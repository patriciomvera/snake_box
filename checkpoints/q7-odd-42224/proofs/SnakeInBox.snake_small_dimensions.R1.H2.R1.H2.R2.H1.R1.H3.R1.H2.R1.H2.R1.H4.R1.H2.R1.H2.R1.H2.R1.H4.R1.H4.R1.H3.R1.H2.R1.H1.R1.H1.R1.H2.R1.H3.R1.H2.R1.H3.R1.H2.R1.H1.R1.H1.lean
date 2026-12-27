import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2470677 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13087473688) (lf 155653) (lf 155653)) (lf 55528088969221) (lf 1468229558850879559) (lf 139104127639781)) (node (node (lf 385041) (lf 117660629778496) (lf 385041) (lf 385041)) (lf 129204361732267) (lf 1794259) (lf 2023603)) (node (lf 10256777031044749778962) (lf 417827) (lf 53332690034775) (lf 572024230268092478)) (node (lf 6375612447) (lf 35738356211743) (lf 486445941139210276) (lf 3350935))) (node (node (node (lf 2483101701) (lf 1278031) (lf 2483101701) (lf 2483101701)) (lf 30239724216359) (lf 1679555) (lf 69826438291503)) (node (node (lf 5435957257) (lf 1695816) (lf 5435957257) (lf 5435957257)) (lf 130303739076749) (lf 1761367) (lf 8523800679)) (node (lf 18143619768341) (lf 34638307680279) (lf 140202833862815) (lf 141304358772929)) (node (lf 14966841503) (lf 140200686117039) (lf 4353927054535982596166) (lf 3162451))) (node (node (node (lf 1237127) (lf 123156577386536) (lf 1237127) (lf 1237127)) (lf 127005875364007) (lf 14027432133) (lf 17248936145)) (node (node (lf 1543675923) (lf 16913129596) (lf 1543675923) (lf 1543675923)) (lf 11745452199) (lf 9076798002144061472918) (lf 8389615707)) (node (lf 119307280507017) (lf 106115288719529) (lf 123710025179345) (lf 3178761)) (node (lf 123705863954585) (lf 106115691421881) (lf 7047274597) (lf 3309933))) (node (node (node (lf 92919001391241) (lf 17047060606) (lf 92919001391241) (lf 92919001391241)) (lf 97318121824393) (lf 53331750395977) (lf 974899)) (node (node (lf 10268876947) (lf 139653412798566) (lf 10268876947) (lf 10268876947)) (lf 106114751783081) (lf 15101272217) (lf 8389607516)) (node (lf 120407194820755) (lf 1126004373065121946) (lf 6778806307) (lf 3178785)) (node (lf 1335331) (lf 1630403) (lf 7449976939) (lf 12886007872)))) (node (node (node (node (lf 1106053) (lf 117657945423896) (lf 1106053) (lf 1106053)) (lf 125905424130211) (lf 8486466157489704943750) (lf 15906676941)) (node (node (lf 1302673) (lf 138551351017536) (lf 1302673) (lf 1302673)) (lf 11745452195) (lf 14698569875) (lf 1859795)) (node (lf 118207768879251) (lf 1499315) (lf 53332690001951) (lf 140204578693311)) (node (lf 6375596055) (lf 69823216672815) (lf 9003074085041039229124) (lf 3211591))) (node (node (node (lf 4630814725) (lf 15302099044) (lf 4630814725) (lf 4630814725)) (lf 56628540203047) (lf 1925327) (lf 17114718443)) (node (node (lf 2951695242168969035784) (lf 15435874376) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 8707709976289488486540) (lf 4353854988144777773126) (lf 7986798647)) (node (lf 396334361072549908) (lf 531458844581576726) (lf 8265145767599913156766) (lf 17248821441)) (node (lf 53330676293663) (lf 17114325175) (lf 4353927053985891008550) (lf 3178845))) (node (node (node (lf 22541666164741) (lf 139649252048936) (lf 22541666164741) (lf 22541666164741)) (lf 1384489) (lf 13758931085) (lf 17248919729)) (node (node (lf 10134659219) (lf 125358687682646) (lf 10134659219) (lf 10134659219)) (lf 16040452263) (lf 6510288983) (lf 16980599019)) (node (lf 6789122479188201341064) (lf 105565532897448) (lf 141302345490593) (lf 3211535)) (node (lf 123705863938201) (lf 141300197744817) (lf 7047274537) (lf 3244399))) (node (node (node (lf 86321394720901) (lf 12214460470) (lf 86321394720901) (lf 86321394720901)) (lf 128104984289445) (lf 12396644407632502292496) (lf 811091)) (node (lf 10268876933) (lf 97318390276241) (lf 6241869907) (lf 9445872513900345131196)) (node (lf 88521223397525) (lf 12953559197) (lf 15772459235) (lf 3227943)) (node (lf 11208532131) (lf 55530505183301) (lf 15906726059) (lf 1695879)))) (node (node (node (node (lf 1204359) (lf 138548666662936) (lf 1204359) (lf 1204359)) (lf 125905424130181) (lf 3246987285079943315464) (lf 15906480301)) (node (node (lf 1433735) (lf 1695939) (lf 1433735) (lf 1433735)) (lf 97318390292645) (lf 14564237461) (lf 16980549861)) (node (lf 100615985488019) (lf 1466515) (lf 105784551419033653416149022) (lf 9445881521099734106302)) (node (lf 10805829783) (lf 11732696719070564040734) (lf 9003074083391570215076) (lf 3195211))) (node (node (node (lf 10000375941) (lf 11544100904) (lf 10000375941) (lf 10000375941)) (lf 96218610196643) (lf 1053962173398220994) (lf 17114718383)) (node (node (lf 10805715081) (lf 14362992726) (lf 10805715081) (lf 10805715081)) (lf 3288719399) (lf 122610110881991) (lf 17114783927)) (node (lf 88520954929301) (lf 105015642742935) (lf 1843297) (lf 3195139)) (node (lf 53330676293649) (lf 140200551833759) (lf 131407143297191) (lf 3342685))) (node (node (node (lf 40133852274697) (lf 1409096) (lf 40133852274697) (lf 40133852274697)) (lf 26940786663433) (lf 647239) (lf 1153052362330144976)) (node (node (lf 12013756563) (lf 125359358771296) (lf 12013756563) (lf 12013756563)) (lf 35737416622121) (lf 5973401625) (lf 17114816731)) (node (lf 7969822190145161576584) (lf 12819341467) (lf 1013431976446263456) (lf 3326223)) (node (lf 106113677861009) (lf 141300197630113) (lf 57731139051561) (lf 3252619))) (node (node (node (lf 112711552868493) (lf 125356540198966) (lf 112711552868493) (lf 112711552868493)) (lf 8560118009301034123428) (lf 15101206673) (lf 2023669)) (node (lf 30238247673875) (lf 11879686289) (lf 14698569883) (lf 1153060609204256956)) (node (lf 720662262378037388) (lf 16980091037) (lf 15772442787) (lf 3178801)) (node (lf 15235113123) (lf 1459221259950268420) (lf 9224444023324234498218) (lf 15436144742)))) (node (node (node (node (lf 1597603) (lf 12215091254) (lf 1597603) (lf 1597603)) (lf 1026915284114751620) (lf 745549) (lf 139104127393965)) (node (node (lf 927837191354318982) (lf 15436636262) (lf 927837191354318982) (lf 927837191354318982)) (lf 103915460059301) (lf 134154915823764) (lf 1040503)) (node (lf 7895918115861830975622) (lf 409620) (lf 140202833862875) (lf 9408965512754617893054)) (node (lf 12819095707) (lf 17114341567) (lf 61029942616103) (lf 3342667))) (node (node (node (lf 13221666949) (lf 11274879016) (lf 13221666949) (lf 13221666949)) (lf 127005338443943) (lf 7315529805) (lf 16040960209)) (node (node (lf 14027071633) (lf 15302516836) (lf 14027071633) (lf 14027071633)) (lf 7449468967) (lf 9076798002144061571270) (lf 1144050110474928310)) (node (lf 88520954929289) (lf 9076653869361651925142) (lf 436900847076180048) (lf 3285391)) (node (lf 88521357631641) (lf 4362584112) (lf 9076843046387410583718) (lf 3318163))) (node (node (node (lf 9740205143287027277828) (lf 15033794656) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 468400752277372936) (lf 1695943) (lf 1153052362061512880)) (node (node (lf 1677893651) (lf 126459138850916) (lf 1677893651) (lf 1677893651)) (lf 1369129474381430800) (lf 5973286937) (lf 2072701)) (node (lf 10537361555) (lf 16845725851) (lf 1153045214162190496) (lf 3326229)) (node (lf 7084274890716363292816) (lf 9445602264933595480224) (lf 15638257833) (lf 1278087))) (node (node (node (lf 112711552966797) (lf 13087801408) (lf 112711552966797) (lf 112711552966797)) (lf 8560118009301034107016) (lf 5839151123) (lf 2007219)) (node (lf 47832447000599) (lf 12953460881) (lf 68725987057741) (lf 69826438225983)) (node (lf 846764701413179532) (lf 139100905906333) (lf 59930162274341) (lf 3211583)) (node (lf 55528088969251) (lf 1026932878448541828) (lf 1639370194860933196) (lf 92369177608216))))) (node (node (node (node (node (lf 286725) (lf 10201137176) (lf 286725) (lf 286725)) (lf 6778298373) (lf 1468229559387799623) (lf 130307900350637)) (node (node (lf 385055) (lf 123158187999296) (lf 385055) (lf 385055)) (lf 11611234467) (lf 1728659) (lf 2056419)) (node (lf 10256777044239291965458) (lf 417811) (lf 69825498701915) (lf 572022031244836926)) (node (lf 2080595991) (lf 69823350956087) (lf 128108474425541) (lf 3178821))) (node (node (node (lf 4630585349) (lf 1695900) (lf 4630585349) (lf 4630585349)) (lf 56628003282983) (lf 1794253) (lf 13503516619794991923246)) (node (node (lf 3288604689) (lf 14362001480) (lf 3288604689) (lf 3288604689)) (lf 6936768500368374268044) (lf 52232641470487) (lf 8523800663)) (node (lf 13745439023113) (lf 34638307581975) (lf 140202699612375) (lf 17249050849)) (node (lf 1318945) (lf 140200686117023) (lf 4353927054535982596134) (lf 3195219))) (node (node (node (lf 1368199) (lf 125355600674856) (lf 1368199) (lf 1368199)) (lf 6715398561535624495238) (lf 15906513101) (lf 16040730801)) (node (node (lf 3422724115) (lf 17046683727) (lf 3422724115) (lf 3422724115)) (lf 12819226795) (lf 9076798001593970114710) (lf 8523833451)) (node (lf 119309428007061) (lf 106115288719513) (lf 123710025179297) (lf 3227913)) (node (lf 123708011454623) (lf 106115691421873) (lf 57731273498697) (lf 3342701))) (node (node (node (lf 684626317392527492) (lf 105565330604086) (lf 684626317392527492) (lf 684626317392527492)) (lf 101716168335497) (lf 53331750395921) (lf 1007715)) (node (node (lf 10537312403) (lf 139654889193596) (lf 10537312403) (lf 10537312403)) (lf 11879702697) (lf 123159866687640) (lf 68727664902236)) (node (lf 14698143899) (lf 1126003272882405530) (lf 7181492323) (lf 3244321)) (node (lf 2617548835) (lf 1728707) (lf 7315742819) (lf 1597575)))) (node (node (node (node (lf 1204357) (lf 123155503644696) (lf 1204357) (lf 1204357)) (lf 125905692565667) (lf 44535120453701) (lf 15906676909)) (node (node (lf 1433745) (lf 139650862661696) (lf 1433745) (lf 1433745)) (lf 15772016811) (lf 14564352197) (lf 1859763)) (node (lf 100615985504407) (lf 12282388643) (lf 69825498701855) (lf 140204310388959)) (node (lf 6375858207) (lf 69823216672799) (lf 9003074085041039229092) (lf 3227975))) (node (node (node (lf 10000343173) (lf 15436316774) (lf 10000343173) (lf 10000343173)) (lf 10846928735012546469922) (lf 1794243) (lf 16040943791)) (node (node (lf 9731940489) (lf 16912449608) (lf 9731940489) (lf 9731940489)) (lf 8707709974640019669132) (lf 4353854988144777773078) (lf 7986667575)) (node (lf 396330512580509704) (lf 531454995955236886) (lf 9371954918371161129118) (lf 1157564759124213952)) (node (lf 35736342700049) (lf 17114325167) (lf 135805726957799) (lf 3195229))) (node (node (node (lf 40133852209157) (lf 12215222326) (lf 40133852209157) (lf 40133852209157)) (lf 26940786663461) (lf 1062963875027648652) (lf 17248886993)) (node (node (lf 10403094675) (lf 126458199326806) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 53332287348761) (lf 16980599003)) (node (lf 7969714099905612644488) (lf 105565532897432) (lf 123709622460577) (lf 3244303)) (node (lf 106113677893777) (lf 141300197744801) (lf 57731273269289) (lf 3285391))) (node (node (node (lf 95117487743109) (lf 13893025846) (lf 95117487743109) (lf 95117487743109)) (lf 128105521160357) (lf 15101206733) (lf 811059)) (node (lf 10537312389) (lf 11879686313) (lf 14967070931) (lf 1153060609606975676)) (node (lf 88521223397517) (lf 16980123837) (lf 15369789603) (lf 3309863)) (node (lf 11476967587) (lf 55530236715013) (lf 16846282987) (lf 14362402902)))) (node (node (node (node (lf 1335431) (lf 139648178307096) (lf 1335431) (lf 1335431)) (lf 125905692565637) (lf 3837319124235667931144) (lf 139104127590605)) (node (node (lf 1433759) (lf 14362894422) (lf 1433759) (lf 1433759)) (lf 103915728511147) (lf 16443449493) (lf 2072821)) (node (lf 118209782145171) (lf 3422855189) (lf 105785658228184424664121374) (lf 9445881521099733975230)) (node (lf 12819112095) (lf 12953575607) (lf 9003074085041038983332) (lf 3244363))) (node (node (node (lf 11074117765) (lf 100066832859176) (lf 11074117765) (lf 11074117765)) (lf 100616656707747) (lf 1679437) (lf 140203773485287)) (node (node (lf 11879456905) (lf 15033172047) (lf 11879456905) (lf 11879456905)) (lf 4228259887) (lf 135804653084887) (lf 16577781975)) (node (lf 84122774184073) (lf 135802505322647) (lf 53332690051153) (lf 3227907)) (node (lf 10625612834976808763408) (lf 9371810785588483047582) (lf 9076870068535266394310) (lf 3211615))) (node (node (node (lf 40134926016521) (lf 1409103) (lf 40134926016521) (lf 40134926016521)) (lf 26940786647049) (lf 778319) (lf 1153052362330144944)) (node (node (lf 14161240211) (lf 126458870415456) (lf 14161240211) (lf 14161240211)) (lf 35737416572945) (lf 6510288969) (lf 2089211)) (node (lf 7969822190145161560200) (lf 12819194011) (lf 1153045214564909216) (lf 3178773)) (node (lf 123705863905425) (lf 7121298999747529801888) (lf 7047028777) (lf 3187075))) (node (node (node (lf 95118293049477) (lf 126456051843126) (lf 95118293049477) (lf 95118293049477)) (lf 8560081976655523119240) (lf 1008921229322190992) (lf 2056437)) (node (lf 47830433718291) (lf 106114751733905) (lf 16846119067) (lf 2089087)) (node (lf 846764701413228692) (lf 106115557073053) (lf 1876069) (lf 3244337)) (node (lf 8338730055520019054755) (lf 15369609413) (lf 1941613) (lf 16912539772)))) (node (node (node (node (lf 873787397950718084) (lf 12886179904) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368103) (lf 876635) (lf 9298226494919463764140)) (node (node (lf 1187857) (lf 16913031292) (lf 1187857) (lf 1187857)) (lf 130303739125925) (lf 1098997070428668052) (lf 974951)) (node (lf 7896026205551489900678) (lf 3355738132) (lf 123710025195679) (lf 17249067261)) (node (lf 14966579355) (lf 106115691372719) (lf 61029808365639) (lf 3178833))) (node (node (node (lf 13221798021) (lf 11274936360) (lf 13221798021) (lf 13221798021)) (lf 127005875314855) (lf 6241755205) (lf 17248936169)) (node (node (lf 14027202705) (lf 15435874383) (lf 14027202705) (lf 14027202705)) (lf 7449600047) (lf 8191327264458147414166) (lf 2056315)) (node (lf 101715631349911) (lf 9076626847213796245654) (lf 436900847076180000) (lf 3293443)) (node (lf 106113677910173) (lf 4362584096) (lf 9076870068535266164902) (lf 3342687))) (node (node (node (lf 84122371432581) (lf 15302230116) (lf 84122371432581) (lf 84122371432581)) (lf 468400752277356552) (lf 1827023) (lf 1153051262549885104)) (node (node (lf 1677893637) (lf 138553766936676) (lf 1677893637) (lf 1677893637)) (lf 97318524526761) (lf 15101272279) (lf 68727732019293)) (node (lf 120407060603027) (lf 855787295240175770) (lf 1859683) (lf 3211543)) (node (lf 8264866511433774596240) (lf 9445602264933327044768) (lf 15638241449) (lf 11275395112))) (node (node (node (lf 918820095555379332) (lf 12885491776) (lf 918820095555379332) (lf 918820095555379332)) (lf 163834346455083) (lf 6107586579) (lf 2056439)) (node (lf 47832446984211) (lf 7084346957107568115856) (lf 1567305453124927564) (lf 572024230805094494)) (node (lf 1302559) (lf 1135012671898615964) (lf 486445941139456068) (lf 3244351)) (node (lf 6778298403) (lf 1630279) (lf 15906726117) (lf 11543969816))))) (node (node (node (node (node (lf 286739) (lf 10201194520) (lf 286739) (lf 286739)) (lf 10773348921001831055364) (lf 963883583311200390) (lf 139104127639725)) (node (node (lf 1216014783430770704) (lf 125357211287616) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 129204227498147) (lf 14698602707) (lf 2056403)) (node (lf 87421443301523) (lf 3691405347) (lf 53332690034719) (lf 141304358756543)) (node (lf 6375596059) (lf 69823350956079) (lf 130307497681093) (lf 3227973))) (node (node (node (lf 2483200005) (lf 14362574934) (lf 2483200005) (lf 2483200005)) (lf 56628540153895) (lf 1925325) (lf 13503584176538449985582)) (node (node (lf 5436088337) (lf 15033172040) (lf 5436088337) (lf 5436088337)) (lf 8707709976289488486564) (lf 47834326425623) (lf 8523800631)) (node (lf 48930482233367) (lf 279253416822489110) (lf 140202699612319) (lf 17249050817)) (node (lf 35736342749209) (lf 12819292335) (lf 4353900032388126785574) (lf 3227987))) (node (node (node (lf 1630343) (lf 126455112319016) (lf 1630343) (lf 1630343)) (lf 8486285992611741450374) (lf 14027432077) (lf 17248919785)) (node (node (lf 5570207763) (lf 17047347326) (lf 5570207763) (lf 5570207763)) (lf 16040452267) (lf 1777753) (lf 8523833435)) (node (lf 119309428072601) (lf 101717107875993) (lf 141302345490641) (lf 3244301)) (node (lf 88521223381137) (lf 141300197744829) (lf 57731273498665) (lf 3162479))) (node (node (node (lf 756683911430455428) (lf 13087719478) (lf 756683911430455428) (lf 756683911430455428)) (lf 128105521160359) (lf 53331750363153) (lf 1007699)) (node (lf 86321931657349) (lf 12953460911) (lf 1794139) (lf 8389492828)) (node (lf 14698111123) (lf 1126004372394033306) (lf 6913024035) (lf 3178789)) (node (lf 6644080675) (lf 1859779) (lf 7449960547) (lf 1105992)))) (node (node (node (node (lf 1335429) (lf 125354526933016) (lf 1335429) (lf 1335429)) (lf 95119098552453) (lf 40136939708425) (lf 16980484301)) (node (node (lf 1695889) (lf 1597512) (lf 1695889) (lf 1695889)) (lf 15771984035) (lf 14564352149) (lf 1728691)) (node (lf 118208171548823) (lf 12282388627) (lf 69825364451415) (lf 140204310388927)) (node (lf 3468267126628559306774) (lf 11732417495893667069982) (lf 8707908163813707907236) (lf 3342663))) (node (node (node (lf 11074084997) (lf 16912711804) (lf 11074084997) (lf 11074084997)) (lf 10847144907794660253730) (lf 1925315) (lf 17114718439)) (node (node (lf 10805715085) (lf 17046683720) (lf 10805715085) (lf 10805715085)) (lf 8707709976289488437388) (lf 4353827965996922093590) (lf 17114783975)) (node (lf 396334361072549896) (lf 531458844581478422) (lf 9371954918370892693662) (lf 3162371)) (node (lf 53328528744465) (lf 17114325151) (lf 131407277777095) (lf 3244381))) (node (node (node (lf 40134925950981) (lf 12886310976) (lf 40134925950981) (lf 40134925950981)) (lf 22542605918217) (lf 1695823) (lf 17248886961)) (node (node (lf 12013707411) (lf 138552827412566) (lf 12013707411) (lf 12013707411)) (lf 8781505959783715651750) (lf 5973401673) (lf 2072827)) (node (lf 7969822190145161576596) (lf 101717040758936) (lf 141302345441441) (lf 3260687)) (node (lf 123705863938193) (lf 141300197728433) (lf 7047258185) (lf 3309935))) (node (node (node (lf 95118293082253) (lf 117659958689846) (lf 95118293082253) (lf 95118293082253)) (lf 128104447385737) (lf 123709085556881) (lf 679987)) (node (lf 702645114753925252) (lf 106114751766673) (lf 16846151899) (lf 1153060609606910140)) (node (lf 86322065875085) (lf 12684992669) (lf 15772475619) (lf 3326247)) (node (lf 11476983971) (lf 1459208065542299652) (lf 16040943787) (lf 15033491552)))) (node (node (node (node (lf 1335443) (lf 11275567144) (lf 1335443) (lf 1335443)) (lf 774711505958748292) (lf 3837319128084159971336) (lf 139104127590573)) (node (node (lf 1695903) (lf 15033983072) (lf 1695903) (lf 1695903)) (lf 97318390292621) (lf 134154915823812) (lf 2007269)) (node (lf 118209782210711) (lf 3355738132) (lf 105785658223678075989245982) (lf 9445881521099197104318)) (node (lf 14966595743) (lf 12953575599) (lf 1892455) (lf 3260747))) (node (node (node (lf 13221601413) (lf 105564391079976) (lf 13221601413) (lf 13221601413)) (lf 127004935774371) (lf 5436448837) (lf 140203773452463)) (node (node (lf 14026940553) (lf 15034081376) (lf 14026940553) (lf 14026940553)) (lf 7449485359) (lf 119311441649815) (lf 16577781943)) (node (lf 101715094462613) (lf 7010591510958326464662) (lf 53332690051105) (lf 3252619)) (node (lf 10625756950164884619280) (lf 1581121) (lf 9076870068535266394278) (lf 3244383))) (node (node (node (lf 40134926082057) (lf 1695916) (lf 40134926082057) (lf 40134926082057)) (lf 468400752277372964) (lf 909391) (lf 1071986469257216176)) (node (node (lf 7748434236364146507923) (lf 138553498501216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1369129474381430824) (lf 53332287234073) (lf 2056427)) (node (lf 87421711769747) (lf 16845889691) (lf 1153045214564843680) (lf 3195157)) (node (lf 123708011454617) (lf 9445602264933595545776) (lf 15638257893) (lf 3219847))) (node (node (node (lf 112710479093893) (lf 138550679928886) (lf 112710479093893) (lf 112710479093893)) (lf 8560118005452542083208) (lf 1728595) (lf 2007267)) (node (lf 30238650343447) (lf 12953460905) (lf 1126021967331868826) (lf 69827243663455)) (node (lf 846764701413228684) (lf 139101174472877) (lf 59930162520101) (lf 3309873)) (node (lf 1351717) (lf 13758931077) (lf 68726792478821) (lf 17046757502)))) (node (node (node (node (lf 1089541) (lf 1597596) (lf 1089541) (lf 1089541)) (lf 30239321546787) (lf 1486246157188972620) (lf 1957999)) (node (node (lf 2214731785) (lf 17047249022) (lf 2214731785) (lf 2214731785)) (lf 130304812884139) (lf 134154513055892) (lf 974935)) (node (lf 7896026205551422750854) (lf 294932) (lf 140202833862871) (lf 17249067233)) (node (lf 12819095703) (lf 106115691372703) (lf 61029808365607) (lf 3244369))) (node (node (node (lf 7231862348606289805445) (lf 13892911144) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100617059360931) (lf 7315497029) (lf 16040927441)) (node (node (lf 7674638256168252833928) (lf 15436734566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702695) (lf 9076798002144061571222) (lf 8523849851)) (node (lf 119307817394327) (lf 9076653869361651826838) (lf 436900846807679008) (lf 3326211)) (node (lf 123705863954589) (lf 35738289045536) (lf 9076870067985174806694) (lf 3178861))) (node (node (node (lf 92918464454789) (lf 15436447846) (lf 92918464454789) (lf 92918464454789)) (lf 92919941079177) (lf 1958095) (lf 1007735)) (node (node (lf 1243006692703223812) (lf 139653278580836) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 106114751783085) (lf 14564384921) (lf 68727664902236)) (node (lf 14698127515) (lf 1126004373065187498) (lf 6913040483) (lf 3227927)) (node (lf 8265006124671624773776) (lf 9445602263833815416992) (lf 128108541542568) (lf 1409159))) (node (node (node (lf 918828891648401540) (lf 12885549120) (lf 918828891648401540) (lf 918828891648401540)) (lf 96218878664867) (lf 1522266157846519826) (lf 2023651)) (node (lf 47832447049751) (lf 1466419) (lf 1567320846287716428) (lf 572024230805094462)) (node (lf 2214846487) (lf 1564735) (lf 486445941139456036) (lf 3277119)) (node (lf 2751766533) (lf 56630687899719) (lf 16980484331) (lf 100065759117336))))) (node (node (node (node (node (lf 141839281831940) (lf 13892780056) (lf 141839281831940) (lf 141839281831940)) (lf 95119098552483) (lf 1035941177349128326) (lf 16980484325)) (node (node (lf 1187975) (lf 126456722931776) (lf 1187975) (lf 1187975)) (lf 15772000427) (lf 14430134419) (lf 2056371)) (node (lf 100615582834835) (lf 3691405331) (lf 69825498701911) (lf 140204578824415)) (node (lf 4228112407) (lf 69823350956063) (lf 130307766132933) (lf 3342661))) (node (node (node (lf 4630683653) (lf 15033663584) (lf 4630683653) (lf 4630683653)) (lf 56628540137507) (lf 1794255) (lf 16040943847)) (node (node (lf 5436219409) (lf 15301640264) (lf 5436219409) (lf 5436219409)) (lf 8707655931444491223180) (lf 52232641372183) (lf 7986798679)) (node (lf 18143619751945) (lf 531458844581576742) (lf 140202699579551) (lf 141304224555201)) (node (lf 53328528793625) (lf 12819292319) (lf 4353927054535982366758) (lf 3277139))) (node (node (node (lf 1122313) (lf 138549740404776) (lf 1122313) (lf 1122313)) (lf 8486322024707295297670) (lf 15906480325) (lf 15906709713)) (node (node (lf 3422740499) (lf 123159664394326) (lf 3422740499) (lf 3422740499)) (lf 12819226791) (lf 53332287348809) (lf 17114833147)) (node (lf 119309428007049) (lf 106115288604825) (lf 123710025113761) (lf 3162383)) (node (lf 106113677893785) (lf 141300197744825) (lf 7047274569) (lf 3211631))) (node (node (node (lf 147339658502148) (lf 12214403126) (lf 147339658502148) (lf 147339658502148)) (lf 97318121808009) (lf 12396576851988690042896) (lf 1007667)) (node (lf 10537345173) (lf 106114751766697) (lf 6376104027) (lf 1153060609606975724)) (node (lf 981871590655615122) (lf 12953559213) (lf 15504023779) (lf 3211559)) (node (lf 3615787041520735256611) (lf 1613893) (lf 8255299691) (lf 1105999)))) (node (node (node (node (lf 1597573) (lf 126454038577176) (lf 1597573) (lf 1597573)) (lf 125905692598437) (lf 3837319128084159971396) (lf 16980484269)) (node (node (lf 1302663) (lf 1597519) (lf 1302663) (lf 1302663)) (lf 1053937981860438178) (lf 14161584277) (lf 9224480056518695862450)) (node (lf 118209782161559) (lf 1466531) (lf 69825364418591) (lf 9445881521099734106334)) (node (lf 10805829787) (lf 11732696719620923834398) (lf 9003056068993060733092) (lf 3162443))) (node (node (node (lf 13221568645) (lf 17046929534) (lf 13221568645) (lf 13221568645)) (lf 10847144912193109418018) (lf 1925339) (lf 16040911023)) (node (node (lf 14026940557) (lf 14362001487) (lf 14026940557) (lf 14026940557)) (lf 1433647) (lf 4353854988144777674774) (lf 17114783959)) (node (lf 396334361072533512) (lf 135802102669463) (lf 9371950412022486253726) (lf 3187075)) (node (lf 53330676293657) (lf 140200551833775) (lf 131407277777063) (lf 3277149))) (node (node (node (lf 22541666230281) (lf 1597612) (lf 22541666230281) (lf 22541666230281)) (lf 57727112241189) (lf 663631) (lf 15638077617)) (node (node (lf 10403111059) (lf 139652339056726) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 48934106505241) (lf 17114816747)) (node (lf 7969822186296669536392) (lf 105565532782744) (lf 1153045214564909264) (lf 3293455)) (node (lf 123708011454621) (lf 141300197695649) (lf 7047258153) (lf 3342703))) (node (node (node (lf 112710479126669) (lf 123157516910646) (lf 112710479126669) (lf 112710479126669)) (lf 6789194545579406164104) (lf 14027432081) (lf 549504032302579762)) (node (lf 1237015) (lf 12953460909) (lf 14967070875) (lf 1139548161054703804)) (node (lf 6936696433977169445004) (lf 16980091053) (lf 15504007331) (lf 3195179)) (node (lf 12013854883) (lf 1459221259681832964) (lf 16846250155) (lf 15301927012)))) (node (node (node (node (lf 1597587) (lf 1409180) (lf 1597587) (lf 1597587)) (lf 1026913085091496068) (lf 3837319128084159954952) (lf 130307497500845)) (node (node (lf 1695919) (lf 15302418532) (lf 1695919) (lf 1695919)) (lf 130304007577771) (lf 118761350267028) (lf 2023543)) (node (lf 6715326495144419672198) (lf 409636) (lf 123710025195735) (lf 9445881518900173848766)) (node (lf 10671579287) (lf 12953575583) (lf 61029942616135) (lf 3293515))) (node (node (node (lf 11074183301) (lf 13087604776) (lf 11074183301) (lf 11074183301)) (lf 100617059377319) (lf 6241787981) (lf 9372022478413690945710)) (node (node (lf 11879587985) (lf 15301640271) (lf 11879587985) (lf 11879587985)) (lf 4228243495) (lf 122609976533143) (lf 16577650871)) (node (lf 119307280507029) (lf 9076653869361651925158) (lf 53332689952801) (lf 3260675)) (node (lf 10625756967207516225552) (lf 35738356162593) (lf 8781695141208057757862) (lf 3277151))) (node (node (node (lf 9740061028098951421956) (lf 14362706006) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 468396903785332744) (lf 1712335) (lf 1153052362329948336)) (node (node (lf 1220629) (lf 139653010145376) (lf 1220629) (lf 1220629)) (lf 1369121227842846736) (lf 6510288921) (lf 2056411)) (node (lf 10671595675) (lf 12013887643) (lf 9445746397715736690848) (lf 3227925)) (node (lf 123708011454609) (lf 9445602264933595545760) (lf 128108608659625) (lf 10201653272))) (node (node (node (lf 112711552835717) (lf 139650191573046) (lf 112711552835717) (lf 112711552835717)) (lf 8560118009301034123400) (lf 6107619411) (lf 2007251)) (node (lf 47830836387863) (lf 11879653521) (lf 68725987057755) (lf 69827243663423)) (node (lf 846763051944411276) (lf 139101174472861) (lf 59930430971941) (lf 3326257)) (node (lf 2751766563) (lf 15369543813) (lf 68726792429645) (lf 10470227992)))) (node (node (node (node (lf 1409359877) (lf 1278024) (lf 1409359877) (lf 1409359877)) (lf 56627600613411) (lf 1695949) (lf 69826438324327)) (node (node (lf 3288473609) (lf 647240) (lf 3288473609) (lf 3288473609)) (lf 130303739125901) (lf 134154915709076) (lf 974903)) (node (lf 1253401) (lf 1499191) (lf 123710025162911) (lf 17249067201)) (node (lf 14966579351) (lf 140200686117047) (lf 61029808136231) (lf 3342673))) (node (node (node (lf 1122439) (lf 117659019165736) (lf 1122439) (lf 1122439)) (lf 127005875298467) (lf 7315628109) (lf 16040927409)) (node (node (lf 1204243) (lf 16912449615) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 9076770979996205891734) (lf 8389615723)) (node (lf 101715094462601) (lf 9076653868811560468630) (lf 436899747296051232) (lf 3350935)) (node (lf 106113677910169) (lf 4362469408) (lf 1908841) (lf 3244397))) (node (node (node (lf 92919001325701) (lf 16912842876) (lf 92919001325701) (lf 92919001325701)) (lf 128104447402149) (lf 1712209) (lf 974947)) (node (node (lf 86321931657363) (lf 138553901154406) (lf 86321931657363) (lf 86321931657363)) (lf 11879702701) (lf 123709622509721) (lf 8389607532)) (node (lf 10671579283) (lf 1126004373065187482) (lf 7181475939) (lf 3277079)) (node (lf 8265006124671624741008) (lf 1614019) (lf 1925227) (lf 12214919222))) (node (node (node (lf 253969) (lf 13893107776) (lf 253969) (lf 253969)) (lf 11745468587) (lf 1761491) (lf 2023635)) (node (lf 10256632915856673923090) (lf 450611) (lf 1826911) (lf 572024230804963390)) (node (lf 4228128799) (lf 35738356211759) (lf 468429893160960036) (lf 3326271)) (node (lf 6778331173) (lf 1468220762757857351) (lf 15906726061) (lf 105563317338136))))))
set_option maxRecDepth 524288 in
private def p2470677 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e3c0ab835b06be1a0418785ed0e2129be53788d095731c7c31686528ec31d840424ab781de285a55ac08503661d863a387d30ec12ace305820f0b192ac63198710898329ec46244bb897619fc2604aaf81de0532556c38f13f327e4042474d8f961d32555c32309590d8631689cf14b50d6e1b0868706b52aa60fa890694631a645184aa783fe216a552c2ff12312a8e34e869f10d92a863088656953f0d9c1ec4a9d86ce2a6e1cc83d89533068c1ec4a97868e0f7254ac2ff12252a4e0fa8a4c95230a142f84a8f86fa0d724c4c339066e042c4c44a8d846e0cda514c69914512a2e07784aa95130df4077833c950f0e741cd8098950b0da440c4a838732164a540c6850e1d24ae49585d30b8e2112495c92b107125664c785210b251c5e1798958875f0ebc1d880988e2b018405e45938e2e19ec38a458d8b2619d42c64a7f949a21ba53ec661063129ee35e86e094f3159c52d4a7793820c6253ac903029529ce0778a7189fe12f2537c60b055929b62b385690c6d17b62f6828e94d7081c14182a294d30a0c0f94a678ce219d411c862f0b692756338867513a9299623b85010951298e35e86fe94bf01b452f4a618ce619e44df86f114bf07140bc4a5d8fa61cb400347858fa21e123a1c7d10e85296e356862d0b6525761a0895c94b312fc26084850a55295e24e849708fe138a3ccc7990839295617f832a84c70ce4131833e94a7119420a495f86760ce4163895e93ff1b544ff449f86fa0cfa24bc4970cee127a528c67b066d293e2b185651209293617f8316949703d40788734949307fc4834a4783fe2372522c0f90d560ca2521c3fd0b49290617682dd01311d263a48084862b07fc18a4a3f8aba168251ec903093928e63428673147128ee3428673092a050c24e4a398ab2110424a4a3784760cda51ac5d50b1528ce089833a94631a7c43b47938f261072517c10f097d28b60878338945701540974a298d362382513c10f068a0ce2512c1f50635288e2eb858a9443068c1df4139827209ba50fc233066d28761f985908f2b1ebc39cc41d0e721e5250dc0790559286611285a4942f015426c812a942b1a4434186e694271b8c508c6630af9283e087833a92331aa448c4a0d8afa282e33186de941317141128254940f0cfc502c35d06b61b5c501c19702cd280611285cb04ad27fe184839306bd27f60e882f3068e0f6a4fdc085072227e63a687cb0ef927de0ca89f5816e02623a9c00701ba1cb43e9875293e70fcc24a49f1890212724f7c69504220fdc2c749ed821a12f24f5c3990e2127a6313856d0b65279e28b848509712796085809893c7068c1dd49e185fe0ca24efc21904e527761c186fe85c70b8c04c49db8d7a1b724ecc0d71211275e2fd85690b11275611d85b893a703a424d49d18c5a08ec2da49cf8d061c424bcc6c712f11e3e17c82e501311cbe397878f083927362ae857c93971f5439849c98d7a1b7a4e3c5e10bca15ea4e2c19b09de14aa381c4130142103a380c7030cba1c024e1c6610cce1bfa378c6790ce601b44df46ed8dda19cc37849c18cce1b824dfc9b5013226f60ab83a706bd26d613f89b49377038c24e49b982b2252a4dbc791083926d61d2835c93671ac419c490d875624324d8c607110926be28e86af0e2526b604f83be93570a0c1b149a981ce269e34989a588fe12624d1c1c9029526861848157074e25ca4b3c39512cd267e28386fe933b063c4c2c35f06c6064c4c2499b85b602624ccc3a90671265e11b83a506692656073814a93271a2424c49918d260ddc375498f87420e8c04c498d84ee07a413c498b87260ce24c4c2370131261e175820f04f1261616180989307082413a49818ace16224bfc6150b1525f622386e692f71b1c37349798c5a1c424bbc6d306c925d62d8871892e70ce44b8c67b06bd25be119830b067525b61cf86b10e2125ae34f896985fe0c9a4b3c3970131257611b895d07362596340833c92c708cc185833492c30afc4afc193013125761cd833492b70b8411b827692b30b8404c495784f209dc0f4821892ab120424c49538d261baa4a8c6af0979253e17582f510991dbe3ea876e929b15742e0857e9297120c06a494985ea194a4a3c8390bb6229a4a2c19b02cd250e042841d0e921f543c84941866e0cec0ce8118927f0e0c1dc493d88fe12fa49dc197019e045a49cc5070a7524de0cc84f4926b08942d149338c160bc415680af0cb524c626888a2925f11fc25c492d81c2120c24c492b8b9222a2494c15706bd249e35485a30cd60caa492c0b504e5248e03682ac8ea31e3439fc0850e7e1d42490c85106e6207a48fc1f5062d24760f682469237070c0eb809892330894193491788fe130a478c6a911e12456305858a922707fc18b4911835e0eea487c4710aa924361d68098921712243474735800e021439887d50e911cce00387350e65242617f8318920f0bfc18d4905800e107439987d10f25240e06b8318920317cc36f48ff859e0ee247ec47105ee196239ec0070e7e1cf247dc08505ae1d1c3e9877091f30dbc37448f786da0d4c15448f5839a06f404c48f38bb208ec13b442d885a006a478c2250b4619ac19348ef8d5603e426584ac91db03f4284838111d712ac336832891d3132426b880891cf239c46384cd1149239e26484d31145239643684c910dd) (ReplayFast.packedGroup 6 0x6400b87c49713119c29e43c786760f1c19f4b878d9218043774b85843603bc19f4b6390fe2d8a5aec00f16b92e0e1fd861d0b652e061c283870e752dfe2ae85c50af92df6233872f0f352dee06b8b7981de04aa5bbc86b0032003c00b883696eb0f9c2bf499f8d46267a5b9c73b0f1610025b8c6a9044a17145b7c55d0b492db61ba860f0dd92dae02781ad025d2da6024825696cf21543068b5f801e2d7a5b2c0170fa12d8e00c8017001e20725b0c0850f9a188a5afc01700321ee25aec019002e1f4a5abc22116ad2d6e27f871296b303e44404b57843a292a3a8c4510ea2100a5aac8d10b9e21025a9c36d00da0a8a5a8c6730d0a12625a7c8b30e692d36238871d0ab12d2e1b6892296931af453183bb07721b840c084e70a22028c39f87ba968f1e0439a49938cea264a5a2c3090506081c11981f30cfa0cec19b810b074a026403082e904dd2d0e0708107020a05244cb806101310b761c9836706862d0c1e982dd1482042c59f4b4385ce0d1c1e94b418d6e059c08a819b09792cfe1848335067219ec35a835d0506091259ec28315ba006259dc2ef0e520f62565c3111596005a59cc8b509ae201a595cb2b11692cde45084d311692cd6339835e9667204c26b88d69663006c26b880091d323a446384d110152cbe36b84f4965b235c26488ce95e713145798b2b899222c2594c86709b21ff2593c813164b13644564b2386ce0d4c1e482a892632c8c49888029647133426c880896432c8440584d911492c8626b84d310052c7e25d84bd0d66101a58ec6950ad21a3a4bbc309075225da58dc311061e10aa58cc30106061cca58bcb150552112424e4b15888e1272589c67d067d2c4618483a90da60d72587c05d01792c361b382dd05da26da4b8c68112e12c0628185070f321ce43a7873d0ac219ba54dc6950b2126fe188894a820b0c44241810502be03524dbc9670132055c1ad499d861e0d8a48ec1530292137408e489d8cf21a3424e45bb902a07fc41445b78b6e19f42dd489b82ca10aa44cc6790d1a0c3c44bc3df0939225613f82830f4e02623b2c03500f5081652e87330eca1e4c2fb820491270aa415185ff0c1600640078216912321fc143800f10fe0a0c14380171039223e38f8a9a911b0db44df4865811e267200dc7ed0035213e3f9886490031f5c40048378fbe213a40ec7e1106d1f663f5881c8fab1fc43ea47d38fb21f4a3e8c7ef0fa11f2e3fa87ca8f8b1f6c3e247b98fba1ee23d5c7e50f5521e63658b0c88631fa421847818fce1e021f0c04507c11f8e021891c88131164204440588b21012203c459080d1e9e3f487a688071144201440188a210021ffc45107fd10c63f1843080330064218400f801e10c200bc0170861006e44a801a90cb226c00d48019002006a427c865003520de43c801a903b224c00d47d59132006a3e9c81d00351f4644b801a8f97227400d47c5906e006a3dcc84f00351eae446801a8f4f224400d4781911e006a215c42b00350f861f0801a87c70f8c00d44218842006a1efc3df00350f961f2801a8eff1e043bf47778f021dda3b6c7810ed91d663c08758883b1ee420e40858f720212003c7b9000d1cde3e5873688fb1f4423e47698fa21da23aec7d10eb91d5e3e887568f171f443c5474b8faa1d2a3d2c7d5136d1cc63ea87308f471f543d547558faa1d523cbc7d30f2d1d1e3e987468f431f4c3e2447d8f4a11f23cbc7a108f91d3e3d3847c8e971e8c23e441d8f2e1072042c74f01091d1e3a380848e771d2c04240078e76001a39bc737000d29861b68a6095372c0454d4989868a2622503c309140d26fe18489be91db1aac4764abb85de2aea3c8c4550f211bc61b686f0933b02544ce4973861225ca580c2ef16012c3624084f4939b17044e649b5861226d24cbc309132d261e2ed898692b70d044ad462588aa1892233c44f08cd188e22a86228a2b114c28a451188a61442289c4530a2511a6227846894cf17645334a6d88ba29b257fc3a915fd27de22d89f693e31a4c4f84065807e0192031c03f00c511ce22b84728233010408c411d8082047208bc041022d046e020811a923b0b0448e424580860912121c0430485091e02182468a57116c29543f987be0fe2297c45b0a5d14a622d85288a5b116c296440987c21022202c3e1080918de22e8636880f0f8420345ed858a17b24e2c45b138924ee020893a95e7116c22b8af296170e7c38f83da961315742d14b078cba1b82582c721160714742a9474d8e9a02124e5c00713961d6a580c71f15392bfe3588afd8da61c6257dc303060207f439949f993f20e3257cc0f906552bde33e86710b212bd611c82cc8e631cc40034af38aa222d2578c22504ad2bbe30e85a292c302dc4b0413b866e04ec19f4aed8ad607ca575c6830b692ba6335857c95cf044c19c472d800e081439687d30ec925d64ba833e95cb15f4571c66b06352b8617882df01312b7e141835c95bb1b541ae4adb850a07ca3c8c41d0c461e443ea87c695b31adc08a833895af010402187f50d620cfa56ac10f09752b4e184804100860cd2568c309159f0db45654acd86122b2e36a828706b92b263148710958f1fe40ff880c958b182c2c64a9b86d22aec54d4ac38d020d72560c16706bd2afe1a683dc955f2abc1944abd8a1e14344a14abb8da60e641b482e50e3e)) (q (ReplayFast.packedGroup 6 0x170c5b74d27890e044c2614d2588ca06c429f4d2388ca14f2690c36d02b205da521c5c30aba290a68fccd918e9347623284169a370fa41f589049a33141c4cf86650951067619d819d066d345e35e86fa9a2b1b4c1d487109a270de44264d0587ee3412688c04100860cea687c9b712ed00b6138802d04ed3436174805d1a17083413c4a1f8616287a682c9ef01d633e6344849c93ff2f8425649b7819e33e20cbc30907260da419c8337046e08cc68282e705e602644db819713fe0a3a684c6a1070a188437e4d07842209e2682c369194e0f4a681c03f008609da680c3a10c621c42545c4ff151533fe3528ba50e92142c37f4cfd88ba116c3874cfb835e339267cc197023133de06d804b025d33d626d849899e71464368871299e30c2c11f833a99df0534015815099db00341224ceb86160f825aec00b002a085a059c271016609d2519c30d146525962b3821104120f842dc482390462d7219ac965066933a61fe86a30a0e168433186fa93bb1a644ee4ce788fe136c3498c0c93eb063c4fa4ce580aa13540974ce38d9a1b5c5d84ce185860b1c0f94bc18da21abc5e04a8188b2116c22e86af1502130a66fc489019613d266ec017001e03b266dc1ff0606036418d4cd98d7e17d436f4cd796320c5a66ac7930e9e1b0c3374bdd8abe2f7219ec34705e60b84543809902160cf2669c10f0d6e137449e4cd18cce1b7a4f2c6b513c9317e1f38c5f092d2b8e24a849907ce035c571857e999f29743c183ec999b32ec2be4b7596ea125a665c18b0a7933261c18a62998f0d140858150998b0d144794cc382a606440a74cc1856614fc29d80a703161cea65fc6930dcd32f615a82b10b4525e638d86ad12f132ee335891299730c5c65bc66b0afd32d60ff82d6996707ec3994cb18baa159c3488588995f18343774ca78396329a656c6270ada16d2655c2eb143532a633284aa994f06ec04c4ca58ab62a6a53cc5d514f131ae63586de9947147438e870e994318b4356870f03421c4264fc0a1013a14f264ecbe10951326e32b859308e2148404c495985f21e3c31f895899330bac3294c9783c60c5a64ac37f070223ea649c0db01b21cc2648c2ff1489323e0d3812c991b0ff42574c8b8f66144a644c1ad0259321e110821d0e693216627831899031aa407c84cf07fa3202641c3050e9132061958c7f8cda12b25edcbdb025931f61c186a512d131c617f8c71077131ee073849698f319fc24d4c7789ee1b043704c758dc21b7c21f8c7389ee1e4a638c32704960c5a637c3b9077e308c1bf81b1128531b616981b1077d31ae331857a98d30c7418b8c6781b62c62632c7490e761cc458c80d906312ba65748316989b31342bd4c6383fe1602630c1f518bf035c18e4c5d870a0e1c4a14c5b87ce127257dc31d15f60c62544c3bb151204b262cc02b006e09d262bc21b0b4d3156230894298a7030407f4c51821e28bc25d868d0e0a0ce2627c0d70931313633186dc9897009c3a94c498a0e14244fd49cf86161ad411f833e833f1ab4316871d139e16f208bc4bf0972067c0648116988f12ec25f8a590d1a068456c4c4587fa169a61fc6c3187d310e1f58b18988311fc24a4c3f8d8a250a61ec0ef097530ee33485a0987315b43474c378d8a1bea61ac0f90996291433684aa96ff07fc5bf4c3387fa1682618c6cb0dd528661fe8a18985f082c109842c985b159c2dc4c2b81de13fc58f4c298d1a1262613c6cd175d30961b2835d06d2059a611c381184306a41dd410186560c9c39b81870ebe040260fc0d70346054a60ec7310f120ffa60ac2c11829306e101831a9833305c4278adf861e2b7a60bc31102b20d7a609c6a5182530560f6828e85c70bdc1714c1385fe0e0c194498b8612262a608c191022d303e0738498981b1254605c499181300e41fc4c0788d61562602c1ef0485300e33386fc93cb0d0c5438337067209044f24c0188ee11e44824bff851a07ca5fec30b061a0f7a182c305060e1cc250cc5cb143219ac48c4a198d522862550c2f108de2a825fdc6af09c22fe628e892e97ef19d4344849a97eb0bbc1b983d897e71a8c28386fa97071a8c2548b830df52fc6164824297df21641b9882697db19dc2c44beb86fa164a491c2ed12452fa6036817897cf0ae415a825497cb0ad43c84be38c3e16825f0c6690b492f7e31486cf0e1d2f763c985610e652f6e191825897b30b441c283b897af1ad42b7823f0b692f562f089c8976b1d2404287310eea0b645da4bd3820604b25e8c085179f1dd416c47c18bf210743e04bcd814604ba5e5c2d303560efa5e4c1a701ea04b23cac79509f526ce1cf89b2978f015420a4bc58246095a0fcc56103f12f0e4298942978312143474b57864e2d5c1944bbf83561cea5dec56b0b212eee024820104b52ee6039803c976f06941dd4bb584b6078c12c4bb380f2112a5d8c8c10032003c00b884e975f1a4430386e696cb1b24365860716c92eb63068b6296cb22e43068019001e2d925d5c60710b52ea63038828974f06bc1df4ba587160e243a441f983f215f25d1c1a71743061c0944b9f83fe0c725cec255004209625cdc05504ad1416282853a97330f8c1f2868e972f113c229853c972b1c9438d888a9727185434886ee9397272c0814b9182fe060437f4b8f8ec206da5c6c45508a61bea5c5c83d001e) (ReplayFast.packedGroup 6 0x36ec226845b08ba1c7445a86df0dca336433386c109f20c5c18c879903f6080c57f873d10d63716060832a9b87116434c869b118a29e445e4dc1917a08ec4354dbf86fa338257ec37d15f935c64e4837d0b26231267ec6c70e3633f214fc6b119f90a5e213842916ce0a5a14ec5d91ab10a5e42a829d053e0a5c30588b90aba230414d85950be611342e08a0d0af61b9436f8cd9040610ec36087930f0a2dfc1f6883d089a116c22e8a0d0af6272436f8cd903f60f9c46286670d822bfc18c8d1b0fc6035c06c827104e6125c0a38806853f230430588b9053a17cc32287a710d635c443f829f0d5216fc2ae844d08b6117412488a10af60fa436f89c919b2199c36088c50f32164c3bb837d064e0eec1dc82b101460b5a6b8c5f30c8a36ec541c45b08ba2a0a48bc30701e20caa3d3c45b08ba2bfc6dd429f96fe20f214ec8bd053e22e4460829d079f117422d8aff1b3a231214fc4290c16175460a8d58853b21ac46088bd0be610a420f85730c360a0c14d8297053e0a746df883d0bb2117422b86591ae223146ac821b08b2109c214845b083e25ac1c1887f0e52208c3d381a3079e36f413c88071672011c09680ef01f222c435989168f4f05d40bc815901d61e9a6b8cd5904361a7c22d845d0da61ab438c837d1ae21b7a6dfc429083e15cc30d8283117a23042f980970492090c6ac86451392231436986ad19f936f62138429083e071c4114dbb939223124a9c37112a536e61c18c9093eb06746968098827727d415e813a9b6f2b8430882a893370b3c4cd4d718cce0c9a196c1ff11b10c961968661064904d635a823f139e04d419b4b538cd6197c1934a7394e61bfa59ec69f18e126ae11a8d7093370df41dc42a18506004c1b682a106b6055c570836d002600344d582a1167a01e4141835b02ae224c0098a6b05d2266a4cec2a9054617cc0fa857c85430a845a9899d06aa36d25a9c36d002600344d58283054225845a949538d9a254a6dac30f05060db41ae836303320a84009800d13562b845a9cb531125287610586171439338635e899e933b0db40ba43b38c0636d2150c283002600344d5836d061e01e4036801912ce24342b8899d0daa066444683b319c20b2c15085f096a70a0c009800d13560db4187820714d62d4c03c80190ae2267467081990131181630c86050031224e1548611112536d630b80189b67197436f4a5380a6294a6d8c5cb044a0ff435584cd123216942d386690df212a2649cd5d0256324c3a44daf82e605dc056807c9377120c4dd49ab86da057436b8b1b135536b61ca835a9b171b34375416d90d605b40e587df12ce362a6d5c441092d36a63438d009b1705b443587df03761e3c6538d8b1095369e01a889c9b4b1b4c6804da38cb2110c3294da18d2a295a6c5c27f06b605740b58da1055105b642582ef1b460f4c3ef8da500f201cc0b681731132362a0b6c07301c605b441b828306b536960bc80e701d6038c1a68a6b106d368e42582ef0fbe21ac4b3806d02ea23dc0ae8da18c2217fc5bb4d8b82ba2ddc36a8d8a9b3f0df45314d9d8be627226cdc5db04e53666073834c9b2f05740ba4d9582ae05ca6c9c0730559364637f82bb0df5363e04287cc9b1b0e54145835c95931b3c5644d8b982e0d741468836933b1b544ce4d898bf6162a6c3c27f0545361636b815d06bd2b762f48adc9b07072c03481789b0307fc1024d7f8e9a1d7c0814d7d91ba0e0c4384d7b83fe199c18b4d798bee35de27c86e49aeb1af466c89c90dc217dc27b894298cf0c7418b8c671a3d1d860fe81f70e6506d63b081b49ae703e42014d71861e15bc1038a689adf0bfc3548225065535b61b6835e9ad718442ff8bb09ad305740bb4d67850e17fc31385f09acb05745974bed8d122fb26b1c6cd197d358630788609abf0d1c03081489abb013c6444d5780a2355a5a1c011168534ae33a8d2a968b004c5a24d5388fe354a5ffc57117fd356e02180450b6d356622c845d0b6d2c062298b0099832e5c6604c9b8e3a326a6abc4d514a534663518d189893114c62448eb8d5623aa61ac6ab18692af62298abc9747135c5d14b43868a2d0a61dc6a7187534ae3448d2a832f0d040cb49598c9a256260cc36d183135564618942968b0d145a24b3d861e2cf24afcd1112bd25962eb89649a0b1a546824cab8c2232aa1b0c6ad06c1226618888989aa71a4c67a4d018e3e3402651c6af194528be35b8a2e946b159c51a4bff861e2ffa491c37312452d9e3078b6690cb02244324d5189c23502519c6b71465349e35b8d269963181c6584b878d222e1a5d5c60f17552db63928b6c96bf21545af410581c20412671c6d519c51d962248764881301142044407808a101a6a7c36d02f205cc03981590f95350e462800f1a8535360f682449907013c0248c828bcf19bc2d185e70c49352e13f835c9987330c08e4d49816201926a3c28706c535161128c8087d70fac101857e9a87231400c80170f95350633f8671181d34fe01280dc9a7b01ac01d829b089534ee0d084eb0a5534e61ca836303d60a3a61dcc3b095934de33e86710b1534d611d86b5185934ce1c98d3186120cda697c6b7136d30b62eb8c2c928334444a04405808a101256cca8715b20262696c309046e0e9419b4d2b892a126401c80c907c934a61bb86ec96df15bc11a85b48b87))) (q (q (ReplayFast.packedGroup 6 0x363a3e1c1a30392201c6e480db025e008418e479788b2116c26d8dc68c9b266c46289c9087e1af467f886b0c9a14c42df82970fd211642138095011a10a422d841f0f2e0c6418e866b06020c0c58c81f5000e1efc3e4876b0a22106c27385f91046364437d81ff06da188c11582a5055a169403988a107fa225469388b08a231ed435e844d0a211e5e4cd88c5139210fc35e8cff10d6193429885bf052e1fa42138095011a10a420f8797083613a4273882314c6364437d836d167207d418982a5055a19bc03981e50aea22542fc80bf0e7a1f0a59cc0d71336231422683170cd60c041818b1914ba001c3a987bf0f922e043c1876b0bf2188c5e5857f04560f9c1f685a5092e0ff426d88b08f2f10fc35e844d0f2e0c5c58c87b50a231e4c2f08c930dfa1bec1c385108f2f10fc22c844d06261e5c595c80719a622c464987948f2f10fc22680d909f61e543d485e319261e5c3374b079506130414b87e9089a109c04a808d0852107c45a84f709f2208c58386670d761afc6dd831706321e4c43581f5004a0db43ab8c6f059e0a941568073112a02fc60b80dd06fa2442583ca830b7e22d42608b07107a176c2ec88b9117a22842ae83eb16722ed2583ca83116a130436f84f909ee2cac5834b37804e2c62583c8bd049222d458383b50b7e116422688a1166e17742b987c10bc6178464985a31162086c112886b19a61adc403834f035e01545444b2b8b7e22d422685d51172228468f81ff19760fac66b4b07889a197434d869d1b8622f445888b90bb2356441e88070bcf07fc63344c1960e16fc26088b508b6117453b86e50dc229ec4e086bb0cca1b0435f8dbb118a0c5c4358c2317460df41bf87190d5a1abc45e88b11656179c19184ad07fa22825d1c025089a25a44f08ba303c6030410244c19336130267fc44d1336231435e8383127e1bfc37e89c914f60eec2f082b5087e139c5c880a312850a7e34c829f0e3a2312649c5bf0bc617842fa88b90baa228461988bc8c9b115c22d82cf0c9a0efc0d1855493370a5c22b845b08ba1c7432b899b0b25179e22686e11382198c332832b0b4a179c25387cf0a76320e0d8873e9747308c22c844d07760ee448c81b105a222f44a18a790bee22e2541c5bf052e115c22e887f150620f42ed85d905ea22e445e88a10cae1c7c3948725118a22d446086bd0aba2e8c1f58bb497a308346c94bb5889a347c58c831897471af453d8b3989ee157434d844d07d6347c66c86df16320c5c33781fb018a0812541c87f052e115c22e8a831b9622d2541c87f052e115c22e8a831ae22302541c531174621ac34f887f0b7e2a0c46286bd192635cc4038b39190603e45d1886b0d3e25a46b98807174621ac2df869f0a622ce45da8dd104ad2ed62df887f1506231435e8c8306420e2407880f5089a2f445da81ad009e2f6c053853f09ee13e40fb87610e6e241466a85e313912ed607880f50b7e11346e88bb497a311340128b9d16d62f42641c44d06560c946ae8389071633fc641830504ae00940954d73974621ac6b988b10d3e116422d82ff065603bc26e84ba9ae721fc54188c50d7a267c1c482ff1ae622f46d888a0894b12942d24d73823e16fc34f85d51172228435e844d05fe29241e7832b009a014c0608cff0eaa0372649c87f174621ac29885bf1506231435e869f043a089445e85d51172228459b8a491926201c6ac88b1133e141c19184ab0cd211e41f587529ab3116422d86b319fb13744974c9394920884112821d089a015466d80db17921cf46438c930f1a35cc5294ba390fe0c7c67e88071b92373445a8d5911621a746e088c50a0e36f439288c11b7633846c88ba301b2141c2df8dcf00fe013c0d6838d0a7a1dec053876104b5373e6e781a701ee04b46e8c0551141373e22689f8974711345b58ba313f1370622d845d0e3e37026acc5bf10fe33f44038dcd116a1adc6e4887f052e1164226845708b6117423f84c301de228402a8dcf118236ec50b8d5d025a069c06c80db1ab2195c38f88c50d322ed46c8853514f5373e14b845708ba35c63928d709b93116422d84c509a237226e6c457052e11746e5c7291ae133f622b845b19fa1ca40ea855499fb33f46dec457052e11746b8cd590cad33f645a8343084e10a420f864d0e3e1c9446288c1151e22c467e8369104533f635e899f06fa36f41e94a8f86861adc087898a95030e4c1eb4297951e0a5a14fc45908b6117434b86990d361a7c34e88c5117a21ac4588593053e2a0434183310b791e9e34b869919fa231214bc42708522d9c2f982970f4e22e446085bf03fe28326acc2ef10a91e9e14b8a8f117209242f98459084e025c42a860f1ad635c44628b7f117a296c6ac856f0f4e090a6b8c42710aa183c6ce8d6a951f182c42a43cf83fe095a14ec3fd11610a5e42a84270c1e35ac14b8d71053a109c214841f06da208a14ec83d079e21ac30588b9053a22f42e0869b0aba17cc22689cd0dbe1aec36086bf0af61b9421d879300520f9c0fd89090e66035c06089e1113a2a3a541c71f150536ee22d845d0d7a2bfc4624d7190aa109c3078d6b107a17cc6dd8d710dbe1aec35e829f118937061cf85929ae311746e0821b08b621ac6b889689b9322c46e3c6b7125d36ee41e8dbb1b831a6c34f8dc09b77086c42a860b1172109c3078d6b0be6) (ReplayFast.packedGroup 6 0x7d42f98a349bc71a6434e88cf08fe28a451886610d2e378c6f2c91311b9378e34a85671b81378618588c10f95377e2b5868e980b340438f85670c5a175434785b512da30126ebc3f30c2e16325bdc93d16f6126a523c62d1945179e2f38a470d3a375c41f851d0d3e20cc34d88450d2e11fc26d8d930e3a18b42c983af08e2153a4ccc3091331377649f84129baf179c5238dd70a3a1a5c23f84db125e101c3168ddb994619cc6234dd98d2a311a6ebc69d0d3619845998dbd880a29e44654b95819203b22f3c65d0cc22e542f3883b108e21046de88431bab0c6406d80d91ba7319c6598d1e9b7b1a7441f847f0d3e20cc34d8845148e1a5c6dac6950ace370a2f3c6611b7a179c48988848bcf36f45ca86610bce244c46845e78cba198426b81af1ba629f406d85e700aa0efc16982d107760c5c0968b971b69179e453889f0bcd374e330891311b53746077812c9b7b1a7c34e869b148e1a5c34a8dbd1b9f234c4378dcf118d36f634a869f0d3a1a6c52386971b7a221c44088631b9f159c6e5c47f1b871b4c6e04dbd89ae1a5434e869b035e36f445488cb08fe372a6dec5671b7a11fc0d784d70d2a1a7c34b8dcb1b861a3c5e086cf14fa035c24e83f707e6005c6e6c0190f55372e34e869b0cc2174c02a83bf06320b4c16880d7093a0eec09683e7030e1d442094dc38d2a219c40f830b061a1eac1fb8bb581d612725caca47172a20d442081af0d36370c4224b958cc22e545da869b1b770cb418b4bb5948e1b1c6dd4b958d26291c5ca88270e362ed442c4b95948e1a7434986c70d321a5c6e48881172a18b4387852312f62eb62fe8bac9b9306bc6e1cd2f12f13706184868e9b7b101453c4dbb8e362eba6dbc0d7134d2cce48988c8948f1a64424869916661a74467866108fe136c62383170d2a291a599c6991116230c08f866111ae2ccc0d788ad00aa04b467b83bf062e2f2c1dd82d11b6b07dc0c38c649b27010402284be9ae70ebc38987110a4e35c631880989acf19844894d59830e04b269cc0d7127d34be1be83ba9a570acc63249f583ea27d267fc21b06fa0cd266ec15b09e9335e0f48242994f18b42da4c9b86fa26ba649c8250d4e20aa623c661190930262408b8a976b1b1c1bc86ea97472a9c4184b4587ee1f4a5a1c311003527d62f9858a922b083c2b38914811b02344fa413b811a04ea59cc08d1b6d1c5e04687168c0b023430243b3811a0eca449c08d11252cae0468db485430234150433d811a0cf2586c08d19b9065e046819695b3023456c4b07811a311a4acc08d12b12bf60468c9a95e7023465349e5811a2792171c08d05c5003e046800e802f023400b4acb811a2b2a570c08d168529060468a40957702345a24a87811a2c3200cc08d00310b7604682dc950702345434961811a25821d7c08d075d2436046890c931f02344c74a61811a2aea447c08d111d2626046898894b30234570495f811a257a516c08d14b1289e0468a608f1f02343c746f1811a1bc248dc08d123526160468984911b02344464967811a259a04cc08d013123d604688f4933701e4151803702f125f607583f5092d24fe1f38496918b0834139802f0056125a460c4950072126245ec495093225f460448b9816a02ec13b48b589da1a3a458c56d0daa359a18ac661062922860e6817890ff2eac305885e90d7272c09648558a7610dc29e483d8c1e1bba403c0ef0fd30c2419d47c3808234aa3d3c36f0ddd1e5e35b8309144d1cd61a08d328ac3036406d873c88bb0bfc22dc47f19091166031826e88af027420b444d87fa12a2214c1e30e69109e0f1832a883f0f9c2c042fb81c605ca14fcd3906bd0a7619b8d2f06690a5e24183e283cf15840f3409781de12ba046c09708ba115c14b84590caa023442a88b5100e0b3c1778ba710fd023642a8097100e023426c88a0811b0a5c22b845d08b21954175883d011a2304328871d118a1af4394887f053e025c40382cf089a29ec1df893f17b227245e5843f172221ac39f87b10f9e14c427d8797083613a427388b111421bec25483fd0c45025e22e8457052e11643288655012e1ca4270887f059e115c22d83bf0346154213ac1ff04b5025e42a8459052e115c22e86550ca2023404b886b059e0bbc175887f0e5620f41dc8275152a293445c81f51a6d09d622d845d15f9099e083833a812f116c22e885505de2bfc395408d88b20a5c22b845d0caa19443928723116a21fc167808d174e201a04ac6630b45023622e8457052e194438d88c50e4a21fc39186550f4e1f0c36688b5059e11342138097011a10a420f83bf034606c441183b906fa0e0c1c28b8110d61da4184835d012a0bec1478c15068a07ac13a826711410256366830906ba305c3f48095011a225414a80e502f1099e4358097011a10a422e82fb051e09241a2826703c22f5c50f8d37045622f435b88b9053a170a3e1c4270852107c1b888228a231adc516445988b2230442a836f08b2230436685108c9b19b418b4511852e130634986ee80b301643a1873a88b321545418459089a13045838531053e266c67f88c510d6272421f864d0f8614445798c6916552bce10181fd1172176c41e47c38d7a0a7c22684270852115c22d841f083613a4273882314c6364437d83870f2e22c43e1855115e61384254880711420ff467b86230356)) (q (ReplayFast.packedGroup 6 0x8ec1a28dcf01321a2c31a8b26817702ec3294ddb8da237ca6eac6d306da17ba6e9c23f0b71373e68883af1311260e11989829b970844034803c9b6f2c746f94db586fa36ce30e8ca389fe164a62cc1c502a5311e02f834504760cd419d89df18b225840a44be580be33bc0a78961006e09ba5ebc5e117c92bae06f881c8bdf297c44645b180ba00f2236c5230e2501be03785ef1452337428e869709b6101c497406f88da28c42f7806f0d2e2a8c2d8891b8c5a246a2d8caa30a3a1a5c26d892f08fe16c46ed491b8bb2246a236c46d0c5a01bc236823b15d619d45eb85ef0ce6328a5ebc6970c5a2c9e20285bc95d711b4037823b17ae17bc330831908fe136c62749d58bb218b42db491b95d6328a236cad70d32238c34c869d119e1fd4037823b0bde047c34b84db08fe22b459389d50bae159c6f08695123616d42f58b1f0a2e11b24eac69d119e11fc11d866111ba173462388610bb20bac18b8db313aa07d42bc83fb1b952b5e56b83a912f129f6319856d0b791cd648f826e8c33186414745ef8e6a01bc2f78a7d0d361a7c439839f068220ac38f82f507aa0dcc42e41978682065c0218d3299bb1a6c34e88ca94fb1a7c6db85ef0e6a29f4542ca85103127d634a865d0cc20c5c4fa86de94fb01bc330869704760e7c1a08335066e010408a871706320c5c06b81f504de22740178bfc93bf1a2c11d85b9005a0c522f7c73500de092432f865d0cc21a5c34d869d0d3e277c2f7887d1106221c440886308fe21ec6da88850b9a0fac18c83170dbe1b8466c80d903f613dc10249598c3a34522f7c9df0d3e1a7434d873500de197434b895910e6234c45d882b119611fc2038a7d01ae036c06c8dd311b21a542ed8d0519ba1f54119830b0ad608240f9858f0d1e2f042f78df299bb1a5423f8697061a349c291849d1be626ee3678b1c92b3277c34f873500de197434b8db712b221bc434881914fa035c06d80d91ba621c434a862d0bb211fc2b38a791a0a16d411a88371b9e26ec24c8df309621b4466e4dcf8d9e0c4458e49598e6a18b403785d91b6e277c08f865d0cc21a5c11d85b50b6e2c8433a868b0ace0fec4ac88a511a2173442c82eb062e1b7c0fa85791b9709cc6e4c0470825256623f8697035e311c25a89589b6f1cd46e5806e97af17643168db693bf1a7c34e869b0e6a01bc34b8dc9110e2204431888908fe08ec363869316ea17643168cad1ab62f5c4ef4b758bae159c4f78b750d1d372634d87351b92237c349871b12f6183c42e4dc98e6a1a7c6e7886f1b9221d26e7c06f0e6a372c23f85d90c5a356c34b823b17ae32b42da85b70cea1a0c2b389df11aa06bc53e80d7077612641be84b10e31277e38d8d730e1e0bdc29186590ca6368c05a860f001e277a6e5c5d90c5a2a8c11d8db7880a16da6b0c71b0dd533ce6db831899d705746f14c2d8876103a602c3a906120cfa5bac23b062a30b258ac23701312c363688b059be6163a57ec17302ee064405681de92db0dc41af4735945228c4037896d0d2e08ec39a496d8d32235c57e869912da2374461865d0cc2375257ec69911c62b5e3668ad70d321a4c6b086ee95af1a64417837910c128e6243868e92db1a6451485670d2e01bc518823b0bae30b444581af13de0c5448d89599a5e0cfa48dc6990d3a233c23f86971452159c34a8a3100de08ec61685d713de0c5434785b50bd6044c4b2858f0bcf1b5c6f94315861a33aa037c69900de21242f3869f10661a6c42286d31bd9067e34b86951b9501be2f38c0512da1c84037839f07421a7c55187df0a3a246c26d855280df179c602896d00de1c8434b8cf3023e067c28e89af08fe136c2c986cf160a364c5a881cf14722c320cfc69d0d361c8434b8cf30d322a8c46588c916ea37ec18a80d7080a373c34386730d0a18b41b0819f15ae2c544ac824115f928e6342851d0e42136c51c8e030c6a246a5bac6cf1bc925b60378c050d32237434c869d119e136c2e781ff0cc20c6c32f80d716e901be6fe86d300dd11b626d8df3188101be2f38c051bfa01bc1cf8e01154501be34e869b0e421a6434b89af0e261c4455188cb12da148431a83f30d2a11b42a18a7d01ae1274037882488db1254236868d15ae246a701c407097138063908399135d01be346848d15ae02640378dff86d205e2236c559092a11b43468ad7013137f66028dfd0d321a7446784db0ce61a146234dfd980a378634c869d119e28a42b38a310d2e1a5423f84db0d1e0c346f04a3989b628e24b6c7210d3a1a6c34b8aa311960e7c4b68cf30c6637ee007801700321f626f1c017001e006400d4c059bc61b4c6024df98b760c5a6fbc1f504ad37d622f86569be3174c2e788a69b771a743308b32980b1a6c602882b180a378c34f8df110313016602869b0cc236ec6f1869f0bce37c4542ca8502d937c66f685e69b9f37b45514c059bc6179c602869f0d3620ac6f68818980b1a546f1869f0d3a1a6c34b8dcf0d2a378c34f869d0d36179c08f8697180a21cc465839f0e3e25b438986290a4622a46f880d714ae37ce1fb83f30862005c00c83de9be333940d18def97ea2172602c6950d3a1a6c2f386971b7a11fc6024ded8e3e18b44b64deb8cc20c5a6f4c0170032379e00787d49bcb18cc4b64de38d3219846f186730d9a379434c88e31452197433083170dbe) (q (ReplayFast.packedGroup 6 0x36aa6e9c3091ba620546e984dd00b6386e41284c50a0e047c415881f1c1f0ff429684a89c0334646f5c82b1bb30ff440f4dd389ba25d44188b7d898a01d24bac69301ce0de452f8dbf0c6a05e40398065029225d441e40758d26039c3668371117a1bbc3078caf0bfa01d41be896d02ba2d7a03ac37110ae141c4cf8d190e021b0c36283bd034605cc03a815d00310ef622883bd10aa2df416883fd0f2101d61b8817302ba01d26dfc6710cf620f25bec3bd10aa14f41698b7c80eb1ee403a8b5e9b7b0cfc0f6835c9b570cfc1ae82c1048934c61658b2699532204283823b0d6a201e0d98665100e12aa040c3bb06fa34c202dc08100b5308634983791b152b5e06087528367141c11d86b5133e1bec1be861d066e1a2c59340818d6a08ec1a283090fd2344456b405b80b6206c02d8883111620d4262887d0d6a0c7c08f84dd080a220443d8507010214ec42a853d08ca14b425587a3030e06cc4cf47a3818e1d6c3af87a30e9a364435e86c509f914b6336847906320c5c0fe81f70ea506ce44586bb0d7a14b444440818ba6141c43e81b3010205f46548b908103020455a41b38146014c2328c2104b6105c30e81f503fe0f9c68b888510fe36aa040c0811b2206cc33386650ec60c6418b84ab01821d823d8c7b10f9e13f420d86229843028c029825b04b207fc10d88850ace16f2537c6930d9a05cc377815d1759016e262805b104e039c46b88411166047c45e8c21077e0eec16782d310b22e041b682a1003600740398b19062e07d40ff8a6e9843235c5ec88a50ba622cc61088d50d7a27245c885f3036a0b4c02980a504b6105c0fa81ff07ce23446d5c56715353086366852d86e214b25c9c36f17252dce1c38c20818f314c07f80c7063105162288b7280b7016c0a2882f102a16545ec882d09ba1af453d89c9104a2fcc27b84f90bc21e420a2c14500b627d61b78816828b016c36686930dde183c40b405b80b605141b6886109ba0db42ca8daa828b016c6de886101ce22f415087cb00e6297c6a78177028a27d26dec6b50b2a13746d58dbb81ce22f418482a114be36ec513888d0d0a1b5436b849d07be0fd40074dbb8082002402187f30fb236fc19f4dab90be215c678c6bd14f627242838bf3175713dc27c8a3b8bc2291a02dc37100b525d607381790d921b2c4ba8a3b1be611241fc452d8d261bbc2f9860f0c0e2eac6f88aa719990b1e36684dd0d2614b437785fd0c1a2e2c0ae887880b71b3418486b51b560b1c02d813719e1016e07383090d26016a6d5c6cd02860514678c69302e61bbc0ae8b678bfa2d9a66ec6b519e125d636586c9001e01d603a817880b71ad468882c706760ce40a48241047e0e9c366809900b602ac4ba8b988dd31b343744ad7833a05046f04a479b221e4437d49f582ae1ad41848d11111a02641aa8241066d0b1e09e82c693db037c07287d8937312046b2497582b205ba45ec309020e26e23a1c6b504820e9419f465f82f218d60a282c7838a257a0cfc56f1ba501be34d869f033e21cc037880f19ba101c669419f8d3e01bc34b89f5033e197c31a8aa30ffa20cc3ef84df0a3a18b42ec871d148e246c47e85930d0a0b1c4f680988e131a4c45e46358d2e27d432f87090c6a08ec48d47098cbe067c4fa869d00de1a5c3fc883f021e147426f89748cc3056406a465f8d3e197c56b89f5154601bc3fe819f106621d432e86611096137431685d905d60c5c36f81f5103217cc6d586548cbf197c11d863513ea1a5c31685d90b6e16d4341868b07521c6425b833e8cbf18d456b819f108e21040cf883b00de1fe432f865d0cc220e426987091086173466983fb062e0fac36f8d1f0af21d0c209870300ad1c260cf89f500de1c243fc463593ea0ea4037869d1012067c41f834513ea1a5c70f8ad3021618d4679c0611bc132c670d871295af2b5c037869f0ffa2a8c3308c4789ba33ca384c6970e112cce42f837310591c2626e87089463003c00c8e00833f2ccc5188c47166628c434f806f1962159c0cf8b32988f1374124806f188d32c626e87fc96671a743308cb1166528e636786d1003125d64a884bb0d1a1a141d48974946336ec5188a390d3e19846de824913ea19846fc86610d2e11fc0738d93062e37545534dbd922621c26ddca311b75359e072805b038a052a518ca3119611c2623f89d30d2a159c0878cd3097a0c5434787091c3a273c70749d38d2a274a658c9f50d3a1a6c6de4a39849201bc51c8c47958e37aa51cc06f0d3a2024518c47f1bb1067e0cf89f58d321a74467806f102628c434b8a3913ea212251cc10f0fea0d1411d85d9188e38824fac69913ea359c46e49f58d3217542b3869d119e28c434b89f50c0e1a4451c8a35041621824fac69913ea238a51cc5670fea181c65886910d9a28d401d87cb17fa28e2710ca3306760c2c3e54e1f868a08ec19a49d387ee274a236c6d108d9387634a849895631b3c5584e1b8a4e026270cc4b70e31385e3688e158a461c62709c6d3182d38461fb82131535383e07083e09c1b130c365852a9c1707440df80989933176464c4e058da2148c3874dab81ce38146d584729c1308e404c4e0781ca2ee2702c2e9169525fe348820f12fd380e26e89a89c03005c4004dfd829a054c0868061013137b60e280989bcb003c00b80190fa1378617188f28c6b) (ReplayFast.packedGroup 6 0x1324716ce3110ad38ae7188e2e9c43239c7154dbd8b92016c7168dbd17b22dcc410882d0d7a1b7c53d843f09ee38e44128507099238826dfca63105936f6716805b1c72205c473836f0b2a209471d8dbf1b7938ee2ca8e0186fa380271cc5950d6e101c49e4e2d80b616547168a7111ce38de2ca814294e3165402d8a71028638c471ac6711c6719fc24c4e3186da36ea538ca711c5f2dcc5ec85c910be214c42b86bd14f61b7c283843f09ee3882538c6b716e62f642e4885f10a61af453d86df08fe10fc27b8a711c4138b602d8e2b0286239a715c05b061226a403a4dbd8d9a0dbc517c3091b790c563468315145d34ee348858e99db338c4c24a2d8cd60c5a0a1c10f0d6e101c5178a2d09761a340498089037234ec0a5833f19da019209bc7c70c49016e09b805b0286137446781dd098a238445683fd0b8e0d14077810b028212b433686690b4a086c48f87f505c609ba0eec82f0fea0772714c479018212b267fc1e30b490ba6103826f05b60ba404c4bb9841a2ee239ac23704dd04de09b805b11a6050c1a28cff01de043c0858141118e13143f688a50b8e0ff4256866d0cd2169410d82e30e6933a60728ce89c4f039c4134cff99fe209a711c1e3169d315e1be86f918ae0cd269fc3a712c5348e3988767045533fe3f681dc99d3037c00d4137826e33a428384dd110133a609b805b110e131467480ef021e2204646887a99d304dc02d888702860d1426284dd110221ec2e383fd182b12a433286690dfe33fc2d2479f80be03946f68149037202620eec34501ce37b44cb88bd03ba0e9c04c41378286092402d84c5023e04dc3cf80ef0082043c18489a10a0e233446586bd14f614d441283bf077634241be8c15013626247118856982b142c22988fa9343268446f8bab8d7a29ec68b8bab139126864d084ab095e19b4332847908a20ff437d88ab0c3e31d418b83190eae34fa4d0c8af119a228c35e8a7b1a2e34245b984f909ee187c4a181b11a451e7e09b814300b6131426e86490a0e389c46680e714f614d41dd837d117a0772324c64912ae20ac1a28997063e047c3cf8b73104a031c3ae89a101ae0c64333866d17e62e34254861f07fa31d445549a186120d14674837d12c62b4c19c8671112e017c0a481a3172e14f41df80a7170119261a280e71bda265c45e81dd06fa0e9c04c8a630fe5077618483451bda258c5698335162a0ce40dc8157134219ec0a4836506da017c2168c14826f050c1a2805b03ba03bc0878137027a0504262864912ae141c4124957904a37ac25746498d261b341b886eb16fa1bbc0b9860f0c1a17f4324864502ba003c4ab41dd83ba38a4713c50710f3137441241dd8286016c0ee8d03105507760a18e2909ba13141a289970f3e077406b80e910f20df44b183350f561f6410d83fd0b8e327243cc9c306311e7e18f811f002202fc5708105034602645cb809b0a7a21541dd8387070a209439f8b810f3e1d7423380ff191907761848693068a0c7c08f8ce906fa0e1c1c2896315a60ce433f8897003a017c0a481a3172e14f442a849d07ce0fd401d88251c4e07740ca818f10f20efc00780a70bbe1d3439f87990ebe11dc06384aa9c4f092404d80b70e8e09e43a0879b0b7e015c712846699d30d146748345132e00fc02f806101320e9c4b187ab1c4e1f62714c1431a070d140738ded1a05389e1fe8d189c4b0ff4209489787c6225a681c693132e1b341b886eb13421bbc04c86490c8a340a6f6c061038a05226d5c1b91bd935366968098962b2b4c58a83348deb198c37a85a299d3278c0a44c558a6a0eea4bac60b14b20ab247cc6cd11f1197e184835d066e0b061608d4c8287016c262811f0286222c41a8883110e13744408c5510f518d66c8853b0a722e440528ab4828725d402d8ce911aa209c262884111a61fb408f885906120db41508143118e14b407388a5117a297c1fe801b111a12b4039867b01de197a0a1c30911a6235c35e8d091166128435b810f169218d4203837d1b560ce43428143098633c64e2817299d325d402d8cf1105e2054262892b09ba2094712845519d222ea712c50717b22dcc4168a7b139213e427b8e21105533c64ba805b098a0c7c08f8cf11092211441d884716e61af426e883f1072141c5f983fd0c3e12bc707cc750eba031a678c4c500b60c7c08f84dd19e2230c47088cf0b9214b445683fd095212b45298509018e1d7c3a682d104460ee415d85a699e3016c4ba84dd125633c422a88bb115e33a6674889e99e3047c262805b1c1e386c4658cf111bd386e073811f1c36272453d8bd916e613e427b8e210a0e22f4150836d0fb236ec52f80091c4719ec4464e219a2e187c3e0894303fe0b4c64f825a9c37233462a88aa9c1f217442b885118ab141c707497592ea206c4ba8883111620d4262805b110e172443e84dd1102141c073869310f60ff467484af14ca12a4529861f0c4211d4332849d133e0f9c0c38c55081d05be0dc816e96fb1a4430386ee92eb25d4020813716fa209c42c86cd06e217ba5becb7d105e25d408780ef00b6131470d8845107e141c64688389c37016c4ba810f1c362df64ba813d026e2df46e9c8611a9f0a846a74b7d92ea042c5be8371058d2df61848975021e2df24bacdd3104e0c244ba88589ba7374c4178dd3061225d44304dbd9b7a))))) (q (q (q (ReplayFast.packedGroup 6 0xc0c3a9413b81ce1fd434a813b092e12641fb82968287039c35a888b0fea043c23f814b034606e40e28099048212641dd8679093d031e03a884900b623840a18b2d119e031c02388ad00ea17241fe8413105e0f9c02d8c7a83670c5c18e83010606312a0a1c82f01ce050a063c07511ae23842e488ad080e134c66988cf07fa294c4178075063e235c46187f500b6047c073852d095212b428480ef018e052c3af81b9038a1d34157809882771ad42ea819e8103084c703407580ea016c0d985870fda04ec403823b0d6a220c1a287e9020e042c04081a302a603a4165801a900f08ec35a87ed068a017c0308807020e042c00d8099139e287a403c6b519ba0cec186801a8b0f06cc03a805b100e220c03a805b104e234c1a2874301ce231c24b83e7114a171c1fe8dc90b0d201e3a188e68c8b0dbc37545878bde0ff42e3858701de12b461d866d0df20c6460f83ba8b0f315c4f1815085970ba442c41b380ea0d1402d8a71059601d41a2805b0b0e1ad4322813b100e1ad41a280e7175603bc47381b304761ad44668a7b010214d44c98d170c9318745934587859601d42c38be50c9213244124649823e2094283864901de26825f2c05b1a8201d41a2805b0c8a2eac0858be500c235325f2cbab0216039c1a28153038a35325d5c0e7068a053c0a68ded00be257c33c868d17fa126a2c3c58700e929c63f08a71027622042648ca894e301d41a288870b0e29c44404b9381d22072538c507099217bc43d4587868a2e4a165c2cb14e2161a0d9c507095619940d94a7180b601d41a286b50c8a04ec403c8071049273e2b78d30900f1324283805b00ea0d1435a8645027608ec40342cb80b601d42c383450d6a191409d89cf068a1ad4322813b047619d433c8b27033a0cdc1658cf30131273e11d86b5068a039c60789930d1a2c9c0ce8337059602640308c58827708ec35a8345021e04ec5198e1f12de2f941f045878d2629c44e780750d6e239c41583451756141c40f8deb0b8e161a5d5c6b710492c1e07087d894e3273c33f805b181d289e01f814e939f01d41a2805b080e04ec4e78075068a016c203813b01ce289c23a8498944f016c1bc807511ce215c28384ab01de340a4e7c825068a0c2428388e712ae03bc70083388e870d1453846458082010c3f445ef8b8e0ff42c3c09718290cbe366837118f6161c377413b821e2c1a03ac075065e235441380e702762162197c07500b604d6413837910b101d603a832f026a20d21bcc0e70c1e0de209ac81b110e1ad402d813511121af42f78e31109917be07388bd06121ad43f0887d063e043c49e847f0e860fec25e887b09fe134c2e986ff1b22294c1be89f9139e05ec1f08d67013104d607383090d6a1f8434986cd06e231ec53786ef137a1bac24c81c5088e02642408b6304821914656407580ea0cbc2f7830901ce03a4070882d10561f4c53d813506fa31546df45ef80ea039c70d407580ea0cbc2f7883f0a0e289c5d58846944f01d402d8c088bdf043c03a832f108a1ad402d8815127a11fc0228499144e20c203ac31f023e17bc28384c900ea208470d8bd91059386e40b8e0f8d2636ee1b789a78d9a20f203ac5ef065e01d408f831f1c1e269c1b686b5094236ea4d3c31f023e2dcc264850710be214c35e89c9134e345a707c4c90a0e22ec46f8bd98d7a272468b8b73134f14b42f08e0f095501d62648309094201d22f7c32f00b617bc4158821104a1ad408789a7105a2dcc5ec893d08fe0fec24c881f0d2a134c2e98a531aea20a22f7c32f00b617bc70d88cb0d6a38b270dc05b0d6e043c24b893d08fe0f9c02284990d2a289c42d8ba31be21df665d857e82df055c0b745ef93520dc43668e450b9e2df4464432f865e389c4138859027617bc46a413b86da0c243f689c90be6297c446867b0daa1b5c6f1807902ee05e41ac835502760aa22f7c36d0fda1b342f7432f865e39043be4b9380b629c635b810f080e2c1a3bec32f0efa38f4197ca7101ce0cbc02d8b931c36039c18486b7021e11fc19c84bd06fa13fc6df4b93972629c602d832f061238fc71d8a71107e211c41d8e2094e3016c1848e3f14e2386e412882d10423882538c05b061238fc473805b061238fc70d8507023e29c40778e2a9c3717244578e1b1c5d38ee02d8e3b1813302440a4e3b865e0c2402d8e3f11ce38ea722c6cd0d260dc463d8b7d0dde0f9c4648e438be6318a71dc32f0612016c71f8075061238fc41285070d9a047c296881709560dbc4da80ef1c762cfa71fc6b7021e053c0a680b112bd0cbe1978e3f1c83039c40d43798d260de45a886ee9c7f0cbc71f877d91121af443e859500b60c7c08f881b0286220428384c919c22fcc6c886350c3e13e427b872f0e721e6c3be838d00fe2e440c3853d095e0ff42334e3f865e38f641a881b0d261b341b886ef16fa17cc5bf88849c6f10f4667432f865e38dc07388149c731b34349868e9c6f0cbc40a832f1076016c60488471c4238dc41f4e218d7a141c2648a7b09f213dc6848d1716e6187c4a181b1077e36f6053853c98131b341b8869318f61bbc24c85fd088e3022197c32f01ae039c5ec8b7306320c744108301060607f43988c6d0e912e4e07380d7063a1b342dd8b93102d0cbe08f8dbd021e0cbc71088e701de20942838e2b8a5a12aa710ce211c56) (ReplayFast.packedGroup 6 0xdfc37281f503ee07f439d85f30e6603041958225146a2382214c7a518de0dfc1db89a90e91014e0298c86865f00d4110c6cd0d261f3c430413b87720eec4b480a3056210a209aca9511b900d601a813511aa220c02d886f0276088446982ff0d7a0e0c3f689e114c60cbc46384a30cde156c22b867108b719fc642432f88fe0cba110c8b30d7a0e0c11089e114c634242518b4888af0e0c63e86fd04361922110c2ff070619bc63e859d0df904d601a888300b621bc09a813b85fe0e0c26e88c713c231f407d80fd06320ee41dd8a4d004a0ac40518e22806b016c01a8863028604ec44486bd10fa047c4ec883d0442141c264863509f213dc24b8889099233841c5837d0d7a141c6c88bf31036128443d840513c6221c42689ab06da115a110c83d05fe22044d0837d1036116c33c8673109a08841b6897d06be0d740ae889093430bfc444888108fe1f84197483d93b2222435e87e110fa047c26284dd110221ec202881b0a0e18d46708d171b2213e427b837d0716278c30e8887109a0a841b6883d08ae127433a86710bb216ca22bc8870c3a21f41f389a1110a17344e383791286115c29e49a187ee175c2b3881d0b6619ec60b483d8906122c1f1805f177104ee01a813b10f51f3e1b7883c846b1a4c4aa413b80b600d443189a107120e2c09d888109921f3c11a85070d2621f40a18a3b13c6068c44388550a7a11944c984990bb230fc23a867f1705268601a813b110213243e7805b10c6141c43e896913c2267c38080fd0cca1b0c36282b90952167c1bc853d034628ea3e7c05b13b2218a11ac9a10276101401a887b00b6218c44084c90a0e1a4c3f0887d028628ec0d188550a7a117c232849d07ce29bc1c5838913c61cfc61f88870d9a1f3c5f985d90c4618744e385df0b6e22144d88df3046a08e41fb8655113627dc27a49c78b9a271a537c50712d227844cf870101fa0ae461f4a3b806a206c1b88a6e93c7171c1fe84af09520c8c5f049a1827600d443d805b10c62204264850705fe050c08f868908ea122c25484ab07fa03ec4438319062e00940fa89a1110a07ec3a949a18bae34ea09dc05b006a218c03ac2ff188d00d64f1805b0276016c4f18a3b02862cdc43a881901ce2d4424b89c900ea17cc4258b2b05d626841b68837006a0ab251dc4dd0277047c09d886910ea21b435e8a7b0a0e388427c84f717e628ec4e44b87981631024f1c9e3166f047c09dc2ff063231f46098a4d018204ea4f1c05b0d261b344f1836f109529ce2ad866e947f017c0a74a118b8228fa4e7c1e3045926a6053853e934f1154229870093430834103883691cb083c69b480785b6361a0a1c143139d131e26385cb07fa32720eeca7313c1050e0a1881b00b6050c41a886303ba201c39588e5134e2202472c83510c60bfc22d86951421088611082a11039201e3498c0f0d0a12041b88693175a1bba3d1c2a106da1a34342848109060f8c1ae897d050e003a231c35d170e0d8a1dec56f061e38e21bcc6230f221f3c231873e865f0ca46158a628287077402d89a902860ef44d0811f10d221d459b886d11ca31b423a85070f45050e4d4805b03ba050c419883f0706141c26489dd0cca31f4254870104360fec2cf861d108a16dc197880706f22052197c693065e20520a1c1dd17b20bfc5d58df903ba26a45ec8bab18f60de41f3885b10ae2e8c2e7850702852f6602d881906f2212a5d5c05b134220641b880e716c126a602d81dd13522eac41988470d7a0e0c53d8c5513b92eae23f89a1166f21a443a86bd1032039c70e88710b9e07fc65d86df0bea31d418b831d166e15fa4d4c1dd1352205402d81dd1352268440c4b878332059a485c31112152df618881591a8e005a538c2250b92169c49383fb187928661128b088443037c03a41dd8442209c110881b09ba088402d84c510322054412881f0706141c50c88ed1a32267c4e187010d861b140ee83268ebf06a46414221939e137402d822110c620d4440875f0e56269e43d88890a0e345c07382ff1b62221c426836d14be269c508ca951109269e30e86950ace182c2ea86510b121104239475f8442344c34982c78d9a20f4426422189ba016c1638221077b20cc41f88470a0e1d7a110c4dd1342269a0eec22103ba06c41de49a7898a047c434886d10ea141c5ec47a394f613e42558b730f450b1e07389a706e20b1c0dc8d94934f016c26e80e714e20dc434989a716c2141c50886bb13b9284641e86ef1746216c2f989dd1be228425b0c69316fa2e1c34286cb164f37cc24e49a7934e215a575c03507f129c634983710d9a278e41e884a939f220c02d886f108226861c18c70900f2e8c52647e981ca2baa03ac311021201d23afc6bd13b91d0e18880748cc310fc2c045878b7216cc0f48bf08a5b028c6de449f8c3a086c2db41dd93ba1c04361845516c1050e2bf866313b9031e33786f70b4501d6243866080b701d4417807500b6031c3fa81430d6a2eac083810b10c2077402f89ab0f9507761a287f51bc1050e4708743119e2cb4456811f0b8e0ff40ee80ef095a19b4334847906320c5c2d2813b804a078c3a940c780ea212402d80c7105e050c023813b01ce235c66988ad07f6134c2e98ddc828701d402d81430277016c03a811f115a10142e9813b11ba0b2e0ff8cbb062e0c741f582978602)) (q (ReplayFast.packedGroup 6 0x216407c81af19352ede1c08bb696b72a8c357811f16422d6a092c3bb024a27825adc85910a624445d3837d192a14b43698b5a9b2703143374b039ae22612551cb031546214c425885705fe03e4268831901b632441958a4d06fe0e040f18c650356326e09683bf0776027c64a4b039936068c5814c9b99360eea48dc4db0a3a11fc4a886af1b262fe4581854f0322101c2388e09123509ee35886d304f625da64dc6d3193529a6346868914d138be1b6820d00e6201c00483f5007a22740bc8865013138b6106807317a232ac6b485ff001d12261b68311091138ae34684811bd5278e18889e295cf0c345734b0389b62c0a62dc0d718b5389e07784ff095d35066f98d4093ab08ec4ea4e23841209c2586c6950d062c32710c5231be5387e3c986c118e92fe626d8bf89967080c6594e1d83ea0cba70bc3b30b2135c60bb80ad02e524a6494809880bb34f4197403d80ba083401e44ed89da14ba5a6cb4d075f1ac41d78d709abf12142918d5e98ff1aac63f4e078fe2223442e4e058e76344c47d490f8da61c3c3898631121a23d4487433787520cda700c2fd063137e61af815706ba09fc04c8d85175a29642378d3d143537c61a783389bd710c400b87429bbb06bc5cb4dcf833613bc2944d0388de0bc46814dcd8c5a1c625d0c17f1741372e6c2800e9b9322bc4a14d718e3a1c4c38885211ae125162778944935f23d400480450fb214744d7854d097509ee2f6871083cf09ec0f348bf971a1af445f4dc397ba15fa6dfc7231b1508c611881f29b7b058c4114d478daa351a6cbc073055533b60bb817300f201b46764d959a4201e451d4d898542212a6b9c2a10fa931f63658c7c9ad711f437d4c218e4630826b3c011001220023bec1ff0ef924e619383290452089c52544cb899624e261ac5071869358642e82a114761f526afc4c3127613d25ebc9c914f610fc2738bd69aab10fc3ca4b1d8daa2c726a6c7470f3611a2192c21b0649350630485889a771b5c3474d319a262bf268cc5e10ac6168263fc0f918fd344e634876101b22bea688c0eb02f1340e308865a99e7038c075801a976b085c01d8bb499bb2bac24b4c7f98fe291265bc499092a230407183de995319fc6064c9d88ee12aa647c4e7176711dc2544b9988d618445d945d18ba20fa42fb8c62893f03e45cc849f0649320e2b48d888f4f1b343d34c7d8e462eba63dc3f701d2125a0cfc5670baa28d42c4819f18e300ec1ef4c5988fe2c7a62bc4811be6125c07483e3143a006262ac68518a31b5436b8df30929014e026805298970c5c1f38cb6988f0c241b68ad11b0a28c261ec0e301d62002302c6050ddd30ae2fb857a983f1ad411d833e980705643ea4b998d4a300c5224743801e00645cc418582261d0a0c1c1850306270c194497f8bae25fa4fac37113e906d61dd83b9014606d2538c6a914e130562658c1496eb1a545ba408d8612023250cc6a91431302e3588c0a943b1a5450e41dd80de07721bcc45506f1131e35384c6982b03dc6474b758d6a2dd2607c6b11ae50236688808c93431adc628479f8012268237ac0090f3d197632e86f49433171450c42e980260ba2605c3451b9d277e34089de981301746e5491b8d5e246a52ac06f14a905561868154980b0dc46cb49bd861226f245ec0e31179290e3538a4294770db451d4bf18d8e35824b6c6cd12d924562ea891497cb1ac46e14be183a2357a50ec56b1439278603789e0907b1adc41e4bd98d5e385a5dfc6af1c092ee63588c0493331ac44cc4ab18d5a2ac253ec6ad14f9067e35a819e90ff15cc43f4bad8c1e35aa575c44915d525fe2b3897e975701841374b8386060c625bec041022a02625a4c305065128de60983bb121228dc5264b37856a2d22596c80711e9283e35b8a0e934b06944d24b2b802e003c6e64b278d921b2c41141b5830206d257ec1a5177d2b060ac817294df015412c4a3b96fa1b5400b4a3782fa04ea0aac11102aa035250ac06102a527de34887230bb6181c50a858886f70dec1ae49e381960d924d8c42f0daa2b024d4c6b5146d26960d587488913056457e8d2101aa01e4342848916f917962f287909343084c4ba49698c16196a41ec487022612f23f6c0550ba6096a3e7c411082e171c20147b3858a18da330c60d0dd9192636b815d16360d7a31ac2b70b4511f630e865488bb327c0964457963211f4337442983fe1f02197c88d05e22d2a09ac21b008e09ca040c6c50a061bfa02dc43b0cc100d601a888b00b621dc19788e3010221841b6882e8103235c040869511ba2a5409a84f909ee115c324413591ae020434a88dd1186115c214408191ae04d404088dd08ba13e427b882f01ce18d4324c2ff1186047c18c8c23149a336410181fb027631bc3d2875306fe32543b387b3018a0304296832b0a2a08b425683fd1159117604088dd11ae230c21484c508ba2cb2214c2ff0632308c52686e10dca336409d86c10bee10a2040c13510920bfc46b88c30632035c4178c23149a04ec1be88610102167634286d70daa2c9a22bc4d3115902061508c170f96017c1fb8080827700944f080c1027504d62ce84570269167646b811f0b3918d626289a51659167627b84f905fe0c646368c71184629341bf81f703fa35543a986bf018a19bc2f186de88af235c17f88c314ee31b46388c23149a) (ReplayFast.packedGroup 6 0x28a651488d3006a38f2727c36d1aee05d2721ce43108a1b4c2f385db11c219cc3418d9d0b11393636b86d51bd1390e1968e43063a035c2ce4e43865a1aec36f85f30ce61a0c0fa85e70b21385e3df85f8865b23642e7832d0d0a19cc62dc77d18b60c726f3c3b3177936d634a86890906385c1f14d3d89a622a267ac2a106da0ea41848ad11c2636146f348a191b2173c3f8832d149a21cc42e831d0efa20ac06b83e706da1bc4450849d0d0a381a213c06f05fe242473e8121084d1ec64158bd7070621cc2988a7b13921ec4633c38310e622ec634831d1702035c04d859d1c0d1ec621f85f30ae607d43d887ad0f7e30e627d896d883617e23d8c7f11a26211442e85db1566179c1974743870a224403788bb10561d0c4698b8311be1af44e48a7b19b217dc3ca84e70df6188c5a987c88e8722ec415806f1a9621cc184837d11221fc43d888cb0d6e2fa446f86cd0d2625b41b8815902ba1bbc65785fd0e852fa635e8bb59a3e32cc6334b99935a04ba5c1c72312a51ec6037850716e606bc48883bf10aa132c1c2852d1c9e35d439f87b096a732cc6344b038d36171c1fe8db4944706b4027853f014e096a3a8c751044a35fa244c5d30d3a08941fe84c7154629942d385090cd615942b18b5306560aec07d8e8485e31ab461c422f909a0bc4117848892b30c445814489910a0a84726895903ea084c18b881d05fe122445e886292b30a84726836d0fc225642ce8a2307ee226440e8b0382b22c0a5acc1f706020c5a178c84d05e20a8472642f1845e0bc444248f588fe33d2178c60b0fc20db41788be90b3a06f447a8a5904fe0aa4039816b11322612511c695093a1a242408e791535167634a859c92b30a8472682f0912303645c147e98d622562178c36d1d1908be444884d1d160a843f487ff1c9a3a3442682a11c9a21341508e8b0fc208bc44c881d02b234846a38d71130a01e436b8b62845f068c2e781ff1d162134124807302ee063c178857d0b02198c1f386dd092e131411742f182ba01cc3f085f314b2224c156827f112202642378d3c845f07fc2e78e8b109a01cc0bb815d003a336c43e805b05e207e42be89cd0b021cc46678bdd07ce1d9c02a87ed09ee125c12b812d0562220c26d8b59045d0bc60ff85cf1d16213443e86db062e1df454a8b1907ce218c68f82f11732220a3f4c06f0b9e21341508e8b0fc21fa474781c91b5600d41d5827f0da6384c1ad835d103a05743468679054215cc124889d176a0f9c1fa8e4314453a3e15087e91d1b0a840bc817300e6056440e4e8b86da21325f4c36d05423934450c1cd17d11bc61b686730de222844464d9789d219ba511c2a1147622446cb881c93cf159c511448580de121425c89e70a4600d2744c5d913be26a2743c487021212fa742ca5312861d242308731009a1052741c3dd07aa07444b34e818cde0fac615c47908ee300468d8c2a982305740bb8ced00e62c6a098c1310192304273fc4310032003c00b83df07c612524e7c24d139d39f60128c649cf71dac1164e798c2e180c5b14e778c5a34521acc36d00f205dc1ac8157167139d627f8c8c9913014464444b189621012537c5cb14dd0a4e1af829306c938b6426894f1c5936d607c8c7f187636d42574e7386fa25aa72dc0cb06bd38b6150836d1c96396c716881c85e31f845b188910daa17fc15482f11119179e36a85e69ce3092c1954e6f8d7e17d436e4e6d8daa1a3a735c2a10ff52f5e35e869914c61bf45eb83b8946f0e0c34c8805146d39a628384ae9ccf1fdc34c83b51cc60aac40686950ff6392c1508801187a0fdc52b4e658b9a2ba2731c8110d2636ec3fd4d4b870628da19bc6b1066d346636f86e1087e34643e043958ce619e41ca8d4a9cc30a8403c806d00e6259c44b88991cbf361456546e986d61ba272ec6e51c5f13e43c94dad92ce2b726c9c287150e0aa26bbc36d15e609fc6d64b1187fa12a43818abc958f063c0bc42ab90160ed440287fb0556199c68f8b190fee00741508e4b10010aae3fd8cd90ae6201418b831903ea07fc1018ac703f6364c35d86c10d7a204c1558905040a35da155c0d7100a02fc3fb836d0542200471780731ad2003c1438b1105560a8c3fe85f3059e35dc6374d939a3e1b7c39985751b2525de4bb82c11771396e1508e4b01d6207272cc28d06b9395e2ec8ca78d5a329a72ac4db1881394e33f86710929394625584a901fa0512727c6fb0e020acc61f4e4d81d6038c40e4e4b81c61222174c23305d125a62ed8968812f1ac43888687012e0cfa4e8c6b10bb22742724c1af09ae14ec0c58b970a7e1b9437084390d7e250a723c1af09ae1a4c36c869910a61b341b886ef16ce1394240815d1aca13fc29d885509fa1ebc39c86c313ba1bfc425837d06120d7a6edc5d914b5330e661814e944f010451349bb893a26ec6ed868e9c8b336442d4e418faa17043e84e3d89ae203a71dc19102310556047815507bd30e63678c389c631b4427a4b378d7a01bc37e83b912222cda704c18913c1326e0e98e0b00692a8e34e83fd0b8e16920bfc17f1ab123a64258aa319361c744744c9b88fe1abc55188530e3a21640d784d7077e244464d837d192a03bc29686d309fe25446c784c29b9b10ec2bd4d8f8d5e12c46e6840696b711546c786249547212c5518b5b11d3047c474885310ae))) (q (q (ReplayFast.packedGroup 6 0xfc01a84e10fa607244ca41f98082010c5dc87f5002600440048309067e0e4c40e87eb06fa2f5c020804317721fd4184833f06fa1af434c86fd0c3e1bfc286899f0fce29ec6aa89c881bf1f7c020804317721fd4009800900221ad435b87eb01be0df41c981f90fe610cc670801a88671fcc02e85310d7a1fac34b87e714f61bfc37e89c90a1a187c6aa41f98026004400486970ce21f4c1b88dbf00260044004881d003600d44888d6681bf037c3ef86b70fd607e435a805d0d2e19ec020804317721fd41848013002200243e984d10a6210cc3f989c914f610fc3f287e70b8e0ff464787950ac62f8a219c09100260dc4260835d1b0a2b7430c843083f3004c00480110fae35443e940df8fbe2b4c34b804100862ee406f87d7068600d206fc7df0d6e1fac020804317721fd400980090022006c28384c90d6a017434b867f0ce20c243f381f901be1fcc35e8d171b22187c3e987b906da2b346c28431092a10cc1f983e70fca1fbc7208b110aba2b8c1f581fb1855037e0fc87df0d6e1fac33d867f0ce2037c00980090022006c26487e7103a1264324c0d71a5507e608f87df0d6e138a06fc36b0e4a1baa033c3431501017642e882b00ba234c03381c906da037c0fc436f89021c22033c82b10ba019c02e88d306de19241a5834f05d6291c3ea81cd0c223934703464980ba234c32487b100ba234c3948def10551ec602e88d30e521fc43d884db0ab211c44b347b191960df44078c91072621ca324c1cf10550dbe422869500ba234c1b788451142221c46f882b101e1ec4470871d00de1fc4324831d149a0c5c06b88730cda23d43588999119624c4545890e8c931fc40fa885d0c920db40338975158f2b1c0bb48a19056017446987290fe22ed2422c05d11a62cb44508844965b0dbc46f805d11a61fc463186670d7a238418c80d710560c5c324885d03ea0db45968a4698c7318c2f9885d05d620ac3eac7f100ce0a841b68a4717a21f54690895900f23932631c36f0dbe237a1b7c36f00ba1c8c469436f8d26362c1b7885c969b0dac6c543af875e07345a64c59813a1052601c34f069a2fd61c9830906b92f561068806948f0db40fc48d99c1604f44ae48bb99661e4a454c1691aed0cb61ee83d705da259a06fc0df01ca35ca17dccd10631019e07580e31ae501763f8805d110e217441582ef06e60a8403385f301520bea0fcc2a102e63444601406780ba221c196806711b221140ff88bb1152173c037872511be1c7c47086bd18c607e42be8a9915ca0f9c1f4855f1a36035c5238cdb092e141c40784dd119524a633c837312ce0e54494432d90560cb402e88871bde017444387f110560cb444788e100de0df41c9887317aa254c46f89e119c2298c07788cb09fe137462c4bd580ba221c1c987f110562ed446c834c865b1fc402e888710562ed40e381cb06592ed61b48b6103962bcc4b38e7896c30f5c5b083dc865b20ac46c834d11b221140338573065a381a5b0c2f912cd29861a38e8294531abc4c78cb091b30174443885d06ce20ac44382f50fe223640548d770c2217fc0ae8de891b30a8417dcd110faa056417d479191222ed23a2c34105ea1c7c58586b113fa382c6d48c0a8e87017c68346e98466388a054caf31aee09fc0b582a880cf20ac46c80a900cd193e23f82d589ba1262054c05d110e1ba446f81c70fe20b5426e80a885ab017444386e911be039c0e386950fe2126423f80a9919602a444788e081531af44cf8bf314f60aec27c84f717aa1e42033c8d900ce182c42e406780ba221c41588d90dd2237c407836909ae1d0c27b84f91c8614c403788bb00ce1c7c47086bd139228a442e87c106fa177c2f08d1717e613fc465847f0542305c6b287d51be603ac6d0406780ba221c46c882b0dd2237c40784d70e8613dc27c889100de22ec3f8864f11c21af44e48a2906fa21743e082ef17ea17842f183d503462bcc68b8bf3055e13fc2858533119611fc20388a919ee115c3a287730e76019c0288c89015203bc16a84c304921adc1a6445780de115a514c6bd09ee13e403788bb0dfa17843e0464f90560174443839900ba221c3f8864e8e87017444387f114f61b8437288e11d0a17cc38f83690c9f298432746e98c0e1c9469446918c0e1a44374405d876a14c403788bb00ba1bcc01a8a29101e24443a18d2b1056236406b8c6711be0dc45b04c6780ba14c41da86f3145201bc01a880f12221d0c46c882b1ac221cc3f889c91c8617cc6338e1d10b901766b088e11a7a20ac4708873076a14c436987f110ba381c3248e4b19ea0a841b6808916721844237805d0fa934f669e8d6110e620ac3f88dd510b934f669e88bb01ae34ac40780e7105534ae18c8301063a06bc094812f07760efc0c3809f004234aa6b0cd6100de22ec6a54d6191c220ac17f8d61101e2e9c18b8319059e07d406b885d0c920db46b48e8e9ac30bfc42e8649123e3a42324c85d06da1fc4039806d00f2358448686489d230db407387f11ad205bc52c8e8f855a18442ff8de89d1b1c6c4bd4a998d8213dc36e464f87b22bcc31886530cae164c27f845f0c9e2a6429e4e8b81ea04a45d0818111d53a1635e839911c139f635787109cf30b941ea4e3d87ba0f5c1ce87169b6b12042478db497570d1418582331756302a688c0731a211b2636485fd197d) (ReplayFast.packedGroup 6 0x9bc3f28d450fb5023e1ec83d705ce0d32043c4e101ce095203ec7dd01be004c00282ff0632035c00480110fc21f4c1b88d6700fa136c3f58c9106fa0da40e78b3a80fb004c06b800900221f4c1b88d6706d2073c0b9815d02f2037c0478087092e2d443eb84490fd610c403e8c91050e0df4612840b8cf230a21b8c4e104a90a3e0be83ba84ab00fc02089a283f3095404f8256804305e40b9807902ba10c2002c00501be1a7c26082ff004207e426e87eb0fca047c00980090022006c18f808f008a00fc3f38319062e035c01287d3038e24741a387db09122a540fb87f10fde1d4c06280c10956141c53c87ca800b07e406f869f006a004c00880090982008426e87eb0fca006c3f380050fb612243f880df008a2a5453c87ee800b004c00480110036130406f869f004207e426e87eb103a23b417f87e5023e1f9c1248319062e04ec0fa802506fe0a3c1df81b10e921cec3aa876901ba00140608e2906560ff4116428f8492037c021803f0fce0b3c64a827308ca027c2df84150bb20a3a0fcc0df05fe004c004801103f21f4c1b687b883f307e41b8860f0fb90dc634983710fd611fc047804500823a34377867b1c1907e648f840b0026359c1b887eb0fca130467b847f0012004400d87f3062e07e425d84cb0982011400980090082004429d8a7b09fe1f2c35784c28997037c34f88910fce13e427b86db0f221fbc3e08695146a178c2f0805d0cde171c3a785a3044e1cda25dc891008600fc3f380130012004454c86df0dca1afc27c87b90f261d8465987db0fde0bac6cd41f991221f9c0098009002217cc54c86df0dca1afc27c87b90f26182c0fc445d80aa2bc2205c0131ace102c09086188817004c6b380df0816049c484440b8982004c00480110036359c06f869f06520cac15b81a7035a04ac06d80d9192e2d1a1b8c0210942138a11ac7130c821c62050c1ad08b900863d880210982004c11a8d670012004400d8045008202843f584bb09fe14ec0d181af0fc21f4c1b886af06d233c21b8c045008224f2050c02101be130400982351ace0024008801b01f2102c0d784cb025a14ec29f85010142037c009800900221f2c648837f0fa639243f9869306e22fc2205c013046a359c06f80f900421a7c26080090022006c17f8c9106560adc205859900ba089c3ef8479101e062c0d3853a901f1f9c556838f035a1dec094812d003e1cca3efc0df11de0ff43f2460781b6306a2ccc0130012004400d82351ace008420587cb0c5a1ab40228043132616f2205c0df0d3e130464880f905fe0cac15b85071cd20e2c2658539095606b4332847717e618742cf87f106f205146ad840b138e17543f7428f87fa0172010c0df0d3e130400982351ace0024008801b051e1fac01080d70b322d443ef8e330c0d1f7e3f58c9101bd181e00980090022006c11a8d6701be1a7c260828f0fd6166401080d712aa181a33bc013001200443e9460780260024008801b01be08d46b3869f09820a3c3f580f90042035c04785290cee0df42cc86070fa6207424b83830f961c643dc836d0c5205e422484308cef037c34f8013046a359c260828f011e0024008801b0fd6166401080d701f2021c0ef808f0a520df43f580130012004400d860780260024008849908ea12ac28384330f95166626080df0d3e008406b80f90fce004c00480110cf219cc3498695092e1fcc3f783e705fe324406d80d909f213dc5ee832b06fa1f4c3dc836d1b0a0d74143843108921f940bc85cd0346370c2bd812d03c609342fa820488671c7c389428f808a010414786710cee12fa147c045008212ec27f80df011e24f462086b30d5e0f9c02e87f50a562714217828f14c6270c37f87010fe60c9c33184330b3217cc303857b0fdd0a3e33d868101be0244009837d07061f844b8836506ce0a3a010c0df0d3e004c004801101f23a2c0958129013a14d425588eb0cda11e419582b7120e00840f18b468faf0114020847f127a1f5633884988f63276406f42358026002400880df0d3e00fc0208235006a1f4c07381c70295186648480de846b037c17f83190026002400887d301be0bfc18b81f5007e010406b814b0346289c11a80130012004418f8043038e20741a483bf07760b3c1be82730da61ec4369867f0c311ec624c86710c331c4c31d8718846b037c34f84c105fe18643f5811f00260024008801b011e00fc3f3804109fe14a42408319062e035c012814b046a12640d187f30d2a21543f781fb19b21d4c6008697818212aa30cc0df008a010430c44c181be011400980090082004426284c100362cc426487eb0c3324f433889d90c9d130600984c11ace13643f244c181be1a7c02287e70026002400884c1103a352c3e58bfb0fd613343f244c181be0bfc262803f0082075453a44338d9a1bbc06f87e700260024008836b1a9620720fcccb30fdd037e3ef804300820c245dc87f501be0cfc1be839303f210cc3f980130022002440e84a1008a1f9c0098cd3166e359a219c1f90082010c5dc801300220024184833f0726023c0438045086624f4349847f09b6130c0ef852b084636ec03e8c050fa507e6009801100121f4c009801100120c240208043067e0e4c40e84331ace0df40fc8911003507e60fc8b830fe510ce020804317721fd4009801100120c2419f83930d32)) (q (ReplayFast.packedGroup 6 0x176c2fd8569163a320c2c484830412263a579c2bb0c49240e17f890295e30d1c0e383da92071a54481864e95c71a542ee4add978237ca56cc56b07c91f9600980450fc92b4e28080910e212ae647988f5052a055c4ea4ab194b606fc3c74aad8d121642543c0910e1d2a0e260840694fb1c943498b4c8bfb130439282f50bfa15bc329439b80c2054219ec3470466287c19e839b11da26344ba80ab016a1c5253cc97502a129d601f8cd294cf1ac468a48d591aa383c42c46b9847610c435c80210676011c5bc4a61912e0d7a52dc06707aa0e6c4ba4a5991da0f6a3a2c39f0e89291e1a18b0a87930d1c1e487171483042c19a4a35861e2d0a504c4311a651ec61a287b093131bd4147c10b013104ee147813a879f00dc0764059844a0bfc037832b154a061c50483cf0566027c02c4289865a26240df88f484630c3c144823088c7005414182a108c528be218833e945311fc265868e935f22746c189ae800b001471e48d9800a2362454c00511510cb6002832c925300144944a27800a2ed24f4c00516c1279e0028a6093cb00145144745800a1d12054c0050151277e0028db493ab001472749d1800a326a1acc00506b1271e0028d9292b300144ac49af800a36b24d5c005182126a60028d76934700147304995800a36aa4c7c00518e126260028e82930b00146fc4981800a33b24bfc005196d25e60028c56833f00140cf432f800a0cba3d1c0050f4525de0028dd492eb00147054967800a37f2356c0050d5925960028c0e92c3001459c4717800a1c5a19ec0050679255e0028ad8925700145794915800a2ff2487c005185d16f600285bc85c70014171489b800a226a486c005163523d60028a40912b001444a4899800a22621efc00507bd0f9600283e48857001421543e3800a0f8a479c005150d1086002842091df001458f42dd800a0b72476c00515052386002896091bf001448648d3800a263a447c005111d232e00289889163001452c478f800a1e3a450c00513092236002888c912f00144b34099800a0262443c6931ca90dde1bb899116ca1bb2439c3f5089521766c4881882db218c0b688188de3142c5c8853a885b00141d78801076a1084215842d0de61a6401a869310b90ebe1d786f1109d0ebe1d7878114ee035c42a87d10d2a20aa1d7c3af09b21eaa1d7c00500de0f7c1f086490f960ebc44b84970ce219cc3dc88730d8213dc36f801b0be62fe438e87d90f56323c1fe80910bae1c3c52c85410cad21ce00288910c920ebc44b86950fa22d4c66c87811c5e001432483af112e1a543e88cd90f021eac2e6879507d217dc63543af823e1e0406b8d2b075e006a42accd91122270437086e5062e181c36081fb1b0120ae00288968de30ed43784649876a1924378c69310a9192600286990f02213c32486730d2a1f444e485f31a9622443dc87d3106e2fa400d832f18c21bc2324c005109e1e041ef882b0fb2395444b8649003520ae00283e50f020f7c1f089c91b7217cc41b889701ae34ac18e801b03ea2a6c3d587d1173e1f144158844875f1f2c07680050da6035c1f183e506320bfc41b8be509260eba42ec4e11cfd21563e9895310aa1c8c00d4855901e207442a87811a55215600280d7112d2116260843104760952415c5cd0a6201bc3c083fd0aba168430f87d30f72308442786bd13921b842fb8c8f0f29025e6518096901f00141ef83e3098a1a4c24a47b38c620e842c945958b2a1eca02ece7700b91fd66ed805c8fe7279c02e47f18b2a25da178c2f100b91fbe744805c8fd7274402e47e79cae01723f2cca700b91f8e4ea805c8fc316544ab47df998a01723eec9e900b9127e24f805c8fb7307c02e419f833e01723ebcb6f00b91ec64d4805c8f2334d402e475592fe01721dec3bd00b9197e2ca865e8e9f165451745878b0e017235cc9df00b91ad664c805c8d67245402e46ad9bc2017233bc59519251906558805c8c6f260402e463396ea0172160c595058118be458805c8c5b26ac02e462792ca01721b0c36100b91866656805c8bbb28d402e45d992f201722ebcca100b9175653c805c8b7b279402e45b9957201722dbca6700b916d657a805c8b67165449545af94b60172120c24100b908e611c805c847f08fc02e45ad8c5e01722d5c5af00b91666319805c8adf189c02e456d8ade017211dc23b00b9159e2d6805c8a031ab402e44cb8d660172260c5d900b912ee2eb805c889316542ee44318d6a0172213c5950fc509162ca8244848f165412344098b7a0172203c5b700b90dc62da805c84ab16e402e40df8b660172048c62d00b9021e2d5805c80fb15b402e40458ace0172021c595081101062ca8636807f1654203402191e60172009c5d500b900462ca86b880130e643698e7c800b037c17f8677008a0c6406b80050fba0db401040058026002400880df0d3e1f9c03e80050cee352c3e586d305fe0c5c0fa83b5063e0244021803f0082068c0e483bb077e359c1a5837d059e26bc13780f91ce21f6a022c07d01be1a7c3f380451a961fd2022c005008a010c53e805d04aa021c5fc87ea810f01140218a7d010e017212ac6af0fd6021e33b807d01be0bfc00287e700260c5c12a80871ace32445db81ab06fe109a12ac0df05fe0c5c0fa867700fa0ed400283bf059e037c18f8043007e004c0438d670696) (q (ReplayFast.packedGroup 6 0x19ac331856515360f9c20b80a7063203040128a5d0f3611a421c84370dc50ec604b88c708fe04fc420825b0b920ec41fd83c1098613fc19d88a509ba202c02a869b098a095c0fa8a6f059e1a5442c860b0256035c2e2861d0b46249c2ad866310de2a6c1fb8915137611122e2c8a5027e210440580550d2a216430585c4878304fc4208097118e0cec45284dd1016015412d85c90d36131453782cf0d2a216430580ef0256035c1e085a30c3a171632b845f082e0f9c52b43c1812e231c19d88a5027e210426e880b00aa096c2e4869b098a03bc09580d704ae07d453782cf08fe1a5442c860b0ab619ac54d832b07ce0fdc4378417122a044c22f89bb0d1e006c32b85eb0b2a01041648aec867704fc420825b012e17241d883fb0d36231c23f869510b2182c452833b10162c8402a8a6f04ae0b3c0fa83c107ce105c22f86570c3a168c33185c50c7f03bc627812a8b8b11fc477893d09fe1abc222c6fb11ad0f0623f869515ee2dea1d8c69b114a04fc420833b1016015442c825b0c162c842d38a6f082a18741678df4867700fc04b88c708fe096c42c8cd309ba21bc4e981090036050c2b5820b0c161a545de86af067624bc3148e20867728741058695177a2efc51c8a911be5050e42c820b0c161a545de813f1082235c0a18aa506fa28d414185e706ce0d72084c4dd08fe3a1c08480e10d021abc4a589c511dd025e35388a50b8a025c0fa833b145a2a8a19dc13f108208944378977104d025e250813f1082172445283fd11ce296c04b83e7081e1c0c1d8409792ca04fc4208a5b044a21bc10d85c50d4e096c25085c9114a0ff447388590c162b1454d8af7012e156c341868b0b42187432b8445055a193409f8841044a21bc10d85c50d4e128445283fd11ce113425684ff01de1c3c19f833b11ae0f040a143b1827e2104112886f0446086c2e2825b09421a9c2e488a507fa239c42c860b11aa22cc22f83b10c3a194404b865687631a9c1fe85a1187619a422681891a9a1cfc20c8439086e1eec4ed8512812f216417788b10c7e00d41d8809692cb296c09f8841049a259252dc5c50d4e096c250813f1082172445283fd11ce21643058aa30b4e156c334861d153611341f384ff081e117c32b82ef116200d41d6859292cb1a9c12d84a1027e21042e488a507fa239c42c860b0ae61054209843507ce00a454d83f10ab61e0c551821f14ba0c0c71483188b8b096c250813f1082172445283fd11ce1a5442c860b1166202c2718055082a104c21a83e70b8a07d454d8bbd17ee1fa667988268b8b117c02a83fd0b921fb412b82cf0562029c32b8d4d0c3a03dc61d425b807e2294468855d027e21042e288d511661a6c22481ff16fe0fac2bf85f30bee17d4500886f0fd2096c12b82cf043e194c32d861d0b420ff44638cd31016336c48284e50d82259446b86fb09ce21524b2c6d30c5225942378de28fd304fc42088d1114a07fc2e2855d0afe2804437869b00aa103440585a10fd2296a500ca01081a2dc259bc015001a03b252dc859006a0bbc1a18bef14b5268e3388c78852321641508cf30d2a0d9c4d1859d02f222841098290965b0efc0d18d1091eb344445048f386ce23cc151429186ce06ec49588f51b0d02a642c8037052201cc1b380a902f10a4614888f2961f21641b382ad143601cc51a8b0e92ef21644bb8035038e0b724bbc859054233a44bb4b0f90b20a84039806d0036225c72f4445815e111209cc975046e04e44ae49e59a022792222c44508e525ce0c8818f12e504fe413813f11062c3c42c82a106e624ac4d4815902d62f5400d4b0f90b20a84441837319e62b065608d11003529a642c8373015226a430885ff19d50b16107860b0bb60a941628652914321641b682a1146a006c0ac86479ae222840b9414786da2d2c46f8e12827f04fc42c86470c16176c1078ac500de0ed4596880b006a0bac0a3801514d22b5c2138247054a0a9c045836d0ec92b5e1a28b3094d31a54359414790b2191c10785db158a182c175814705060fdc00d414790b20a941b68826827f2164323820f0bb6182c69b8ac507ce01bc1da8b2d101600d417582710fca09cc023805f028e04fc01f8995097e3a1c53483e2932b22942e388c711ce3892323cb2d1016234459b834510de2a4c596880b11a22cdc1a2886f1166191c1be813b85fe01bc526831902760ca2323cb2d1016234459b834510de0bfc03783b5006a21641758ad70632035c41382a106da384c00d805f00e62f44139816f100e191c04c8995161d2b5e596880b11a22cdc1a2886f04360bfc0378a4d063200940fd8ad706552cde03783b5165a202c01a885905d6229459b886f06120ea419b85110f62086c52188c6966f01bc59b83b5165a202c01a885905fe242406b882705420db459c80ef13c20cac1be821b1c2609bc02f801a967321641b682a11bda237c709801b0dea01cc4034b3780de0ed4596880b006a21640fa8207041a006c53f8b31820e2662133c30d04cd2cb61da8859023e209c596820d16612cb6413885906da0ed408f882710b20bac6558b2d166321641508e4b00352cb642c807301d62f4415185e91ad2378a50ac4b90b2600fc04841d183a2285258fc57b0ab615743fa42bd857a335a2dec1d10b792c6e20287e296230c2419b4b0b85fa086c19b4af58d2a) (ReplayFast.packedGroup 6 0xe0c4d3444589b22f1a1e0c4cd08990ec622884550b410cee5cb8cc109f231ca165c4d7035e2e5c16586e50dc214fc42a86c108721f02165c1af09ae01bc5cb8d2b01b622441df8911056613e427b8e1f0e7210744828a4f18d21edc3ba87cd03c60b5c312807f013e14b42d4812d094e1452155ccd91cb90a460ae8d6c85130a843d1897e83bf118427c853e836f0bac6558bd10bfe350a041c30f103900d60418035027f222434980b79b76213201ac083006a025e70d882c806b020c0db801b00de00d404b84d711c6217c150836d1c96192403980eb1ad202dc33c867305122ec4688886503be02e409f4289810606dc04b806f006a238c05b867910be006c0d78d2f159d02de00d84d710be0db472582a10c9203ac0398d690512003c14380eb00e60db4688817702ae077c05b85ff05510a2607583f514ad08d6075868519c60fd424e41b784421a4c6dd801b1c8e025e03780351cce204a041c06f006a020c04b81b710261fec03782ab146e20343fe89c90d2a0db41508e4b0be630f4415859d165a084c44682cf169506de00d84d7012e06bc0378b9711220efc48882b31a56036c0db86bd14f60e0c1c389c917d213dc27c8e050f8214b404f85e30a0e04b44e5810306021d6c3a5866e836f06dc00d8097035e01bc01a84d7172e34ac06b83bf12220acc04188611c0a026c11a424b894619ba11ac36d0542392c6a783af03be01cc56341b78036135c04b81af00de00d4488837d0106308c0c588770a7a0c24430836d0542392c568845f1b0a0ebc6a18073027f1844439409780de00d404b8082815322ec3e040978db208bc716883481071b64395806f006a206c417801b0fee135c4108ba716e60b3c488838511222fa469588171052035c702809b18da368440a83f308e625a200dc859003602a404186790ce219cc037813f104e18bc1b688a100e634446b4817710ca025c6f18dcf116223dc4be887314d208d401a84e2827f020c33986790152006c42c88270c5e0db445080731a2235a443280971bc622c44be887314d2137405c81de810723540418859036e1b6439582ef0152209c5f782a114d22b02041c13f01062d544688841114a092c08f82ca849706dc38f88a5027e020c5aa88d11082202c1a7805503fe2a5418b8257161621ba0dbc13f01062d54468801b108222cc45281b71106092c4058b2100aa0d3c0ff8a4d1a2609d412b886f05a2086c21881431511092e0db808311a2006c09f884100de07fc01a8a4d0a020174437421786ce0a220dbc82710b20bbc1b981b707ba085c1a1886f0106234409f8a951081085e0548083042e2bac52b421790b206dc1b980a902f106de42c82ef14d102a609f808301ae23445cf8840812f21642ff86111bc5020e04188590d2a006c30585dd042628d2041c8590d2a006c30580130c6e179c42c86950036182c2ee820b002618dc4c7848303ea0114347843114fd006e413809711aa1b64041872b0da6006c0d1885905420db467988f481072164177813f1082020c4688b7f104e17cc1508b0f0152085a041c291104d006e00d88c7012e235409f88410d36216436c88b311061cac1df83bb05a60b4404181b7067607d412581ff11a2182c452899515460f9c652433b8de6006c463869b11660c5c52689fb0cda061c0c588e7095506de1298317063a0c04181801f0ea5020e16882d309a2381407b817f031612ac129864c8037025c46a813f10821a6c250847f114a00fc00d831f0d6e334c1d8880b00aa020c10d821f036e33dc096812f01de030426189cb09fe05fc53188d70e3e1c141a78334836f04fc4208083044600fc00d8cd3101622cc0db8d31110506de45988d5027e210404b88a5007e006c669880b00aa020c11188270b921a6c1da871f11ae1af45c88b8f014609d414888d0810704fc42088a5007e006c669880b00aa172412b8a6f07620c7c25088b303fa07dc0418a17025e05f444889ca810707dc0fe80d90ec21d8c3b981090146050c04182d1036d050e051877315fa0b62084c12d1396020c03f817f07760b6200dc8a511aa04fc42085c90d3621bc112833b12d60bfc19581870036202c590805508ba29bc07881fd03ee0acc52e8b4f0f06029c20b83f1087a10ec372401b8d3621bc09f8841044a0bfc19580ef0676234401f847f09ba04244e9893d00361abc0a1433b827e210443788a503fe096e500894c812f04fc4208097118e0cec112886f04b60ec601f8cd31641096e09f8841067608944378097118e096c452803f00aa334c405425b84b6025c09f88410b920cec111821f044a0ec4463886f0d6e11fc34a803f19a624f431f880a8763231c34a885909ba209c1d882a119e6295a1d8c8c7114a0f9c20b849109ba202c44883b100fe029467b886a87632354448845f10de0fdc48a88c70d6e11fc34a88590c1622cc1d880db18ca29740bd879b116211a432d84390b0627244dd88d6876304bc095817d1afd0cee09f884104b6025c2e488c710b2182c19d84dd114a202c02a825703ea0ec433d8af707ee12444508826876304fc4208097118e0cec45284dd1016015412d85c90d36131412b81f514de0b3c34a88590c160ec41e085a30c3a17142488bbd0fd10f0609f8841012e231c19d88a509ba202c02a825b0b922354262825703ea29bc42c860b0ab6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26ba015c36715722654454802b1a861b5c0ae89d500da01cc4868a6080570a8403c817502b2055c3e58037133600ac156827f088602f404c499586ce353c4d4818f125605ac0ae827f12c2350a100c20116d125de01a89528d5b018435649738d7e1b7c4b2c5e30bc223ea4abc6cd128700d45d7493987fa38a43a9491b8d6e23b454689568c33130411d8618920b0ae45ad41378e8e04da014c029004e0c7247ecc2318da1c84168837f077123ee2e38c3291a7073404c461b912e0d72164c58b0ca60b24536439783760e5c1ec45b98b7202446d186590c3611c4469864091ef0df404d869091eb133428385ee91cf23b40eb800491af147425c48d581221ad2468c69914c5231e45886569187070c0eb8098917f0e0c092472f89fa1cbc3d4401b88e2006a45dc041116f022c23948b586d2073c1ec48b38d5e147438948af8da62232196c367065a0f540eb8896914b01bc6598575060619bc0628318914310fc2f0874a8c8f1b5c0ae8646855f0abc04c45fb808a15bc64189d70bf61b542f8862f042a07ae0f5898e913f13bc29546a58b06075c0e186a4911f1a546418b04910f088447148838a022a1a3c2c4f907db0fb43c2872290fb24b441b47818b520b3c45883b90a422faa1d8c7330e41027604e878085570ec4155486f8762387a054c3b10151050e1d8814282770ec409d405987620162435c3b11c0921a61d88be890cb0ec469544898762122242cc3b1185521561d88e8090a70ec468c484187622412348c3b10d2120ee1d88c5c80a70ec4029482787622692410c3b115f906d61d881b490170ec447d4429876210a2402c3b11afd1fae1d88c3e8fd30ec45ee475f87621d7a3f0c3b113f11f061d88ab48f770ec46ba47b38762347a3d2c3b119a91e8e1d88d1a8f370ec463a47998762321a3cac3b118c91e4e1d88c6e8f070ec464a478187622e3a3bac3b116ad1d8e1d88b808ea30ec45d2474d8762250a3a5c3b10f811d261d88794883b0ec420e472f87621cba39cc3b10e711d1e1d887a48e7f0ec43cc473b87621cfa395c3b10e991ca61d88748810b0ec4042472787621d1a391c3b10f251c861d8873a840b0ec4102471d8762292a2f5c3b113f513ce2358558842b002c00a8214885b2d8c00b8019001e10b2033c5eb00cd13ae27588b489e313c4279868e8e0b11fc178804515b91b8e23f8b868d7311ac2a746a98aa602e42a743b18762227a0cac54f0ab206540eb86a581321e3c2d686588d47130435c46918d5224e22f7c6a10bdd19de3558e508c9b133c581445188a21d42324c24911d118fe33b87e08b971a9c1e0445d8b9611722fec4231a81060e352818282730d1c09c45eb86862ac2226c6a70899175e3518e6889ab1354644427b875209ea2e2c19312e507461a381d0800b0d0400245af811627422abc5db156500d639280348a6314c439541db8a62076a271c53109c511ce29884728a5714c429545298a6214a200dc557003515462a8801a8aab155400d45538aa6006a2a7c54f003515662ac801a83a7074c00d41d783ae006a0dec1bd003507060e0801a8387070c00d45178a2e006a0eac1d50035150e2a1801a89b7136c00d454d8a9a006a26fc4df003515062a0801a8a97152c00d447188e2006a2a3c5470035147e28f801a8a93152400d45458a8a006a290c5210035146e28d801a8a33146400d451d8a3a006a235c46b003516a638e801a8393072400d41cd839a006a2c1c72900351386270801a89871c8c00d44a38e42006a0e7c1cf003511a6393801a8013223c0e7871f12561ecc3698d010d020da40e58a610c6200246e744558b9e07fc22a40358e361c8c01a44558dce17cc666445380361c9c348444f85ea0f621dec695041e1fca1d8c44f0036128c41d83b109820ef446180910e3a23f422984050b5e101c34182390bae0262229c71d12350ef61d884a31076113c00d8453098a13642668805115e0ef439481d5180e11542fe846919cd115603788be877b01bc45f887d08fe0ec42658693125a23041de842c88a7128c41d844f00360ec4229845100de22fc261887d08aa21a45c689a70cca0df425488af06121e5c3ed81131706221c6a9803901d9130e03788bf16da214a234c9f718fa37ca227c4a3107601bc29884d3089e1bcc01a82f5117e269c5cb872506fa068c1b583d8889f230c251883b0762113c2e688b7008a130c3f5886905fe1a5448f85dc889f11a41f384d308a2113c20744c391860ec40488469094620ec02285d50fca17ec3f58405043621a46f98e7317b111a62698b970346114c1d884a310761304461845100de2084447887d08d220142c188af080a12a42d784750cea130a251c451089e174c22288050946103c1f385a88987130c24e45a988a2114c0378583115e12a433684751042039c24e8695122622da2c1c4dd092e130e0738820894701bc2278451088a20141d884c509a6133400d88af099611fc25188c3117e1a4c49688c1077a1e02251c3b1115e11fc265851d11de03bc087886913c20df428e871d142911162e984448763114c228844f00de0ec433586690aba128c00d889f0b8e0f0426988af081e0f9c45b869508fe28f2251c3b10946230c334845300de00fc44f83c1115e1abc5fc44a380de0ec43318b8c876301bc1d885c7113d11a626b8ddc88ab) (ReplayFast.packedGroup 6 0x1a6021830918160e7c4fe404388860c2403483c9046e25d41cd8043051e08cc1e684ed0a22233a1cdc345021e0e6c48d4511868a26cc4d0810708a513b61e68069079208dc147823306121444297810709d914be1a289b3115914461e6844300d20f2411b828f12ea08cc10d8309068a124c07789b319de03843e54493899a0ff42e3869b13fd0f36221869b00d20f2411b828f04360d1424983cd01de042c099871704f216fc28883fd099a27fa288c3c9046e0f34034828f020e08cc276c0e90f550f3603483c9046e0a3c4ba8233068a33bc1e680e10f550f361a28493079a110a249c069079208dc147897504660c241a2849302a233bc030891b160d124e03483c9046e0a3c1198107021e114e07487d8851f25d41a281d1051e05321e4c309068a0f24137806111da232c19a813300d238d21e6c8f50b050f16074810480d301a446c8393018d041601f8cd309d901a61848345078a14441e6844311b2114c0828107021605041378279043608dc11989a50132291c3258715092601a4035882510a2290c47a88dc820b0c241a289b3078a258c288844309c2041407484ed81c2124a082c4e1078a0d1418489b312c62574288844311b205245f0805f0926041404c44938fb21eac47a87ca88a70f141e68309068a176c13886e904f21d0c11b80610132232c33e86710b1e04141ef403980722452227c34504de04e40308a5887c71b842e684f90dbe17d44ca88a50f350e5e26d847f0d5e235a0e9c43d0872103a0e0c1d30382026214fc48307c5093e158880a83e303bc52a4193832602620f6c0a3101503f623888968157160c0e781ed05ea03f40558397112e19e423885550ab214bc249864683db160c51381cf03da1e3c0ab8d9902e507b62c18a27039e0f6444b84710ab213841a640ab8b06073c17a80fd072e225c23885550a5e13b4217815d02e605d407180eb00da02ac215890d053e0d8c0f881ed09d609cc00884c081bf0bfc06f831681fb160c22740df81be1fdc02980f909a2304c4f0838b0712027406d881b14aa078c2b087870f2a03f454a804f049e20a40968453014a207c41684170d7a0fbe36f843d07e103f606f87f701f229540f189e107160e2402984d11826027406d879501fa04b4028881e81fb1a7c02980df0fee03e426889e114aa0e2c1c48c13013a036c0f185610f0e03643988767045a03f43ca8127014a3764208881e81fb376425784ad0df219a461d88fb0b820fba06fc05301be205407e899b103503f61a381d505fe0c6406b881705ce0d9c1e984e103a2225a06fc2ff00a61a7c270845b0d2a03f441686bd01be19bc23a8c8481fb1a542b986cd01f9037e331805309c2037c34f86fd0df60e0c27f881b03aa160c2a940df85fe037c6d8881e81bf037c22dca9510510de61c18bd681fb2ea437340df80a6138425084050d2a011430e82ff0026116c06f40538d3e1324283805307060e2c1c482ff0142047c07e8d170b2e13e427b837881f711e407d84aa86f30c5c18c89c9004a178439f875901ba031434b40fd816e014c1c1888901fa2ccc1bc40fd816e014c1c1888901420bfc34f84c90a0e068c4ba853d08be0c5c2cf80fd11560ff455183230bad167e17281f50b5a167c42381ff11b621fc475459f85ca0d1c260823904e10de605b80530706222405082ff06fa0de418b81f5018e211c0ff88db10fe2b8a1bcc0b700a60e0c44483790141165e33b87c10a750de61be8379108e031e1a3899e8143028434f85071a2e014c1c184a113b2031c3ff87f706d2167c27184970bca1a542cb8aeb039605e22cfc0c71005165e33989290ff508be2f086de818f276434f84c90a0e028468b861d00a6128407c80c714aa12ac25783fd043611d41fd84e3045d0cae3fb8e6b1879028634f84c9016e014c1c4838b0a0e128440880f90142295425584af010a086c23a866507f61dac5f9861d0b3e138c11780d7120e273c095422f8932264c3388408828b08bc40d40c78a0e03e405084af0a0e0cac1c4838b028a03f42cb859f018d179634f84c90a0e014c19586f707121fac27b84f9093211d42e585e50cdd267e17a83d291d7004c32a47eb80a60e241c583830a0e132434f89db0a7619dc29c85e10f82118407c8c9d0e990b86170897486f3014c28384c90d3e0de23a0c0cd1cb519de4d7853a8b3701142c544a58bc2188a200c3050f310de611285c901fa031c195c66d064212aa063c0c7065503f6283866901fa12a2063c4a5018d03f6331859b17e502de029838300af1a4c05b836b0e4a362a029cc350a0e132434f88eb133e1c044e180fd01f6199436286c30c3a0c9c254821b05720fec2cf840706f216fc29c84010e4e021433b87eb0e821dac21d841700a6015c001822c8803141c34f84c9133e1b1438086c311d603f44e1832705721994254859f06f214e410d861d07f6101c2df8ce10802327c20b843b0e5d26be05285388803141c264899f0e02199436184a908021e2c3e48622934f0d9c40b49a58b0607541ed499b870604ea373c0350dcd239e1a082f511ce160c1ea48e78b06239a04ec129013a04aa4caca0d0bea0c5c65c8c4310dd25262c1894888870d0411d8a08860b07f406d8906817b0c145a4832701e20874398402b854200ac212842f14761f2c143807311e60d9c4e3898f006e)) (q (ReplayFast.packedGroup 6 0x2fcc37d885709fe11fc35b8d651b6e12720c2c8911a460c0464b410b90c21a5441885db021615ac1048be50902223a085c95701661fec426883110c21ac41d4810b075e1b4c18481850b52345413d85ed02b20dea0c2c0b309061a5440b80e309320614271410b8bb6341440b40b3861220c41a2819d10b602cc119810b042221845988c0b0f720bdc3a1421190a2042c41880b3046e08cc10d819d10b60cf4010834511ea0704551855b15c227bc3dc410b906206742ed885a816720c40ce885b0bb6067442d8831068a02cc33e89ef042209a4085810701321ee4104823084d3265c1348334842320c41a2819d10b602cc33e89ef06120cdc03780610b5e260c57087b881670d14133808d00c202cc4c182110f710cf61a28431097608ec133808d0c4e02ca0cec19d10a109be18b8cb915d20c0418180291c6d06760378831004217341a28309063e09bc335830106060fac1478431047602340ce86ac851f290c14788fa84df01bc4188021099a0c7c18c8317004a07d40fd826f0aba290c1fe88fb1c520a3a137c831068a0c24426843104761ec4046837d00c223fc137433385660154169817f0bd50cc61d4874e862b188411183851a12197438042e98b522b4a03ec07d1cd907ae24c8b51092e120c0f5835c85c312b4332885285b7038c0758420853b133c1fe8c8f095a11343a380f7191509b6365836e84bb072427085528433343c4cc41a18b06230c1ed41998226058626d893c82a323045ca849882930c241b38d3302830a744b8413d86820cd41ed8e3b03ae002c00a821908b104e603e85f08267184c300801681631014204404383ea107a010c02109ba02c403481a306fa0eec02140b180d20084087834502a233bc0308315141e08dc11d8099034200fc56a40698f2e0082021c021068a1adc087896f000a010c5c9802101c2010e1a286b7021e25bc0028069103a0c345198ae7047600fc02140698612043c1a2805f029201bc35b895f133216ba021c3451c7e137c087848701aa349c0cc8999113d0086021834502c2010c1a28b310266263c1ef8857008604e409983e7016223241a282eb004201a42ae857b0be62094175834502822d2c09e413380861ac41a2825d0982215c099826d04be083413387d884db010c0998043068a098409c87d9104a05044f68073007a04f2099c20702650976021834504da302c044806105b6215c1748d0d04b90a5e14b831685b72c6c021426d868a0c3418587d904da343442b426d861a0c2c3ec834510ae041416d813d1049097613087d8827b0d144c440b1904a010c56b86b1068a0ea450f87d913da0c2460583f71811010e0218825016222f409e885706da0a8468887d8808700140218880816320941a28997117a039c6f686f5013234fc3ec4043868a010c08380e115c2053c058825c808701bc1a2826d02160b843ec804300be054c0d185af077e026416782371a5a09bc4c789a285c32aec42b426d868a0b844b1837d0776068c0a8806104d90b863ec8043147d04e602f806102721f62147c2b91a4509b64cb8269874e0262131caa314861594396425d861a0972130c0e1061a0984083834504bb265c12e809901aa0e9c33f833884c3041c1a2806116621a6c2d780e1029109760af8997013105861858233066d050616d873482730c2c605413386162eac17b8c0a820b017c6854069800a0d142df85c70b8221ec453803700d204143d58743059e0b8c08580e914420522082c5c70b82229c083830d0b7e01a434d834501c2252c0a4818f05c609dc11b809915ae16ba034c037068a017c03087ab061a041c034825d066a03844a58199074a0262034c05f006e1eac083830d00c20d14070894b00d2098c58a867d02c2223a034c061068a01a40cc8271046e0262034c107061a0d141718261033a066433f80e101a900de1a282330dd20b8c08583a70669001601b806902660014082826d067a19fc0a087d4820b001401b834500d204cc0a0810704ba263c4d18d32806f09a4147800508860d1453a8105006e083409c80ef02161c5c13b821b10ae124c428428f800a0d140f4898d0e2e0e74520410585ea0a3c270834504ee086c198844314ea1f643d58345092603bc09c874502090a3e198844314ea256c4ba8345051e331c0778717131a09dc3d587d90436124a147c345051d09a6002825f068a0cc4199826905c21f2c3588d3285c30014103874510c109a61998331088600fc66982e1000a09a43ec820710ad09a61e284e103aa00141348345134a160c47683c988e215621e2c44307370d1447a433385c200141a28037066600143a2820d073621821e1c9ff120a30ea1cdc443000a083401f8cd3068a23d442b433383aa13840a94331820e038409c42e1800a09a41a282e10ce219fc198813909320ccc46c892107a50cc601b80e10f56081c42842e1800a097c1a28d32851f257453c4139868a25744ba814880d300141a2825d00c223b419a404381c2114a002c34502720a3c034800509c20542002c0050272010c1a2806104c22962147c005046e010c1474005808604e40028345089e1c5c1e18a40851f042c19889fd013101a609c80690086110c1a2828f089e0f6c11988ed06620f145f0428f808604e4002806908860d1438b83c30216258c19a8261078a052209cc2e10271) (ReplayFast.packedGroup 6 0x2efc5af40c58ae62e8c02e884b018a024426087e7080e242433a86830d12101406b8d8f093103160fd81ff00de031442b83fd099a12b423c8452818b157401f81fb03fe173402e884b05fe01bc357841f0e3e16a448483e3109a134c22980d7087a031435f87fb09ba24bc27f893f089d107e02e884b05fe1b4c45984d3073a0c621e6c05d109625ac1be83cd0556217a1e6c5cd00de00d436385d90aba290c2d188570c3a39f2155c573174607ec02e884b05fe0f3426982ab083e0c621e6c05d109625ac52a837d01de0d8401f8a4304ba215a1b0c5a9012213042c983610a3a1012155c1f500ba212c17f869f063200940cb896b06fa0f3442d8aa71c8a07ec1f18cb30d820814155445380ba212c17f8319004a10f43a943cd8122140434a8013008a17546418b0d111e3854202439d90a2017442582ff062e0c1c06b839d0a020f3410d896b06fa2b4c34186870ce61a1435d89bb07c6216a1e6c09110a21f9442d8ba307c613043f386bb080e264c2588882873b214402e884b0d3e0bfc18b8307004a035c01f85c7073a215c35783cd083e08941148831087a1fec3a9864f09ba03040628695092e24f449789e110b639141f3810d09fe0df41718af1109a1574227c66f0d8215ec2fb86db0e7e1d7c29d443d9062017432480091099107e2e382ff0d3e0c5c012819714aa1d4c399812103be074c43786df0ac617842d143cd83ea0174425869f03f6078c0f281f710b625ac2d188310d2a176c1be861d19062c34388439d804a0174425869f0c9a0ff42448e2906171d4c0f18262860f009402e884b0b520c2c428803f060e0df44b589e103c603bc060825d0ea6193442b4307804a035c19b839d16a2078c0f288b3060d0e7606b805d10961a7c19b8b511166215c3268938866f017442584db09c2215c32687fa861716a406b850101220c2c1be8ad30b261a0c34386730d0a2d444dd8ba309621fd2185c5a9004a07d402e884b0db225ac4f0821b03c603043f287531746047c324894f098209c42dc834a860f2a8c42b425d8d5e058210fc0d700ba212c34f811f04ba193c3a984ff01f6215a10ac5ad0599074e35f86c10e45007e00f802504ad065e1838dc482871a7c2e48934827b1d443ba40b38ba62e6a033c58307ae0f540e1878e80bb019c1c9805c80cf019c059885e8213173c13740b3806a01740cb8991102d019e059886100ba01bc1da830b00ce00144a783410fde21442e3810910ae0ff40e988f50b8615cc2c1821b0279042635b810900b9019e18580b310c220c419b814310b62e8c40b826f0d7a0f8c02e83690b0622d403382cf0fda1fea0a1c5f310620c2410a86950ae617cc19b86bd00de214401f81d310ae11fc35b8cd30ff6136402a821f06de1d2c2fc84e50f7e050c58e81f503fa1d846f98b1908f629cc2c8436f887a10e420b421f8d6e11fc35e806f0bc617842d186fd0df6086c10f8223031613fc19f84b901de136c50b84d501b603641d841d3899a0ff44b281d30e9614345d9414380ba2a3c35b87fb09b201543f682570436087c111833f01de285c09680db01b21ccc0a142158d2a011400985dd0b1208540cf84050bce28a219bc5d310a10c2e05989c910c10bde1858dde832f19ec34186850d0e38e2084c197102d02ce02e8009102d0176084885b05ee214419b810910b61a5402e87fb0166174c37089c10dca1afc36083170be61d2c0fa85dd007e334c42b84cd07fa074a19bc85100de02cc084805d10b61a543fd881701ce22f43278857080a133419b86df1392199c4308319062e17540fe81f712710cde266806f0212216c2f9843f033e25941fe8c8f0e950176084885b00ba0bde4ab885e80bb2134084885b0d2a02cc124811f069e01bc18f82f71796344c3ce876310c201742d484d7035e2e9c66082d1066621ac27c846719950176184833704361ac4124805d14ce0b042e4861d0b4608642ad847f17c90bde1dd83b91a260b440a141b397961e52084c109016606762e7810b83fe06cc3be4109816621342e781ff0efa2f2c13783170052136402a87ed06022c6416881430f2a35641dd40b3863e213405987fb0216216c0ce885106de217c08488610da60ea4358806f11222d4c3e48cd90b9a20c413d839d17720bdc1e287e30122386420243c58aba168c65e82b707710e7610d8b09047509ee13d8624821301bc4488b530f921eb43b98cd90d7a272453d88690bee13ec27384e90df63644531862310421d8c2ae844d077e33dc04f866f060204221bdc4db18810dbe01a8953102d0cf636982e885ef1dcc0ce80b30ff60c244268821077e0eec16b837d013e374419f427b85760ad41dc426996ce32fa118c55d0b821364268806f129a080c0fd88910e621e243b3821187fe08262d082090b490676059819d0ff5082615c822a821702cc3fd810b033b1364428410b8216255c42f88310bb61a5418489c90be608240ce86830bce1622104c5db0cfe12045f68af51be5067618480b302161fec40b895710be29ec0ce820910ae272421f85f31062176c682857300de18cc1088d3703ea214463489651c2d084634a85730d1e15ac3dc80e3093a21446db896509ca1d2a104c69508fe1adc26d868f0ad625fa0cec84d021602cc3fd895710be272453d88170d7a1a542b9830900de13dc43288a101ae))) (q (q (ReplayFast.packedGroup 6 0x60e23f84e282a71b541878e588297069c1c58182823b120c23f811c80bb13bc0cd8528805f03e46b740098012218402e884b05fe00bc42688510296028442f871f02a60c62004c0090142217a008c42f16cd002602e884b05fe00bc426869f03ce216c4e489090be6035c18b81f5004a167410f83f307ee2264428801100121fec06c881706d236bc6c6815702b202643dc809b03c21cb409ec7310279087e34a8aad1479079e02e884b02570bfc34f80758d7a27242fa85f7062e29ec45285751b2e1c8a017c05d109600bc4cd8860805f00bc2038850805f017442580a110be01d472281e7025600bc27c84f70f2500be02e884b014200bc1c18861076a16a4155412b80ba212c050885f03ce0efc03a8e45005e0dfc42d86e10dca1b042fb8747104e04aa0f3c05d109600bc1c1886103ce0b4c4188649025704ac3fd41e780ba212c03a802f06fe0e0442d8a95101501d634a81e7083e01d40f7c47f09b6126203ac12b083e1a5403a849d07ee226402e884b0ff6215c07c8851002215cc4cd8891149a242452a8861004a078c1788d450e5901d6095885100ba212c0a587fb08ea266c03a41e783ce134c42841e78142217c02e884b10a2004400485df0ff606bc0ef891110de0e0c4308d1311d1063617f8a5512d6061c39487210ede1cc465981e6830703d40c1850b031907762cc871882570024428410d834e1412068ce6f0dba17dc39f40c58cde13a437040a18d26012e4fa80351b15004640b804b10c21b4c0088695014211fc357849d01d6038c3dc80ab8ad60c3c34740a18096004434a805d109600243fd80a105fe28f2050c14b08ea01d602e884b10ae03e4430869f14aa12b410d83fd0fc9012e008869500121fec40b804b06f60174425885701f21bcc60980ab1099012e02e884b0022205c34a805310ae11fc620849d01ae03ac07187b9009615ac1878bbd00ea18245af407588fe1b5c4dc84b30d1d012e02e8aa91095004602e884b00121fec6f9804b10c201d406280110996004c42b8405093e02841c1884d102e02ae1b480aa8023017442f86810022017442580090ff6218434f80d1021a06bc40b884d13720da427f8d9f1b09043602e884b0296218435e84e50d3e077c40b89b909fe298c6c886fb0a7a0e2c30f84651785034624084db0a2e23bc49d8b2e818b01d433d894280eb12041fb8695121a01d442f86cd0d1e1614373407587ee12040258861121a139434a857300ba212c34f86bd0bce1a3c2b5889b165e13fc37086df11421bea025c48107ee0f9c34a80090ff6052c368807501ae124402580c51c021a3a062c48100ba212c00487fb02961a7c022856b007e1ee408b8cdf10ae13fc05bc0f91919012e02e884b0d3e140435785c710ae03e41fe8c81044e08a474584ad02561c0c23c804b076101d61fb869500ba212c00487fb12aa02dc26d885700ea14046a28831066e128c324884c80eb1b44240851909ea226c34a856b00e902de368848107ee1a5402e800909c6148c35784f51abe00fc38280d10f7207bc3f24075913226ea017c05d0276212a004c009005e101442b805d1096255c01a885b0b9a2a54418890901ae01d443080b709c22d44136826880eb1a4c4bd85f316ce27c41f38b1e801300bc42b811f00ba212c34f885f00ea216c17f8909062e00940fd810d10c20f3410d88170ea60024060884d13c20df41bf80c482a70e7440b410d83f6173435e89c919b215d442a407590be0174425802f080a215c08f814b0d3e205c03a88610baa0ff45268909060e38a40128489061501d602e884b05fe1a540298319133613844268c7b125a0c5c2c187b9004a078410f402f80ba212c481814b10b613742048075083e125c1f383f9005e043412182ab02a6071c40b415380ba212c0a98347152a20c2086c4dd0296216c2e6807510be1024371841f092e0f9c02e884b0ce211fc0ee845f08e2103c1fd893d097203bc08685450a2e29544f0809905562d7c10d837d05ca18ac14582cc88131374204841f092d1026211814b10b601d442f84dd08fe0f9c57584470882107c5a884990ce2077412182ab081223bc497810d007e1e3c32b85670cb5102615584090a5606fc0cd8171102d102602e884b0a4e340454a809903a220c2155c05d10960bfc42f884d0632266c40b839d10c1090e02e884b08fe13740a5885b0b9a01d442f841f09320bfc338869f16a2102412184ff0e3e32e466c83e305562134331866502760adc227424380ba212c23f88ef125e03bc01f89e106fa090a204c85f10c21af41f1424381221c620eec1dd048615440e488168487017442584ff0a3a218435e89dd0879077602e884b0d3e153c2ac84ff0a3a07544308cc9109901d602e80751095052e26284cd10ae11fc229814b10be309c36687088297114c266885708fe13643fd84d3098a0174425869f080e218435e841f16a212644c984970cf219c434a885b03ba0df41c1884d03aa154c2ac84ff0a2e147c22086fb16be0fe430e800b001a00bc612891d02960a2c1a384b7048620c45d1825b0811114e266885709b21fec02e884b08a601d442f4453899a215c23f84d3098a0174425840710c21af420f84990ce207741c1843d8b06213220fc05d13b2212a203c4cd10ae134c262851d0d5e24bc01f86af0a3a16a45ef80910d72) (ReplayFast.packedGroup 6 0xa440044147828e0022162c2c500110ef61de80088ed72b3c004475993be0022316c62d001118be31780088d6b1ad4004408f811e00223aacd1100111d3e6b68008872b0e54004474b93560022302c605001116be2d780088e8b25a40044735930a002201ec03d00111ca640380088c8b191400445578aae002238bc98100111c566a380088e132f44004470592f20022381c7a700111c063aa8008865f0cbc00446f78f3e002237acdd700111ace35980088dd3258400442a185420022373c8c500111b2e5d6800887670ecc00446ad91260022352c99d00111a5e56f80088cd32874004465d9a420022326ccab0011192e48780088c933064004463592460022319cacb001118ae59f80088c4f225400446179646002230acb170011184e5a5800885bb0b74004461194d60022307ca9d0011182e45880088c132b34004460394be0022300ca1b001117fe4da80088bdb261c00445e5911a0022036c06d001101ae035800885030a04004427d84fa002214ac29500110b7e16f8008850f0a1c0044285850a00222f1c60300110a6e14d800880e701cc004428385060022173c2e700110a9e153800885530aa4004407980f2002203bc077001101c603880088bb3185c00442a5854a0022156c2ad0011175e2ff80088b87184400445b98c2a0022106c20d0011081e10380088427084c004429985320022175c2eb00110bb6176800886e70dcc004436d86da00222d7c57115b5169e26d89508b43086c45c41bf87320f52049c347012606fc4b3427f84fe002229ec2b9057625aa114c18b1c1104de269853d040617042ae8cd9026e1b942bd8a990f0904de03784d309ae14f466c820303f60bfc26485f70ea601d443781970f16229411483ff0d8204dc26f453d8b8209ba259c75901b9007e112801f14910fbe269886685470a8c004436790c6008441a428985120022190c7f701f2209202cc2ff00b207dc18b405985fe0c5c48481fd0b41007e0ff801f00b109766f380088287376441240f581ea047c2d740f58b5e0fbc19084d704ba08942e4869f122e249c0a185a711e203d42ad85650bb20acc2f183ff00aa11740fa85c310fe0d9c1fdcd1d07ce2a6a1b3c2b301ea175c67d836687df08942e480f9124d0c862d7832104ba15cc11285c90d3e245c49381430b4e23c4331856507de13641ff8789060a1cc21f7c5c9044a176415980f507de0ffc3c4878d0e621cec024801f17990fbe15980f5044a17241c585d706ce0edc515438b80aa028c0538a2b082e007c39e878707dd0d9e0428bce86430974190825d0716233401f839711c6136c23f85af08ba07d412e82250b9223c44938a7106fa0e0c077851f0a2e222425f800910fe160c3408af706ce0bbc25983f31be62b2c4d843db869a0f6a1c5c8ab06431b3429e425d8b5e170c1c582250b921a7c18f88f1124e28642d380ef01f20fec464832104ba35f2190c5af0b860e2c50c88db044a172449388f10642092418f888506d60d342dc438b89ae08942e4869f122e23c449381430b4e03e407a85650bb20acc2f1838b07fd178e3c4878d0e621cec00f8b6a8717286446d800907160b4c5b68884871708944938a1911e2175c67d838a8bb329bc5ce8c1c8baf048c090801f17b60acc38e45c38b5e08942e482ff152a35bc18c80f10246095c0a180950dc21d842b186df087e385a2dcc91914320df403388848b5f0bfc11285c91ade0c640608143003e15943a945a5803e065c3a945a1832e04021acc3590ffd167e47683d48b2f145c2a9458f89861b1c65f41638da60d7c0b1889b013201ac3cf458587fa137a2b3caa10011152e2d4851d11050d661ac8e628a8b27d46c543598d7a151463b86e113921fdc2f980090a96153c1dd837d07061ff4195836d05420c246c28c471b2a01e4210835902f221cc05c888c8a9f1a641db85350dfd152e27c869907720efc0d885351076178468b45458a5e204400486bd139217cc1c287f70a8a0df41c187fd06560db462383090542191c6ca8079100205e44be854b10e5151634c81b50dfd0e1635e8d09070a2f5a297c6cd0a5d14f62618bae8a5f130c65f85298c1e0022288c60b00111416486868e89db24cc00440d381a6032c24e44df8d36284226ac5db11c912de07580e30fa112ce15081cb125626a4454839504fe05640b588f3131e227424e86850c350bbe1778a9e8963160c352865b0aaa146c3c7420b84160022107c20f0011091e23988b9011602d44c68246890f0d1c24340958d360252243c1d509460f6a052c0a518b111ee1fe84cd0d3e198c3328aab15450e3639f877f0719119e6c886770e51114e36989ea889f0bbc004443d87b2107e1b38008881322c4449440791f200221e6c3ab06b90f066818008872b0d9c1ca43b197421f821bac37500110e7607187ca8717221446d837790521c941bb436980a21054052812c866f0ff422684af08ee03dc3a6430b89b624ba183c83f19a61fe2178c4db10110b960108cd3107d0a2e145853e8557140c61b428b89ce14f2104c1a903621ca20c4c69b07fa168415c82091a461dac23c8085095a06241e0426d908e20fc3fc8e03102909a615d863484870adc11541e78d621abc436414f837a234a05dc0bb08e505360a68d49029d02c62b6823f086202c20c1c49d0306125a0d3c6b705ed)) (q (ReplayFast.packedGroup 6 0x136c4128405095212ac422840d01ee205413a8bcb05a221aa00ec097097620a41de81f3062e0c7406b862f003a12741f38cb90adb173440f401d8cce1b7c2f98481053e208c00e83f500ee2c64225852508d512ee1de850503e61a540228957105a0c5c18e82fd0cce035c36f859d0be61a3c3cb829e877b206c2b684bb0d261a544168829077a174440c44bb8c4620641de804b10590ef640d89090ada20540fa806f06f20ef409d882f10520df41bf81fb0c8212ec29246238ada07d440d870b1052174640a823b03ea13041758271068a1fdc4488cb30f92080c0fd80a1105a336431285d1105e0ea419e45d180de1af41c289c914f6188c37482048a0b10c431c44bb8ed232cc1168196877b07cc34a804509760ef43808c8313de1bd42f9882d10460a7c4e486df105e1aec28085048adb07d4124874e83e718b440a830f03c200540f981f503d20284105882d10520c5c526831d0b9e09bc65d85d119720c0c40c80d707d626541f384310ea6125c08f84db069e25020f9c62d061e15b414181f3047e2064526874f8b761a54385c5110bb91ba627386fa8d471b4c41780df10f22d42042c6bd0d320e1453d83871076021427387cd0c461bea31cc6391031183e1cc86d30946230c389860f0a421e3a2dac5ad04fe16d2320c5a901222b4c32085930da2208c29085c308d61e7a31cc501099620bc06f8824894f0df41c98aa510310ce625389ca85570d0419c418d80de135c37886390102140c15582bb08ce19dc04287310fc21f340c682270c4518e63918b1900de135c37887471602119a31ac679166916f616e83090b79189e04085031b221f82214c6e113821b9435f8429062d15163498544837f107c0df439d916e1952110c221034620bc6e982a106da1d541ce425d841609720b8c0e302e1165617a83410d450dce2b78948844320bc110802b8056222a164c5db0d2a0bd42ab820f06e6144435983f30faa18d415284730b2a1952110c6270442238c31c8849076a0efc3128531059e237434a85db0aae083c3a2851107e60b2449284728c73189c592888718ee18e444583bf12220b441698d131c921c843ce88fd09f2062c1998b888c4f189c46e88ad164a047c288863911160efc16783bb025e035c417836d0542374c2ce814f12b209fc1d780730551197613f82a4806300c407646278c4e222c31cc02b105d189e3138639115a2c941df83bb06fa047c09780d7105e22741b68dd30ed636140de814f0ee209fc03c86e8825f0acc515812f174201444054639915a17342b983e715d6124465c81f503fe2124417836d054219746b481b707bd189e45685cd0ae62c943a781ff0e162124175888b0c4e035c31c882f15d6073c6ff46278b06189a3a7cc5f19711c362c184db0a2e1b8c2a98671118624bc01f85b68e172244659877303fe17341df83bb05660b5c053809f082e34e4097463981ae125a313c8dd12120c7443b81ff065a0d04424462591222d4c29241ed876a0bfc0f64601912e075c4f445258f6635e40e9417182b605c223dca6d0ca911462f38311137e05946db43c5804221b2153c60b0bae0a1c153427b95921c4438987710c62149404c424391c2195a0f6c41f02d905ee03785c10aba05ea0f3c1ff03f6080c2ae85c100de0c0c58c87310ee61f243b380c302f70ee41dd8cbd014632d2061caf30486168a014c06f0b8233642ae8a4d129a0c7418b80290602030c58c87310f921d4c137827b09b223ec1e284df0b46209c2068185077604b40bf8bcb08a1051e2d4806f19b21c340a38a4d139a253418e831703ce17dc01483010186189c66741478b8215742b985a902f61a0433d86b119b21c34338867f0c4a180417581ed0d5e07ec385846b028e164c28c847a828f17042b9855d0b5205ec66c870d03da1a0433d86b10ce219fc312860105d607ec35781f50e1618e40a386128e171abc35885a919b21d3c3be870b0c6207042aa477d8b52164c32b85190b8611ee00c80171bf6003c5bb847b0f551d3e2d4874f0b26195c28c85c30ee300643e0474f8d5e1ac42d48cd90e1618c4309814f0aa9189e2ae85c1099a0ff447d88591b6612a2309c81f104a206423dc55d0b8201bc17f847b10a9051e1b6874f0c26051c384835d02ae189a300c833149a20540fa836d05221d3c5c581570b86182c30046258b8207fc62d41ed80de170466c870d0d6219ec34085730aba16a40bd83b9077632f40f68625167a2dfc3be85f307ce20641488b7708d601e4225470d8d6216a42ae85c100de0df438683b907761e0465e81ed0c4a2dfc2f9865708e2237a312c13b106507b605186b100de1bcc12482d710161dc40be87a113c218940f388fb10cd05ee03786cf0c52175c3c086570ca611c422482490ae219f42f88281013205ec290859306fa0ee41dd8cbd03d915c631487810bae195c23886cf11be1c42142c571050a17c23eac5db190501ee03d82a68f83005c00783af875e20023dcc29f09310afe16182bf0545191e32387848f4f0ecc2c54163888e1252004c1630011135626a800885df0bbc004440988120022082c105001105260a48008805700ac004479f918e0022196c32d00111e5e70880088f0b365400447818f0200223bac8d500111dbe4578008842f085c00441b7836e0022231c46300110a4e14980088523) (q (ReplayFast.packedGroup 6 0x20bc022850500de002434a80ab0d1e0c2418888190fa6037c1fb837b104901a634386850dae01a204bc06f001200741cc833c8013144400e841f0012205417380b30d2a0a9413f809585ce0ab42ab85db0eca13b42c580af0e3e11ea004c5110166207c00e841f0012002c04a881906860b7410b897507a2197204ac11f09a60bfc04a87d3053e02fc18880e1149a030c0fe81f709120894080409589a61e5c1fb80e9008a2fdc24488788017107c34a8bbd05060c3c2f3861b05da0a92004c0b3103e1fdc004800b1032059406c80f1142d002e3fb8055003a107c2e9800b0436096416782ad054a00c414180950fa5002e184801d0726002c04a87d305062bb204ac6950f2e0fdc67c400b8fee035c0768a170f2e03bc58940098fee007420f80b3103e002c00a80bf0622059440c83930012086c07f80cb0192025a004c81900aa174c269801d076a096412b81fd0ec207dc3b98009012a01fc16c409582f61c82004c01d0726107c1248695056a0acc3858009012a1bf4417417b9aba14b419c8a5282cb01542e984d30ae600741da8305179205943b081f70ef605ec12c896b14aa0acc1c7871d0d7a0e2a0bdc2250f3201141fd41658d2a11742ee40b3903e00740fa820f0426082c40a87d3053e02fc20f8311014a02cc1be83990726225c253882f1032026c53180c312d6142c20087f6816707d4107820b04261f4c00e841f0166293440c8343020e262c315867b0bfd030e34a8505008a1a8c34740b3903e07d410788150416084c3e9801d083e029405f85d309a615cc3fb87ed01660154167821b0186036c07f8819069a08745e483d30ac21e640d187871a3a077c1f840ff86220a7c34a860901fe044c06784e306be179c24d40ff86220a7c34a89bf067e226c35b8df309c6126a061c0b304361fb415884d3003a0ed44838a1719ca2dac40c83b101de05f44028bb919c220ba052c311003a035c07080cb0192241c3fb881901660e4c10d809792e20cfa03ec6950d121204241825d0fa61e5c2ec85e3104501a634a8505008a004c03e85fd104500760528829003a15742e0869b103603fc04b806919b2062c2928c771af21da439f87470eee1f1c0b28a7b13820c5c0ff81fb02f609a4061875f0f2604dc29f80a70f05059605288290c4a1fdc292801d0b82059436d83e3043322941374165814a20a4034801d0aba17042be857b0dbe32cc1f386650182125c26e81651049062e0528829012e336407f801d0aba17040c582190af61b9421d8748843303fc04b818b014a20a440d8cd9003a15742e0869b0bee1d2439f874714f61b84214876d0eee1f1c41780290d7605ec2d481fb06fa030c459831f0c25062e03480a5105200742ae85c10d361b0437084e709d219bc189894d04de0f9c2e5849709b6209207fc0d7012e01a640d80a5105200744848319063a336440c866d06020c0c2dd820319661cc40f387730eb605ec1be838703161fdc07f816500d1062e00e80a51052206c484831d0632336433381e7060632cc3b9817b0ec60e1436f857903fe08c40c0c8211731029605280d7030217cc2dc82fb105906060c0881913b202920c0c181031506d64e486bd0dfa234427388a0831706d441780a501ae206c34a8573003a1a6c4ab882d13921af453d831d03ea062c2c585db102906d641780a501ae206c34a8573003a1a6c33e85690ad61c0c41689c90d7a29ec0c588150aae12446f9881f007e1f0c27285c7127a050c429418b887e2bec3d687bf0bf2106c2f084fb0dfa31b43b14181814a035c40d8695003a1a6c37981810ab61a0c344856b03161f4c07487f70e06230441684c5063229dc43286670cda136c36f8825103e10fc4b9829c83170ea435889e301961d04064829913322ee43f8821b04ca1634248881f007e24f4551882483031a543cb8be509061d643258483091a1c1407641658d36207c6ec84cd0959029640d801d02ca205417088190b9206041698bcb077e1fdc40f803f19a620946ec84cd014906060b2881503e6060440d801d05c220642e4869b036a062c40f803f05760adc6698c45104906d61be83091036205434a801d0fee0d3c6898763105e1b4c3588b11058208641b2847f15ce0bdc4a282450c622bfa0c5c8190ae61a6c40f803f19a620946ec84cd031617ac35e8a7b191e214a0c5c81f104a13340c581870c7d060640d801d02ca205417088190b921a6c1dd83b905a20b4c0da83310fee207c01f8cd3104a37642668973077a05f40c0863e877b1c841e1875d18a62bea198c1a510d506d61dc83bb0d7a29ec4688b910a9e21ac0da400986121b4c35885ff0d2e0d7c1988009019e280a170c5c90d3624245268225027635bc1bf81f703fa16945e5871c83e3242411285a482cb059440c820f0d2a007428885db0faa155c26a858b1be60fdc344856b07ca139440f85c70d2a15cc34d804b08a220b40778113020e20944988dd905c1059610782490d2a15cc00e85110bb6155c26a8a4d1212162c1fb80250d1215ac1f280bf0e5a114411381f082bf0c441ae835f04fe05940af80990c660b8c03882ac84eb323c3a48437185907ce4ab882c803b206c1de84bb1052007433a8693105a15b418b89c1063a035c526881906060c04336866b0cce3364037826f19720f8c1f587a307ce1d4c273849709b2) (ReplayFast.packedGroup 6 0x131427f851d0a2e00ac59586bd0dfe0df43b5828713c62d041b24039823e24c435b80f108fe135c26286e303de230424a80390f5602cc28b8b2b0daa36da034c0f1023e24c423f84d7098a1a4c37181ef11821254366806910ce1adc48a81a71b6e203c28b8cde80d3135c08f8931098a03c434986e312ee1b3423f88c103de054440780c911de147428b802b026601a445f887a82a31a4c0f7811f166d03c60bd887b01e2131408f893109ae05444be86b90b522c9445f88670d6e02cc18582a107c1054608f893109ae059c1cb803f02f621ec23f84c501e223bc0a886730a95059e0bd887b023e24c423f84c501e223bc26b802b08d615440c881d9015a170c22583f502a222fc3388867061602cc0b383e082f7131426b846b0b06019c2ac416f8682246a078c4d7084605bc07888aa82df135c08f89310a3a00ac35e86990a3e13fc262847f02ca229c45f860b0b8611ac0b781ff107235ac0ff84c10dbe15e4118416f8b861af434c86fb0c3a19542df826e82cf0a8400441658d2a27ca0a4c4d70946047c1cc86d3116624c20a1c27f1186023a098c56519fd047614085f08237146c49b40f387fa290c2e6828f031203cc1b44109861210c43ed8df081ff064409881ef023503c6078802b01fe130c084842d0c1a358a084c4c30d9104060ea8a9681ff14a41b584c30dd903c6294858e81d319e43458a930b21039e0a2883481bf083439440d3912e0d6a067c37d07060cf401540cb8392002202fc05f07c1030e24b80b981ce0022057c009014b0a7c4bf407d85420db4144897f053e03ac0398755092e053c01d82be805700ac052403783ee08744838bc514a900ae456802b109200dc54a88dd0d2a0bfc18b81f703ea047c03785d303e21c2a03dc0d703dd00ae0578887001200ac03d800901ce22b401b800907c6293409d86bb06da0a840fa837d182e1f2c0398d69036d01ee36c803705fe237418b81f500f614c434a87d50bb61acc17585110dea1d1445d865280f7237401b869505fe0c5c0fa85db063e0d1c17a874304f209c403086b30592144437a842700f500de004887700fa212411088130042128420280b911ba1e44130807d109221dc2ed80371a0a1f2a05cc2211026039c05c80a111c621dc45683e30d760db430185e481730294057c0090392039c6e9407d80fa02961108812812f08f413e8aec80fb21dc08f807d033a237203ec00901ce0db415088bd0f9601cc0b786f680ef004c2fd406580ca022408e4067839e002202ec6cd08a900c62e08090803b16fc2e084710122196200dc78f07b1002600e8031072a006c04a805d105e01f403386bd001220a403b83e3102a16ec08440958b06230c177407780ba20bc03e80670d7a1b7c2f980310ce619e400d835d050e1a5c31a801d072a113c04a82ad02be1f4c03580771b7a026204ac0310ce601f400d86970c6a19c433c801d03ea083418b87d303da033c1554031803a113c02e882f00fa019c01888150036025440c88e708860d040028609133e05242e2823703b6010405680b91b3a0ab412f8654812b01f402e882f00ce1af40048829012a0f8c40f409580ba20bc06f8825006711fc17f84db1909006e02e882f00fa019c34c801d0726225c057881909fe037c41280330b06136c0eb801a8067007444b809b0726206402e882f00fa019c34c80af04521af41be86fd0a7a00243dd8828806300c440c800908b500c6124801d089e01f40048829072607fc04a8b7f129a17cc1f38097068600cc33f8971093a034c1e780310559025e1c983d3012e19ec5fa85ff058225d40a4409786120e4c699898b05820d6c0678a04812b002441481ff003a0e4c2e7844f00fa14140198a0907a6086c120897504ae1fdc02a826e8067002441481ff061200741c985cf0492113c03e806706861fdc66d8033012a025c24e80d715ca0c6c2f985f70cd60c04156857f006202940648ccf067e086c1004097801220a40ff85cf1895025603e801d0726182422786850902120c34b88230fa6170c03b82ac806700741a1807d07261824184800916ba0f3c04a87d3131e00cc0f5849d0d0a120423f8c0310460a6c22584e308d5025614181e9140d019e00e882d0e4a1a4c375801d105a1c943308b2680bb0024414805d0122187404a88251bb2137a02ec067012a007438f86d30732114c2c9868100ba107c1af4095803a0e6436980091052007438f8ad30d5e2b2404b882313ca11bc17c8095102a2dfc2f984490cb5025e357846c812b007417a86af0e3e025456480c3012e1c1c29189e51046107c0df85c3078201c413582ac812f025c00e40c38d5e114c00e409587320072033c01d07320074033881505ea030c40c869f090e1fdc04a84ff0a3a209419084d1095e37641b04095803a1c7c00488290b26187404884df012a050a033c01d089e0924061801d0e3e0e644d3806707b207541a640c3803a1ac46d2860e812f1b4c2194095807e0e5a004c00903e501a62348cbe80131a5400e806f001201f42c1844f0a2201a410782c5012901a6034806f001201f400e8097102a160c34a84a705de075446181c3069a09fc2ff835b0dae179c06981668167136c41e40af803a0df41cc8a63105d025e2c1860100cd01f620f801c80d3007420f8069012e1a34240848300fa118c5a24097812e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a542ce849d024e0fdc33e856b1b6e0f7c44d89bf15162cba0bdc68909162a6a08ac06f0632199c36f85f31212219c18e81f50cd6007434a8c55022a264c24b849912aa162c1f983f7165616fc14f828d17fe17c410d8aef047d045600e86950632199c36f85f31212219c18e81f5022a049c2b5897f0011057628c802a824f1a542b9858b17ca00ac0678946822b1a242478a9a81d71734455407d8d6e045428f84bc803b00240ae801d01d6047c1b686d3054212dc0bc807d0fa103ae0ae801d0de600240d784d712220efc1be82cf10ca035c1b682a11c2603ac3e8812703ea083452688430666229a093c07306da0a8c15685e90b863792075c6d106da0a8470982911ad2369c3e8401d82ba002400e80eb09ae219406b812706da1d2a093c1af077e0eec1be82cf0142007400486d3030219241b68a4d00e607d436582ac81d700740ae80a10012047c369836d054203ac0b88785109e01f63aa814f0756049c33c807c82bb00240c7801d032202841b682a102e205e442780730eaa05ec0a785ff01be05720c8c02b035e0eec1be83830142060626b800910ea21941b682a10612035c38b8179109e05ec0c0835c831f00ac004818f035e0efc167836d01420a8446d84b7019e27240bc88430be61c243e8418f8056002405088db019e210c1b682a1096e05e43e880730eaa037c0a740f3819e0e1407983871015062e3498cae81d70a843a580e301d610aa0c4c00906561d2a0c0c2a102e205e4427817b06ae0d4c0b3417d854205c40bc884f00e605dc3aa818f1ad2026413f80df081105ee339823482f30c44323417181d6038c42741678e6a1dac6e540718d2a10942fe404380e2112c02182ac81130224171806b041a0ab20aac327056208220a3c36d001104e6369802a824f09fc1e64121852e0c72082c2eb09820412084c6bd0dbe1b8421f80f3070e1c9c3d487bd187103ce35e8699036a1b82067c3851796344c4108763077503161438138815310d421c8580806316a401540298012036406d80d700de047c03d8931080a033c0d181ab034a049c09080f3021207d418981470e6600c40f081e303ca0fdc52a83af02f200a405486c1018902a639981e107ee0a7c0f18a5503ca002405485df0d7e37cc370845702e213ec249806d0f5e219c3958155055d00a66898511001210fc21c86e100521aec0b34179823e01ec4988d130a22002436f86e50d761b0435f8749086e00a40b3c32f10cd051e0d2806f023e24c400e87b510420e140a386df0dca199436081d30a2610ec21b84ab1146171c20b41478f7e1ed43d681470a26059c0e984fb0dc1059e21f86e10cca12ac45185c706dd051e20c896c8213007418b8c690cce27043d687bf0dbe10fc61c40f38e1617540fa802b18d21d8c5eb40cf823e01ec4988009077e0eec159837d019e04b404f886b070e01f401540cf8776047c1da807b12620efc15982cf0012035c0778187024621ac04d8bcb014e144401883e707ee018c06780f30bb6083c2f682730b160d2c11b82330d12055404c40f3907e20e41fe8410819f0df41da86b3019e042441940318a221274344848305421e5c1d740298a22036406d878b18d21ccc58c81f503c6177413187cf07ce087a00ec625003a003626c800c803b00a400e80088053336408f86670cd60c0417f89c10dbe17cc2fb80310e92139427380f3005600a42d480910f02195c235862f0ee103ce037831d01b61b7c1c288d10df60e1c0d9806f070a0c7406d889116a61e543e48821094a0efc2e0809f04de04b407989ca8063199c36f89c10602336444881ff04060c4c5a9820509ca139c018802b070a23440c087628063199c36f81ff0be60bfc66c86f30b52079c28080910eea15c43c0865708d62e2a00ec06f19b2224418b860702ce1aec33186bd0d8200ac0bc86e50e9210ec2bd85cd0b8200c43c0854b0b5200740a3876f10cd05e60fd81ff0409059e66c86e10dbe17dc2ba8d970e9101f6150836d00fa1b4c70983af0eaa053c2a6854304fe2b0c389414785fe047c54a831901b22edc18b81f502ce03e4090883f077e0eec5a982b306fa1c841b686d30136193417485a9028e09ea0b3c9e106fe0bfc18b81fb176e0c6406c80db16a61e5441089ad025905764238a9510e9054628e802a82030bd42c1810082931a1c52840bb81761942092c48109c2126208dcd85001104460bc800881e3178c3cb40ed822611fc27884eb01aa124441e40b38b061a5431b83f70b3601142d6856f118637cc24084b108e2190c04c851b0aa6138426d8491080a02cc2188915033e044427880d48167161c1a6867b0236068203ac2bd073a335a034c9010bb900ee63b88a1139100e624083091a7500ce35e8bf2801b01a445580390056047c0068b290d3e24c426b82ff00761a54019403b80ea229a01cc11f001a2ca4078893108fe135c0a486af0a3a0e5c2d3887b007e24ec7188b2b0d9e07741be8124801b00e408f893108fe131400688a70d2a31440d3400d8072003400a811f01e213142b983f9092e0a840764039801203c40a88b2b098a00e405984970d2a0fe401d8aeb0ce60db44de82a682a300e408f8673126211fc26b851709ea03260ae80088167047c49884d7019202cc3d5813381d60022064c11f00de19cc33c893100d222ac078847f09ae) (ReplayFast.packedGroup 6 0x29540038e7a81270184444800510ea242406b841f01260404466409388fe13740e8809301320e5424c40a380c22224051887505fe242418b80d703ea03ac20f88110202233423f84dd03a2024c04c83950e522bac24d410180a60402075c8db05fe0c5c0fd89090aba0fac0308889001a224465987370e6201fc07588cd148a0ff407c83690ea103ae06b82ff0aba01bc250810b0ea201440c281ad08ca347414580ea830b136c033816f99ba0442085c4a105fe15741f5803f00de1a44194805101de042c0b0867100f5042e03780811a3a03ae1f487a48147236c2ae83eb04920184444831f000a204405188cd06820e4c184816f05e6072c20f83d28147157452181150c420612030c25711b6007440880eb133621d4046884700420d14030826f0aba22ac09686f90229018600e881101d6266c43a808d108e0d14010869907760ee405180610aba32f4455812d0a1e202a046c01d0215018621883b9059e0d1411d808d00c21f7a13dc66b07d509be1be838310ea0c243d8426b84d6030a0b1c4db02c5095e1da80350d2627d4366818b080e095c008842c84d72bac088426582b205ca131c05d106908760b3821c836706d40d9809884bf00c412f42618ee22d8a12fc16703b9076e0b381a503b5095633a867104a9095e3498c3084a30d0417a87ee848b14bc4444243836e06fc0e680988483024454140cd80da0022041c899019a020a11ec06d022108d6004829506b508ce27080b9093101760a280350d26309c02e888484630a142d585ae845f2424431422b8172193a114c0e3093108861fe84cf0825087e0718133103908760c781d8842f051c14180f101920d8a104c15706b5058e23f81630dc50816302829e83df051c0f741fd850620720fbc1590e2907ce064817283df063c32f41938bae1e7a0bac1930d2a2214339867103ba18740c8809116c6157435c84db02ea21ea0c9c695110a19cc338815d0326077426d861d012221ec2c2888083d706840ec41e38a82195c0f1865a83cf18742c28090832719cc33881dd0d52076c2a981a10325079633986710cea06442f881d90586026423882430ab1078e224809082eb0454440400982ea00220bbc177001105ce0b98008837b06f400441cd839a00220dcc1b9001106ee0dd800880db01b4004407380e60022072c0e5001105a60b480088397072c00441c5838a00220e3c1c7001101e603c800882af055c004416b82d600220adc15b001105660ac800883c31bcc29841df8de614aa020c6f3008100ae38c802a83bb1c3c01541db8e2600aa0ecc7110055075e2c9802a83a7148401541cf894600aa0e4c599005506fe1d5802a836f0eb401541b5874600aa0d9c3a1005506be291802a8357149c01541a7873200aa0d2c39f00550686318802a832318a40154091812200aa0c7c3a90055060638f802a82ff1c6c015417d8a0200aa0bdc6d1005505e6367802a82e31abc01541678d6200aa0a7c6c7005504be3788466825b13342f740ed861a03b2093c6990df5045635388fa8213120c382400b8416002a081c20b0f4d03ee35e86fc81e71b5c48540c58daa031204bc20b012d03c6187846281d31aac07d40db883e27a2035c2eb0e8900f6035803c819f15a407840a58a22135204fc4310c3101fe1ba8b3280d319fc33885411819016603780588053053c004401d801201fc014801d10fe01a40d7819107760df4369818106da19241fb80e902cd01a600e802900fe002434a836d00d207340be407f92ae0072034c2a106da05c43aa8179105500a6014891106fa002400e86950a2201a42df807f03ea1634641858b1be61a0c345829080ff01a405285c90052003444881af18ee219406d8ba712220acc00e857318d2293418b87730ef63304333830105ae1b7c398807f013e22843ad8391025a00cc08140a580d216fc00e8029001a06bc432851101ae00245d389110d2a047c359870b008a18dc0fa82130416263c6348317053e0cec17e85df014a03cc6f94069803a00a400681af10ca144406b8009174e244434a811f00d231a418b833b05fa177c06786b30e16004c0228213041617f431b829f105602943b880f389c6056c26580d501da12d42c340cf80de00344488029035e219406d8069062e0c0439887670ac21e3400e857318ee24445d38c691982199c36f88a10cd61dec52682b310a6168c11580cf066609441c88c1507fd01a6014800d1122219406d801d0d2a07d438580690cc615942b187330f3501a6014806f001a22440d78c7710ca036c00e869503ea1c2c5d389110ae601a416980a70a5a1cb429f81e30b46228437c86df0d7e0b2a034c02900de003443280db003a1a540fa870b174e2444159857310d603cc1c0817f04a6061416585a30d7e08ba014c06f003a1a542b9811500520c6418e89090cce19ac0fa80690b8e049c1df83b90356069413481090bd5049e08a806f003a1a5401483190cce0c740fa80690b8e19ac65e812703560cc2093c00d003a1a540148115025e0eea08ac01d0d2a00a400e869506320c7433381f50dbe17cc08a812709222ef42c8856902f62cac16d800882f70c740fa801d0632199c36f85f30d2a04540938491177a038c099842a81c7038c0044127803a01bc006831d03ea0c6433386df0be604540bd84db11462424433866d05fa)) (q (ReplayFast.packedGroup 6 0x135c431834b05fe181c0db81bf041a20741888159024623dc1af41bf855a0a940368073084e11620dbc13902fa1304048865508be14e427f802b06fa06dc0df83270b4202620e1c7ff0107051c05c80350296020a0bfc17f0a89043e050810e833b063c0e141538392031201ac03502a505a600e8834821f043c00e80e6821f039c018810f108e00543fc819d0272063c184814702d2070e064835e833b20cc05c88390b9a0f8c269813b02ea1b0435f86db06fe0e042fb8d250e9905d609d86e50dbe0dfc1c084f909ee198c35f857b0e9a0f9c04d889d024505a60a380b9031e0c24304803502522e2a087c19d0029009e2e781ff141a17d42fb8913063a32e463b8303004e12cc39f4035838a048a018c10f006a00c40e780cb85ea054201ac0cb0062073c0ba80350062032c0ba81cf034a05a20bac11f0062073c087817503ae0684461844f07b505d60e7816983a61e3c0a8410f834e00c2065c10f0062073c06587fd034a05a40e188c3034207740eb86730d0a05ec0bc85430a8e125451884470f3d05a601881cf034a0bba0a8c0670879043e01881cf03c61fe40ea84e1021e154c01881cf09e6074c0ae8b8b02f2175c0c881e519520762087c1d5039e0f240d940e9889e2afa018c10f003a07a401887fd06560c240a3812300da0542018c1e9021e0054018880302d213141788a4d121204ec0f381fb04060df43a981d709fe03a20b4c1470656125c2058aeb024605460e681108247051c140810b0131043e00a810f03d21ffc018887b001a0544440840503ce05a4091886282d301bc17f8a45051a03e41be821b03ae39d45414151806205440ba828e824704e414b81470bfe063c184828106be02640ac806d039a048c40e403d82720a5c0a38a13189a1b7473781f503f6080c1f383e90d82210405f881d026601cc44e803d0e5205a20f1ca95002907462e1844a837b064c2b3826082af170c130410f8196043c41a801d0ff1043e0878015011b173c046410f81961ffc00a81ff10f607ac2f987ed059e051c08781bd039a090c0ab410f827200c408784db03c605042aa845f088a0ff40be81d0821f00c408741eb9cca21ea065c0cb00621384087c5590aa613cc23881d300d2043c04c41e98196051c13541db827208720dac139052d05a6140809882a70a0408582690221043e09c81bf03d5034e1a080050726107c00d80eb118500d609c81da802b034c00e880d002a00d446d806f02a6266c438803b11921adc23f84dd021e12f427f89c91a2e29ec63b88a080771af4019803b0dc1054e069801d101a051c0b481c5037202640df82df02a505a609c829704dd053e0c7860881a7053c442841f01a60f2c1e881cb0376026413f835b019205640b581690d59034e442841f089e06d407181330fa20c3c14182170dae034c2e18079055106d6442841f025207cc069c44f083e379436a82870bae03c4154827d00da034a0a7c885029e072c0dd80990f1e107c44b827f06b603240ac816b081205a606f86110fa1053e442814f110a107c1ec826f0f1e0a0c1044163839606ec0abc09902a704e434b827f02160d6c188816b02d222744c782a282330f5c0da878e802b0a6400a401b85ce0d041e9401585362214033841f00360a541378015061e0a0c34b815306b619cc33d86d702ae37943c7807907a6184415182a9069a07a40b18119078d09be13780e302661f4214ac88500ce0a5214dc88500ce053e20f8897029e0d54066423582ae08d200dc01b0533007440680cb052b138405c840b16a2085c137c14702e604440ac829484d7138405c826a80372214033841f0036053c44b83d90f1e09bc33c868d061208cc047414f80da033408880c902b204cc07887d08037019c0a386d70daa379403c800906aa055c00d4035806a0ddc44286930db201840a78644852f0c3c10b412980f2044204ec09d172204a214ac0730fa10a46530815701310a3e26d81510d721b8a146c69f15f10a2e54081bb03961e3c2cf428983960262140c139036e09ba085c139037e042a13ec147019205646f287d1050e01cc154426f828e055c1af424f967a25ac12783b884d301b404c425789b6394c18542278a1e143455e873b0bee373406841dd834a059c0ec41a38d3a1a7c01088748293052400e88108293170434d855d04d200fc269857300c2211c1be811f0346290c1fe821b09be18740a488750646089c256847907d61d4c484414982ce0d140a483351c4e00aa0d1c061119a05c4423802110ea0e0426e8cfd1d0e13fc11b81a3028e07744278073024508de26983bf0a5a202a0eec87506fa0e0c09c8696817b03e41918225017a1e242018a531155074604881dc829701cc099820d05d60a8c1ab817682830074440412382660442072c07301ca0442085c27f06b9040600e888881d70c2411b81411a59001e00388aa80ff01fc0368073112e1a5c427831102b22982051c11107a601b444b409387ba0f540e58896800f018444480a30126001c18b409385fe03aa003c0a3000e128446d820300de024c408889103f61cf43c684030e62003403088890632035c03f81851aae110c43a814b0ea21e544b5832901020ae409186fd08261b0c3d140078146024c40888db0492018444488cd000e03ae2218874800f224417f8a4d148a03e430381fb0712) (q (ReplayFast.packedGroup 6 0x242278583005a0d34196402d8b06113c1c98150801307a404a806900a20024016802106b200542ae801d013d002600484cb098211fc26d80210d321af4316807d007a27741c184ff01f623bc30e80ef0f860c941b84009804200fc23f84db0d7a01f401e89dd09fe24bc12b88ef028e19c4575893b01fe002203ec07d004100b6260840500420d641a58141005a00f41c1849e805b00841ac800d0c5a130434c82eb0d7a218c64882ff01f20e241468147013a086c06b8a83005a09dc12a882b0b5a018c0ac80290199027e006869910f6220443183fd022a03e4069407d802a04ac431405180420254034869905d6014404f823b00fa10144228a830d061a2c30e80fb06fa03ac517407d84761304010835905d6136c00e807d0c5a051c373881d01c6099204fc31f00420d6400686990d7a00542ae85c1013e050400e887b022a0fac1fe86210c3e09d44ed85f7015a1434113872306d22c6412540ad87fa1a64531844d095e11dc07b838c813f027c010869906b2003401f86bd09b61adc49e8dc701de13fc28b8a631b220df400e8147013a182406b812904c1027e00a85c100421a642ae8359007e1af42a685491b8e043c1be83a7074a050407d86ff0132188430f809b044d0146010809500d21a64028809f086208ec05680c3080a211454186830d16187407d837d067e03ae4db814706bd030e26d84f30b2e0982056c069012a014411d82eb00fb00a42d683a501f901460108359001a1a6417586bd002a15742e0803f015a01f40a0801d10f60ff452181150572187430f827513b617cc2fb865708be10540288227066d01f601084db08fe1adc279807d097e12e427f8517024e098430e85d7032611c40618b7d0cea19cc08e40ad80421a6400a85c1007e157417586bd01d6043c1be83a7074a03ec37f80990c3a13fc23880ad037a1204597835106a61a92087c015004215741ac8141003a21ec52181150052086c30e80fd84fe0b32075c02109b611fc35b807d097213fc2a38517024e187432b819302ad034e25786f918fd025603480210d32160c065806706fa298c27f80fd0aa901a6297802100c209144238583014e14bc2c1844f1022034c43a82ff083e01a407588cd148a0a341be821b012a050c10a40eb8982136c087870d01d61b2c1b9410f8b0611ac0ca40eb8a5e1c345d84069802a14bc408887500421a64455841f001a0bfc2ae8069119a03e41fe8115148a1be4257406988fe136c01f858300ce061427985530ab201a408b40dd804204ac00a40c398821104371406f81d601ba047c69905fe00dc182813c80bf13bc0b9402180be023c01040b782d60d6a058c0b101ba02c40d2841f03020f62058c2ed0612048a047c181016e06ec0e580990342076c227811f011d017e010805f0087107c0c0844f0085017e05882490042017c1a6841f0612048c03681cb0656044202fc015016200841a181ff00bd007e0ff85cf003d02c601080c3030202c2082c41f034e03741e940c38042030c3fc82e70682023a06ec1a7083e058a047c1a7083e060404740c3804203060e380b7883e060422781a707b102c620f80b100860b9c3fc40b18086071c08c408f82c6023a00fc25b003d029e20f82e713cd01be0dd828880bf07b418b404387aa0f740e581b2807b00743fe402182fe0082018c31103ed00ae0e281b901310086015801d0056043c1248031002a00f4408804310ea008402f88ab0aba052408a83bb07720ad40d881a91015017e01084a1068a059c04880b104760414133884e80870bac124804302760524455404385fe20440d184c1063229340fa820303f6017c3a9403d8056043c0188015007a173440180b9028e010c01a405f82fa02443eb80bf032e086c120805f04e500f605b80c1007a1b6c10c8524807b03042f982eb13820c5c0fa803d028e030c156831101b900f606085f70bea092403789c1062e07ec1018a7718ee14943a3875302761e4c3b4819706fe1e0c01e822d014e04dc29f40c1941a1b9436f820309f213dc33186bf07da15ea05bc0b7016a030206ec06d024503062698d250bee17d42f98a770dc22704331831707d607d4060852505d61d5c06e80bf018706d40a382ad00da01cc0918309106d030663b8c23049e0dfc3a640b7816e06d41958a99141a07ec66c8d79141605d40fa8203108215ec3fe80bf07ce0c24400812300e616c205bc6e5141615ec1f380c309ba336403786df0cce0c643328a0d040613e454c84d304921c8c39f87570efe02dc06e80c1078a12ac29a8509077e0eec1598390816f1a7c54c841d0f9a1ce43db87230ed21d5c3a38a0d121207ec17f87931846282c10180dd027600f40cb82b315e608dc11681150a29010e0a58898807b0edc0aa402b821e00c400a81c3111200ac2e6887a8057253c43d8147027200f405a802b029e0c240ce812316c6170c23780428057047c01e80b509ee13e41a5802a816b1b6c1f1402b823e135c037886305fe181c0a3813915d207d401581bf0b86175c1308481019213d427f81af016e2202015c1390c5e0244260817d05fe01bc13c8271043608e44b5828d122e0df444087e9005615ec0d581af07ce02645b1806d016a074201ec147036a04e401e85f3036e063c0a78309033a0d7c0918b6302b2022421041b7828e06d409c811f00de) (ReplayFast.packedGroup 6 0x83c00040a5814a0002072c797000103861d9800081bf040c00040dd8416000206cc6b3000102ae055800081a7000c45040d1911e0002062c59b000101de03b8000817f1fcc0004045808a0002009c013000102f612e8000816f177400040b5833e0002059c59d000102a62f380008147000c429406b80d6000204fcbbd0001026e64180008133155c000409598f60002049c109000102464e98000811f37cc000408990fe0002043c6690001021654d8000810317b4000407f8006251a03cc3f3000101d61fb800080df162400040698b160002030c5910001016e2b5800080a315a400040498a22000201cc5db000100ce34a8000805b066c0ef402b800210c40228695002601c42888589080a1e5c0cf89150fba0384083894b09e2005a013c0010d2a060a010c0010d2a00e200ac00102fa011434a80130a220244385807100ea0dc2008c001008a1e5c34a800b018a179c14f80870d1d002600085830026144422780b30ca5000e2b98001800200840248001000600b2003c0b916a202542ff802a80070004001800700420054019801d06b200442e080150aee10c400a8009003a009c2fb85f500422f5c1be8085062e29ec04d82fd119601ba019c015000e17cc0008003006617042ae800901ce0bac0a285f70bea008435e831f10f6023c1f5805106b20e6c1b34051828e00042f98009004200540c680bf0606036418d81f5055a0a9403981fc8067000400480e70042078435a861d0b5a000400480e70006008434c80331102051c184862d01f60df43ed8b7d0226022440e40078002008400380498db227d43498061058d00460088020800f001c000802d80fe000a003c001000600840038011811e29ea003c0150b9a15dc5268866800700840308888800329f400480150092173c0088003000e135c01081ff0002288c34c831f076a014401686c5021a189a028c0150b9e002426b80a9115601541f48416805b005402485cf0022000c01081ff00021a6402d80510abe15f42f985e10dfa0df4016405b9af60052028c009002a173c26b802114461a64378874d17ce1bf415987ed1155000600180070092004418f8051002a008400481ff0b9e016c66d84d709fa1cbc3d6855f0d861d742be85e1024e2fcc28585350002115a028c0210012000c34c84e501020df4365802d883e014400f811100ba00b414182a8809300440018007023e006c423400380421af4008800909ae1a6400a8007063e0ed400185cf03fe336c02486dd1cde1bc4511809f0bee189c3a68bbb05620802024c0150b9e07fc0478ae8800300040248bd28007008435e80110012135c34c8007063e0ed403480990de201e400185030cee189a001c0150042002400886990b821af41da80990dba17dc2f98e6f089e135c20f80d10e461d1c3b6878b025e141c001809f163202fc06c831b03ea024a03cc0790021000e2ae800307d6084204cc0150042170435e86df011f002427c84f700421af400a85f5016a086439140698042004435e8015000e107c1da80690dba17cc227807910721734047809f017e036404983031449024e15682a500e60a0c3e2408f84f6181a03cc11f003501a60108011000e01a44e4806f8012005405a883880d3002426b841f06820a2c128859511da0f2c06b823c80370d0420f839300de006a003c0110012008400a869909ae028c43a82ff0c0e001c2e781ff19b6023c6ae80bd03f1001e00a80a30042211c03485c1000d01a60518847083e0144316802d00d205dc0dd81cb02b2026403c80928147107c1da80dd02d9027e00a802100121af44ed8e6f0bee0632049c62d01be20aa00fc41f0376072c3c78897013209fc05b82a880230044069808d0023107c00f86d901261b3434980108127027c00fc093002a157420f80e50b82007c3fc82e7065603ac05181bb0396026444b827f06b605ac35240eb85ce107c21785d70daa0a1c05682a50552083403688010622186a072c09300421a8420f8009038e02e400f8a8500a6037417f8847119a0d1c06384dd06fa2aba00fc093083e0ed400a801f02d9024e04985bd01a70cac20f83930c12028c0dd81cb0f1e026403c85ff04fe1a1436b86151461024e20f80930db21a4c04f86cd0023062c3778011031228c204fc693083e071c05c811101ca2bac4f8849d0d0a0812049c093013e1fe419582e7083e18bc05181bb0396026444b85b4814704a40758172813f024c20f83b502da02e40e380090042014c04f826d119a0d1c26e847f12ce16dc16a409f80421af40048053002a027c1f188a2813f071c20f809e813b04cc071880081270274069880908fe092420f832b069a113c3178093014606ec0e583cb013201e413f835b0c2a03ae0648a308147107c05140d3838e027420f81e310da027e05c84dd02dd02760048021083e014c3fe80b9038e05cc0728159013902360e382dc80f3107c33c8673072a0a4202ec41f046a1e3a028c07900a100260048015011a027c02e8008813f160c04f81d509c2030e17783c9112d02b636a80f0813f113c0568393013d02b60048249089e019c20f834d0b060f7204fc58302a1027642e8836812b2d4414b8111092e05cc039815907bd01fe4e4802080fb05cc088815900e60eba034c11102520146671807e805b038c099884e801307a400487f902d2)))) (q (q (ReplayFast.packedGroup 6 0x4003803f009200cc172883f10da00e404c80eb0276009c03a806906fa1f64341814702bd006e0038001007e0124019817108fe13740488e8712aa126c1ef808f032205e41424017800a004c41a8001000a020a009c0050db2078400980070002005c01f899b00060b944194013800a001c0008033106a21ec115888100a6141c43183450259004608f80008017001c1fe85c70d36028c33186bf022a2a8c1118b5a80030004005801300220cac0da814700fa00ac01480751132042a009c005000e1a6c000800b0022004c3fc834f0b922d6400a803d000e059c09c81ee802b07c40034013809200cc005803901d6026401380f700ea023c04e809280230074000400d832205e412f4001800a0284073800500660124005803901d6026404d802700d201d4047821f0d061a24000809302b6057427a400b800a0d640098005001a0d6400d8021069e007400280070d4200542e3803f0d7a20d4005814107fa04b428680a3000d002e35b8011001500860028359003600340028007007200542e3803f0066012404c80a501d60bac01383e700ea01a41ef855b0332050411081351545006e00286d906b2078400b801d000a1b640734017800e00e4019804900d6026407582eb00f203dc329847301160102006c00506b20034009c013003a015a009c00502010036002800706b2004c00680150036005c0a083fd004200f41c18c7e804300140038863005e20d200bc00506b2007400280168037001c0028359002a171c1a5801b0282001c04c808107ce011c110401b800a0d64009801d002f00441174013800a1b641a5835903c2004c00e800509ae218c01b8834802b001400e887a8027001c01c806b01320bac2208246802300cc03d400b956e0582002c0050016075427080108017113c002858300ce002c0a8841f07260052005c58300d611c401c80a7019623b40224005800a030400280b1000a010c027834c800b004c0468013000a0124016801b09c6012400b800b006602ba00dc04900360124005401b802e1adc019801b01ae0cac07187ab07be000450b805500420c241c98b84805b00cc0058017005a1f1414f84e3045100b600b801b01c61f12013c05b01ba01a200dc0070d6e11fc019803f002e009c4158079122a00b40898d27006a13bc06a40058026001400d401f844a0162009c01300a202e40e383b5083e05b402f8049000e107c094800b003e2a941be863300e5007e5c580cf00621f12009c051069a012400f801280a3013c20f82f50072071c1a383b502da031c1be896b04362a4c138404f8072011600382f5083e012404c80eb055a01d4152806d084e018c139403b81ba027a01bc0070d3617241828037044a03d45528d6f122e14f40c3871d0e621ccc02781ad0ef2096419d861f071d00d6341868b00a237aa015c033093a19fc019849d113a1a243428481053e039406785c31bd5008603780610b7e37da00cc1470069004e06d841f00260f4c44b806d0c2e033200ac58301d1004e176889700b900462c180c2801f00cc1154009812a00cc24c8cc300ca0532003c0a10012001c0be8033008a0c2401081390d1e004c06780e50b86003a004c00700220024270817d0066011400a80190b86175c73f4019808a00240be84e1002a00cc0728153011e018405e81f5053e293407c8b76802b00cc24080f3015602442154011800e00cc06c8014800f0044004801909c2051c0034019803200440f08009005601240544019802216f4004c03b001200642e185d7001204e401d8431006638ac01d8431006601146e04019808a0394218803306120214009c481053e021c11f80dd0b5e0062004c01300e200241ac4071803a004c019800901b2098a016c30d08fe02b40898d27005a0352009c0490025005e03a8133004d004e01d807709c610142188033008a004c03887dd016a005c071895480ef01dc01d40ad806610ac07180ed004d02a62188033008a004c03880f1017601bc06e856f131e03b40474077808a00cc1848a29002602a4037403b80ee028401d4077815a00f4431807701d60374077834d106e04140ac83110272069c14940ad85fe247c03b4093853e00cc0bd89550856138c0ad81af09e9021609c868e80ef00cc0784011802201dc43a899b111101de01d801100ee02b42708033010a0374077887c810b01140428075012502b654980c509820de4131409389c2011401980b9046604943468685053e024c06880e1046101de01d803300ee08ac001886c80ef00ec0088053006608ac4cd8880807700441ac801d10c622241318a930066367405f401180ee02dc43a82ff123e276406480450066049420f80111762023c01d4011808a034401985d7019e0184056884f0bae0c4400840c980a623344ec80330c9d017e0e380b900bd002601980d9001102de5428a93016d017e240841f0192017c59740b7806627242f980b681571b5c05540c580661af448080c4810b36740424073806620ac039811080ef00cc06c800901e203740098045009201bc4c780770996138c07189550c5e023a03bc03301e203740098045009201bc4c780d900ee03cc047403b8b860212000cad90001000e001803a80e301c400040f982ca0002067c0cf0001002e005800081ef1f5400040f18e16000204bc097000103be109800081d7) (ReplayFast.packedGroup 4 0x3440478bf68007002c0018089000e0004008803f0026172434d80030172028445584d316b2005443a8cd3119a005c00d83e70031006e003801107fa103c2098537009a131c1268120803300cc01d802a802f001c00883fd0d3617242698b59002a31b41df83bb05a2005c2308019189214ea00cca650a6613f425787af030e1caa00bc011081e105401182530241004e019804b000e0004002803f000602240198847115600e4052809901d6134c0348079006a009c46684dd0909002e002813f0007000405c800300260004003801109a6132401f88a319a6007c1f74003800e004c00e869b0b92005c1fe8a5314ca000c00383fd0b921a6c051800b0cca14242e54017800e00440008013002e1a6c2e48b590042006c00a801910d9008600380010d3631dc63685c900661af418a89c914f62dcc21f822b1b92266c06985df10da1bf40598147052e0c241be802b0236023a00ecb59000e0044000803f0b921a6c00a886719a6228c00180198612006200bc0050db20512009c0130002134c26480330c9e228a009c01700260044003801b0d36007401085c707fa2994051866706320c5c0128e2902621d4a013c00707fa171c024803905d6026407583e700d2103c2ad845f08fa0452010c001009200cc03f883901d601a43458018803b)) (q (ReplayFast.packedGroup 2 0xc2978007002200fc00588470b6620e40078833001a0c1a007c005001d002e0008003006613840058207041a1ee2006c001000e0ff40018033024a1a6c27084970932023c23a85cb09fe003435e850d0145003e18f80098692000400184e10066003c11984830011002e01c8001000600cc09284e101ee) (q (ReplayFast.packedGroup 1 0x40018007049200cc09284e1125a02545a884970816264c415808f000a00042eb800309c200cc04b80df050a070431d863d0ab100160028008800f) (ReplayFast.packedGroup 0 0x10172)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470677 : (runProg 6 (evenMask 217) (s2470677,get4 s2470677 0) p2470677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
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
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h3 h14 h22 h26 h28 h30 h33 h58 h60 h64 h90 h93 h100 h106 h110 h120 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470677 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3947,(R u1 Z5 1),(R u1 Z5 1)⟩,Z880,(R (R Z1788 u3 3) u33 33),Z2784⟩,⟨⟨(R u7 Z305 7),Z4071,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1053,(R u121 (R u106 Z2096 106) 121),(R u121 Z2938 121)⟩,⟨(R Z515 u3 3),(R u57 (R u26 Z1244 26) 57),Z2383,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u7 Z714 7),Z1559,(R (R Z2567 u58 58) u178 178),Z3613⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3969 u14 14),(R u1 Z38 1),(R u1 Z38 1)⟩,Z922,(R u101 Z1890 101),Z2824⟩,⟨⟨(R u7 Z341 7),(R Z4104 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1121,Z2170,(R u57 Z3010 57)⟩,⟨Z547,Z1353,Z2418,Z3300⟩,⟨(R u71 Z751 71),Z1588,(R Z2615 u179 179),Z3697⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3992,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z961,(R u101 Z1932 101),(R u120 Z2893 120)⟩,⟨⟨(R u1 Z389 1),Z4129,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1167 71),Z2221,(R u57 Z3111 57)⟩,⟨Z581,Z1425,Z2466,Z3351⟩,⟨Z791,Z1633,(R u60 Z2649 60),Z3816⟩⟩,⟨⟨⟨Z184,(R Z4016 u22 22),Z184,Z184⟩,Z1002,Z2022,(R u57 Z2922 57)⟩,⟨⟨(R u106 Z470 106),Z4161,(R u106 Z470 106),(R u106 Z470 106)⟩,Z1213,(R u106 Z2262 106),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z638,(R u93 Z1497 93),(R u57 Z2497 57),Z3469⟩,⟨Z811,(R u101 (R u65 Z1698 65) 101),(R u37 Z2703 37),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3952,(R u65 Z19 65),(R u65 Z19 65)⟩,Z894,Z1817,(R u120 Z2791 120)⟩,⟨⟨(R u71 Z320 71),Z4077,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u93 Z1060 93),(R u121 Z2109 121),(R u121 Z2942 121)⟩,⟨Z523,(R u121 (R u93 Z1274 93) 121),Z2389,Z3253⟩,⟨(R u7 Z723 7),Z1571,Z2588,Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3974 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,Z935,(R u101 Z1896 101),(R u120 Z2834 120)⟩,⟨⟨(R Z360 u136 136),(R Z4109 u100 100),(R Z360 u136 136),(R Z360 u136 136)⟩,Z1126,(R Z2191 u171 171),(R u57 Z3014 57)⟩,⟨(R (R Z569 u28 28) u140 140),(R (R Z1364 u28 28) u155 155),Z2430,(R u120 Z3310 120)⟩,⟨Z768,(R u93 Z1592 93),(R Z2620 u179 179),Z3742⟩⟩,⟨⟨⟨Z155,Z3998,Z155,Z155⟩,Z970,(R u101 Z1938 101),(R u120 Z2900 120)⟩,⟨⟨(R u65 Z415 65),Z4141,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1174 71),(R u60 Z2229 60),(R u121 Z3136 121)⟩,⟨Z593,(R (R Z1442 u90 90) u124 124),Z2471,Z3384⟩,⟨Z797,Z1641,(R u60 Z2656 60),Z3821⟩⟩,⟨⟨⟨Z284,Z4039,Z284,Z284⟩,Z1009,(R Z2035 u56 56),(R u57 Z2926 57)⟩,⟨(R u106 Z481 106),Z1220,(R u37 Z2281 37),Z3206⟩,⟨Z679,(R u93 Z1529 93),(R u121 Z2519 121),Z3501⟩,⟨(R u65 Z840 65),Z1724,(R u101 Z2736 101),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3958,(R u65 Z25 65),(R u65 Z25 65)⟩,Z906,(R Z1840 u164 164),(R u120 Z2795 120)⟩,⟨⟨(R u71 Z328 71),Z4084,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1103,(R u106 Z2158 106),(R u121 Z2977 121)⟩,⟨Z531,(R u121 (R u93 Z1280 93) 121),Z2404,Z3259⟩,⟨(R u71 Z736 71),(R Z1579 u29 29),Z2592,Z3663⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3980 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,Z944,(R u101 (R Z1904 u69 69) 101),(R u120 Z2841 120)⟩,⟨⟨(R u71 Z365 71),Z4117,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1135 7),Z2201,(R u121 Z3038 121)⟩,⟨Z573,Z1384,Z2435,Z3319⟩,⟨Z778,Z1598,Z2639,Z3749⟩⟩,⟨⟨⟨Z159,(R (R Z4005 u22 22) u100 100),Z159,Z159⟩,Z976,(R u37 (R u7 Z1971 7) 37),(R u120 Z2906 120)⟩,⟨⟨(R u65 Z430 65),Z4147,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1187,(R u60 Z2233 60),(R u121 Z3143 121)⟩,⟨Z597,(R u93 Z1476 93),(R Z2483 u110 110),Z3390⟩,⟨Z801,Z1652,Z2663,Z3854⟩⟩,⟨⟨⟨Z289,Z4044,Z289,Z289⟩,Z1018,(R u120 Z2057 120),(R u121 Z2930 121)⟩,⟨Z496,(R u120 Z1224 120),(R u101 Z2320 101),(R Z3210 u110 110)⟩,⟨(R Z700 u110 110),(R u93 Z1536 93),(R u121 Z2532 121),Z3545⟩,⟨(R u65 Z856 65),(R (R Z1737 u33 33) u42 42),Z2748,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3963 u14 14),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z915 u90 90),(R u37 Z1875 37),Z2799⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4094,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1107,(R (R u106 Z2166 106) u110 110),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z541,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2411,Z3263⟩,⟨(R u71 Z745 71),(R u93 Z1583 93),Z2601,Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3987 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,Z950,(R u37 Z1908 37),(R u120 Z2888 120)⟩,⟨⟨(R u71 Z369 71),Z4121,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1148 7),Z2217,(R Z3050 u124 124)⟩,⟨Z577,Z1390,(R (R Z2456 u64 64) u176 176),Z3324⟩,⟨Z785,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2644,Z3756⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z4010 u22 22),(R Z163 u3 3),(R Z163 u3 3)⟩,(R (R Z995 u28 28) u148 148),(R u101 (R u71 Z1997 71) 101),(R u120 Z2910 120)⟩,⟨⟨(R u26 Z443 26),Z4153,(R u26 Z443 26),(R u26 Z443 26)⟩,(R (R Z1206 u22 22) u56 56),(R u60 Z2243 60),Z3158⟩,⟨(R u93 Z631 93),(R u93 Z1493 93),(R Z2487 u110 110),Z3420⟩,⟨Z805,Z1656,(R u120 Z2680 120),(R Z3898 u14 14)⟩⟩,⟨⟨⟨Z293,Z4066,Z293,Z293⟩,Z1022,(R u57 Z2080 57),(R u121 Z2934 121)⟩,⟨Z503,(R u120 Z1228 120),Z2343,Z3231⟩,⟨(R Z704 u110 110),Z1546,Z2560,Z3608⟩,⟨Z868,(R Z1761 u100 100),(R (R Z2776 u22 22) u56 56),Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3948 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u26 Z884 26),(R (R Z1791 u3 3) u33 33),Z2786⟩,⟨⟨(R u7 Z314 7),Z4072,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u93 Z1054 93),(R u121 (R u106 Z2100 106) 121),(R u121 Z2939 121)⟩,⟨(R Z519 u3 3),(R u57 (R u26 Z1245 26) 57),Z2385,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u7 Z716 7),Z1560,Z2570,Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3970 u14 14),(R u1 Z39 1),(R u1 Z39 1)⟩,Z924,(R u101 Z1891 101),(R Z2829 u56 56)⟩,⟨⟨(R u7 Z342 7),(R Z4106 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1123,Z2183,(R u57 Z3011 57)⟩,⟨Z548,Z1358,Z2420,(R u120 Z3304 120)⟩,⟨Z758,Z1589,(R Z2616 u179 179),Z3699⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3993,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z964,(R u101 Z1934 101),(R u120 Z2895 120)⟩,⟨⟨(R u1 Z395 1),Z4130,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u71 Z1169 71),Z2222,(R u57 Z3116 57)⟩,⟨Z588,Z1426,Z2468,Z3353⟩,⟨Z794,Z1634,Z2650,Z3817⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4035,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1004,Z2026,(R u57 Z2923 57)⟩,⟨⟨(R u106 Z473 106),Z4167,(R u106 Z473 106),(R u106 Z473 106)⟩,(R u120 Z1215 120),(R (R Z2274 u100 100) u124 124),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u93 Z641 93),(R u93 Z1498 93),(R u57 Z2499 57),Z3471⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1703 65) 101),(R u37 Z2706 37),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3953,(R u65 Z21 65),(R u65 Z21 65)⟩,Z897,Z1819,(R u120 Z2792 120)⟩,⟨⟨(R u71 Z321 71),Z4078,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u93 Z1064 93),(R u106 Z2145 106),(R u121 Z2943 121)⟩,⟨Z525,(R u121 Z1276 121),Z2392,Z3254⟩,⟨(R u7 Z725 7),Z1572,Z2589,Z3645⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3975 u14 14),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z938 u3 3),(R u101 Z1898 101),(R u120 Z2836 120)⟩,⟨⟨(R u71 Z361 71),(R Z4112 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1127,(R Z2193 u171 171),(R u57 Z3015 57)⟩,⟨(R (R Z570 u28 28) u140 140),(R (R Z1365 u28 28) u155 155),Z2432,(R Z3313 u124 124)⟩,⟨Z775,(R u93 Z1594 93),Z2625,Z3743⟩⟩,⟨⟨⟨Z156,(R Z4000 u22 22),Z156,Z156⟩,Z971,(R Z1957 u110 110),(R u120 Z2902 120)⟩,⟨⟨(R u65 Z418 65),Z4142,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1175 71),Z2230,(R u121 Z3137 121)⟩,⟨Z594,(R (R Z1443 u90 90) u124 124),Z2479,Z3385⟩,⟨Z798,Z1642,Z2657,Z3823⟩⟩,⟨⟨⟨Z285,Z4040,Z285,Z285⟩,Z1011,(R u120 Z2051 120),(R u57 Z2927 57)⟩,⟨(R u106 Z484 106),(R u120 Z1221 120),(R u101 Z2313 101),(R Z3207 u110 110)⟩,⟨Z680,(R u93 Z1530 93),(R u121 Z2523 121),Z3505⟩,⟨(R u65 Z843 65),Z1728,(R u101 Z2740 101),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3959,(R u65 Z26 65),(R u65 Z26 65)⟩,Z909,(R Z1842 u164 164),Z2796⟩,⟨⟨(R u71 Z330 71),Z4088,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1104,(R u106 Z2159 106),(R u121 (R u106 Z2978 106) 121)⟩,⟨Z535,(R u26 Z1296 26),Z2406,Z3260⟩,⟨(R u71 Z739 71),(R u93 Z1580 93),Z2593,Z3665⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3982,(R u65 Z67 65),(R u65 Z67 65)⟩,Z945,Z1905,Z2843⟩,⟨⟨(R u71 Z366 71),Z4118,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1137 7),Z2202,(R u121 Z3039 121)⟩,⟨Z574,Z1386,Z2437,Z3321⟩,⟨(R Z779 u14 14),Z1604,Z2641,Z3752⟩⟩,⟨⟨⟨Z160,(R Z4006 u22 22),Z160,Z160⟩,Z982,(R u37 (R u7 Z1973 7) 37),(R u120 Z2907 120)⟩,⟨⟨(R u65 Z431 65),Z4148,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1199,(R u60 Z2240 60),(R u121 (R u93 Z3144 93) 121)⟩,⟨Z598,(R u93 Z1487 93),(R Z2484 u110 110),Z3412⟩,⟨Z802,Z1653,(R u60 Z2667 60),Z3866⟩⟩,⟨⟨⟨Z290,Z4045,Z290,Z290⟩,Z1019,(R Z2059 u100 100),(R u121 Z2931 121)⟩,⟨Z497,Z1225,(R u101 Z2322 101),Z3211⟩,⟨(R Z701 u110 110),Z1540,Z2541,Z3547⟩,⟨Z859,(R u106 Z1755 106),Z2753,Z3936⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3965 u14 14),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z917,(R u37 Z1885 37),Z2804⟩,⟨⟨Z334,Z4100,Z334,Z334⟩,Z1109,(R u106 Z2167 106),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z544,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2412,(R u120 Z3292 120)⟩,⟨(R u71 Z746 71),Z1584,Z2606,Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3988,(R u65 Z71 65),(R u65 Z71 65)⟩,Z952,(R u37 Z1910 37),(R u120 Z2890 120)⟩,⟨⟨(R u71 Z370 71),Z4122,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1149 7),Z2218,Z3105⟩,⟨Z578,Z1391,(R (R Z2458 u64 64) u176 176),Z3325⟩,⟨Z787,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2645,Z3757⟩⟩,⟨⟨⟨Z178,(R Z4011 u22 22),Z178,Z178⟩,(R (R Z996 u28 28) u148 148),(R u101 (R u71 Z1999 71) 101),(R u120 Z2911 120)⟩,⟨⟨(R u26 Z454 26),Z4156,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1209,(R u106 Z2250 106),Z3166⟩,⟨Z632,(R u93 Z1494 93),Z2488,Z3424⟩,⟨Z806,Z1657,(R u120 Z2686 120),Z3900⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4067 u100 100),(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),(R u57 Z2083 57),(R u121 Z2935 121)⟩,⟨Z509,Z1229,(R (R Z2351 u14 14) u42 42),(R (R Z3232 u64 64) u191 191)⟩,⟨Z705,(R Z1552 u90 90),(R (R Z2562 u58 58) u178 178),Z3609⟩,⟨(R u26 Z873 26),Z1765,(R u120 Z2780 120),(R Z3941 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3949,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z887 u22 22),(R Z1813 u100 100),Z2788⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4073,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1056,(R u121 Z2102 121),(R u121 Z2940 121)⟩,⟨Z520,(R u57 Z1250 57),Z2386,Z3247⟩,⟨(R u7 Z720 7),Z1562,Z2573,Z3635⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3972 u14 14),(R u1 Z43 1),(R u1 Z43 1)⟩,Z926,(R u101 Z1892 101),(R Z2830 u56 56)⟩,⟨⟨(R u7 Z343 7),(R Z4107 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1124,Z2185,(R u57 Z3012 57)⟩,⟨Z553,(R (R Z1362 u28 28) u155 155),Z2424,(R u120 Z3305 120)⟩,⟨Z764,(R u93 Z1590 93),(R Z2618 u179 179),Z3701⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3994,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z966,(R u101 Z1935 101),(R u120 Z2896 120)⟩,⟨⟨(R u1 Z396 1),Z4131,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1171 71),Z2223,(R u57 Z3117 57)⟩,⟨Z591,Z1428,Z2469,Z3375⟩,⟨Z795,Z1636,Z2651,Z3818⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4037,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1005,Z2029,(R u57 Z2924 57)⟩,⟨Z477,(R u120 Z1217 120),Z2276,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u93 Z644 93),(R u93 Z1499 93),(R u57 Z2503 57),Z3488⟩,⟨(R u1 Z821 1),(R u101 (R u65 Z1704 65) 101),(R u37 Z2712 37),(R Z3916 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3954,(R u65 Z22 65),(R u65 Z22 65)⟩,Z902,Z1822,(R u120 Z2793 120)⟩,⟨⟨(R u71 Z322 71),(R Z4080 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u93 Z1067 93),(R u106 Z2147 106),(R u121 Z2944 121)⟩,⟨Z526,(R u121 Z1277 121),Z2394,Z3255⟩,⟨(R Z728 u143 143),(R Z1574 u29 29),Z2590,Z3651⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3978 u14 14),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z940 u3 3),(R u101 Z1899 101),(R u120 Z2837 120)⟩,⟨⟨(R u71 Z362 71),(R Z4113 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1128,(R Z2194 u171 171),(R u121 Z3036 121)⟩,⟨(R (R Z571 u28 28) u140 140),(R (R Z1366 u28 28) u155 155),Z2433,Z3317⟩,⟨Z776,(R u93 Z1595 93),Z2626,Z3745⟩⟩,⟨⟨⟨Z157,(R Z4002 u22 22),Z157,Z157⟩,Z973,Z1958,(R u120 Z2903 120)⟩,⟨⟨(R u65 Z421 65),Z4145,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1177,(R u60 Z2231 60),(R u121 (R u93 Z3138 93) 121)⟩,⟨Z595,(R (R Z1444 u90 90) u124 124),Z2480,Z3386⟩,⟨Z799,Z1647,(R u60 Z2661 60),Z3824⟩⟩,⟨⟨⟨Z287,Z4042,Z287,Z287⟩,Z1012,Z2052,(R u57 Z2928 57)⟩,⟨(R Z487 u90 90),Z1222,(R u101 Z2316 101),(R Z3208 u110 110)⟩,⟨Z683,(R u93 Z1534 93),(R u121 Z2525 121),Z3506⟩,⟨(R u65 Z849 65),(R (R Z1734 u33 33) u42 42),(R u101 Z2742 101),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3960 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z911 u90 90),(R Z1843 u164 164),Z2797⟩,⟨⟨(R u71 Z331 71),Z4090,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1105,(R (R u106 Z2164 106) u110 110),(R u121 (R u106 Z2980 106) 121)⟩,⟨Z538,(R (R (R (R u26 Z1309 26) u28 28) u30 30) u154 154),Z2408,Z3261⟩,⟨(R u71 Z740 71),(R u93 Z1581 93),Z2594,Z3666⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3984,(R u65 Z68 65),(R u65 Z68 65)⟩,Z947,(R u37 Z1906 37),Z2850⟩,⟨⟨(R u71 Z367 71),Z4119,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1139 7),Z2205,(R u121 Z3040 121)⟩,⟨Z575,Z1388,Z2439,Z3322⟩,⟨(R Z780 u14 14),Z1606,Z2642,Z3753⟩⟩,⟨⟨⟨Z161,(R Z4007 u22 22),Z161,Z161⟩,(R (R Z992 u28 28) u148 148),(R u37 (R u7 Z1974 7) 37),(R u120 Z2908 120)⟩,⟨⟨Z436,Z4151,Z436,Z436⟩,(R (R Z1204 u22 22) u56 56),Z2241,(R u121 (R u93 Z3149 93) 121)⟩,⟨Z626,(R u93 Z1489 93),(R Z2485 u110 110),Z3413⟩,⟨Z803,Z1654,(R u120 Z2674 120),Z3868⟩⟩,⟨⟨⟨Z291,Z4048,Z291,Z291⟩,Z1020,Z2064,(R u121 Z2932 121)⟩,⟨Z499,(R u120 Z1226 120),(R Z2325 u110 110),Z3225⟩,⟨(R Z702 u110 110),Z1541,Z2548,Z3550⟩,⟨Z864,(R u106 Z1756 106),Z2758,Z3938⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3967 u14 14),Z35,Z35⟩,Z919,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2806⟩,⟨⟨(R u7 Z339 7),Z4102,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1111,(R (R u106 Z2168 106) u110 110),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z545,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2414,(R u120 Z3298 120)⟩,⟨(R u71 Z748 71),Z1585,Z2607,Z3691⟩⟩,⟨⟨⟨Z87,Z3989,Z87,Z87⟩,Z954,(R u37 Z1911 37),(R u120 Z2891 120)⟩,⟨⟨Z386,Z4123,Z386,Z386⟩,(R u71 Z1161 71),Z2219,(R u57 Z3106 57)⟩,⟨Z579,Z1392,(R (R Z2460 u64 64) u176 176),Z3327⟩,⟨Z788,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2646,Z3810⟩⟩,⟨⟨⟨Z179,(R Z4012 u22 22),Z179,Z179⟩,Z999,(R u101 (R u71 Z2000 71) 101),(R u57 Z2919 57)⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4157,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,Z1210,(R u106 Z2253 106),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u93 Z635 93),(R u93 Z1495 93),(R u57 Z2490 57),Z3425⟩,⟨Z808,Z1658,(R (R Z2697 u100 100) u124 124),(R Z3902 u22 22)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4068,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1050,(R (R Z2086 u33 33) u42 42),(R u121 Z2936 121)⟩,⟨Z512,Z1235,(R (R Z2354 u14 14) u42 42),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u7 Z710 7),Z1553,(R (R Z2563 u58 58) u178 178),Z3610⟩,⟨(R u26 Z878 26),Z1773,(R u120 Z2781 120),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3950,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z891,(R Z1814 u100 100),(R u120 Z2790 120)⟩,⟨⟨(R u71 Z319 71),Z4074,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u93 Z1058 93),(R u121 Z2106 121),(R u121 Z2941 121)⟩,⟨Z522,(R u57 Z1251 57),Z2388,Z3251⟩,⟨(R u7 Z722 7),Z1563,Z2579,Z3641⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3973 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,Z932,(R u101 Z1895 101),(R u120 Z2833 120)⟩,⟨⟨(R u7 Z344 7),(R Z4108 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1125,Z2188,(R u57 Z3013 57)⟩,⟨Z557,(R (R Z1363 u28 28) u155 155),Z2427,Z3306⟩,⟨Z765,(R u93 Z1591 93),(R Z2619 u179 179),Z3703⟩⟩,⟨⟨⟨Z141,Z3997,Z141,Z141⟩,Z969,(R u101 Z1937 101),(R u120 Z2897 120)⟩,⟨⟨(R u1 Z401 1),Z4140,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u71 Z1172 71),Z2228,(R u121 Z3132 121)⟩,⟨Z592,Z1437,Z2470,Z3382⟩,⟨Z796,Z1639,(R u60 Z2655 60),Z3820⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u14 14) u22 22),(R Z4038 u100 100),(R (R (R Z272 u5 5) u14 14) u22 22),(R (R (R Z272 u5 5) u14 14) u22 22)⟩,Z1008,(R Z2034 u56 56),(R u57 Z2925 57)⟩,⟨(R u106 Z479 106),Z1219,(R u37 Z2278 37),(R Z3205 u110 110)⟩,⟨(R Z647 u69 69),(R u93 Z1528 93),(R u121 Z2516 121),Z3500⟩,⟨(R Z833 u145 145),Z1712,(R u37 Z2714 37),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3955,(R u65 Z23 65),(R u65 Z23 65)⟩,Z903,(R Z1839 u164 164),(R u120 Z2794 120)⟩,⟨⟨(R u71 Z327 71),Z4083,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1072 u69 69),(R u106 Z2152 106),(R u121 Z2945 121)⟩,⟨Z529,(R u121 (R u93 Z1279 93) 121),Z2401,Z3258⟩,⟨(R u71 Z733 71),(R Z1577 u29 29),Z2591,Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3979 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z943 u3 3),(R u101 Z1901 101),(R u120 Z2839 120)⟩,⟨⟨(R u71 Z364 71),Z4116,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1129,(R Z2195 u171 171),(R u121 Z3037 121)⟩,⟨(R (R Z572 u28 28) u140 140),Z1377,Z2434,Z3318⟩,⟨Z777,Z1597,Z2627,Z3746⟩⟩,⟨⟨⟨Z158,(R Z4004 u22 22),Z158,Z158⟩,Z974,(R u37 (R u7 Z1962 7) 37),(R u120 Z2904 120)⟩,⟨⟨(R u65 Z424 65),Z4146,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1182,Z2232,(R u121 Z3142 121)⟩,⟨Z596,(R (R Z1446 u90 90) u124 124),(R Z2482 u110 110),Z3388⟩,⟨Z800,Z1651,(R u60 Z2662 60),Z3825⟩⟩,⟨⟨⟨Z288,Z4043,Z288,Z288⟩,Z1017,(R u120 Z2053 120),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z493,(R u120 Z1223 120),(R u101 Z2317 101),(R Z3209 u110 110)⟩,⟨Z699,(R u93 Z1535 93),(R u121 Z2529 121),Z3519⟩,⟨(R u65 Z851 65),(R (R Z1736 u33 33) u42 42),(R u101 Z2746 101),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3961 u14 14) u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z914 u90 90),(R Z1844 u164 164),Z2798⟩,⟨⟨(R u71 Z332 71),Z4092,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1106,(R (R u106 Z2165 106) u110 110),Z2999⟩,⟨Z540,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2409,Z3262⟩,⟨(R u71 Z742 71),(R u93 Z1582 93),Z2600,Z3668⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3986,(R u65 Z69 65),(R u65 Z69 65)⟩,Z948,(R u37 Z1907 37),Z2858⟩,⟨⟨(R u71 Z368 71),Z4120,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1146 7),Z2214,(R u121 Z3041 121)⟩,⟨Z576,Z1389,Z2444,Z3323⟩,⟨(R Z782 u14 14),Z1614,Z2643,Z3754⟩⟩,⟨⟨⟨(R Z162 u3 3),(R Z4009 u22 22),(R Z162 u3 3),(R Z162 u3 3)⟩,(R (R Z994 u28 28) u148 148),(R u101 (R u71 Z1988 71) 101),(R u120 Z2909 120)⟩,⟨⟨Z440,Z4152,Z440,Z440⟩,(R (R Z1205 u22 22) u56 56),(R u60 Z2242 60),(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u93 Z628 93),(R u93 Z1490 93),Z2486,Z3415⟩,⟨Z804,Z1655,Z2677,Z3896⟩⟩,⟨⟨⟨Z292,Z4049,Z292,Z292⟩,Z1021,(R u57 Z2076 57),(R u121 Z2933 121)⟩,⟨Z500,(R u120 Z1227 120),Z2332,Z3226⟩,⟨(R Z703 u110 110),Z1542,Z2554,Z3551⟩,⟨(R u26 Z866 26),(R u106 Z1758 106),Z2770,(R Z3939 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z3968 u14 14) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,Z921,(R u101 Z1889 101),Z2817⟩,⟨⟨(R u7 Z340 7),(R Z4103 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1112,(R (R u106 Z2169 106) u110 110),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z546,Z1341,Z2415,(R u120 Z3299 120)⟩,⟨(R u71 Z749 71),Z1586,Z2613,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3991,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z958,(R u37 Z1913 37),(R u120 Z2892 120)⟩,⟨⟨Z387,Z4128,Z387,Z387⟩,(R u71 Z1163 71),Z2220,(R u57 Z3110 57)⟩,⟨Z580,Z1393,(R (R Z2461 u64 64) u176 176),Z3328⟩,⟨Z790,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2647,Z3813⟩⟩,⟨⟨⟨Z181,(R Z4015 u22 22),Z181,Z181⟩,Z1000,Z2011,(R u57 Z2920 57)⟩,⟨⟨Z467,Z4160,Z467,Z467⟩,(R u120 Z1212 120),Z2256,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u93 Z637 93),(R u93 Z1496 93),(R u57 Z2493 57),Z3427⟩,⟨Z809,(R u101 (R u65 Z1692 65) 101),Z2700,Z3906⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4069,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u93 Z1051 93),(R u121 (R u106 Z2093 106) 121),(R u121 Z2937 121)⟩,⟨(R Z514 u3 3),(R u57 (R u26 Z1239 26) 57),Z2382,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u7 Z713 7),Z1558,(R (R Z2565 u58 58) u178 178),Z3612⟩,⟨(R u26 Z879 26),(R (R Z1787 u3 3) u33 33),(R u120 Z2783 120),Z3945⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470677 ok2470677)
