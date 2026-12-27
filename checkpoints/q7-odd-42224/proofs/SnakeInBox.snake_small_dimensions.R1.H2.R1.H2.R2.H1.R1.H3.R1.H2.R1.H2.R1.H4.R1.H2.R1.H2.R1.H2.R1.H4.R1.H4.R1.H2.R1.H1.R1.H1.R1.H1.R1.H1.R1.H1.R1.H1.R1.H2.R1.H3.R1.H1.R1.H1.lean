import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s1724098 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 9224227824150620029098) (lf 108203214782563297027211302) (lf 100066027552796)) (node (lf 117108525670547) (lf 46734412161093) (lf 1007715) (lf 117108525670547)) (node (lf 53328528777241) (lf 12544200349672429731908) (lf 140204511707326) (lf 53328528777241)) (node (lf 8707709974640019669132) (lf 139103322218709) (lf 3391829) (lf 8707709974640019669132))) (node (node (lf 40133852209157) (lf 1564735) (lf 16040960235) (lf 102266795671606)) (node (lf 10330573015638421438472) (lf 1884359) (lf 8523800631) (lf 10330573015638421438472)) (node (lf 123708011454621) (lf 12618104422856315682838) (lf 3211535) (lf 123708011454621)) (node (lf 1450033) (lf 69825498701855) (lf 3473761) (lf 1450033))) (node (node (lf 1433759) (lf 106115691405471) (lf 16980484325) (lf 1433759)) (node (lf 1286173) (lf 5436448837) (lf 8523833435) (lf 1286173)) (node (lf 3020202019) (lf 15101272217) (lf 3309873) (lf 3020202019)) (node (lf 417811) (lf 123710025179345) (lf 3285391) (lf 417811))) (node (node (lf 10403111059) (lf 9371806279240076607646) (lf 17114718439) (lf 10403111059)) (node (lf 4228112407) (lf 15101206733) (lf 139105000063196) (lf 4228112407)) (node (lf 100067236438178) (lf 68725987057749) (lf 3522881) (lf 100067236438178)) (node (lf 105015777091751) (lf 15504007331) (lf 3473789) (lf 105015777091751)))) (node (node (node (lf 10872832132) (lf 9224227823600260169882) (lf 1071984270166769830) (lf 1490998)) (node (lf 1237015) (lf 55530236715013) (lf 811059) (lf 1237015)) (node (lf 53330676293657) (lf 121510599237843) (lf 3195139) (lf 53330676293657)) (node (lf 7449485359) (lf 139103322218653) (lf 3539285) (lf 7449485359))) (node (node (lf 110511187435657) (lf 69823350956091) (lf 1941613) (lf 123157516910646)) (node (lf 7969822186296669536392) (lf 99135754527527676485877828) (lf 15638143161) (lf 7969822186296669536392)) (node (lf 123708011454609) (lf 5973385241) (lf 3178773) (lf 123708011454609)) (node (lf 106114751783085) (lf 140202833862875) (lf 3375461) (lf 106114751783085))) (node (node (lf 5435957257) (lf 140200686117047) (lf 16980484269) (lf 5435957257)) (node (lf 88521223397517) (lf 14027432133) (lf 16980599003) (lf 88521223397517)) (node (lf 6778298373) (lf 6241869851) (lf 3473719) (lf 6778298373)) (node (lf 12282388627) (lf 1013431976714764448) (lf 3391859) (lf 12282388627))) (node (node (lf 1677893651) (lf 175926223028256) (lf 1144045712696983726) (lf 1677893651)) (node (lf 12819112095) (lf 15101206673) (lf 139104060407996) (lf 12819112095)) (node (lf 102815948431523) (lf 68725987057693) (lf 3408201) (lf 102815948431523)) (node (lf 855785096552431766) (lf 13134568226422340206628) (lf 3383707) (lf 855785096552431766)))) (node (node (node (lf 4630814725) (lf 103916399599773) (lf 15638257893) (lf 1736788)) (node (lf 3691175955) (lf 125907840311429) (lf 2056403) (lf 3691175955)) (node (lf 123705863954589) (lf 990910679573217428) (lf 3326211) (lf 123705863954589)) (node (lf 12819243183) (lf 139103053652125) (lf 3473751) (lf 12819243183))) (node (node (lf 112710479126669) (lf 69823350956079) (lf 68726792429613) (lf 139650191573046)) (node (lf 10404368998033204142098) (lf 8560262142083443769540) (lf 15571026104) (lf 10404368998033204142098)) (node (lf 3422855203) (lf 53332287332425) (lf 3473689) (lf 3422855203)) (node (lf 12953460909) (lf 139652943790238) (lf 3506533) (lf 12953460909))) (node (node (lf 9731940489) (lf 105015911309471) (lf 130307497500845) (lf 9731940489)) (node (lf 8117414157133615939732) (lf 13758931085) (lf 17114816699) (lf 8117414157133615939732)) (node (lf 125355869642914) (lf 14967070931) (lf 3391803) (lf 125355869642914)) (node (lf 409620) (lf 1859683) (lf 3252619) (lf 409620))) (node (node (lf 46731190542357) (lf 106115557171377) (lf 15638077617) (lf 46731190542357)) (node (lf 14966579355) (lf 5704933395) (lf 14093884496544902529086) (lf 14966579355)) (node (lf 1053944579064422562) (lf 105180088500219139439820828) (lf 3195211) (lf 1053944579064422562)) (node (lf 12416639129) (lf 1062977070778040516) (lf 3539327) (lf 12416639129)))) (node (node (node (lf 13221666949) (lf 139101174472877) (lf 1908965) (lf 2064508)) (node (lf 1253401) (lf 1026937276696404100) (lf 1728691) (lf 1253401)) (node (lf 88521223381137) (lf 6376022039) (lf 3178761) (lf 88521223381137)) (node (lf 16040452267) (lf 69825498701915) (lf 3244383) (lf 16040452267))) (node (node (lf 918828891648401540) (lf 69823216705591) (lf 16980484331) (lf 139652204838996)) (node (lf 102814874558611) (lf 1925325) (lf 8389615723) (lf 102814874558611)) (node (lf 11476983971) (lf 15101272277) (lf 3178785) (lf 11476983971)) (node (lf 1466419) (lf 12986944728738600517664) (lf 3506535) (lf 1466419))) (node (node (lf 11879587985) (lf 140200551833775) (lf 69826438291503) (lf 11879587985)) (node (lf 2214846491) (lf 53331750395921) (lf 1711436586065690716) (lf 2214846491)) (node (lf 56628540203047) (lf 1810525) (lf 3375425) (lf 56628540203047)) (node (lf 1499191) (lf 15504023779) (lf 3375485) (lf 1499191))) (node (node (lf 5704425477) (lf 869299194305052832) (lf 130857454665904) (lf 5704425477)) (node (lf 1318945) (lf 14295916691) (lf 140204578824415) (lf 1318945)) (node (lf 130303739076749) (lf 139103053766869) (lf 3342667) (lf 130303739076749)) (node (lf 11585104751532957909018) (lf 1892455) (lf 126454038577176) (lf 11585104751532957909018))))) (node (node (node (node (lf 1204357) (lf 9224227824150620029082) (lf 131407143526567) (lf 123155772080156)) (node (lf 117108525703317) (lf 55530505183301) (lf 1007699) (lf 117108525703317)) (node (lf 53330676293661) (lf 12544200349672429731860) (lf 140204511576254) (lf 53330676293661)) (node (lf 8707709976289488437388) (lf 123709890928797) (lf 3424597) (lf 8707709976289488437388))) (node (node (lf 40133852274697) (lf 35738356244535) (lf 15906726059) (lf 105565330604086)) (node (lf 101715631349909) (lf 1646665) (lf 974951) (lf 101715631349909)) (node (lf 106113677861009) (lf 1777753) (lf 3244303) (lf 106113677861009)) (node (lf 35737416622125) (lf 8523604059) (lf 3490145) (lf 35737416622125))) (node (node (lf 11678236816) (lf 140200686117051) (lf 15906676941) (lf 11678236816)) (node (lf 51129505521685) (lf 7315529805) (lf 8523833403) (lf 51129505521685)) (node (lf 6778298403) (lf 14564270233) (lf 3359031) (lf 6778298403)) (node (lf 3959873587) (lf 123710025113761) (lf 3309935) (lf 3959873587))) (node (node (lf 14161240211) (lf 1581121) (lf 16040911023) (lf 14161240211)) (node (lf 6375596055) (lf 14027432081) (lf 139105000063164) (lf 6375596055)) (node (lf 126455515504802) (lf 53332555767837) (lf 3547567) (lf 126455515504802)) (node (lf 855785096552530086) (lf 15772442787) (lf 3506557) (lf 855785096552530086)))) (node (node (node (lf 1409359877) (lf 106115557187757) (lf 1908841) (lf 1523770)) (node (lf 1677910035) (lf 11953940565911115702276) (lf 679987) (lf 1677910035)) (node (lf 53330676293649) (lf 119311307530437) (lf 3227907) (lf 53330676293649)) (node (lf 4228243495) (lf 139103053717709) (lf 3359063) (lf 4228243495))) (node (node (lf 83572548509828) (lf 35738356211759) (lf 68726792478821) (lf 125356540198966)) (node (lf 7969822190145161576584) (lf 99135164195684672269221896) (lf 1900760) (lf 7969822190145161576584)) (node (lf 8265006124671624741008) (lf 6510288969) (lf 3375385) (lf 8265006124671624741008)) (node (lf 11879702701) (lf 140202833862815) (lf 3391845) (lf 11879702701))) (node (node (lf 3288604689) (lf 140200686117039) (lf 15906480301) (lf 3288604689)) (node (lf 121506840682651) (lf 14832771277) (lf 16980598971) (lf 121506840682651)) (node (lf 10773348923200854310916) (lf 6376087579) (lf 3506487) (lf 10773348923200854310916)) (node (lf 12550824099) (lf 1013431976714698912) (lf 3473779) (lf 12550824099))) (node (node (lf 1946329107) (lf 175926222913568) (lf 16040960209) (lf 1946329107)) (node (lf 14966595743) (lf 1008921229187940496) (lf 2089087) (lf 14966595743)) (node (lf 129204227498147) (lf 68725718556749) (lf 3424585) (lf 129204227498147)) (node (lf 855784546461073558) (lf 13134550210374361710628) (lf 3408255) (lf 855784546461073558)))) (node (node (node (lf 10000343173) (lf 139100906021037) (lf 1908967) (lf 1835104)) (node (lf 3691241495) (lf 125908377182341) (lf 2056371) (lf 3691241495)) (node (lf 106113677910169) (lf 972894631594852500) (lf 3514795) (lf 106113677910169)) (node (lf 16040468655) (lf 9298154428528259072156) (lf 3490135) (lf 16040468655))) (node (node (lf 95118293049477) (lf 69823350956063) (lf 68726792233005) (lf 139650460008506)) (node (lf 10404369013426501148690) (lf 8560262142083443769480) (lf 15571026104) (lf 10404369013426501148690)) (node (lf 2886000675) (lf 53332287332377) (lf 3522841) (lf 2886000675)) (node (lf 11879686289) (lf 1843297) (lf 3359079) (lf 11879686289))) (node (node (lf 10805715085) (lf 140200551866551) (lf 139104127393965) (lf 10805715085)) (node (lf 8117414157133615939724) (lf 15906611405) (lf 16846250171) (lf 8117414157133615939724)) (node (lf 125355869642884) (lf 14967070875) (lf 3522875) (lf 125355869642884)) (node (lf 3355738132) (lf 6913040483) (lf 3449251) (lf 3355738132))) (node (node (lf 1677893637) (lf 106115288670369) (lf 130857723298000) (lf 1677893637)) (node (lf 12819095703) (lf 745555) (lf 14093884496544902398014) (lf 12819095703)) (node (lf 1417261) (lf 123709890978005) (lf 3244363) (lf 1417261)) (node (lf 12953526425) (lf 1062977070778040484) (lf 1245208) (lf 12953526425)))) (node (node (node (lf 13221798021) (lf 139101174472861) (lf 1908937) (lf 2080894)) (node (lf 10330573015638421454868) (lf 6912811079) (lf 137454121795762) (lf 10330573015638421454868)) (node (lf 106113677893785) (lf 12618104422856315781190) (lf 3293449) (lf 106113677893785)) (node (lf 12819226791) (lf 53332690034719) (lf 3318163) (lf 12819226791))) (node (node (lf 148437157003280) (lf 96114251522628260181950494) (lf 15906726061) (lf 138553498501216)) (node (lf 120409073885339) (lf 1925339) (lf 8389615707) (lf 120409073885339)) (node (lf 15235080355) (lf 14564368585) (lf 3178789) (lf 15235080355)) (node (lf 450611) (lf 12986944728738600452128) (lf 3309933) (lf 450611))) (node (node (lf 1543675923) (lf 140200551833759) (lf 1648386740300103726) (lf 1543675923)) (node (lf 2214846487) (lf 53331750363153) (lf 208915598884972) (lf 2214846487)) (node (lf 1324087980348203042) (lf 68725987057755) (lf 3408193) (lf 1324087980348203042)) (node (lf 11437512784544503578662) (lf 15772459235) (lf 3391869) (lf 11437512784544503578662))) (node (node (lf 83418980732527781374738436) (lf 869299194036617376) (lf 129757943038128) (lf 83418980732527781374738436)) (node (lf 35736342749209) (lf 14698569875) (lf 140204578693311) (lf 35736342749209)) (node (lf 6936768500368374268044) (lf 121510733455517) (lf 3178833) (lf 6936768500368374268044)) (node (lf 105015911211163) (lf 61029808365607) (lf 138548666662936) (lf 105015911211163))))) (node (node (node (node (lf 1335429) (lf 9224227824150619963546) (lf 1071984270166999238) (lf 139648446742556)) (node (lf 117108257235077) (lf 55531042054213) (lf 1007667) (lf 117108257235077)) (node (lf 35736342700049) (lf 12544182333624451366932) (lf 140203706269886) (lf 35736342700049)) (node (lf 3288719403) (lf 139103322218701) (lf 3473749) (lf 3288719403))) (node (node (lf 1188963496839159812) (lf 35738356244527) (lf 16040943787) (lf 109963377180726)) (node (lf 7969714099905612644488) (lf 44535120453701) (lf 7986798647) (lf 7969714099905612644488)) (node (lf 123705863905425) (lf 6510288981) (lf 3260687) (lf 123705863905425)) (node (lf 35737416605713) (lf 8523603999) (lf 3514795) (lf 35737416605713))) (node (node (lf 1187857) (lf 106115691372719) (lf 15906676909) (lf 1187857)) (node (lf 10478164982626875818004) (lf 7315497029) (lf 17114833147) (lf 10478164982626875818004)) (node (lf 3020201989) (lf 1008925627771322520) (lf 3408183) (lf 3020201989)) (node (lf 12550856883) (lf 123709622460577) (lf 3482023) (lf 12550856883))) (node (node (lf 7748434236364146507923) (lf 35738356162593) (lf 17114718383) (lf 7748434236364146507923)) (node (lf 6375858207) (lf 15101206729) (lf 139104999932092) (lf 6375858207)) (node (lf 102816082665643) (lf 68725987057741) (lf 3227973) (lf 102816082665643)) (node (lf 855785096552530070) (lf 1876069) (lf 3539325) (lf 855785096552530070)))) (node (node (node (lf 2483101701) (lf 106115557187741) (lf 57731273498697) (lf 1572928)) (node (lf 2080579607) (lf 125908377247941) (lf 13651140118577370775602) (lf 2080579607)) (node (lf 87046200935750735069642768) (lf 121510599237829) (lf 3252619) (lf 87046200935750735069642768)) (node (lf 7449468967) (lf 121510330736797) (lf 3408215) (lf 7449468967))) (node (node (lf 109960827576452) (lf 35738356211743) (lf 68726792478765) (lf 126456051843126)) (node (lf 7969822190145161560200) (lf 99135754527523827993837576) (lf 1900728) (lf 7969822190145161560200)) (node (lf 2617548835) (lf 6510288921) (lf 3408153) (lf 2617548835)) (node (lf 12953460911) (lf 140202699612319) (lf 3424613) (lf 12953460911))) (node (node (lf 5436088337) (lf 140200686117023) (lf 139104127590605) (lf 5436088337)) (node (lf 6936696433977169445004) (lf 14832738501) (lf 17114816747) (lf 6936696433977169445004)) (node (lf 125905692565637) (lf 14967087323) (lf 3522871) (lf 125905692565637)) (node (lf 12550824083) (lf 1013431976446263456) (lf 3506547) (lf 12550824083))) (node (node (lf 5704425491) (lf 106115691421881) (lf 16040927441) (lf 5704425491)) (node (lf 10671579287) (lf 1728595) (lf 69826438225983) (lf 10671579287)) (node (lf 129205167038635) (lf 68725718556701) (lf 3457353) (lf 129205167038635)) (node (lf 106115288719513) (lf 13134568224772871192612) (lf 3441023) (lf 106115288719513)))) (node (node (node (lf 13221568645) (lf 139100906021021) (lf 15638257865) (lf 1867876)) (node (lf 86871620378770) (lf 954875284611965060) (lf 1859795) (lf 86871620378770)) (node (lf 123705863954585) (lf 990909030104334484) (lf 3547567) (lf 123705863954585)) (node (lf 11745452199) (lf 1826911) (lf 3539287) (lf 11745452199))) (node (node (lf 112710479093893) (lf 34638576148527) (lf 13429720636300764741676) (lf 123158724870216)) (node (lf 102815008792731) (lf 181426532859980) (lf 2056315) (lf 102815008792731)) (node (lf 11208532131) (lf 48933972287513) (lf 3244315) (lf 11208532131)) (node (lf 12953460881) (lf 53332690051153) (lf 3408231) (lf 12953460881))) (node (node (lf 10805715081) (lf 140200551866543) (lf 1957999) (lf 10805715081)) (node (lf 8117414155484147122316) (lf 14832738445) (lf 16846119099) (lf 8117414155484147122316)) (node (lf 1368103) (lf 14698569883) (lf 3277119) (lf 1368103)) (node (lf 3355738132) (lf 7181492323) (lf 3187075) (lf 3355738132))) (node (node (lf 5704458261) (lf 869299194305118384) (lf 130857723297968) (lf 5704458261)) (node (lf 14966579351) (lf 679955) (lf 14093884496544365527102) (lf 14966579351)) (node (lf 59926672416805) (lf 139103322218715) (lf 3260747) (lf 59926672416805)) (node (lf 105565532897432) (lf 1044961022799544484) (lf 100065759117336) (lf 105565532897432)))) (node (node (node (lf 7231862348606289805445) (lf 139100905906333) (lf 7449976939) (lf 100067101294636)) (node (lf 10330573011789929414664) (lf 1638599) (lf 8523800679) (lf 10330573011789929414664)) (node (lf 106113677893777) (lf 12618104422856315781142) (lf 3326217) (lf 106113677893777)) (node (lf 16040452263) (lf 8523620447) (lf 3408225) (lf 16040452263))) (node (node (lf 1302673) (lf 106115691405495) (lf 139104127639781) (lf 138553766936676)) (node (lf 981871590655615122) (lf 15705260236) (lf 8389615675) (lf 981871590655615122)) (node (lf 8338730055520019054755) (lf 14564368537) (lf 3211559) (lf 8338730055520019054755)) (node (lf 483379) (lf 12986944728738332016672) (lf 3211631) (lf 483379))) (node (node (lf 1812111379) (lf 7084410014100092207262) (lf 16040943847) (lf 1812111379)) (node (lf 4228128799) (lf 1513254010118275088) (lf 208915598884956) (lf 4228128799)) (node (lf 1324114368627269666) (lf 68725718605909) (lf 3440961) (lf 1324114368627269666)) (node (lf 11437512784544503578646) (lf 15369789603) (lf 3416479) (lf 11437512784544503578646))) (node (node (lf 86321931657363) (lf 869298094524989600) (lf 1007735) (lf 86321931657363)) (node (lf 53330676293663) (lf 119860996235410) (lf 140203773386943) (lf 53330676293663)) (node (lf 8707655931444491223180) (lf 139103053766813) (lf 3342673) (lf 8707655931444491223180)) (node (lf 138001528610971) (lf 108203214782563847118798918) (lf 139648178307096) (lf 138001528610971))))) (node (node (node (node (lf 1335443) (lf 9224218816401005428890) (lf 1044962122311188646) (lf 1409068)) (node (lf 117108525670533) (lf 46734143692805) (lf 811091) (lf 117108525670533)) (node (lf 53328528744465) (lf 12544200349672429617172) (lf 3162371) (lf 53328528744465)) (node (lf 3288719399) (lf 123709890863261) (lf 3490133) (lf 3288719399))) (node (node (lf 1188989885118226436) (lf 35738356244511) (lf 9224444023324234498218) (lf 116560447045686)) (node (lf 7969822190145161576596) (lf 44535120453641) (lf 974903) (lf 7969822190145161576596)) (node (lf 123708011454617) (lf 5973385289) (lf 3293455) (lf 123708011454617)) (node (lf 1369121227842879504) (lf 12913288357932669026334) (lf 3539297) (lf 1369121227842879504))) (node (node (lf 2214731785) (lf 106115691372703) (lf 16980484301) (lf 2214731785)) (node (lf 88521223397525) (lf 7315628109) (lf 16980599019) (lf 88521223397525)) (node (lf 6778363941) (lf 6376104027) (lf 3424567) (lf 6778363941)) (node (lf 12282388643) (lf 1013431976714764496) (lf 3359091) (lf 12282388643))) (node (node (lf 1220629) (lf 175926223028272) (lf 140203773452463) (lf 1220629)) (node (lf 10805829783) (lf 14027399313) (lf 1139548160517701820) (lf 10805829783)) (node (lf 129204361732267) (lf 53332555702301) (lf 3375433) (lf 129204361732267)) (node (lf 828762948696850582) (lf 13134568226422340206660) (lf 3359103) (lf 828762948696850582)))) (node (node (node (lf 2483200005) (lf 139101174472891) (lf 15638257893) (lf 1638472)) (node (lf 3691192343) (lf 117111747289221) (lf 2056419) (lf 3691192343)) (node (lf 106113677910173) (lf 990910679573217476) (lf 3285391) (lf 106113677910173)) (node (lf 7449600047) (lf 139103053717661) (lf 3424599) (lf 7449600047))) (node (node (lf 95118293082253) (lf 69823350956087) (lf 68726792429645) (lf 138550679928886)) (node (lf 1269787) (lf 99135754527527676485877768) (lf 1769656) (lf 1269787)) (node (lf 2885984291) (lf 5973286937) (lf 3424537) (lf 2885984291)) (node (lf 106114751766673) (lf 123160269373598) (lf 3457381) (lf 106114751766673))) (node (node (lf 5436219409) (lf 105015911309487) (lf 139104127590573) (lf 5436219409)) (node (lf 8117288054694580748428) (lf 15906480325) (lf 17114816731) (lf 8117288054694580748428)) (node (lf 94569074278532) (lf 16846135515) (lf 3359035) (lf 94569074278532)) (node (lf 409636) (lf 1013430876934635680) (lf 3539315) (lf 409636))) (node (node (lf 1946361877) (lf 106115691389105) (lf 16040927409) (lf 1946361877)) (node (lf 12819095707) (lf 696403) (lf 14093884496544902529118) (lf 12819095707)) (node (lf 1053937981860438178) (lf 68725718491165) (lf 3490121) (lf 1053937981860438178)) (node (lf 12953526455) (lf 125909316706469) (lf 3506559) (lf 12953526455)))) (node (node (node (lf 13221601413) (lf 106115557073053) (lf 15638257865) (lf 1884262)) (node (lf 100066162565266) (lf 1026932878649892996) (lf 1859763) (lf 100066162565266)) (node (lf 123708011454623) (lf 990910679573102740) (lf 3383707) (lf 123708011454623)) (node (lf 12819226795) (lf 6510338139) (lf 3277149) (lf 12819226795))) (node (node (lf 112711552966797) (lf 34638576148511) (lf 15906726117) (lf 123159530176596)) (node (lf 120407194837147) (lf 1794253) (lf 8523849851) (lf 120407194837147)) (node (lf 11476967587) (lf 53332287234073) (lf 3522845) (lf 11476967587)) (node (lf 864788446912544912) (lf 12986944728738600517712) (lf 3457383) (lf 864788446912544912))) (node (node (lf 11879456905) (lf 140200551866527) (lf 69826438324327) (lf 11879456905)) (node (lf 8117414157133615890572) (lf 8707854109071898083468) (lf 2072701) (lf 8117414157133615890572)) (node (lf 56628540137507) (lf 9224371956933029675162) (lf 3350935) (lf 56628540137507)) (node (lf 294932) (lf 6913024035) (lf 3219847) (lf 294932))) (node (node (lf 5704491029) (lf 869299194305118368) (lf 130857723101360) (lf 5704491029)) (node (lf 14966841503) (lf 14698586323) (lf 14093884494345342271550) (lf 14966841503)) (node (lf 103915728511141) (lf 123709890977949) (lf 3293515) (lf 103915728511141)) (node (lf 11585104751532957909034) (lf 1062977070777794724) (lf 123155503644696) (lf 11585104751532957909034)))) (node (node (node (lf 1122313) (lf 864795044787617948) (lf 7315742763) (lf 139649520484396)) (node (lf 10330573015638421454856) (lf 15436677319) (lf 1040503) (lf 10330573015638421454856)) (node (lf 123705863938193) (lf 12618104419557378146326) (lf 3162383) (lf 123705863938193)) (node (lf 16040583343) (lf 6510338079) (lf 3440993) (lf 16040583343))) (node (node (lf 1433745) (lf 106115691405487) (lf 139104127639725) (lf 139653278580836)) (node (lf 981886983952621714) (lf 1679437) (lf 8523833451) (lf 981886983952621714)) (node (lf 1351717) (lf 15101272265) (lf 3309863) (lf 1351717)) (node (lf 417827) (lf 123710025212113) (lf 3244399) (lf 417827))) (node (node (lf 10134659219) (lf 9371810785588483047582) (lf 17114718443) (lf 10134659219)) (node (lf 6375612447) (lf 1513262256791060496) (lf 208915598770268) (lf 6375612447)) (node (lf 127005875298467) (lf 68725718605853) (lf 3506497) (lf 127005875298467)) (node (lf 11437512780695877238806) (lf 15772475619) (lf 3441021) (lf 11437512780695877238806))) (node (node (lf 117108257235091) (lf 1613893) (lf 974899) (lf 117108257235091)) (node (lf 35736342732825) (lf 1744981) (lf 140204511707358) (lf 35736342732825)) (node (lf 8707709976289488486540) (lf 123709890928845) (lf 3375445) (lf 8707709976289488486540)) (node (lf 7010609527555859234970) (lf 108203214755541699262988326) (lf 1277980) (lf 7010609527555859234970))))))
set_option maxRecDepth 524288 in
private def p1724098 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xbc617883028e671a3c2784731837619ca2fcc72b0bf114c62b685308e5f0874396c4e509d2131c264845305791cae20984ac8e5307d4257472788220f641fa83f3059e0a52297c52f01411c9620984aa83b712840ed471d89220c42386c2e9079d1b960b4853505791b5626a83568bbb0f6c24d4209838a094c10445d7837e070428645d385a20c522e7c0b504a207fa0d4c20b035206bc1208043016a07fa1b7c4df09b60d7c1b784b90ae517360e582068b97124418945c989320c522e2c1bb03b91696283850d0a7615cc217814a8b3710ec15e455784221b52000c557000114762ab851c856b166c15a403b8b3600ea28dc59b0a3515c62eb85708a13175c284456b8ba615aa291c5dd0a4515462ee85508b2716942c9456f8b4a15ba2dbc5c50b6d15b62e2856c891b172c24645778b9a1232293c5cf0919148e2e4848c856b15dc15a403b8a4e00ea288c5230075000628880008bd3128c37242a586560a921d2c5e907491b560e286d48b030dfc2c045e983621c722b1c1990e19154e124827a8a131424000454f8ac6154a074c5e90a9d016602c80e88d0317a43404723836606ac021453589a60802058c0b10a1700042858534869f0d3c1a685028e370b4c16a817e8def1bdc26e45d5892a12442134539838a0844269816d0401147e22f850085970b2c1698476874b083428f871a87470e941d186a08a3f1344121820d035a1b9c05a81ff0406072c386850084c3098401d42a5876e0a9418d42618a3e175429c403f807e00f413046e9896e1372102c4610dd21c1a0ffc205092607fa390c02f01991c7e22584768e3b082c38dc24304f1105620a846108f11c6623c847b05a61c5e21082bc8e2b022418e4713848e0914021425b828e185212cc25904b6010a322c2b90c891c46177831e8e1f0f641ed84688e1b10940b7470b85e60e5c18d45d1896e13ca283c5d50a0e00022b2c5d10ac91c26044831e8e0f1184202470580de07422bcc57905691c0e0aa81ea8e03027c297826a8db71bf436d84dc8dff16bc1f443d787aa0f5c32446fd86c20c0a37dc48306051be60dd81d283cf05540f346df850a1b7a37bc6db06051bd604784a703b91bce14d83fe8bc306bc0d480428b5f17842d74533867212ba28ac5150a65150e262861a8a43148401d45178a86145c2ac82688cd307cc334458189220f3c164830e882f105c255457b868612ba16ec2dd007615ec2ea851e8ae715cc15a452d8a5a160236fc3d307cd181636484470c0918ce19981090135187e03b830786c60c1a302c4c5098e132c31986df0c7e06f437980770c0a1904274821d0cfa187a379c4c5099619dc319430786620c1a378c07703a11bbe17083ce8ddb0a143554307850a0c1a36fc6df098a132c32e86328dbf123c09f841907e5192e0f88341095d165e03a83048aeb114c274450f8b2e0ad428785748abb123c1ed864b09c114be2ae852e8b831b7c27182cd0d91162e20c84ac8aab042434a84da8a5301d40eb45258bd2162a0a9c1c5047a080a0a8c151000a054a11dc03b047614942e0855480f7000403d85070baa14a21efc45d07be1012375c3db07e11ba624785008dcf06d40d680428dcb07740ed809102b2055c33046e3896e136a370c1bd03a91b7e27484e50d8f10e422386c689ef0bbc18e4049855a012415444f580ea0cd4355447d89ee11f427a46dd88fe121427946db8bbe160e2e985828db3121426e46d58daa010c36bc0b504a2080a36ac1650da915c62b882b48dab093c10046d384aa095c02146d182d2081a120c23f04811b3e1ce84f28d9b085427246cb883612aa364c4c70d8f132415e46c5871e086c272424d8496093402146c3839a072c00446c187b20fc235fc25b03c91af616782cd09c11aee19f84aa8d731314270420989a2082235bc4b70862136a35ac4bd09b91ace2ce83bc89630cec25845e18b8a1782358c2490a0109061208042832316bc2e2858481d3064407480428a6f145429b45ab8bba16aa357c44909c51ab617b83108d570bbc18246a9889e138a2d6c5d30b591a9e26284fe87f70fec27846a5882212aa05ec0f101791a8e04d85430bd214aa350c03b056a14842eb85708d3f125418583f48d3b0e0c188469b883212aa34cc38f09c91a5e20884ac8d2b19bc13545a38b4a168a2edc3b90bb617742ce46898ab609aa2f3c6890bcd153628a854c8d2717a42f34691873a0ee2347c5ed0a8f174c2a3468d8bda163e2e9858e8d170bdc24d46898bd21562343c46b079514b62ee852c8b8f123426e85c70bd2176203fc07f05f20c42342c36d09b91a0e0f984ac8d03171c246467f8076009c28f85d50a3119f60a381ce8cf7106422283f28cf306ec0ed4587821209a2289c5130b0d19de0de81d0826f060c0bf813702e119d60de867380ea0742338c2690cdf156c336c5dd0bb519ae0f88669867a12ba333c2e9079505f6017817c8b6717a42d946658ab2198e2f485428abb174c2ae4661800200ec28485d70a411436000850b8a1a142a32fc5c50b5d19760de81ce8cb7051c32cc1bb039d195e03b8655837607422b0c5150ac1194e17783028ca30924129821e8c9f156c326c5dd0b01192e1ba83850579192600082b50a1617442b9464787021382322c2bb072507ee10881fb02fd190e08f8111008519061be83910579) (ReplayFast.packedGroup 6 0x14d41c682bc8aaf06ec37a425f82f205a400286c3042214b20bcc169000a1b0c10881cb006e00bc15e82410da60f8c29a84d301de155c12f813d033e05e42134765873a1d923e0c72302fd1efe1a1829c8f7b138c16984e48f77034406a805300711b6633686d903a11b461bc838b05791b0e10880bb09aa1b0c368423f847e07fa3dcc01700711ede268850a8a5b14b40bf47b5828a175a3d6c62b0f33051c32e45c38076170a3c0c27d04ee06d412646e1891e140a28fc4cd0a3d1b5625b86ce8b9b051c370453589a6173221bc43707e512c626a80bb0405108e211853486af138c1ab837d08720af2233c66d03ae073c3cc87ac84c3106c25841618812101424783e10d62119c0b0410d84c204322a1c2210446140c268860a87cf0f9c18841dd89420772298c46508e914b6225859a89ef02ec36a43b7892a0fc216ec54306f21382160c0710a590a962218780831f008c298404d86c212dc26e85d90d261d5c192852505de127c1ce85df0b060c042f185a3054a1b3c0c784f701c20ee41db804d05820b7202bc4a700ad02a625180a88a630cdc298476b865e1daa3c5c2170f151e1625387848db70c9436d46e583961b9237ec3330df900ae20d802a8dbf103436f440f8882103a3d9c6f50f3f1534293452d86da14b23b6c34d07610c161e982ef05360c9c14283ff0f3e0c12054c32705360bbc1e9840d050a0fac2d485b10a4a15bc289831f055a0c14044801f00ce02a2298c2db020e0abc298809e8cf305b41034517887e138a287c08f065a1db202bc1df00ae152418f85b70a1d0fa628b8678847b0a240a483ea83cb0f4c20683e882a708f4265820f038a054c03081e48f63086c1c884e8860f01c4183472d881a1cb239ac40d07a61cd23d7c21101720352379c40d07a61bca3d6c34b0f450a0e14182890c911e3618f85778b2615da3b5c4a50536023c3c683fc83ab051c0ea45af81ee0eba24ec76b07f90f9e1c6831386f60af2076c313062209fc1ac83e70b5e137a030c06101d9116624e823108b213c20c2c10306c606123d2c07106da1bda38ac35909c9142e125830388ca1402132c3950e29061618183b88217042c13281f7025e061433040ed81da0252010c073004202820cdc3a9099e140a053c02d0155004e05380130155065e25b83690bb504f60cb819b02790d2e25c842b09b502ce1a5850b01651bfe37f86b686bf0d7c3d2446788ce092c28047838f060c42360c1430a19103e20786c086af0e4422384e6821f04740878042816f02dc1ab47ab897210b426d479d821209aa2a3c36106661e4a20ec1bb094212dc37a86550a8a151c037866d0bda1b8c26e85d109e20d1c163841d06e11d962e885e78bce161a38cc1d10f3a1372243c1b1088a0fc41f9847b029a0b2414a42b1894a023c197829b00ae0c7c245848703be1d941ff4057894a16542c8854d0b6e077c24483fe80ab104c3d4402b867e0b9415882b3002a00ac02a80570ea60f341a687188f531184102870708120f840cd81608e670ce439441558942101c202815508aa1ccc33c47a781060c5a3d0c4bb0e161e8426e47a5897613723d1c4dd09b60b1c1ad85728f4319b42c64397873e0e5c350479f8b6e16123adc3950eb51e76033835906211e6e0eb81cf0f3301cc2eb479786761b2a3cac5210a2214242eb86bf80d20742237c2490dce11bc249c6b10a0a124c07a86be8f17047408787130f151e4e03a87930bbe160c32947938db219ca36dc2ef06c21b6a37ec2ef00ea1bf22edc5db09b90c0e181859c8f23168c15283008f1f0e741cf823a8d77106c35d478d8ed60c823c5c5e104e91a8e35185c48907152c2a385930bda120a3bec77d07e1079e0dc81e68f130bbc18d478786f20c423c2c08f065a1bd4245831c8f07019c0eb478188320fc4164847b08e6064c234470f88f611cc0c9870e89070c7424186ce8ef7106c3bd477f880e04d43aa477d80360a523bdc34309550c0e32683028ef30d8c3bbc2ef06060c6c326858c8eeb0ce4255477383220c023b8c06f03ad1dbe1e380eb81d60ec2296c0ff060614b404d4739863a1ce404d476d8202026a2e0c44109c6170424783f08ed7164c2dc45a18ada16823adc75b09fd1da631084bd0c5d06760cd819d0a0114be03981d704d60034297416f832a05ba3b3c1cd0172080a0b7c13902dd0a7e255841308360a7a0eec1bb045e077227ac64d09e91d962db85488ec7006414b45cb86fe1bba1b9c37307520f22166c5cb059a1c723b0c2f305ea19223afc1c7039200223aec08d0116198238fc1b305c61c7a34ac69509bd1d6e22a83fc8eb306c410b82788eaf127c1ce84ee8eab101c202819d02c11d4e172833f079d1aae19486aa8ea30ca432947378472070c39b868f0de908d611b82350a2116ee2ef858306010366113826901b207e2287c48707fd10d622f84cd09fd0ad621a82b50b750dc628783708e9f09240f2474d806e0b5a3a5c2e1079513ce081826881bf037406f84f28e931cc42f9434587660d123a3c41b0e851d162ad8266848f07bc13e8277048e17823a1c1ef09591d0622084e08e7f08c411985108e7b0ab42b4c3eb0b5615a239dc4c304521b3a319c2ef066618cc18e87398a4a14aa39bc4c30d9d1cd614283ea8d9f127c367472d87a60ffa1d0c2190e590e661cc83a10d41)) (q (ReplayFast.packedGroup 6 0x124417d854085a31a3436e4199829a1f6a09bc71b05aa0b2c0cc8136825b17fc096860684bf193437d4093812618320eec51d0af905e626586cc8127024c30841698f5605e2049c613012605a42a3861882d300542fb804d0bf5024e30880930c2505763988628821b19cc3da85288127043433a860b02ba085404985fe82bb043408486750c16132c19980750e2a194c2ce8690825b1abc22484e907221b22086c0150be5037e2ac86930db902960e080a4802b005430d40db896e08bc331869301be171418c85d080db12dc0dd86f1045e1a6406f85590bb2196432a80db0dc61ba4007806d06ba0dac2d283d7025a149c2a6816881bf06ec11786630d261a041fd816881b708bc134810d01b6037c34781dc82ab0bdc3c3410382821422057c12d02b9029603681d081270e7419285f4802b184c30686830c1208bc00a8619012612a42ff40938d06182411780150c32101c17f809901821b542f8854d00a306ec0e781dd02d2195409680910ee500e612f82110932124417b82f900120804311816d05790056341840702aa0e74304822f002a17fc08184f307d215642af86630d26168c0ee86cf08fa024404984bf0982063432c8655025a003c28686610ae60d9c16c83ba802b18240dd822f01061e9c1c782070c16130c39d85f10ac215342a7853503ba07e407c8089015e029406880cf002a014410e82d1007112a608183690951101e30686830c12184432b85ff02aa101c338c7250c2d101e341860902aa101a178c06d05e1101e308822f07f212ac20d860f0662101a301c57f060117b630e84cb0fb10d5e10a84cb06ad163e14e81348a83073405c86790579069e01d8541034d055619e81550d06163c2f686028c6f10642e045ed8c52195c31b458f8c1a055419187d2895319c43744155867a184c1a1815506461a0c30686090c2208bc39584078c1e101c2c78618826b104409a41558c260c8c34183430f7e12a430686090c2208bc02686190b1e04d40aa8215043a182c361865c82ab18240aa83568b1f183c30b829b0faa163c2f6873b0d9e182c25a821506af0d5c2724407873a0d8435e86d482ab123c25a8154826b0f643aa8407000a04d4393444f889e17e2027c2150b81012e025804e8fbb08bc11486208d0707c434184ae863b038418e435586aa0bf2027c04f077904e60e28138863f194c2ad405b85ea016c18f477980ee1de2086c26904ce012c0d1810c8a7b142429e815a8ee7003c03d43eb87a60a143b983ea8d07183434186128d330f5422b85230d310f861b683e08fb3084c35746838d061f6430d46db80ee1bc424286da8fb7111439181828fb31f6419e86108fb30bfc3ec46838c361a0c191861703e20d0c19e860f0c220e74177829b0636162c256858d0b1e185420585ab0bda0f4c14286df0e760fac214860b0d8617e626585f88ca719343294195873e0c8209cc13903291c8605c8721008504e60f58139040106560f58201032a058a3ecc7910c311f5e1b180770ca51f561ce87888fa718442ff839d0be91e4602686108d7b0bbc2f585ef0c9a164c3c8468383e21caa2fac2ef03090f8603b84b70de2122c37b42ad8cba182a0afc3e102bd009615680490049061603b8184882b13343b142e785ce105223fc4d10ecd102609181130085042e085847f081112960f9858a88ff104c341841308fe1d0c25385f48217042c25286bc8bf3084c27144a58dca17e425287d3082e1b923e9c6e50f7e01522fcc29d00a9129623f85f503ea12942fc47d1898a14023d3c38f0f4d057e0af84068f9f074403380ec8f9b104c35d829d0f970784256410b8812104c23f84ad03e217ca07ec0fd021504ae12981c503d5014e06880d501ce014c09547c9842a080a3e3c28d057911361c5844d0d711146146845107ed188e1c686228f8b13440e2849a89ef13dc15e478b88ca010a123c78b048d064636f81910a591f0e233855a88ff102423f872a8f830df415e447f8f8211fc33986108a5b0cd429646a9843a1aa23e0c7c10c1a07bc25386088f831f0419d84a90d7a1024131809903ea0a740f047c18e4a10223b1c4cf05791d16307840d0c2d1c161f883db057910262518616840b0bdc15e41e1840a11840f084088dcb129c251862c8d87096c30346bd893e186a148c4510521188e043828f851e0c5a148c14d05220fda103c215040d0c4618780190621173e18783110d7a1d8a2cdc41b0965165e3178627071e180229ac22904d114b6142859689070e7424141fd841e138a0edc29b063506060de870482f306943504169837608bc0ed40ef867e0a72066c0e1013502d61088169016a05e429a85cf019902d629a821102d205e405a81a901dd033639180ee816b05a41088181019a07fc05a8722830314d4108816902f203be225817e819b14d4108816902f203342258180819b01640d082210a5a08440bc813f01de07f406980cd06b2019c2cd86f90c45166e36c87448a6b084400286c302d205e415e8535016a1f0400286c30b351a662f584f08a5b03bc265861881af0e3406b4179800a1b0c108803702f21b92103c4cb0d3103be0e581690422080410380ef02f20014361852c84bf05a400286c30422097c37281ff006e02d4296c7230a59097e0bc825f00b21f0c07787228d47129c35147c382d20014361821101a6) (q (ReplayFast.packedGroup 6 0x132411482bc812713ac049422985c21dbc2c0416f898e1b4206fc3eb06ae132c10285ff073a01bc27980df03a104ce00a80390452182c0b7809904c604cc128c1f50b1504ce0b7810b06aa132c0e2869b0e820e2c1bc830902660af2102c61306720e0432385cf088e10e4102416f82de08be26587d90c0d05be1178609013208840b9810b06aa09440e284cb071e085414a84e704020184211816f03d509462ff825b0ee108ce219842d0af104ce26985dc8143051c099403980721862025c44307e100e617983eb0072005405082ff04661a94025825084670cbc196863481430bcc1f5803901420052118c41107b210143bf875507e60fd434f81cb0842126c26a87c681430944191829d05fe12dc1198231009610441ec840508aa184c084839d0eae176c2f885eb0bde0d941ad85610cda168c050404b846208cc08584b707ca183c309861702120e7414d85db06ea0d94145845709de17c42f585ef0ac219b42d1879d0f56012a145c5730d42159401182db077a169c2cf85150ad6008414582aa85e70fac01c816986721a6a0aac13f0cb900e601c8618818701bc32a403980721852050c79d02d2012e02581a680730fac00a80a10072030c3128635045e10fa061c459065e12dc1178233046218a4084839d0bb60d941ad80c30292050c1794039876600e40aa86248073093c0a3814900720ecc1dd86088107112c23d40398672088411787dd0c3a00e430080ff00de0fec19783d305361034041424f8cb21822050c0a10c1e005412781490286094400a832f046208cc25b861302120e742ed836506b60bce179834b0856178c2aa85a300961e52179c5730bae1afc286424f802a093c128c43f0c25093e00a832f0c26030e22e8105096e119c1ce82db0d6502861f5860f080e028400a814902860d1c14d83d3028e0cbc1d981d9096e042c17f835f049e182c0de80c30dc613741a5842f0ec20dc4291858d05e5093e19c86070bfe00e41c18251049e190c386804286bf050c0a4814701fe01bc134855b0cda0744371834b06be07042d240a18292051c00a832f06720884114860b068e0f4c14d840d0c0e00e42ff80ff00de020e0418023086d020e08580a103a214ac24585250b66020c18d44378e7e175c0e84407802a13ac1a383d3081a04cc3b882ad0672181c2ff8383007210dc128824f05ee101c0214347868e185a22ec79b0e7d116621f83bb0c5110fe085876487f70d1c316403980720fea21bc3830f050fee05a83fa883b0ef42d082ae880f0ec4321866687f70e0c34e8311010200221a3c3390e490bce1a382f30635055611783ba829f0b84225874c826710c437f40db87b610da061c40d0185006e00d8008810713b41fe40158be60054275826300a30a7c34d401580a217cc1f5810b09d6098c00a829f0cd61864304838101b604cc32384e5088e112421c82bd043e020c0aa41338702131c264871d0a660af405185ca81b7053c3618658818706f41e9810b0bb2177c07485b30d261a042d681f7054a116417a823d026614f2028c6150be613ac131829f0ce217cc1f584b7021613ac13182ff053e0f4c3358609045e06ec06d85590bb2195413486e90e32030c176879f00a10fae0858355802e184214fc3410216005201bc037071a0dec14f406380c60d520b4c1a302d10fa620683ea860b042c18243e1864a1f5a1ddc73108390e8e25387b286eb0d6c3d040db893e036a182c3250ef10b96108872080cb128c03241db8946076a159c1c50dad0a9625186f2853f0844182429589961f220fec10b0b89079e26581fc81df03bc14f41b7838207420c9c6750a52182c0a385ec82ef1cc4316405385de1bb42bf829b0a4a1c240f34029864e1bb200bc05309d60bfc131801702ee00a41dd80ba80531064220855d07e618dc1a0829f01760b94014417780a6005c0bb86750a52182c0a786c282ef014c00b85f30c96182432c825b0d86053c30580770bfe0874096407780ee19da0a7c4cb042617e40a7843f09ca0dd415e4029856611cc23d802902ee064c0db415f8cee182a0a7c3850ae902ee31b84190882157414e83f307e2006c14a82b905c20a9423d858f02ee057c0a7406d871205e200bc61900a601b405d86bb002d02ee3988608802f183c19a879306b20f842ff805309d60bfc1f4841909560a741d183d9080a118c22e86750a52101c321860b027e110c39383f5057a006400b80bb019d0e8e02983e9083212ac30783350f260dac1ac83e10bfe12dc275861707f60e8c3718429080f106433a85290c1604fc20383f2874717642f285250d2615840ed845909e209a422b810507450fee30b805307d21064255860f066a1e4c1ac83e10bfe13ac17f82290c1607141fd86e30852101c1f983f100360a5423ec2b90549101e24a83db0e1e0b841e084f687f7088414d83350bb214942d981db0e2219cc276808909121c0c20043e98c1e0cd43c9835d00ea185437685830bbe19cc29486e30d6e0d2c0df81c102921692036c0530be60d041f486090e4a014c1d9861705de01b21f4c0530c9617ca1ddc33f053e00aa1b3c6750c15004600885d6860b150426982bc85f719bc34242d9870a13820f3c5b307a61cb40f3868083b70bbc19381da85ab0d7426e4065881a0c12029c4eb05fe098c04940378172014c3d78065006e) (ReplayFast.packedGroup 6 0x42c08480db0c2e0a6c1ba8573011614bc03640d9800a18440ec84eb08321dd4059c613004f0364013406d8bae01b2045c433085a0cb40d281a302ea0e5c08481cf0f3612142b9835b0bb5009e1968109016604240d281a3004e0cb4084810b090a122c26d85d90bca14942b082690f1e0c7411d4027821607440e7807300d205043ae87950a0e0e7c28c80270116136a013c32d0bb217942f185250a2a168c190809f077a0a9c01340d9837a12f426d85550bb217940d281a301d2158406c86770cba148403980690205000630380050002135c06080dd0c4e165c103860b016e1eb206ec001018a0e3c05b80cd8cb61852062c0050c2102de262874080030004304408b89761eac26d84df090a0d9404540b38d2a1554297836506b6121425c808b8ae601b60e8806901bd0006303808b0c32042403680b302121e742ad866d0cb219543d58141028a01a428680010f4612ec119864906ca1a52059c22d0456069432c81410cb205143ca408d872a11543b5408b800a098c04c861100e31ccc309406d811e0182032c3d30ed50186134866503f901560a486c080730eb405b402b811e1a8a002c0050043005430d401180861b4c1814005802a004403880ff000a0bfc04c802100aa0ca4036802b000a00e431d40558042004403880ff000a0ca40ae8363063e09a201cc3e10c9e161a010c32900421f34010801505fe026401c802b8c0a00ac1b340398042042c008807105de0bfc30c836d0ca619dc2c6803880430054010860505fe1aec06e8055088210642ae810c80ab1cc40c9862a8043026413180c50022015403286e500e203fc1b682ef019a05dc3a882c10c4a1624046808b0cee074414d85150a6e06fc3bb802101660182036c36d04d201b412f855a81df096411440dd888e0b62066c2ef011e0b02036c2fb04d100462ff8011002a181403683670127085412980dc8057094c015406d80da1cc4300406d802a0044302826300da03341c8837d01260af2066c01102f20d9a036c3890d7201b40a78439019a0af408883a90336097423286a681c306ec0de8620819b0e2435c814f08720af41d486870d4d024e22f84350b5e1402008c0110c310196398862e8023004403240398c16094c26881c5007100a61d68502802300a407780db0d760bfc08582ef065200442ac85250ce619d40dc860b09a2094c01cc50304ca0332008c3b30c1e001417780390022193427a80a50a5219cc29682870262141c29d814a80230014134810501f6099c00a80390b1a16d4194879306ba042c30b81a70536076c0c48187074e10042cc80110125036e20987ca812704cc24083d307aa137404984da805300a4070805581de0152014c263013200a407080c5867e1ca2014c0e10dca1cc430086250c5a0a6c19a80750a5219d409f860b01060e541d487890b1a193427a802904fe18ac20c80db07ee110c15e408389a2020a05fc41b0959020e27f850308ca1b4c321808306ee199a041c4ff08be0af41c3874a800b0054002861a80c303fc03880c4800b088400a82ff01320014302806100560d9a030c367002a088400286050a060e54085807500c218cc047832905de1f440c28421010602fa0c2c0150c0a140c1ca810b00ea18cc047832905de138c10a80bf830a1802041c64102f1018600a8221000a181403a82ff0132020c0af802b8a061f4401580dd00c203d41098209012a001c2b14083800a020c39880ff0c521804036836681070bfc1948015044200143028503072a0bbc03a810b0e72022404183670057140c3e881c50256037405f8213019a158c201802a810701d4177810b0652005411080050c0a140c1ca8739011e1f44314819b010506762ce83b8800b001430c414f888e0e4435c40cd8a0603340f540dd8a0213941a787bd0e2e138a041c45f01060af2066c19d02c602fe003813b09360d4417e4083888e0e1435c4005802a186c00280658a8e184a031c411052100c617181b30105001600284d106cd00ae10480630f89006606e80cc800b08840cd850108be0ca43c9836d057a17fc110850108c20a8404c802b0c1e0b84110806506521e4c1ac850108c20a8404c802b08ca140c1d5839503360bfc114864300620944002814f0d8614a2002c2990006001400c809502c6033c09580be84a30ca43c9835908860b5c13f84f50b1a076c30b411f88261c1a032c67500ca038639885470c51004603a85df0b0619cc00886aa80cb0194242867280cb182c268822104c60264070818b045601d411482ef06521bdc28087a506b21184300862d023e1d4c312806504a218aa070c3290c16134411085030a020e5423086e5052a0374070807505de1ce214ac60b09a2088400a873104760a2e02282298a0614041d5878a817b0d4c05e420586d610cc26f413389760b52008c0110a5104363be83f281bf14342eb8141039d02ee24483ec81270dac15a403984d2099c07d8105034604342884017811e0cb41ce8016802b00541f5833b0956106c00a401789061bd41688784802b00e400a829d09d6098c0858017012602ec20c8725081e0f7c18687c709921d0205dc44108321a6c05d84e10da20c3437540bb891e131c264847d0579005e2758169017500560998039002a037c30584eb0216005c30882050c26179c39d420587660ce41c08205098e)))) (q (q (ReplayFast.packedGroup 6 0x56a006c333001a1bf2040c081010e00220d4c00d0a59069e0f781a58aa6068e23784ac834307cc083419f86f2132417b85ce833b092435881850a09028620680a080e30cb4038419b8b76031209ac18d08b5049616282c3055104560928115008504660b9821e80fb1344108807d0ece1b4c12a825702320b9206fc12704f5032e06580608033037c00c412988be10d40b78128821304d40a58108832f090410041298e4611da08bc1170252010a077c1e9038e03ba057c217015d064e2378552830b133c04e417d824205f40c240b3841602cc13a8129048104d60a5829c81ab1eec2e980d482230364255410d82220432099c1350265062e0b1817e830305a40b1818080a7128c029404b856e012a05ec243017904d60f6813480cb127c0324023866e008a0c4c3b305d5061e1e68612830b0f2c30941838792184a0c0c3c70c2505fe1e78612824b049430941298252184a08ac1150c25045e08b861282fb0ddc3094127824e184a0bdc3c10c2505e61e2861282ef0ba430941758786184a0b8c3bf0c2505be1d5861282db0ea4309416985c2184a0b1c37f0c2505861c1861282bb0d0430941218242184a0a6c3a50f6e043a0a5c33f0c2503fe010860c81f703fc07d40b1841602c209dc20b035205ea014c4cf005102f63db813b0179051607781e282471e0413a8123049904ee08783a4823f0f441e9811e826b04d408986e68053093401480428273086422483a102de138a09ac13304ea0914204413383da09dc13e81b50e2504461a18110816302cc05881130bc101c61ce8070802f128400b401d896e0072098c46504961412069c3f901a5027e04f8616823f047c30b412b8462185a088c4170c2d04362c78616821304d430b41078e56185a082c3f90e89040e173861681ff078430b40fb8f52185a07cc6a50c2d03be1fc816281cf104c30b40e38d2e185a06ec4550a0902f626885010a0603742b1820103fe073405e40dd800e072c05e8202810b021414740db835614c2069c19f08d1031e10c8516818b0d8435a40b7818e0182059c27d04ee06bc12040af83de091a04dc20d015e04740878241013502be13b827d036a090201cc1f30af5007600e8038813b0ecc1d7409b835a09d2023c21100c2034a01dc069036d00663d58205026615ca006c08f00ea06ec085857f0b12198c29285150aae077c38881d3013a026c00c818b001a011c33f803b053614fc05740b184fa09d40918240814f19a430840138026029a04fc41308c2058204ac2190d5d024e07081ce80af0a6c02b408b873e02c2011c023020e027a044c06f0a1d004636980110a0603c410140718202065a036c4b908561362032c39d0641018e0b681a902fd0186108810f02ca08fa002c0150c7200142fe40398f561e8a01bc0e7012900ce11b802781c607f200fc5c308b5007603681450f3500060028001003a184426284eb08921ae432382dd07160af422f84350b5e1f4200ec01d0c16007c0c085fe803f031430c801d0c1600cc309800102e60cb4084867700ce01cc034802704420894113803706760a7430781bd0216007c25e80db0c2e0a6c01c861501261d141e982db0046063c20e82af06321a042b340398832111402e8039061a0dec1c6870480730c541468415062a0a4c3af85010bba126c23283dd02e200e202ec30b076d00e6222831505261f1c3af80390d161c8c02183ef02f900de0de84bd065a1a6c39287970c2a185c3a2860f0536022c24884cd07cd00ce06283830066031419c801d0c16186400f800102e6009c07c83730dde1c3415e84cd01dd00ce0198615018a0e0c00e860b044e089411080c5067219740a481430cee019c034871d05161982019c1690189007e00e860b018a098c04c86090386088c37a86630ab2161c038401d818a007400f86150216094c26887970a061404307839508aa1184232832f0c2e1d1414d83d307fa16e42c9832106360224176812b0f8a04ec0b1401f803a094c2688619018a000404c801f0bfe03fc20c85030eea0e5402e8612803f094c0e284d1016a0844159853908fe12c40048095057a018c09c401d89a203140008263013218240fa85330c260424047832d00c21954110806700de17fc05a8211006e0024019801d0c2a098425685430a02183c2058413072a11540328616803b04240a68293003a007c38081a1088a060a049c1090a22069c286826b02861f0a045c3d30212042c2818501072a11542ed83fd06ca16d433684670a460d2c0a18760806f08440e6803680bb01bc1b4832d0db20672013c1bd097a09a42ac855b01d219b40fb81f90cee197435a84db025e107c02e834900e61692000c0c5012600042ff80270c3201bc04584c504c602dc226838106f20af421e84e30ca2087c3e88503084a0ebc0788208804f13ac04980c5000217fc30381d900de009c05980d98672184a059c69b01171b0c0eb404b8f8e012a013c06f01fe0da401386d901161a22049c0010c12023606185fe810714040468502800300140008083098a024c3058611071e06f405b86c3039d020e303800103b213ac30c80d90c2a10c436180b301b2185421880050c220e0c19c810b0f2e0d1c30781e50f0619742d4832f05360bb4305852506360e5404140d9800a184406c842d08661e5c20c869b0c1e1dd41918613053a) (ReplayFast.packedGroup 6 0x5b408a818b0579011626782bd02d2058c16680a302fd010e0218049099a133c27d804480930124025805909fe061c232811480b305b427e82bd02c605cc0bf805908ed012e23681690275012622f84350cb604a4072817102d60c4403f80088087125424c82f705f201240b784fd00960af432d812901ca05dc2ea81670085012e0b48163010a05fc004811500b204f423b815101ad012617b8435008b060415e4035800e183400080350ce1007e003860d0002007c01985f2804f06ec331852503b60e5401385030a8602e4369403382ba1a6c30a40258832185200fc3d3081a007c39a85a9036e1344156401f8002052400f8025098a1862012c40d050a0f4c193829b03d606dc0c182c70ace012401282a8803f000405281430292103414283d3064e0bbc14d810b09d6011425a84d10c1606f42468523032e15b432f85b702b6151401980490dbe0a941fe842b02b2007a022c143028e0524206832703d6060c1ae842b0b4900ee25780070c1a000401ac15d0be500a60a586ca800f001c3078023883612b43cb86110072003e0f787490c11001e15180d100e607cc0f78609000e00a430a8419001e093413686370c32008c23d804502ed008e011843508860af426784ff08d603bc022817c8047106434d84fd08f201140bd400f80e607cc2f981ef0c12001c01486150832008c00780c901b6043c04640238a3e140c37084cf057a110c23d82c907e1003e03981ef0c1207cc2f98395001e1cc4308400f80e607cc2f981ef0c12001c30a869b0646042c06c829b011e0234190814d0b2a182c28a854d0076195432c80230aae003c0a0850d046900a603981f303de001c151827304de06d4373811304e206b428f8029017a182c30a869b083218242f982bd0886020c0b780f1068a023401a805d00960e3406a83dd0101020e22184190dc205541f94073800e01b62c5861480831cd42d8856f0b521494142829b01520c9c17781db02ba0aa41da83e8800f0a8c14e809f00da18240f780410be6001c0d781a70c22045c177842903210106036860903de068c020406d85460a7404f810507a60a6c0dd806d0be619a40208611036a044c1778327049a051c06e8735096a0592036c2a3020a0f4c14d810b011e0cbc0368221048609342ab860b0a92152c2db85930f320ff41908455072a032c21a876309fd01b60348611065e06ec151810507a60a6c28f8083092212d426884cf01ba182c15e82f500da03640c0816902e606aa036c32f054604140dd808f00ae05640ab83d30536063c0a28237046a198402a807303a501a619782ef03510106151829d013e041433481f3008218440918327095e05740228619098a086c0f583630bfd01060f9806901be0104232818480d307cc098404589d6098c01b80450f2e00e4308800d0be50116121860b097a0934081822109d6098c01b81bb03b2042c307832b0536011430a858b03e617cc077808f0aae030432a85450a9601cc03485510b26024c0fb81f906421c2c097808a808b183c121860b097a09340818045044213ac131803707a604140a285f300da029a0a2c29b065606ec085808f0aae0e8c15886550a960bd40ab815900e6164c0ca86608207027c081829c821f043c0dc40ef811a17ca04ec2bb013900de306860903de186c0ce800708ca1d0c2048192800f1d1c12481ef053a067404f8465000e03bc01b81a481df09240774007800e07240a2409d899a02720cec249092606720b5c3e302d6109a036c4a300d907ae17783d3050a06dc30140dd8946148c0cb85b5072a03741fe41e98296166a0f1c4c7018d05ce16782d3061d04de09b860680c3018430341218242181a06ac17301a901f603e8606825304a430340b38166181a057c0af0c0d02c60588606817b05cc05e41398272181a063c0c70c0d036e06d8606808f011c303406380c6181a04ac0950c0d0786397860683bf113c30341998332181a0eec67b0c0d075e3578606838f114430341c58d52181a05ac0b50c0d06fe243860683731d6430341b18742181a017c02f0c0d059e0b3860682d705ac303418d843a181a0a8c17302a105d60fd860681cb10ec30340d78896181a056c4490c0d02ae10b8606810f08443034035810e00d406b406d85360c941778361050a1034180857f0b0a160c29285b30ada197c2ef81db00920aa436f806d05860632013c0e5004d017e055805f015904c6204827a822f045c285813102ea06aa09bc453043206c409b83a0832f15dc18d418387a61b7c0b2c1b70b5104ee15e816d09fd032e38f86068193111430340b9808a17a205bc38b0d71018605a80cb023a043c03080b702ca02e4064813b0036172418a8491032d04860d8820b04f1042608480f881a30a7404f40cf81b204840b0818302fe0c5c35682c9076200f407880d1019e085c3dc410d800217ca071c0e303e204320dbc4a3053614942d9875b03b503be077874e830b14140c28500822706c430340f5807a044c07a8012825310ec09440318062181a0d9c2190c0d06be06c84ae804b0b7c0ee802482b715b42db815b004a146c29f418d87a61cb41fe818d0732116c00f85bd073615c204ec45f013a10d207bc61101ee086c30640f78c1a0e3c27486c70d89027628080f7013901ae03585a4835713e40b786e708ed056e1fe83ff031a)) (q (ReplayFast.packedGroup 6 0x1840908241005e00c40ba80630626011a004c00703de18240dd80030be6000430d80050c2a002c308800f0c3201c433e80170e6e17fc0898008801f001c005800303de17cc30480c304c603dc2ff400d836a047401f82788017001c001800e8013088430580ab00c209e2002c029001a10640888005000e00240f7800d0832002c08980c908ea11ec00880010c2206fc03a83db0d36034c0bc812102bd00360088009001a184400381ef0c2a1824034860e801b001c00481ef001a001409c861901b2042c00880010c361854304860f096e0f4c0dd832f0536023c3c682ed00260584046401380360c3a006c0d90ce100160038001000a07bc07f4005800a096c127400b82220422002c007000a18340f780110002182439886110caa019c03780cf0bfd00160018001000a106408840078022001c00a800b002601c42ff4007800e1834083800d0026002c03683d3002a028404d80af0c161cdc30440158032005200dc311052e0adc0b4818101d605fa00cc013001a01b400c828500ea006c296848b03a9006e0a384310b0a197c05d81d48033001c306811301660d9a006c013000e000c000860f0b3607a419d8611003217f400680368033183c2cd833b0c2207a40268012802b06bc3084013802607a430784af020e186400a80070c1a004c06c8611064601b400180010be6054c30d860b098601d4029401580260364308806d000617cc0348608802701b400580110026184430c8261000e183430881070006183c14d80150c12054c07b860b0bfe006c00f8379057a131c00c80c6803f00640d8401b800e183400181530c160ae409b801980de173200ac32d011e01942ca85150032111c3d8801480331b243628015811217fa009c6190022001c3068013045e02540f184c9026e0af2009c075020e001c3068147017e183c39a85cd0b62182c289809b060e17fa008c0030be5002e000861a800f000401040038002001c0288002800f1294001c77b000e00040018009001600443058019003618640f98013022609f408d80148033002c00480030002006400dc63f0c7a013405340198022182c00580090006001c30c80130156005605380c50bbe160c307861f0bfd004e0e1867c802300240f98007019a02c2005c0090cd21854004861103e6041c0018001020a07cc30d860f073a0a6c020830504b617fc055812c8007000407f815d000e076400081f3024e12cc073801101be09f4334800302ee00fc0c3817f0136083c1a686450726034c165400383e60574259801101be049c00a800703b2004c04b8003005a017a003c00b02ba001c00481f30966004406f801900160574003800903e6049c259801101be00540008177030e1db40bf40198e26182200ac03d01e6004a008c1270dce11c407a81868017000400580e70022183400a863103e20a7c25940118342002e004860903e600e400081330cd6029c30d86150c1e1e4408286190082096c0d94009800203fa003c001007215ec30681f1002a18c2000c00b000e185400484c5000219640a381d7031a195c2ff40018016000400480330c1e0cc4003861500220414262801f0c1207c40f5804106b20d8c0a381e10bfd004600f803b00210026019829d0022002c00083250012182c26880070c2a041430c836103d6183a008c10701ce03ea004c0330002002c17780070c2a0a7408f8619037a042c25e83610b8d001e00880090c16007c2c581f101c21a6c191800b05fe038c085803300020bbc00386250c5e1da414d83610cee0dd40cd85c7014a01e401a40078022001c306800100161a6c19180090032182a008c0010016007c2c5869b0012182c003860d083207c41918011098a071403b85fe802302743048019098a004200cc0250c3100463a085c10232053c3e04009803e162c0f88609003e002c17f80e3083200cc00080070c1a183c00880c90012125c0e581cd07e2006c0ee401183761bc42ff8011009e1862008c4d10caa029403c80270bb20062004c4d103be186436d85ff00fa021c05a8011001200f40178198806b0a041eb402586c203142ef858305e217942b085d901d212f40de82230cb21954133826900f203f2005c01f0c220cf425580250066183c308801f067a19c41e9810b0956102c34d866b013200cc000832b0536027400582a50b6a16e42d5866d0b2608f43858609008606ec02b865b012200d432c86550c32050c02a85a506de01ea005c001013a002c021c01f0cd6182432d801f0cd618240dd833d0ce20f4c08584ab08161a6c01980350c3210ac1a584b90bb21a0417687ce8017007c335833d0ce20114000809d05360cac1e9810b0956102c275869b0066002c12d81490c1206ec0ac80350c320dd40e8804305ee0af415f85710c9216f402d845b0939010e0a4825b00ce0f9c076806b0bfd00d6056819f0069002e00f866b067a19c4022829b00020cac1e9810b0956102c275800b008607040e7404385360f4c28680430b7e07942d485b30091002e144873d00161be4304404385360cac1e9850d008616fc38585910b6e012609a83fc808b055c30440438c920a0c2b4812480771efc3384035816e0af2019c6cb0686007e003810d0c190006014860f006a00ec003860d0002007c2f981f102ba00cc30486110d3612ac021851f008a1404281804b08ca) (q (ReplayFast.packedGroup 2 0xaa005c0030be6000430d800500e2001400185f30016151c308400b800a001c000861b0012000c2f980230c1e0cdc0f7860900160a7404787370c160034032829b025603e2006c58d0cda0072005c0070bfe001400080090832008c0f78113019202ac23d800b0c16003432e8189027e071a005c0ab0226) (ReplayFast.packedGroup 1 0x101fe001c0f780050006000430d85f30c12008c3078337001210640058619088217040f3821b0c1617fc11c810100de)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724098 : (runProg 5 (evenMask 217) (s1724098,get4 s1724098 0) p1724098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  intro h20 h26 h28 h30 h43 h56 h58 h64 h84 h90 h107 h120 h122 h123 h124 h128 h154
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u154 := negOk (f:=f) (i:=154) (fun eq => h154 ((endpointIff z 25 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3899 u20 20) u84 84)
  have u67 := (R (R Z3900 u20 20) u84 84)
  have u33 := (R (R Z3985 u20 20) u84 84)
  have u97 := (R (R Z3986 u20 20) u84 84)
  have u39 := (R (R Z3988 u20 20) u84 84)
  have u103 := (R (R Z3989 u20 20) u84 84)
  have good : Claims4 f s1724098 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1495,Z2620,Z3963⟩,⟨Z473,Z1723,(R u57 Z2923 57),Z473⟩,⟨Z771,(R Z2138 u58 58),(R (R Z3259 u123 123) u128 128),Z771⟩,⟨Z1127,Z2367,Z3708,Z1127⟩⟩,⟨⟨Z156,Z1553,(R u101 Z2729 101),Z4034⟩,⟨(R Z572 u28 28),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),(R u57 Z3012 57),(R Z572 u28 28)⟩,⟨Z800,(R u43 Z2195 43),Z3384,Z800⟩,⟨Z1182,Z2392,Z3761,Z1182⟩⟩,⟨⟨(R u71 Z330 71),Z1582,(R u120 Z2790 120),(R u71 Z330 71)⟩,⟨Z652,(R u37 Z1906 37),(R u57 Z3117 57),Z652⟩,⟨(R u26 Z869 26),(R u124 Z2268 124),Z3550,(R u26 Z869 26)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2466,Z3823,(R u57 (R u26 Z1245 26) 57)⟩⟩,⟨⟨(R u65 Z424 65),Z1605,(R u120 Z2837 120),(R u65 Z424 65)⟩,⟨(R u7 Z722 7),(R u120 Z2051 120),(R (R Z3205 u122 122) u128 128),(R u7 Z722 7)⟩,⟨(R (R Z964 u67 67) u84 84),Z2341,Z3619,(R (R Z964 u67 67) u84 84)⟩,⟨Z1372,(R u121 Z2529 121),Z3877,Z1372⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1499,(R Z2645 u123 123),(R (R Z3982 u20 20) u84 84)⟩,⟨Z493,Z1728,(R u57 Z2927 57),Z493⟩,⟨Z777,Z2144,Z3319,Z777⟩,⟨(R u7 Z1139 7),Z2371,Z3715,(R u7 Z1139 7)⟩⟩,⟨⟨Z185,Z1557,Z2753,Z4043⟩,⟨Z596,Z1839,(R u124 Z3098 124),Z596⟩,⟨Z804,(R u43 Z2227 43),Z3412,Z804⟩,⟨Z1210,Z2411,Z3775,Z1210⟩⟩,⟨⟨(R u7 Z341 7),Z1586,(R u120 Z2794 120),(R u7 Z341 7)⟩,⟨Z680,(R u101 Z1932 101),(R u121 Z3137 121),Z680⟩,⟨(R u26 Z884 26),(R u37 Z2285 37),Z3577,(R u26 Z884 26)⟩,⟨(R u121 Z1277 121),(R Z2484 u128 128),Z3835,(R u121 Z1277 121)⟩⟩,⟨⟨(R u26 Z443 26),(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2858 u103 103),(R u26 Z443 26)⟩,⟨(R u71 Z739 71),(R u120 Z2057 120),(R (R Z3210 u122 122) u128 128),(R u71 Z739 71)⟩,⟨Z1054,Z2345,Z3653,Z1054⟩,⟨(R Z1392 u123 123),(R Z2563 u58 58),Z3881,(R Z1392 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1534,(R u124 Z2675 124),(R (R Z3990 u20 20) u84 84)⟩,⟨(R u43 Z509 43),Z1757,(R u121 Z2940 121),(R u43 Z509 43)⟩,⟨Z788,(R Z2166 u122 122),Z3327,Z788⟩,⟨(R u71 Z1163 71),Z2375,Z3721,(R u71 Z1163 71)⟩⟩,⟨⟨Z288,Z1562,Z2771,Z4049⟩,⟨(R Z621 u5 5),Z1865,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R Z621 u5 5)⟩,⟨(R u1 Z819 1),Z2234,Z3436,(R u1 Z819 1)⟩,⟨(R u120 Z1223 120),(R (R Z2434 u103 103) u107 107),Z3782,(R u120 Z1223 120)⟩⟩,⟨⟨(R u71 Z361 71),Z1591,Z2798,(R u71 Z361 71)⟩,⟨Z701,(R u101 Z1938 101),(R u121 Z3144 121),Z701⟩,⟨(R (R Z912 u84 84) u90 90),(R u101 Z2313 101),Z3591,(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2488,Z3854,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨Z453,Z1643,(R u120 Z2904 120),Z453⟩,⟨(R u71 Z746 71),(R u57 Z2074 57),(R Z3233 u64 64),(R u71 Z746 71)⟩,⟨(R Z1075 u69 69),Z2351,Z3663,(R Z1075 u69 69)⟩,⟨(R u124 Z1430 124),(R Z2588 u122 122),Z3886,(R u124 Z1430 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1541,(R u124 (R u120 Z2684 120) 124),(R (R Z3997 u20 20) u84 84)⟩,⟨Z546,(R Z1762 u97 97),(R u121 Z2944 121),Z546⟩,⟨Z795,(R u43 Z2183 43),Z3351,Z795⟩,⟨(R u71 Z1171 71),Z2385,Z3753,(R u71 Z1171 71)⟩⟩,⟨⟨(R Z296 u69 69),Z1566,(R u120 Z2781 120),Z4139⟩,⟨Z631,(R u101 Z1892 101),(R u57 Z3110 57),Z631⟩,⟨(R u65 Z849 65),(R u124 Z2261 124),Z3469,(R u65 Z849 65)⟩,⟨Z1235,(R Z2458 u64 64),Z3791,Z1235⟩⟩,⟨⟨(R u71 Z368 71),Z1597,Z2824,(R u71 Z368 71)⟩,⟨(R u7 Z707 7),Z2026,(R (R Z3179 u58 58) u64 64),(R u7 Z707 7)⟩,⟨Z935,Z2329,Z3614,Z935⟩,⟨Z1341,(R u121 Z2516 121),Z3873,Z1341⟩⟩,⟨⟨(R u26 Z460 26),(R Z1656 u128 128),(R (R u120 Z2910 120) u128 128),(R u26 Z460 26)⟩,⟨Z758,(R u121 Z2100 121),Z3251,Z758⟩,⟨Z1121,Z2361,Z3670,Z1121⟩,⟨(R Z1470 u30 30),Z2594,Z3955,(R Z1470 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1496,Z2633,Z3973⟩,⟨Z479,Z1724,(R u57 Z2924 57),Z479⟩,⟨Z774,(R Z2140 u58 58),(R (R Z3260 u123 123) u128 128),Z774⟩,⟨Z1128,Z2368,Z3710,Z1128⟩⟩,⟨⟨Z159,Z1554,(R u101 Z2736 101),Z4035⟩,⟨Z584,Z1818,(R u57 (R u43 Z3013 43) 57),Z584⟩,⟨Z801,Z2223,Z3385,Z801⟩,⟨Z1184,(R u43 Z2394 43),Z3762,Z1184⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1583,(R u120 Z2791 120),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z665,(R u37 Z1908 37),(R u57 Z3118 57),Z665⟩,⟨(R u26 Z873 26),(R u124 Z2269 124),Z3572,(R u26 Z873 26)⟩,⟨(R u57 Z1248 57),Z2470,Z3824,(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z431 65),Z1606,(R u120 Z2839 120),(R u65 Z431 65)⟩,⟨(R u7 Z723 7),(R u120 Z2053 120),(R (R Z3206 u122 122) u128 128),(R u7 Z723 7)⟩,⟨(R (R Z966 u67 67) u84 84),Z2342,Z3620,(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1389 u123 123),(R u121 Z2532 121),Z3878,(R Z1389 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1528,Z2647,(R (R Z3983 u20 20) u84 84)⟩,⟨(R u43 Z497 43),(R Z1737 u33 33),(R u57 Z2928 57),(R u43 Z497 43)⟩,⟨Z778,Z2145,Z3321,Z778⟩,⟨(R u7 Z1146 7),Z2372,Z3716,(R u7 Z1146 7)⟩⟩,⟨⟨(R (R Z188 u67 67) u84 84),Z1558,Z2758,Z4044⟩,⟨Z597,Z1840,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z597⟩,⟨Z809,(R u43 Z2228 43),Z3432,Z809⟩,⟨(R u120 Z1212 120),Z2418,Z3776,(R u120 Z1212 120)⟩⟩,⟨⟨(R u7 Z342 7),Z1588,(R u120 Z2795 120),(R u7 Z342 7)⟩,⟨Z682,(R u101 Z1933 101),(R u121 Z3138 121),Z682⟩,⟨(R Z887 u20 20),(R u37 Z2291 37),Z3578,(R Z887 u20 20)⟩,⟨(R u121 Z1279 121),(R Z2485 u128 128),Z3839,(R u121 Z1279 121)⟩⟩,⟨⟨(R u26 Z446 26),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u120 Z2888 120),(R u26 Z446 26)⟩,⟨(R u71 Z740 71),(R Z2059 u103 103),Z3211,(R u71 Z740 71)⟩,⟨Z1056,Z2346,Z3654,Z1056⟩,⟨(R Z1393 u123 123),(R Z2565 u58 58),Z3882,(R Z1393 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1535,(R u124 (R u120 Z2678 120) 124),(R (R Z3992 u20 20) u84 84)⟩,⟨(R u43 Z512 43),Z1758,(R u121 Z2941 121),(R u43 Z512 43)⟩,⟨Z790,(R Z2167 u122 122),Z3337,Z790⟩,⟨(R u71 Z1165 71),Z2380,Z3722,(R u71 Z1165 71)⟩⟩,⟨⟨Z290,Z1563,Z2773,Z4064⟩,⟨(R Z625 u5 5),Z1869,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R Z625 u5 5)⟩,⟨(R u1 Z823 1),Z2236,Z3439,(R u1 Z823 1)⟩,⟨(R u120 Z1224 120),Z2435,Z3784,(R u120 Z1224 120)⟩⟩,⟨⟨(R u71 Z362 71),Z1592,Z2799,(R u71 Z362 71)⟩,⟨Z702,(R u101 Z1939 101),(R u121 Z3149 121),Z702⟩,⟨(R (R Z916 u84 84) u90 90),(R u101 Z2317 101),Z3596,(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u57 Z2490 57),Z3861,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u26 Z454 26),Z1649,(R (R u120 Z2906 120) u128 128),(R u26 Z454 26)⟩,⟨(R u71 Z748 71),(R u57 (R u43 Z2076 43) 57),(R Z3234 u64 64),(R u71 Z748 71)⟩,⟨Z1076,Z2356,Z3665,Z1076⟩,⟨(R u124 Z1439 124),(R Z2589 u122 122),(R (R Z3940 u20 20) u84 84),(R u124 Z1439 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1542,(R u124 (R u120 Z2690 120) 124),(R (R Z3998 u20 20) u84 84)⟩,⟨(R Z569 u28 28),(R u43 Z1773 43),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z569 u28 28)⟩,⟨Z796,(R u43 Z2191 43),Z3357,Z796⟩,⟨(R u71 Z1172 71),Z2386,Z3756,(R u71 Z1172 71)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1579,(R u120 Z2783 120),Z4151⟩,⟨Z635,(R u101 Z1901 101),(R u57 Z3111 57),Z635⟩,⟨(R u65 Z853 65),(R u124 Z2263 124),Z3488,(R u65 Z853 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z2459 u64 64),Z3816,(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u1 Z389 1),Z1598,(R (R Z2830 u39 39) u56 56),(R u1 Z389 1)⟩,⟨(R u7 Z710 7),Z2029,(R (R (R Z3180 u30 30) u58 58) u64 64),(R u7 Z710 7)⟩,⟨(R (R Z938 u3 3) u20 20),Z2332,Z3615,(R (R Z938 u3 3) u20 20)⟩,⟨(R Z1363 u28 28),(R u121 Z2519 121),Z3874,(R Z1363 u28 28)⟩⟩,⟨⟨Z462,(R Z1657 u128 128),(R (R u120 Z2911 120) u128 128),Z462⟩,⟨Z764,(R u121 Z2109 121),Z3253,Z764⟩,⟨Z1123,Z2362,Z3689,Z1123⟩,⟨Z1487,Z2607,Z3958,Z1487⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1497,(R Z2641 u123 123),Z3979⟩,⟨Z481,Z1726,(R u57 Z2925 57),Z481⟩,⟨Z775,(R Z2141 u58 58),(R (R Z3262 u123 123) u128 128),Z775⟩,⟨(R u7 Z1132 7),Z2369,Z3712,(R u7 Z1132 7)⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),Z1555,(R u101 Z2742 101),Z4038⟩,⟨Z594,Z1819,(R u57 Z3014 57),Z594⟩,⟨Z802,(R u43 Z2224 43),Z3386,Z802⟩,⟨Z1196,(R u43 Z2401 43),Z3763,Z1196⟩⟩,⟨⟨Z334,Z1584,(R u120 Z2792 120),Z334⟩,⟨(R Z675 u30 30),(R u37 Z1911 37),(R u121 Z3132 121),(R Z675 u30 30)⟩,⟨(R u26 Z881 26),(R Z2271 u107 107),Z3574,(R u26 Z881 26)⟩,⟨(R u121 Z1274 121),Z2479,Z3830,(R u121 Z1274 121)⟩⟩,⟨⟨Z436,Z1614,(R u120 Z2841 120),Z436⟩,⟨(R u7 Z725 7),(R u120 Z2054 120),(R (R Z3207 u122 122) u128 128),(R u7 Z725 7)⟩,⟨Z1051,Z2343,Z3635,Z1051⟩,⟨(R Z1390 u123 123),Z2541,Z3879,(R Z1390 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1529,Z2650,(R (R Z3984 u20 20) u84 84)⟩,⟨(R u43 Z500 43),Z1755,(R (R u57 Z2929 57) u58 58),(R u43 Z500 43)⟩,⟨Z780,Z2154,Z3322,Z780⟩,⟨(R u7 Z1148 7),Z2373,Z3718,(R u7 Z1148 7)⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),Z1559,Z2762,Z4045⟩,⟨Z598,Z1842,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z598⟩,⟨(R u1 Z814 1),(R u43 Z2230 43),Z3433,(R u1 Z814 1)⟩,⟨(R u120 Z1217 120),Z2424,Z3778,(R u120 Z1217 120)⟩⟩,⟨⟨(R u7 Z343 7),Z1589,Z2796,(R u7 Z343 7)⟩,⟨Z699,(R u101 Z1936 101),(R u121 Z3142 121),Z699⟩,⟨Z909,(R u101 Z2304 101),Z3579,Z909⟩,⟨(R u121 Z1280 121),(R Z2486 u128 128),Z3840,(R u121 Z1280 121)⟩⟩,⟨⟨(R u26 Z450 26),Z1633,(R u120 Z2891 120),(R u26 Z450 26)⟩,⟨(R u71 Z742 71),Z2064,Z3231,(R u71 Z742 71)⟩,⟨Z1058,Z2348,Z3656,Z1058⟩,⟨Z1426,(R Z2566 u58 58),Z3883,Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1536,(R u120 Z2679 120),(R (R Z3993 u20 20) u84 84)⟩,⟨(R (R Z541 u67 67) u107 107),(R Z1760 u97 97),(R u121 Z2942 121),(R (R Z541 u67 67) u107 107)⟩,⟨Z791,(R Z2168 u122 122),Z3339,Z791⟩,⟨(R u71 Z1167 71),Z2382,Z3724,(R u71 Z1167 71)⟩⟩,⟨⟨Z291,Z1564,(R Z2776 u56 56),Z4107⟩,⟨Z628,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3105,Z628⟩,⟨(R u65 Z840 65),Z2238,Z3445,(R u65 Z840 65)⟩,⟨(R u120 Z1228 120),Z2437,Z3786,(R u120 Z1228 120)⟩⟩,⟨⟨(R u71 Z365 71),Z1594,Z2806,(R u71 Z365 71)⟩,⟨Z703,(R u101 Z1940 101),(R u121 Z3150 121),Z703⟩,⟨Z917,(R u101 Z2320 101),Z3610,Z917⟩,⟨(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R u57 Z2499 57),Z3866,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u26 Z456 26),(R Z1654 u128 128),(R (R u120 Z2907 120) u128 128),(R u26 Z456 26)⟩,⟨(R u71 Z749 71),(R u57 (R u43 Z2080 43) 57),(R Z3235 u64 64),(R u71 Z749 71)⟩,⟨Z1089,Z2358,Z3666,Z1089⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z2591 u122 122),Z3943,(R (R Z1441 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨Z87,Z1546,(R u37 Z2703 37),Z4000⟩,⟨(R Z570 u28 28),(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),(R u57 Z3010 57),(R Z570 u28 28)⟩,⟨Z798,(R u43 Z2193 43),Z3359,Z798⟩,⟨(R u71 Z1174 71),(R u43 Z2388 43),Z3759,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z320 71),Z1580,Z2784,Z4156⟩,⟨(R Z647 u69 69),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z3112 57),(R Z647 u69 69)⟩,⟨Z859,(R u124 Z2265 124),Z3500,Z859⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z2460 u64 64),Z3820,(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R u1 Z392 1),Z1600,(R u120 Z2833 120),(R u1 Z392 1)⟩,⟨(R u7 Z713 7),(R (R Z2034 u39 39) u56 56),(R (R (R Z3181 u30 30) u58 58) u64 64),(R u7 Z713 7)⟩,⟨(R (R Z940 u3 3) u20 20),Z2335,Z3616,(R (R Z940 u3 3) u20 20)⟩,⟨(R Z1364 u28 28),(R u121 Z2523 121),Z3875,(R Z1364 u28 28)⟩⟩,⟨⟨Z467,(R Z1658 u128 128),(R u57 Z2919 57),Z467⟩,⟨Z768,(R (R Z2112 u97 97) u107 107),Z3257,Z768⟩,⟨Z1125,Z2365,Z3696,Z1125⟩,⟨Z1489,Z2615,Z3959,Z1489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1498,(R Z2644 u123 123),(R (R Z3980 u20 20) u84 84)⟩,⟨Z484,Z1727,(R u57 Z2926 57),Z484⟩,⟨Z776,(R Z2143 u58 58),Z3317,Z776⟩,⟨(R u7 Z1135 7),Z2370,Z3713,(R u7 Z1135 7)⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),Z1556,Z2748,Z4041⟩,⟨Z595,Z1825,(R u57 (R u43 Z3015 43) 57),Z595⟩,⟨Z803,(R u43 Z2225 43),Z3388,Z803⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z2406 u39 39),Z3764,(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z339 7),Z1585,(R u120 Z2793 120),(R u7 Z339 7)⟩,⟨Z679,(R u37 Z1913 37),(R u121 Z3136 121),Z679⟩,⟨(R u26 Z882 26),(R u37 Z2278 37),Z3575,(R u26 Z882 26)⟩,⟨(R u121 Z1276 121),(R Z2482 u128 128),Z3833,(R u121 Z1276 121)⟩⟩,⟨⟨Z440,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2850,Z440⟩,⟨(R u71 Z736 71),(R u120 Z2056 120),(R Z3209 u122 122),(R u71 Z736 71)⟩,⟨Z1053,Z2344,Z3652,Z1053⟩,⟨(R Z1391 u123 123),(R Z2562 u58 58),Z3880,(R Z1391 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1530,(R u120 Z2674 120),(R (R Z3987 u20 20) u84 84)⟩,⟨(R u43 Z503 43),Z1756,(R u121 Z2939 121),(R u43 Z503 43)⟩,⟨Z787,(R Z2164 u122 122),Z3324,Z787⟩,⟨(R u7 Z1149 7),Z2374,Z3719,(R u7 Z1149 7)⟩⟩,⟨⟨Z287,Z1560,Z2770,Z4048⟩,⟨Z599,Z1843,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z599⟩,⟨(R u1 Z817 1),(R u43 Z2232 43),Z3434,(R u1 Z817 1)⟩,⟨Z1222,(R (R Z2430 u103 103) u107 107),Z3780,Z1222⟩⟩,⟨⟨(R u7 Z344 7),Z1590,Z2797,(R u7 Z344 7)⟩,⟨Z700,(R u101 Z1937 101),(R u121 Z3143 121),Z700⟩,⟨(R (R Z911 u84 84) u90 90),(R u101 Z2310 101),Z3589,(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R Z2487 u128 128),Z3841,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u26 Z452 26),Z1637,(R u120 Z2892 120),(R u26 Z452 26)⟩,⟨(R u71 Z745 71),(R u57 (R u43 Z2067 43) 57),(R Z3232 u64 64),(R u71 Z745 71)⟩,⟨(R Z1072 u69 69),Z2349,Z3658,(R Z1072 u69 69)⟩,⟨(R u124 Z1427 124),Z2577,Z3885,(R u124 Z1427 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1540,(R u124 Z2681 124),(R (R Z3994 u20 20) u84 84)⟩,⟨(R (R Z545 u67 67) u107 107),(R Z1761 u97 97),(R u121 Z2943 121),(R (R Z545 u67 67) u107 107)⟩,⟨Z794,(R Z2169 u122 122),Z3341,Z794⟩,⟨(R u71 Z1169 71),(R u43 Z2383 43),Z3746,(R u71 Z1169 71)⟩⟩,⟨⟨Z293,Z1565,(R u120 Z2780 120),Z4133⟩,⟨Z629,(R u101 Z1891 101),(R u57 Z3106 57),Z629⟩,⟨(R u65 Z843 65),Z2241,Z3458,(R u65 Z843 65)⟩,⟨(R Z1229 u84 84),(R Z2456 u64 64),Z3789,(R Z1229 u84 84)⟩⟩,⟨⟨(R u71 Z366 71),Z1595,Z2817,(R u71 Z366 71)⟩,⟨Z704,Z1957,Z3158,Z704⟩,⟨Z932,Z2325,Z3613,Z932⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u57 Z2503 57),Z3868,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u26 Z459 26),(R Z1655 u128 128),(R (R u120 Z2909 120) u128 128),(R u26 Z459 26)⟩,⟨(R u71 Z751 71),(R u121 Z2096 121),(R Z3236 u64 64),(R u71 Z751 71)⟩,⟨Z1113,Z2359,Z3668,Z1113⟩,⟨(R Z1469 u30 30),(R Z2593 u122 122),Z3953,(R Z1469 u30 30)⟩⟩⟩,⟨⟨⟨Z141,(R Z1547 u90 90),(R u37 Z2710 37),Z4016⟩,⟨(R Z571 u28 28),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 (R u43 Z3011 43) 57),(R Z571 u28 28)⟩,⟨Z799,(R u43 Z2194 43),Z3382,Z799⟩,⟨(R u71 Z1175 71),(R u43 Z2389 43),Z3760,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1581,Z2788,Z4157⟩,⟨(R Z651 u69 69),Z1905,(R u57 Z3116 57),(R Z651 u69 69)⟩,⟨Z864,(R u124 Z2266 124),Z3505,Z864⟩,⟨(R u57 (R u26 Z1244 26) 57),Z2463,Z3821,(R u57 (R u26 Z1244 26) 57)⟩⟩,⟨⟨(R u65 Z415 65),Z1604,(R u120 Z2834 120),(R u65 Z415 65)⟩,⟨(R u7 Z714 7),(R (R Z2035 u39 39) u56 56),(R (R (R Z3184 u30 30) u58 58) u64 64),(R u7 Z714 7)⟩,⟨Z958,Z2339,Z3618,Z958⟩,⟨(R Z1365 u28 28),(R u121 Z2525 121),Z3876,(R Z1365 u28 28)⟩⟩,⟨⟨Z470,Z1712,(R u57 Z2922 57),Z470⟩,⟨Z770,Z2117,(R (R Z3258 u123 123) u128 128),Z770⟩,⟨Z1126,Z2366,Z3707,Z1126⟩,⟨Z1494,Z2618,(R (R Z3960 u20 20) u84 84),Z1494⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1724098 ok1724098)
