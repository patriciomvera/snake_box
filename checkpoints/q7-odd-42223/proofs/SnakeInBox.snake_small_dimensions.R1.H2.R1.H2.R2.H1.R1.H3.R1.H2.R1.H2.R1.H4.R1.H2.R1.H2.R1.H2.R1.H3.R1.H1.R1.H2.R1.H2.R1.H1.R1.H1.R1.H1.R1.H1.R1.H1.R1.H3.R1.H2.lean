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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3260747) (lf 286725) (lf 286725)) (node (lf 10773348923200854310916) (lf 15435874383) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 116561924366530) (lf 7449960491)) (node (node (lf 9961593105864873607174) (lf 3219847) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318390292621) (lf 5436448841) (lf 679987)) (node (node (lf 47830836387863) (lf 123155503644696) (lf 47830836387863) (lf 47830836387863)) (lf 12550824099) (lf 15101272217) (lf 17114718399)) (node (node (lf 2214846487) (lf 126456051843126) (lf 2214846487) (lf 2214846487)) (lf 35738356244535) (lf 105785658228184424395685918) (lf 3277089))) (node (node (node (lf 4630618117) (lf 3473751) (lf 4630618117) (lf 4630618117)) (node (lf 127005338427555) (lf 139652339056726) (lf 127005338427555) (lf 127005338427555)) (lf 99135754491495030974873608) (lf 8389501029)) (node (node (lf 5435957257) (lf 10201653272) (lf 5435957257) (lf 5435957257)) (lf 11879702695) (lf 14295916691) (lf 16577781975)) (node (node (lf 18143619768329) (lf 117658213859356) (lf 18143619768329) (lf 18143619768329)) (lf 1396149973036613654) (lf 16846119067) (lf 3285391)) (node (node (lf 1318945) (lf 12885450816) (lf 1318945) (lf 1318945)) (lf 96111964126363120197550110) (lf 1585320401457250336) (lf 3195179))) (node (node (node (lf 22541666164741) (lf 3514795) (lf 22541666164741) (lf 22541666164741)) (lf 828759099802173576) (lf 1925327) (lf 139104127393965)) (node (node (lf 14161191059) (lf 589831) (lf 14161191059) (lf 14161191059)) (lf 26941055115281) (lf 121510330785989) (lf 8255135803)) (node (node (lf 1269787) (lf 117659019165736) (lf 1269787) (lf 1269787)) (lf 12953526425) (lf 68725718556701) (lf 3244301)) (node (node (lf 87045020344130017658339344) (lf 1695939) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1581121) (lf 13134568224772871192612) (lf 3391803))) (node (node (node (lf 42334217707533) (lf 3211631) (lf 42334217707533) (lf 42334217707533)) (lf 102816082665643) (lf 14832738501) (lf 140203773485287)) (node (node (lf 10182981046450943836164) (lf 16912539772) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 106114751733905) (lf 1540282755446358038) (lf 14020088513050138345532)) (node (node (lf 51129505521691) (lf 123156845821996) (lf 51129505521691) (lf 51129505521691)) (lf 1126004372998078618) (lf 139103053717661) (lf 3277079)) (node (node (lf 2886000675) (lf 1695816) (lf 2886000675) (lf 2886000675)) (lf 1614019) (lf 1108016365720617126) (lf 3547567)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211601) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239724216359) (lf 17046683727) (lf 30239724216359) (lf 30239724216359)) (lf 98530627489893313900199942) (lf 16846266603)) (node (node (lf 1695889) (lf 3441021) (lf 1695889) (lf 1695889)) (lf 129754184655018) (lf 5436416017) (lf 2023603)) (node (node (lf 84023517438318590189256710) (lf 139648178307096) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12349489300) (lf 6241869851) (lf 2089185)) (node (node (lf 4228112411) (lf 12482797626) (lf 4228112411) (lf 4228112411)) (lf 35738356211759) (lf 123710025162911) (lf 3309861))) (node (node (node (lf 78582687194285503361908741) (lf 3490139) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1384489) (lf 139653010145376) (lf 1384489) (lf 1384489)) (lf 647245) (lf 8389500973)) (node (node (lf 10805715085) (lf 11275395112) (lf 10805715085) (lf 10805715085)) (lf 16040452267) (lf 8043744303020015894674) (lf 2023609)) (node (node (lf 1261025489527685128) (lf 138548935098396) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 7010591510958326464662) (lf 68725987057755) (lf 3416479)) (node (node (lf 53328528793625) (lf 13893107776) (lf 53328528793625) (lf 53328528793625)) (lf 106115691372719) (lf 6913040483) (lf 3391789))) (node (node (node (lf 40133852274697) (lf 3424613) (lf 40133852274697) (lf 40133852274697)) (lf 828759099802173576) (lf 1053962173398220994) (lf 1135037413527748780)) (node (node (lf 12013756563) (lf 1695879) (lf 12013756563) (lf 12013756563)) (lf 3288702993) (lf 121510599237781) (lf 16980598971)) (node (node (lf 10404224882845128286226) (lf 138549740404776) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1515673) (lf 123709890978005) (lf 3244303)) (node (node (lf 106113677910169) (lf 14362894422) (lf 106113677910169) (lf 106113677910169)) (lf 1441187619047702576) (lf 15839568068) (lf 3195197))) (node (node (node (lf 9887797121270329483268) (lf 3441009) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 129205167038635) (lf 14832738445) (lf 7449747505)) (node (node (lf 117108525670547) (lf 92369177608216) (lf 117108525670547) (lf 117108525670547)) (lf 3959873587) (lf 9076798002144061571270) (lf 16980484317)) (node (node (lf 51131384569877) (lf 139649520484396) (lf 51131384569877) (lf 51131384569877)) (lf 35738222026781) (lf 9298167940976811278492) (lf 3473689)) (node (node (lf 87650737709102135901454371) (lf 15301640264) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 46734412161093) (lf 57731273498665) (lf 3211591)))) (node (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 125358553464916) (lf 56628540203047) (lf 56628540203047)) (lf 1035941177349128326) (lf 1126030764565946538)) (node (node (lf 1695903) (lf 3359103) (lf 1695903) (lf 1695903)) (lf 4228259887) (lf 1728595) (lf 137455463973042)) (node (node (lf 118209782145171) (lf 102265050841116) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 14967087323) (lf 1843393)) (node (node (lf 10805829783) (lf 13893058618) (lf 10805829783) (lf 10805829783)) (lf 69823350956063) (lf 1843297) (lf 3326247))) (node (node (node (lf 319495) (lf 3277151) (lf 319495) (lf 319495)) (node (lf 57727649128487) (lf 138553901154406) (lf 57727649128487) (lf 57727649128487)) (lf 745539) (lf 59930162339885)) (node (node (lf 1543675923) (lf 12214919222) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 46734814781461) (lf 8523849851)) (node (node (lf 119307280507017) (lf 102265856147496) (lf 119307280507017) (lf 119307280507017)) (lf 9076653869361651826838) (lf 53332555767885) (lf 3490053)) (node (node (lf 53328528777241) (lf 125357211287616) (lf 53328528777241) (lf 53328528777241)) (lf 140200551866551) (lf 6913024035) (lf 3178801))) (node (node (node (lf 79791760533807327459983364) (lf 3359079) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 58827026571307) (lf 5436448781) (lf 7449960495)) (node (node (lf 15944596496403) (lf 14362402902) (lf 15944596496403) (lf 15944596496403)) (lf 4362477585) (lf 990910679573217428) (lf 16846250171)) (node (node (lf 120407194837147) (lf 105564659515436) (lf 120407194837147) (lf 120407194837147)) (lf 12416524441) (lf 121510733455517) (lf 3408145)) (node (node (lf 106113677861009) (lf 15302418532) (lf 106113677861009) (lf 106113677861009)) (lf 1441187618913386528) (lf 13208364209916567371846) (lf 3277119))) (node (node (node (lf 112160656195725) (lf 3539313) (lf 112160656195725) (lf 112160656195725)) (lf 26941055131685) (lf 778319) (lf 1657385143260282928)) (node (node (lf 14295441557) (lf 105563317338136) (lf 14295441557) (lf 14295441557)) (lf 3959840787) (lf 9076798002144061472918) (lf 69826438225983)) (node (node (lf 86322065875085) (lf 13087719478) (lf 86322065875085) (lf 86322065875085)) (lf 68723570860061) (lf 69825498701915) (lf 3244315)) (node (node (lf 24741763391523) (lf 14227767375) (lf 24741763391523) (lf 24741763391523)) (lf 55530236715013) (lf 7047258185) (lf 3408201)))) (node (node (node (node (lf 1409359877) (lf 3539285) (lf 1409359877) (lf 1409359877)) (node (lf 100616656707747) (lf 123159664394326) (lf 100616656707747) (lf 100616656707747)) (lf 57729796874309) (lf 7315742765)) (node (node (lf 1140957193) (lf 3473791) (lf 1140957193) (lf 1140957193)) (lf 7449468971) (lf 6107619411) (lf 2023607)) (node (node (lf 7896026202252887867526) (lf 10469572636) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11437260579116744491030) (lf 14967070931) (lf 3195139)) (node (node (lf 14966579355) (lf 125356808634426) (lf 14966579355) (lf 14966579355)) (lf 69823216705583) (lf 53332555735073) (lf 3457321))) (node (node (node (lf 1368199) (lf 3408225) (lf 1368199) (lf 1368199)) (lf 10920940888539839889416) (lf 1679555) (lf 139104127639725)) (node (node (lf 82814444134824463330082835) (lf 12886007872) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416622121) (lf 1531270608053633044) (lf 8523833451)) (node (node (lf 7969822190145161576596) (lf 11274879016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1515703) (lf 53332555702301) (lf 3211529)) (node (node (lf 35736342700049) (lf 589891) (lf 35736342700049) (lf 35736342700049)) (lf 9371810785588751548590) (lf 59930162274341) (lf 3473719))) (node (node (node (lf 92368641532038) (lf 3506535) (lf 92368641532038) (lf 92368641532038)) (lf 58827831861283) (lf 7315628109) (lf 69826438324327)) (node (node (lf 46731190542357) (lf 15301927012) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783081) (lf 1761367) (lf 1711436586065690716)) (node (node (lf 120409073868947) (lf 11543371820) (lf 120409073868947) (lf 120409073868947)) (lf 94905178124558541550665754) (lf 139103322218701) (lf 3424531)) (node (node (lf 1335331) (lf 16913031292) (lf 1335331) (lf 1335331)) (lf 565315) (lf 135255904018630) (lf 3440961))) (node (node (node (lf 385041) (lf 3539315) (lf 385041) (lf 385041)) (lf 90673421238059478307651620) (lf 1827023) (lf 1007699)) (node (node (lf 17044108140563) (lf 10201194520) (lf 17044108140563) (lf 17044108140563)) (lf 1466515) (lf 15101272279) (lf 1720444884026638398)) (node (node (lf 990879889489084564) (lf 116560447045686) (lf 990879889489084564) (lf 990879889489084564)) (lf 68723570745373) (lf 69825364451415) (lf 3440925)) (node (node (lf 55528088969221) (lf 15033172047) (lf 55528088969221) (lf 55528088969221)) (lf 97926090784102505085681668) (lf 1925227) (lf 3539273))))) (node (node (node (node (node (lf 286739) (lf 3342667) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 15436734566) (lf 1368103) (lf 1368103)) (lf 125358017388738) (lf 7181459499)) (node (node (lf 1187975) (lf 3375485) (lf 1187975) (lf 1187975)) (lf 130303739125901) (lf 6510223437) (lf 1666398938913718322)) (node (node (lf 47832447000599) (lf 125354526933016) (lf 47832447000599) (lf 47832447000599)) (lf 12550824083) (lf 1008925627905638552) (lf 17114587327)) (node (node (lf 4228128799) (lf 138550679928886) (lf 4228128799) (lf 4228128799)) (lf 35738356244527) (lf 105785658223678075989245982) (lf 3326241))) (node (node (node (lf 2483200005) (lf 3490135) (lf 2483200005) (lf 2483200005)) (node (lf 127005875298467) (lf 125359358771296) (lf 127005875298467) (lf 127005875298467)) (lf 12101532526851584983048) (lf 7315693645)) (node (node (lf 5436088337) (lf 10469212167) (lf 5436088337) (lf 5436088337)) (lf 12819243183) (lf 14698602707) (lf 16577781943)) (node (node (lf 18143619751945) (lf 123155772080156) (lf 18143619751945) (lf 18143619751945)) (lf 11437260579116744491030) (lf 9224371956933029675162) (lf 3293443)) (node (node (lf 18144022470681) (lf 13087801408) (lf 18144022470681) (lf 18144022470681)) (lf 96114251522628260181950494) (lf 1585320401323032608) (lf 3309867))) (node (node (node (lf 40133852209157) (lf 3539297) (lf 40133852209157) (lf 40133852209157)) (lf 101166882300070) (lf 1794243) (lf 1135037413930598604)) (node (node (lf 10403111059) (lf 1105992) (lf 10403111059) (lf 10403111059)) (lf 3288703017) (lf 121510330785941) (lf 17114833147)) (node (node (lf 32437673631771) (lf 123156577386536) (lf 32437673631771) (lf 32437673631771)) (lf 1581241) (lf 68725718491165) (lf 3326221)) (node (node (lf 87046200935750735069642768) (lf 14227767363) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738356260897) (lf 13134568226422339960868) (lf 3440955))) (node (node (node (lf 24740957888517) (lf 3285391) (lf 24740957888517) (lf 24740957888517)) (lf 129204361732267) (lf 15906480325) (lf 1144045712696787118)) (node (node (lf 86321931657363) (lf 17046683655) (lf 86321931657363) (lf 86321931657363)) (lf 864788446912544912) (lf 1540278906820018198) (lf 1711436585126035516)) (node (node (lf 51129237069845) (lf 125355869110316) (lf 51129237069845) (lf 51129237069845)) (lf 1126004372998013082) (lf 139103053652125) (lf 3375385)) (node (node (lf 3422871587) (lf 14227767368) (lf 3422871587) (lf 3422871587)) (lf 1630403) (lf 1108016365720617126) (lf 3178821)))) (node (node (node (node (lf 1204359) (lf 3244369) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 17047347326) (lf 56628003282983) (lf 56628003282983)) (lf 98531217785703672605851654) (lf 15906726059)) (node (node (lf 1302663) (lf 3473789) (lf 1302663) (lf 1302663)) (lf 1062946280693907596) (lf 6510223377) (lf 2056403)) (node (node (lf 84023517546408279781031942) (lf 92369446043676) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12349489300) (lf 6376087579) (lf 2089153)) (node (node (lf 6375596059) (lf 13087752250) (lf 6375596059) (lf 6375596059)) (lf 35738356211743) (lf 140202699612375) (lf 3227943))) (node (node (node (lf 1105927) (lf 3277149) (lf 1105927) (lf 1105927)) (node (lf 26940786663461) (lf 126459138850916) (lf 26940786663461) (lf 26940786663461)) (lf 745549) (lf 7315497005)) (node (node (lf 11879456905) (lf 11543085063) (lf 11879456905) (lf 11879456905)) (lf 12819226791) (lf 1744981) (lf 1777849)) (node (node (lf 1261025489527668744) (lf 139648446742556) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 9076653869361651925158) (lf 53332555816989) (lf 3424517)) (node (node (lf 53330676293663) (lf 116561118134336) (lf 53330676293663) (lf 53330676293663)) (lf 106115691372703) (lf 7181475939) (lf 3440941))) (node (node (node (lf 40134926016521) (lf 3457381) (lf 40134926016521) (lf 40134926016521)) (lf 101166882300040) (lf 1679437) (lf 1957999)) (node (node (lf 14161240211) (lf 14227767303) (lf 14161240211) (lf 14161240211)) (lf 35737416572945) (lf 119311307415701) (lf 17114816747)) (node (node (lf 10404368998033204142098) (lf 139649252048936) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288604825) (lf 139103322218715) (lf 3260687)) (node (node (lf 88521223381137) (lf 15033172035) (lf 88521223381137) (lf 88521223381137)) (lf 1441187619047702560) (lf 1876164) (lf 3244349))) (node (node (node (lf 9887797121271134814221) (lf 3457393) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 102816082649251) (lf 15906480269) (lf 7315529777)) (node (node (lf 14295408787) (lf 94568200896536) (lf 14295408787) (lf 14295408787)) (lf 3691405347) (lf 8191327264458147414166) (lf 139105000063196)) (node (node (lf 85837127663781805736280084) (lf 102266795671606) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723839311931) (lf 9298167940976408625308) (lf 3490073)) (node (node (lf 11476983971) (lf 15435874376) (lf 11476983971) (lf 11476983971)) (lf 55530505183301) (lf 7047274569) (lf 3227975)))) (node (node (node (node (lf 1597603) (lf 3424597) (lf 1597603) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 126458065109076) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8486466157489704943750) (lf 1941613)) (node (node (lf 1695919) (lf 3383707) (lf 1695919) (lf 1695919)) (lf 7449485359) (lf 5839167571) (lf 2089207)) (node (node (lf 118209782210711) (lf 105563585773596) (lf 118209782210711) (lf 118209782210711)) (lf 34638307680295) (lf 14832853203) (lf 139654889996480)) (node (node (lf 12819112095) (lf 116560715481146) (lf 12819112095) (lf 12819112095)) (lf 34638576148527) (lf 53332690051153) (lf 3375401))) (node (node (node (lf 581639) (lf 3318163) (lf 581639) (lf 581639)) (node (lf 26940786647049) (lf 139653412798566) (lf 26940786647049) (lf 26940786647049)) (lf 876635) (lf 68726792233005)) (node (node (lf 1812111379) (lf 12482723847) (lf 1812111379) (lf 1812111379)) (lf 26941189365801) (lf 51132995510293) (lf 8389615723)) (node (node (lf 119309428007061) (lf 105564391079976) (lf 119309428007061) (lf 119309428007061)) (lf 12953526455) (lf 68725987057749) (lf 3514795)) (node (node (lf 35736342732817) (lf 126456722931776) (lf 35736342732817) (lf 35736342732817)) (lf 140200551866543) (lf 7181459491) (lf 3359031))) (node (node (node (lf 79791760605864921497911300) (lf 3408231) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 32438613270563) (lf 6241755205) (lf 8523735143)) (node (node (lf 46730922074131) (lf 15033171975) (lf 46730922074131) (lf 46730922074131)) (lf 91880723694654925561987088) (lf 972894631594852500) (lf 16846119099)) (node (node (lf 102814874558611) (lf 11543273516) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 139103053766813) (lf 3457297)) (node (node (lf 123708011454617) (lf 15435874371) (lf 123708011454617) (lf 123708011454617)) (lf 12953575601) (lf 13208364209916567371814) (lf 3350935))) (node (node (node (lf 112161729937549) (lf 3359091) (lf 112161729937549) (lf 112161729937549)) (lf 33538393350181) (lf 909391) (lf 1657385142991847472)) (node (node (lf 14295474325) (lf 10201096216) (lf 14295474325) (lf 14295474325)) (lf 1499315) (lf 9076798001593970114710) (lf 1720444884832075870)) (node (node (lf 121506572230805) (lf 12214403126) (lf 121506572230805) (lf 121506572230805)) (lf 35738221912093) (lf 69825498701911) (lf 3277083)) (node (node (lf 55528088969251) (lf 14228774996) (lf 55528088969251) (lf 55528088969251)) (lf 55531042086981) (lf 7047258153) (lf 3424585)))) (node (node (node (node (lf 2483101701) (lf 3359063) (lf 2483101701) (lf 2483101701)) (node (lf 127004935774371) (lf 125358687682646) (lf 127004935774371) (lf 127004935774371)) (lf 44535120437257) (lf 68726792478821)) (node (node (lf 5435957261) (lf 3506559) (lf 5435957261) (lf 5435957261)) (lf 4228243495) (lf 5839151123) (lf 17114783975)) (node (node (lf 7896026205551422750854) (lf 10469629980) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1396149973036711974) (lf 16846151899) (lf 3227907)) (node (node (lf 12819095703) (lf 126456320278586) (lf 12819095703) (lf 12819095703)) (lf 69823216705567) (lf 1585320401457348688) (lf 3506473))) (node (node (node (lf 1630343) (lf 3440993) (lf 1630343) (lf 1630343)) (lf 10920940892388331929608) (lf 1794253) (lf 139104127590605)) (node (node (lf 10134659219) (lf 1597447) (lf 10134659219) (lf 10134659219)) (lf 3288719401) (lf 12544200348022960848916) (lf 8523833435)) (node (node (lf 7969822186296669536392) (lf 11274936360) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107875993) (lf 68725987057693) (lf 3227913)) (node (node (lf 53328528744465) (lf 1597512) (lf 53328528744465) (lf 53328528744465)) (lf 9371810785588751548574) (lf 13134568226422340206660) (lf 3506487))) (node (node (node (lf 1155085) (lf 3539303) (lf 1155085) (lf 1155085)) (lf 10994736874783114616866) (lf 7315496973) (lf 69826438324271)) (node (node (lf 46730922074117) (lf 15435874311) (lf 46730922074117) (lf 46730922074117)) (lf 106114751766697) (lf 52232641372183) (lf 1711436586065690684)) (node (node (lf 981871590655615122) (lf 13892943916) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178124557991190806554) (lf 123709890863261) (lf 3490067)) (node (node (lf 2617548835) (lf 17046683715) (lf 2617548835) (lf 2617548835)) (lf 581699) (lf 135255904018598) (lf 3473729))) (node (node (node (lf 647185) (lf 3252619) (lf 647185) (lf 647185)) (lf 90673421184014633310388236) (lf 1958095) (lf 1007667)) (node (node (lf 30238247673875) (lf 13892780056) (lf 30238247673875) (lf 30238247673875)) (lf 12550856883) (lf 14564384921) (lf 17114816751)) (node (node (lf 990879889489084556) (lf 117659958689846) (lf 990879889489084556) (lf 990879889489084556)) (lf 11658900734477227884572) (lf 69825364418591) (lf 3522845)) (node (node (lf 55528357404677) (lf 15034081376) (lf 55528357404677) (lf 55528357404677)) (lf 97926681079912863791333380) (lf 7449976939) (lf 3162443))))) (node (node (node (node (node (lf 548883) (lf 3440973) (lf 548883) (lf 548883)) (node (lf 30239321546787) (lf 16912449615) (lf 30239321546787) (lf 30239321546787)) (lf 1630279) (lf 109412288176133265261609002)) (node (node (lf 1302673) (lf 3391869) (lf 1302673) (lf 1302673)) (lf 130304007577741) (lf 6510223433) (lf 2056439)) (node (node (lf 47832446984211) (lf 126454038577176) (lf 47832446984211) (lf 47832446984211)) (lf 12416606357) (lf 1794139) (lf 9408965512754617893054)) (node (node (lf 6375612447) (lf 139650191573046) (lf 6375612447) (lf 6375612447)) (lf 35738356244511) (lf 123710025195735) (lf 3359011))) (node (node (node (lf 4630683653) (lf 3539287) (lf 4630683653) (lf 4630683653)) (node (lf 6715398561535624495238) (lf 126458870415456) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12101532530700077023240) (lf 7315693613)) (node (node (lf 5436219409) (lf 10470088732) (lf 5436219409) (lf 5436219409)) (lf 11745452199) (lf 14430134419) (lf 16577650871)) (node (node (lf 1261025489527685140) (lf 125354795368476) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 105015777091751) (lf 1810525) (lf 3326211)) (node (node (lf 35736342749213) (lf 12885491776) (lf 35736342749213) (lf 35736342749213)) (lf 106115691405487) (lf 15101321437) (lf 3326251))) (node (node (node (lf 40134925950981) (lf 3375461) (lf 40134925950981) (lf 40134925950981)) (lf 96768366002312) (lf 1925315) (lf 1135037413930598572)) (node (node (lf 12013723795) (lf 1695751) (lf 12013723795) (lf 12013723795)) (lf 35737416605713) (lf 117112149942421) (lf 16980599019)) (node (node (lf 32437539397651) (lf 125355600674856) (lf 32437539397651) (lf 32437539397651)) (lf 12416524441) (lf 105180088500219139439820828) (lf 3162383)) (node (node (lf 87046201075363972919820304) (lf 14228676692) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738356162593) (lf 15839568068) (lf 3522875))) (node (node (node (lf 42334217674757) (lf 3375473) (lf 42334217674757) (lf 42334217674757)) (lf 102815948431523) (lf 13758931085) (lf 7449976913)) (node (node (lf 10268876947) (lf 17046757502) (lf 10268876947) (lf 10268876947)) (lf 864788446912512144) (lf 1540282755446259734) (lf 16980599021)) (node (node (lf 33537319477269) (lf 126455380754476) (lf 33537319477269) (lf 33537319477269)) (lf 1126002723126591642) (lf 9298167940976811344076) (lf 3408153)) (node (node (lf 6644097059) (lf 14362001480) (lf 6644097059) (lf 6644097059)) (lf 1728707) (lf 7047274597) (lf 3195205)))) (node (node (node (node (lf 1335431) (lf 3342673) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 117661971955796) (lf 56628540153895) (lf 56628540153895)) (lf 98531217821735768159698950) (lf 16846282987)) (node (node (lf 1433735) (lf 3506557) (lf 1433735) (lf 1433735)) (lf 129753983303820) (lf 101553310987325458780586000) (lf 2056371)) (node (node (lf 100615985504407) (lf 94568469331996) (lf 100615985504407) (lf 100615985504407)) (lf 1458324) (lf 8255135771) (lf 2072801)) (node (node (lf 4228112407) (lf 12482838586) (lf 4228112407) (lf 4228112407)) (lf 69823350956087) (lf 140202699612319) (lf 3260711))) (node (node (node (lf 73735) (lf 3162463) (lf 73735) (lf 73735)) (node (lf 22542605918217) (lf 138553766936676) (lf 22542605918217) (lf 22542605918217)) (lf 745551) (lf 68726792429645)) (node (node (lf 11879587985) (lf 11543830572) (lf 11879587985) (lf 11879587985)) (lf 16040452263) (lf 51132995625029) (lf 16510550200)) (node (node (lf 88520954929301) (lf 94569274638376) (lf 88520954929301) (lf 88520954929301)) (lf 9076653869361651925142) (lf 68725718605909) (lf 3449251)) (node (node (lf 18143888220177) (lf 117660629778496) (lf 18143888220177) (lf 18143888220177)) (lf 105015911309487) (lf 6778806307) (lf 3457325))) (node (node (node (lf 40134926082057) (lf 3506533) (lf 40134926082057) (lf 40134926082057)) (lf 1400875) (lf 5436448837) (lf 7449960551)) (node (node (lf 7748434236364146507923) (lf 14228185172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362477609) (lf 121510330671253) (lf 17114816731)) (node (node (lf 10404369013426501156891) (lf 100067101294636) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12953526441) (lf 123709890977949) (lf 3293455)) (node (node (lf 106113677893785) (lf 15033983072) (lf 106113677893785) (lf 106113677893785)) (lf 11806208975238779502624) (lf 15839568068) (lf 3277117))) (node (node (node (lf 95118293082253) (lf 3482023) (lf 95118293082253) (lf 95118293082253)) (lf 1053944579064422562) (lf 663631) (lf 1657385143260479568)) (node (node (lf 10537345173) (lf 100065759117336) (lf 10537345173) (lf 10537345173)) (lf 3691405331) (lf 9076798002144061571222) (lf 2089087)) (node (node (lf 85837127663781805736230924) (lf 105565330604086) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 33539064438813) (lf 1826911) (lf 3522841)) (node (node (lf 12013854883) (lf 16912449608) (lf 12013854883) (lf 12013854883)) (lf 55531042054213) (lf 7047274537) (lf 3342663)))) (node (node (node (node (lf 106663500726406) (lf 3473749) (lf 106663500726406) (lf 106663500726406)) (node (lf 88859811084653856798556166) (lf 138552693194836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 44535120453701) (lf 7315742821)) (node (node (lf 927837191354318982) (lf 3408255) (lf 927837191354318982) (lf 927837191354318982)) (lf 3154468903) (lf 6107603027) (lf 2023655)) (node (node (lf 6715326495144419672198) (lf 10469531676) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 30239992635415) (lf 16846135515) (lf 3162371)) (node (node (lf 10671579287) (lf 117660227125306) (lf 10671579287) (lf 10671579287)) (lf 34638576148511) (lf 53332690051105) (lf 3408169))) (node (node (node (lf 1122439) (lf 3342687) (lf 1122439) (lf 1122439)) (node (lf 10920688686960707141640) (lf 139654889193596) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 12175328519692063703106) (lf 139104127639781)) (node (node (lf 1812127763) (lf 12483354682) (lf 1812127763) (lf 1812127763)) (lf 35737416622125) (lf 1531274456545771588) (lf 8389615707)) (node (node (lf 6789122479188201341064) (lf 11274838056) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416639145) (lf 53332555767837) (lf 3547567)) (node (node (lf 53328528777233) (lf 138551351017536) (lf 53328528777233) (lf 53328528777233)) (lf 140200551866527) (lf 1876069) (lf 3408183))) (node (node (node (lf 92919001391241) (lf 3424615) (lf 92919001391241) (lf 92919001391241)) (lf 58827831877675) (lf 7315497029) (lf 7449927727)) (node (node (lf 46731190509587) (lf 15033491552) (lf 46731190509587) (lf 46731190509587)) (lf 97318524526761) (lf 990909030104334484) (lf 9372081034554964132026)) (node (node (lf 120407060603027) (lf 13087637548) (lf 120407060603027) (lf 120407060603027)) (lf 94902964506261946789871642) (lf 123709890928845) (lf 3490065)) (node (node (lf 8265006124671624773776) (lf 15436636262) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 869299194036617376) (lf 13208337187768711561254) (lf 3375425))) (node (node (node (lf 139271) (lf 3391859) (lf 139271) (lf 139271)) (lf 59927477723173) (lf 1712335) (lf 1657384043480219696)) (node (node (lf 954848893111279762) (lf 13087473688) (lf 954848893111279762) (lf 954848893111279762)) (lf 1532083) (lf 123709622509781) (lf 1720444884832075838)) (node (node (lf 88521223348365) (lf 12214460470) (lf 88521223348365) (lf 88521223348365)) (lf 68723839311917) (lf 53332690001951) (lf 3326235)) (node (node (lf 24741763391493) (lf 14362001487) (lf 24741763391493) (lf 24741763391493)) (lf 46734412128261) (lf 57731139051561) (lf 3457353)))) (node (node (node (node (lf 4630585349) (lf 3408215) (lf 4630585349) (lf 4630585349)) (node (lf 100617059377319) (lf 126458199326806) (lf 100617059377319) (lf 100617059377319)) (lf 12101532530700077023300) (lf 59930565189677)) (node (node (lf 2214731785) (lf 3539327) (lf 2214731785) (lf 2214731785)) (lf 7449468967) (lf 14430150867) (lf 17114783959)) (node (node (lf 1253401) (lf 13892812828) (lf 1253401) (lf 1253401)) (lf 1396149973036711958) (lf 14967070875) (lf 3252619)) (node (node (lf 14966579351) (lf 138550948364346) (lf 14966579351) (lf 14966579351)) (lf 69823216672815) (lf 1585320401457348640) (lf 3522857))) (node (node (node (lf 1122313) (lf 3473761) (lf 1122313) (lf 1122313)) (lf 10920940892388331913224) (lf 1925325) (lf 139104127590573)) (node (node (lf 10403094675) (lf 1105987) (lf 10403094675) (lf 10403094675)) (lf 4362477615) (lf 1531274456545656852) (lf 8523833403)) (node (node (lf 7969822190145161576584) (lf 13892911144) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416639145) (lf 68725718556749) (lf 3178765)) (node (node (lf 53330676293657) (lf 1695811) (lf 53330676293657) (lf 53330676293657)) (lf 9371810785588751483038) (lf 13134568226422340206628) (lf 3522871))) (node (node (node (lf 24740152582149) (lf 3359083) (lf 24740152582149) (lf 24740152582149)) (lf 10994736881380318601250) (lf 100344827939109294114897932) (lf 69826438291503)) (node (node (lf 46731190509573) (lf 15436144742) (lf 46731190509573) (lf 46731190509573)) (lf 97318390276241) (lf 1540282755446358086) (lf 1711436586065559612)) (node (node (lf 981886983952621714) (lf 116559775957036) (lf 981886983952621714) (lf 981886983952621714)) (lf 855786745484361882) (lf 139103322218653) (lf 3195157)) (node (node (lf 2885984291) (lf 17047249022) (lf 2885984291) (lf 2885984291)) (lf 680003) (lf 130857387475110) (lf 3506497))) (node (node (node (lf 647199) (lf 3449251) (lf 647199) (lf 647199)) (lf 90673421238059478307651596) (lf 1712209) (lf 811091)) (node (node (lf 47830433718291) (lf 116558433779736) (lf 47830433718291) (lf 47830433718291)) (lf 12282388643) (lf 15101272277) (lf 17114816735)) (node (node (lf 990878240020267148) (lf 123157516910646) (lf 990878240020267148) (lf 990878240020267148)) (lf 11658900736126696652828) (lf 105784551419033653416149022) (lf 3178785)) (node (node (lf 10773096719422698307588) (lf 15301640271) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 97926681115943859833552900) (lf 7315742763) (lf 3195211))))) (node (node (node (node (node (lf 548899) (lf 3178833) (lf 548899) (lf 548899)) (node (lf 56627600613411) (lf 16913129596) (lf 56627600613411) (lf 56627600613411)) (lf 56630687899719) (lf 16040960235)) (node (node (lf 1433745) (lf 3416479) (lf 1433745) (lf 1433745)) (lf 96768634470540) (lf 53331750363153) (lf 2023635)) (node (node (lf 47832447049751) (lf 138548666662936) (lf 47832447049751) (lf 47832447049751)) (lf 1507506) (lf 6376104027) (lf 2089213)) (node (node (lf 2080595991) (lf 105565599039546) (lf 2080595991) (lf 2080595991)) (lf 69823350956091) (lf 140202833862871) (lf 3227941))) (node (node (node (lf 4630814725) (lf 3359067) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707362447494) (lf 138553498501216) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 12101532530700077006856) (lf 8389501005)) (node (node (lf 82209907429036952849055752) (lf 11274616839) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819226795) (lf 14698569875) (lf 2023641)) (node (node (lf 1261021641035644936) (lf 126454307012636) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 135802505322663) (lf 53332555817045) (lf 3350935)) (node (node (lf 35736342749209) (lf 12885549120) (lf 35736342749209) (lf 35736342749209)) (lf 106115691405471) (lf 8302034753247350751392) (lf 3375405))) (node (node (node (lf 22541666230281) (lf 3391845) (lf 22541666230281) (lf 22541666230281)) (lf 101166412513416) (lf 1925339) (lf 1135037413930401964)) (node (node (lf 14161207443) (lf 1105999) (lf 14161207443) (lf 14161207443)) (lf 4362477613) (lf 121510599237829) (lf 16980599003)) (node (node (lf 50031738724379) (lf 126455112319016) (lf 50031738724379) (lf 50031738724379)) (lf 1515689) (lf 105181121531399715726917660) (lf 3211535)) (node (node (lf 123705863954589) (lf 14362001475) (lf 123705863954589) (lf 123705863954589)) (lf 11806208975238779502624) (lf 1933541) (lf 3178813))) (node (node (node (lf 9887797112474236461060) (lf 3408241) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 129204227498147) (lf 15906611405) (lf 7449944113)) (node (node (lf 10537312403) (lf 85772107743256) (lf 10537312403) (lf 10537312403)) (lf 1466419) (lf 119311441649815) (lf 16980599005)) (node (node (lf 51129237020685) (lf 138550008840236) (lf 51129237020685) (lf 51129237020685)) (lf 35738222026797) (lf 9298167940976811344028) (lf 3424537)) (node (node (lf 6644129827) (lf 15033172040) (lf 6644129827) (lf 6644129827)) (lf 1613893) (lf 57731273498697) (lf 3227973)))) (node (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 123159530176596) (lf 56628540137507) (lf 56628540137507)) (lf 963883583311200390) (lf 16846250155)) (node (node (lf 1433759) (lf 3539325) (lf 1433759) (lf 1433759)) (lf 129754184654988) (lf 114912791199888) (lf 1728691)) (node (node (lf 118209782161559) (lf 100066027552796) (lf 118209782161559) (lf 118209782161559)) (lf 1507476) (lf 104576584825608357357961242) (lf 2072769)) (node (node (lf 6375596055) (lf 12482895930) (lf 6375596055) (lf 6375596055)) (lf 69823350956079) (lf 9371954918371161129118) (lf 3309863))) (node (node (node (lf 188423) (lf 3211615) (lf 188423) (lf 188423)) (node (lf 57727112241189) (lf 139653278580836) (lf 57727112241189) (lf 57727112241189)) (lf 876623) (lf 68726792429613)) (node (node (lf 1204243) (lf 12214255623) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 51132995624981) (lf 2056315)) (node (node (lf 84122774184073) (lf 100066832859176) (lf 84122774184073) (lf 84122774184073)) (lf 9076626847213796245654) (lf 68725718605853) (lf 3482023)) (node (node (lf 35736342732825) (lf 123158187999296) (lf 35736342732825) (lf 35736342732825)) (lf 105015911309471) (lf 7181492323) (lf 3522861))) (node (node (node (lf 79790579942186610048679940) (lf 3539301) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 32438747504683) (lf 6241787981) (lf 8523735147)) (node (node (lf 1220629) (lf 14362001415) (lf 1220629) (lf 1220629)) (lf 3288670225) (lf 990910679573217476) (lf 17114816699)) (node (node (lf 102815008792731) (lf 102266124582956) (lf 102815008792731) (lf 102815008792731)) (lf 12953526425) (lf 139103053766869) (lf 3326223)) (node (node (lf 123705863938193) (lf 15301640259) (lf 123705863938193) (lf 123705863938193)) (lf 1441187619047604256) (lf 1892455) (lf 3326269))) (node (node (node (lf 112711552966797) (lf 3506545) (lf 112711552966797) (lf 112711552966797)) (lf 1417261) (lf 647239) (lf 1657385143260479536)) (node (node (lf 117108525703317) (lf 102264782405656) (lf 117108525703317) (lf 117108525703317)) (lf 3959840803) (lf 9076770979996205891734) (lf 69827243663455)) (node (node (lf 88521223397525) (lf 12214362166) (lf 88521223397525) (lf 88521223397525)) (lf 68723570860077) (lf 53332690034775) (lf 3195163)) (node (node (lf 97867944738979) (lf 17046683720) (lf 97867944738979) (lf 97867944738979)) (lf 46734143692805) (lf 57731273269289) (lf 3375433)))) (node (node (node (node (lf 872488965) (lf 3490133) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 139652204838996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 57729796874311) (lf 8389501035)) (node (node (lf 1187857) (lf 3441023) (lf 1187857) (lf 1187857)) (lf 4228243499) (lf 5704933395) (lf 2023639)) (node (node (lf 7895918115861830975622) (lf 13087506460) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638307581975) (lf 14832853147) (lf 3187075)) (node (node (lf 12819095707) (lf 123157785346106) (lf 12819095707) (lf 12819095707)) (lf 69823216705591) (lf 53332689952801) (lf 3424553))) (node (node (node (lf 1237127) (lf 3375457) (lf 1237127) (lf 1237127)) (lf 10920940892388331929636) (lf 1695949) (lf 130307900350637)) (node (node (lf 5570256915) (lf 12885426183) (lf 5570256915) (lf 5570256915)) (lf 3288719405) (lf 1531274456545771540) (lf 8389615675)) (node (node (lf 7969714099905612644488) (lf 13087604776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416639129) (lf 68725987057741) (lf 3178761)) (node (node (lf 53330676293661) (lf 139650862661696) (lf 53330676293661) (lf 53330676293661)) (lf 140200551833775) (lf 55531981545509) (lf 3424567))) (node (node (node (lf 83572548509830) (lf 3457383) (lf 83572548509830) (lf 83572548509830)) (lf 58827831894059) (lf 5167947789) (lf 8523735087)) (node (node (lf 15944596496389) (lf 15301640199) (lf 15944596496389) (lf 15944596496389)) (lf 106114751783085) (lf 990910679573102740) (lf 2072701)) (node (node (lf 120409073885339) (lf 11543314476) (lf 120409073885339) (lf 120409073885339)) (lf 94905178124558541550665770) (lf 123709890928797) (lf 3358995)) (node (node (lf 8265006124671624741008) (lf 16912449603) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1597507) (lf 13208364209916567142438) (lf 3408193))) (node (node (node (lf 253969) (lf 3473779) (lf 253969) (lf 253969)) (lf 59926403915789) (lf 1695943) (lf 1007715)) (node (node (lf 1237015) (lf 10201137176) (lf 1237015) (lf 1237015)) (lf 1466531) (lf 14564384981) (lf 1720444884831944766)) (node (node (lf 121506572181645) (lf 13893025846) (lf 121506572181645) (lf 121506572181645)) (lf 68723839311901) (lf 69825498701855) (lf 3391773)) (node (node (lf 55528357437477) (lf 14362992726) (lf 55528357437477) (lf 55528357437477)) (lf 55531042021381) (lf 7047028777) (lf 3490121)))) (node (node (node (node (lf 2483134469) (lf 3424599) (lf 2483134469) (lf 2483134469)) (node (lf 127005875314855) (lf 138552827412566) (lf 127005875314855) (lf 127005875314855)) (lf 12101424440460528091144) (lf 68726792478765)) (node (node (lf 3288473609) (lf 10200743943) (lf 3288473609) (lf 3288473609)) (lf 7449600047) (lf 14698586323) (lf 17114783927)) (node (node (lf 18143619768341) (lf 116558702215196) (lf 18143619768341) (lf 18143619768341)) (lf 1396146124410372118) (lf 14698569883) (lf 3260675)) (node (node (lf 8191210140627843104918) (lf 139650460008506) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216672799) (lf 12986944728738600452128) (lf 3162411))) (node (node (node (lf 13745036271621) (lf 3490145) (lf 13745036271621) (lf 13745036271621)) (lf 97318121824393) (lf 1794255) (lf 130307497500845)) (node (node (lf 12013707411) (lf 1597575) (lf 12013707411) (lf 12013707411)) (lf 35737416605737) (lf 119311307530437) (lf 8255266875)) (node (node (lf 7969822190145161560200) (lf 116559507521576) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12953526441) (lf 51132995575837) (lf 3195149)) (node (node (lf 53330676293649) (lf 1597519) (lf 53330676293649) (lf 53330676293649)) (lf 9371810785588483047582) (lf 13134550210374361710628) (lf 3359035))) (node (node (node (lf 24740957921293) (lf 3391851) (lf 24740957921293) (lf 24740957921293)) (lf 96218878664867) (lf 15906513101) (lf 110621361574202983892762670)) (node (node (lf 10182728842672787832836) (lf 16912449543) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 106114751766673) (lf 12617996332616565440534) (lf 14020088513050138345532)) (node (node (lf 1286173) (lf 117659287601196) (lf 1286173) (lf 1286173)) (lf 1126004372998078634) (lf 139103053717709) (lf 3211543)) (node (node (lf 3422855203) (lf 647240) (lf 3422855203) (lf 3422855203)) (lf 811075) (lf 135255433986214) (lf 3522881))) (node (node (node (lf 647215) (lf 3187075) (lf 647215) (lf 647215)) (lf 90673421238059478307602444) (lf 53331750395977) (lf 811059)) (node (node (lf 30238650343447) (lf 117657945423896) (lf 30238650343447) (lf 30238650343447)) (lf 12282388627) (lf 14564368537) (lf 17114816703)) (node (node (lf 990879889489035404) (lf 125356540198966) (lf 990879889489035404) (lf 990879889489035404)) (lf 1564735) (lf 105785658228184424664121374) (lf 3244321)) (node (node (lf 10773348921001831055364) (lf 15302516836) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 125908377247941) (lf 7449960547) (lf 3244363))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x168a51bc689060d 0xc7251cc4830a72 0xe2c51dc4e10d02 0x174a51ec1070aea) (w 0xc6a108c2110caa 0x8342e98a3f8cfe 0x264c1f684b49483 0x1ab2521c98d1332)) (q (w 0x71c04a4a45868e 0x21fc3d84a47839e 0x1ecc18e47b18e8a 0x2439387249493) (w 0x292e30985c68e4b 0x10d438d887b0ffd 0x33c1864a4d8012 0x29464438810949f))) (q (q (w 0x3dc18e4a538fae 0x1f7e39a87de94ab 0x1c6a52bc86d1095 0x1c76004871b8e3a) (w 0x20438c88810e8d 0x21f43ec4a598012 0x297644987b294b7 0x298618d8a5f8faa)) (q (w 0x92a531c89310a1 0x3c41854a6580aa 0x2212533c2f3066e 0x29ae3eb8a69910e) (w 0x1f5a536c3cb0dba 0x29ac1e54a6f910e 0x29b60de8a6c94e3 0xf2a399c733102d)))) (q (q (q (w 0x13ec4f24817837a 0x204393874e94e7 0xc3a53ac7ed0e9f 0x29e60788a77868a) (w 0xc7a53dc06d051d 0x19fc18f4a7d85d2 0x3cc1864a7f8ba6 0x1d1443f87369503)) (q (w 0xc32541c08100a6 0x21cc3414a8581da 0x2a262a086dc950f 0x1b7443988931105) (w 0x221c3b248738d06 0x2a3624e84e89517 0x1a42547c8930fa9 0x21f440f4a91893e))) (q (q (w 0x177a54ac8971527 0x21f43db4a97843e 0x5254cc8970f6f 0x176c4f54a9b85ee) (w 0x2a7e0d783d0953b 0x2a860ca80c30229 0x1a42551c0f10619 0xbcc1964aa58d92)) (q (w 0x2aa61798306954f 0x2aae42a887d112d 0xd62556c8931121 0x6dc2ce4aaf8282) (w 0x1cd43de4ab18a6a 0x2ace34b86ac8f7b 0x21f442a4ab589f6 0x2246547889090ab))))) (q (q (q (q (w 0x3ac1844a8f8dea 0x2a6c1834ab785f2 0x2ae655688649537 0x219a55dc66f0de6) (w 0x1bf43484abd94d2 0x2afe30385d88dfb 0x20e2560c49d09dd 0x2b164428ac3910e)) (q (w 0x13fc3564ac78b3a 0x20fa565c3491593 0x2b363ee883f9082 0x1342567ca6b07a1) (w 0x18dc2e34ad18aae 0x12fe25f85ca95a7 0xc2a56ac7df07a1 0x66c08b4ad78d12))) (q (q (w 0xc2a56cc32b065e 0x1ff256dc2f30672 0x20421a87471102 0x1ecc449876295bb) (w 0x2b7e1cb86f68f67 0xc1a570c89310c9 0x26ec54d4ae385ee 0x1b143484a9b9186)) (q (w 0x2b9e52e879295cb 0x20da574c2f70619 0x2bb63798aeb955a 0xf22577c8910799) (w 0x218c3c64a8f951e 0x283c3848a168f1b 0x262c45a801495e3 0x212643e88489317)))) (q (q (q (w 0x27cc04a4af38f56 0x271400a4af5919a 0x2bde17a8306938b 0x1e82537ca6f0eed) (w 0x9023d0c75f1102 0x2042120c2db067e 0x2be62d18ac39586 0xbe457dc0e50611)) (q (w 0x1ea644387a895fb 0x22043b74aff8fae 0x13b2580c75f0edf 0x124c25c4b038d3a) (w 0x1cb6396883a960b 0x170a583c49f09a1 0x2bce317827f15e6 0x219c584c887108d))) (q (q (w 0x2c3633a85c31617 0x1eb216cc2d90129 0x2c3e44587ad90da 0x19d4408888710cd) (w 0x1dee39a877a9623 0x64e15181930129 0xcc2589c8411119 0x219c33a4b158d12)) (q (w 0x212c4368814962f 0xe9e1d380949633 0x4f258dc8390b45 0x222a0e9c1d30a02) (w 0x2c3c36d4b1d90da 0x1a5c2094b0f84fe 0x19e436e44138d2a 0x2c8635b86dc963f)))))) (q (q (q (q (q (w 0x2c8e358862f0db5 0x1ab2592c381078d 0x87c12344138826 0x1dde4438776964f) (w 0x104a594c63d0b8d 0x99414444138076 0x2cb634c86ac9657 0x168a428cae110a1)) (q (w 0x2ab44414ae18a66 0x167a598c6f7165f 0x11222cfc50b0a12 0x2c6a599c6c50d8e) (w 0x3cc18547298e52 0x2cd61a383069637 0x25209bc0ef026d 0x15cc37b42d585aa))) (q (q (w 0xe961d283a6966f 0x13421d3c7271005 0xd92393c561093a 0xe5c4db4b3984ca) (w 0x2cf610181ee9677 0xece1d983b50129 0xed6513837512c1 0xd7a59fc3671339)) (q (w 0x1ff421a43ad875a 0x2d06329866c8ffb 0xd821d6c2610759 0x2541d7c14f075e) (w 0x19ec36e43ad875a 0x2d1624884ec9687 0x204a5a3c3970639 0x2d26444881390fa)))) (q (q (q (w 0xe0436e8a6b0799 0x19ec37b4b4b8d6e 0x2d3e35e8356969b 0x2d4621180a10839) (w 0x163a5a9c49309c1 0x16ea5aac1990a3a 0x29025abc5fb0bfe 0x2d661c686530bda)) (q (w 0x198c15782a906bd 0x1ac436d42a98c0e 0x2d76245867496b7 0x220438c4b5f85a2) (w 0x194c2b986f896c3 0x1c5c3fd843496c7 0x2d9630686908ff7 0xf225b3ca5d1105))) (q (q (w 0x127c26a4b69871a 0x2db61ff84ce96d7 0x1f463a588630fa1 0x12321d1c0810746) (w 0x1df440381c3009a 0xa6c04087450e2e 0x1c5e0518237047a 0x56a0efc1df0401)) (q (w 0x206a100c0bd0a2e 0x153c5b5481b9126 0x6f456786da96d7 0x8342f7823896df) (w 0x2a3e33d8a8e96e3 0x2dce2f4820d046d 0x16f45bac6770db5 0x211e423888516ef))))) (q (q (q (q (w 0xc7a5bcc4c50801 0xf225bdc02f0062 0x1adc1c086db14d6 0xe5c59886da96fb) (w 0x83418d4b318d6e 0x17dc242842496ff 0x2e0e52d87669703 0xa3a5c2c8410ed5)) (q (w 0x1c844004b8780de 0x20064158721886a 0x8f25c4c3670791 0x8641954b8b83ea) (w 0x2e3e31d85c6971b 0x4aa5c8c2ad0cc5 0x2e560d88b93809a 0x2c125cbc3ed0979))) (q (q (w 0x19f425c4b9987da 0x14d45cb4b9b8b7e 0x2e7e27d86ac973b 0x170a5d0c1bd0249) (w 0x177a5d1c3ed0be2 0x1b0c34285d91722 0x16a42dd46858d8a 0x2e9658487949723)) (q (w 0x1da2408ca8b1021 0xf2a545c79910da 0x1ffc21a4ba7835e 0x2e9e1b48ba68fff) (w 0x1fca5d4c4850b45 0x109c1e78bab94b6 0xb345d6c485037a 0xe04026870d1452)))) (q (q (q (w 0xd0c4c28909136e 0x1a3418383390692 0x1b0c1f686c9133e 0x2ebc59a894a975f) (w 0x1e5a5d7c6c30d1a 0x2ec61e78a5b94b6 0x1c345144bb3847a 0x2ebe2f88bae976b)) (q (w 0x8345bf8ae70475 0x168a5dbc2e90702 0x2e3c5994bb9959a 0x2ebc51789dd1416) (w 0x3645ca4b338d86 0x2eee23285cc975f 0x1e5a5dec33f060d 0x296c11e479790fa))) (q (q (w 0x1b0c59989ee977f 0x2f0610f832a9667 0x204403887f0e89 0x1cbe39787989787) (w 0x2dfa3ccc06f0519 0x5725e2c7d90f6e 0xf9c21141998332 0x101c2d485d0978f)) (q (w 0x2f2e1a183069793 0x1db23a3c7470101 0x21f43b347358e6a 0x1db631086da8ecf) (w 0x212a3b5cb130ed5 0x2c4e36c884b963a 0x168a58ec4cb0b95 0x212c2dd4bcd8362))))))) (q (q (q (q (q (q (w 0xb4c3d88080979f 0x1ec620385d485a7 0x2b625e8c1030639 0x2af433a4bd38432) (w 0x8ea5ebc6db17ab 0x2d2425b4bd98406 0x2f7630985cc97b7 0x2df25c8c3ed1721)) (q (w 0x3ec52c4b7d86d6 0x19e425b4bdf81fe 0x2f8e52f8bd097c3 0xf1e1c082e9078e) (w 0x29325f2c533096d 0x29322d8c5af0b62 0x17542e8820f0c9a 0x83e2f583ef0b62))) (q (q (w 0xfb425c8b190b75 0x2fa641d85a297cf 0x2fae185868f09a5 0x134c5f6c68f0619) (w 0x2f945a486dc97df 0x2fce243842497e3 0x16f2423c887108d 0x16a42f48b73174a)) (q (w 0x4a45c183d096e7 0x2a9e19c8aa697eb 0xf2a5fbc2f50619 0x10d25fccbd114be) (w 0xcfc18748039006 0x2ff629d86dc97f7 0x1a543564bff8d6e 0x300e53187929803)))) (q (q (q (w 0x13b2602ca631105 0x1ca44424c0789f2 0xd1c1874729890a 0x13c4251858e910b) (w 0x1cb440f4c0989de 0x137440d87ee8e5b 0x207e2f58407083a 0x1cea605c69b0d21)) (q (w 0x21ec3f3473b90f6 0x21fc38a80088fcf 0x303635886f68e2b 0x303e24c856f09b9) (w 0xa1a608c26503dd 0x15b42764c1384ca 0x22d404a4c1581ee 0x306607b84ec982f))) (q (q (w 0x159e2b5843b0acd 0x138a2b5c4850ce9 0x19e425a4c1b8926 0xb6260fc6dd183b) (w 0xea404a42d985c2 0x12c42df42e18756 0xf9c2e443a98cfa 0x267c2b989948757)) (q (w 0x192c2f044b1932e 0xd8c346835c9843 0xd8e431874a86bb 0x1b723a5c7d10101) (w 0x1a1c27847d18d62 0x194c2eb44eb89d6 0x224c52444f1841a 0x1d1443f877c8d0f))))) (q (q (q (q (w 0x70604081c11493 0x308e2cd841509b9 0x922524ca490101 0xea425a4c258406) (w 0x15ec2bc8adc984f 0x15ee134835e8af3 0x1b7260bc991182d 0xc12d4bdb97b6)) (q (w 0x15b427440038296 0x10d41d387a49853 0x23c1dc43a784b6 0x1c6c3b843b98776) (w 0x7ba1ddc14b0012 0x1b441af443584ce 0x1dc6132835e8e37 0x64a3d2c893150d))) (q (q (w 0x224c3df4193815a 0x1f163f087c48f7f 0xa22543c56d0e09 0x1c640044c2b84ce) (w 0x30b60a0817a8e33 0x1d7a1d0c74b0741 0x2023a5c00916c2 0x40c270436386c6)) (q (w 0x16a42e94b618926 0x2a82618c653185f 0x11e45aa4aa1806e 0x8060b9820096ab) (w 0x104208cc0370231 0xf8c207441187c6 0x198e23d8662881f 0x12a2201c3e10805)))) (q (q (q (w 0x11e42c744a987ca 0x89601c82248b1f 0x452113c039044d 0xdc08d4115806e) (w 0x45e01b81168237 0x15a23ac475091d 0xd402c4057806a 0x10061f0840080b3)) (q (w 0x422247c699154d 0xbc0854109805e 0x160623885808217 0x1022246c46d0919) (w 0xcc20544098066 0x1036019840c8817 0x142027c02d009d 0xb40294051805a))) (q (q (w 0xfe61ec83f880a7 0x15fa1fec3d907f9 0x11c42be457f88e2 0x160e23885828afb) (w 0xfea32fc4730cbd 0xc410a43fb87b2 0x84e0188212842b 0x74a10bc031042d)) (q (w 0xba45a341d3869e 0x2d1e1f08b78954f 0x104a5bcc697180d 0xb4541441387c6) (w 0xaa623d82a89507 0xeb22d8c3df0b61 0xdac5a543ad85f6 0x2f7e0178bde9697)))))) (q (q (q (q (q (w 0x83a38bc46d0e2d 0x1c7c004420f87d2 0x2639180088e3f 0xa2391c7310051) (w 0x1d2404040298e56 0x1cc63a280808e57 0x29a040c74d0101 0x1d4c05347458eaa)) (q (w 0x29e3a880a68e93 0x2e23a6c75b0171 0x1d5c05c47518eb2 0x7a63c281e88173) (w 0x143a22ec80508b9 0x209c28747539052 0x1d5642f86048a1f 0x1a0a302c85d0c09))) (q (q (w 0x21e4341475790ea 0x1a0e43b86828eb3 0x7a205cc8930171 0x224c28741e99126) (w 0x181644986048a1f 0x215a3adc86d0fe9 0x21b4435478590da 0x1d2643687488feb)) (q (w 0x208a3fbc8410fed 0x210439148059082 0x1d1642087448e47 0x1d4a3a6c8410e99) (w 0x221c3e047539082 0x1d5644387548f83 0x1fca3abc8870ead 0x21f401447f390fa)))) (q (q (q (w 0x1d4643e87508053 0x1e723d7c7e10f5d 0x21fc416479d8fc2 0x1e7e43f879e8fc3) (w 0x1cfa398c87f0e61 0x22043ae473f9102 0x1f2644087c88ebb 0x1c623f2c8810fc9)) (q (w 0x22043fe47199102 0x1fae43d87ea8ffb 0x1e2a3c3c87b0f0d 0x218c38f478b90f6) (w 0x2641980088e3f 0x1d0a040c8330101 0x1f4c3ba47438fa6 0x1e0e3e987828eeb))) (q (q (w 0x1f3a3c8c7d30f21 0xf8400a47cf8fa6 0x10e621c801487c3 0x521f2c3e50029) (w 0xf5c00a4445888a 0xf8e1f1801487af 0x52221c4430029 0x26fc00a47d39176)) (q (w 0x209e4e080149047 0x52414c9bb0029 0x24dc00a482d92aa 0x21064ee80149067) (w 0x5242bc9d10029 0x275400a485d922e 0x218e4e4801490bf 0x52435c9a30029))))) (q (q (q (q (w 0x23d400a486d92e2 0x21de4ec801490eb 0x112200ac9cd0029 0x4c22440118022) (w 0x112645f84488027 0x102a204c3db0811 0xf6c206440b87b6 0x10262378408881b)) (q (w 0x1032205c46f0815 0x2324413440d88de 0x104623b8410904f 0xf5a207c477081d) (w 0xec1f143d7917a 0x1f4e01587d287c7 0x1122411c8c71045 0x230c41444499192))) (q (q (w 0x20b6456882c9053 0x2102419c8a91065 0x236442b484191ca 0x2176452885c90af) (w 0x218a42fc8dd10bd 0x23344e2486391a2 0x21ae45c886a90f3 0x21d2436c8b110d9)) (q (w 0x238443b48759142 0x5646a801490ef 0x2a5a209c4770825 0x60c38b487b8d46) (w 0x21f6008886a8e2f 0x98413288270129 0x22061f084d490ff 0x110a443c5731819)))) (q (q (q (w 0xc0c1b2415982b2 0x566369844302b2 0x564449c30106c9 0xd720acc5170da6) (w 0x145e1d28095029e 0x145a452c6211289 0xd7a16bc2d705be 0xec617d83b10d9e)) (q (w 0x145e18183010885 0x13ac27686a10821 0x99438d80129177 0x23363a78834917f) (w 0x23d615e861715b9 0x30e0ca80c30235 0x46e49d893514b1 0x245e34d86610bb1))) (q (q (w 0x24de02f84890e89 0xba44aac2090635 0x24dc06b8bde92e3 0x270c026812b0252) (w 0x7c411a493793e2 0x278c0268937040a 0x29743b3879712e2 0xafc3ea87d90fba)) (q (w 0x24de1c08ba7035e 0x23f449b870f1355 0x24de4ae891f127e 0x25e24d1c1f70479) (w 0x24de4c98a15126e 0x14d44ddc1b71751 0x1f7441f870d1202 0x23dc15f83810792)))))))) (q (q (q (q (q (q (q (w 0xc6a4dfc8eb11de 0x25c41748bdf040a 0x11c4dc89df131a 0x4940958041009a) (w 0x1f543ec8a5d0ece 0x2e0c09549c18796 0x263415f804d07a2 0x27064e08381129e)) (q (w 0x241a4e2c0d9035e 0x200a4dfc9c5137e 0x19e435f84b70a7e 0x93c1aa83570a1a) (w 0x364174872517be 0x2ccc348435581f6 0x20cc5a782f9094a 0x1a5c1aa81d904a6))) (q (q (w 0x4ac4a080430092 0x29443b38bd1024a 0x1f5c3ec8a5d0f7e 0x2e9c06c81af0faa) (w 0x23a44a482e90702 0x24ec45389351272 0xd564df892d1262 0x14361b48373129d)) (q (w 0x118c200435586aa 0x249429fc5cb0b8e 0x1e5c2fb823d03ee 0xe0402683c90fb2) (w 0x242c48c82bf06ce 0xd54486891111ce 0x1a5434b8a1c86ab 0x24341b389108d7f)))) (q (q (q (w 0xb1c33a450d8a1a 0x27260268972937f 0x1f643b380d90256 0x243c15f81af07a2) (w 0xd544a6892f11da 0x10321aac9370a1a 0x8e24e6c46f14ea 0x8ea4e8c20503e2)) (q (w 0xfbc5ef82090566 0x109421383db08de 0x1343c987ef13a2 0x27463cb88688567) (w 0xb0c33a49d58cea 0x27763b38be893b3 0x6c45ca8be9890a 0x26944d78c078a6a))) (q (q (w 0x30ce06c870f0e1a 0x26d43888c07144d 0x301e06c8c3313da 0x30d64c3870f1339) (w 0x244c61bc70f1251 0x8145ef4c07980e 0x30ee1278a589873 0x241c61ec70f11e1)) (q (w 0x24cc3878948987f 0x1c3c38689ae9883 0x30fc6038c409887 0xeea1aac93706aa) (w 0xe4c4b843bb8a16 0x24de1048c388727 0x2e02603c70f12a1 0x30fe2028c39809a))))) (q (q (q (q (w 0x3dc2b684eb13c6 0x285c35e8aa70dee 0x28343868707141e 0x297455687f317a2) (w 0xe045d387d50fb2 0x23f450a891f05d2 0x15b45a24c419326 0x2e842ce84b701ee)) (q (w 0x3644f289e70a6a 0x24dc18d4b45835e 0x311e4e589f9188b 0x12f423683d91889) (w 0x11c62385350b46 0x36409581250082 0x29443868b44988f 0x1afc3ee883f0fae))) (q (q (w 0x1f5452e8bd116fe 0x1f643b38b9305d2 0x3640d78381174e 0x1f643b38b9313da) (w 0xe0406c81af174e 0x4c008885c968b 0x30fe61f89189893 0x248407b856d09d6)) (q (w 0x1fcc5e88aa70dee 0x1f543ec8a5d155a 0x6f435e82cd079e 0x1c3438389231256) (w 0xba41c08b451252 0x4c008898a968b 0x1d9c5ca898c9897 0xe3416683cf0fb2)))) (q (q (q (w 0x1c343838997133e 0x24444ce80d9035e 0x1e840844b45968a 0x50c300825b0ae6) (w 0x1bdc1048205028a 0xc6c1ac83570dea 0x29743df8aad154e 0x1af41668b690faa)) (q (w 0x1c3438389011212 0x239c174838106d2 0x9bc5a2890711de 0x51c1d347a19882) (w 0x1bd414c8601040a 0x1af45a7831b06b2 0x20fc5078a171472 0x1c1c52e87bf155a))) (q (q (w 0x2e9c3ea87dd0e1a 0xba41c08369035e 0x270c4f88a15123e 0x311a5a2c26f1326) (w 0x29745288767107e 0x1f543eb87d90fba 0xe0417481af174e 0x33c5c989189883)) (q (w 0xbe43ec83090ece 0x6f4166885d079e 0x1c34620892315c6 0xc1a620c3810d56) (w 0x2b8c4c58c4d85f2 0x310662086ab189f 0x1f643b38b9313d9 0x6bc1c083cb18a3)))))) (q (q (q (q (q (w 0x24a44ce80d906d2 0x29625a2cb451882 0x8140a1809b0042 0x5b425e85a30412) (w 0x20fc067831b06b2 0x29743df877714a2 0x1f543eb87dd0612 0xb345b480af05f2)) (q (w 0x21d429a81b70d7a 0x1c1c57189011212 0xe041b486ab0e1a 0x227c47c88e705d2) (w 0x241c47788fd11e6 0x2a9a057c7a1168a 0x1e861cb82e9188a 0x6c429a8be9175d))) (q (q (w 0xd561888354968b 0x5e25c4c2bf1711 0x1f5406787bf155e 0x6f435e83c91382) (w 0x283c50b82bf06ce 0x27061c082e912ba 0xf241ac87c10fad 0x1a42557c2bf06ce)) (q (w 0xb341e74baf85ee 0x2584620c1bd17d3 0x122c2be4c459712 0x20bc02381b90e92) (w 0x16c3b9876f06c6 0x504285817b0296 0x1af40af82bf155e 0x12cc2d14c5388e6)))) (q (q (q (w 0x2e4c62ac4270967 0x315e02685f7090a 0x1d9c3f9883f131a 0x31661e787d90fba) (w 0x2d40a58b010211 0x2abc0c785730ae2 0x242435e8aa70dee 0x2ab438689010e0e)) (q (w 0x176a580c7d514ba 0x317637a8c5b8c96 0x314a62fc7d5155a 0x1bd437b80fb01fe) (w 0x2f4435e8aa716f6 0x25c61c0897105d2 0x6f4629cc5713dd 0x315a630ca171452))) (q (q (w 0x27044b08c63837a 0x20fc630897112ae 0x297455687670fe6 0x1f543ec87db0fba) (w 0xe043868707188a 0x23ac5808b8892e3 0x57c174838112e2 0x265c0de8c5892e3)) (q (w 0x267a4e0c2bf0e1a 0x27041c68b018e0e 0x25c44a7899311de 0x20fc62b435586aa) (w 0x1e8c12d49718fe6 0x2bc1aa49c18012 0x15b420284ea815f 0x2ab43f986f71702))))) (q (q (q (q (w 0x278c3ea87d9009a 0x28340de82cd079e 0x176c5124c45941e 0xf92632c6bf0e1a) (w 0xec25184a50026 0x2b72633c4eb09da 0x19d45af8c698906 0x319c4e38a1b0be6)) (q (w 0x190431e82cd0c9e 0x11cc35f86130c72 0x13b42ed8a1c98d7 0x15c463586eb0d16) (w 0x1bdc325856d18ca 0x1f6c55687f50dea 0x15f2632c6bf0faa 0x294437b84bd0a0e))) (q (q (w 0x108c3f787f1155a 0xd8c4e683ef1062 0x31ae0dc811f0f42 0x279c1e7804d0bee) (w 0x2f444e589f9059a 0x3fc5bd86bd16fe 0xe0418d8209154e 0x1d6c2114c6d85d2)) (q (w 0x31be09583ef0ed2 0x31146328c4118d9 0x3dc07f82030412 0x1af4553831b16f6) (w 0xba45bf8bd10e1a 0x20fc6294b7b8702 0x1f643ee87670fe6 0x31160de82cd079e)))) (q (q (q (w 0x2dec50b8c539452 0x2dee383870d0702 0x12f2632cc41141d 0x13409185f307f6) (w 0x8140ee8235046e 0x142c1ad825b0002 0x31b6174842b0a0e 0x17dc1f48481084d)) (q (w 0x40c271840b009a 0x31b42be88030926 0x1f8c3d188310fda 0x1cc404083630e9e) (w 0x193c1e781a70372 0x272c16686570ca6 0x11cc35e838111a6 0x2cc07d812498e3))) (q (q (w 0x2a8427640b38296 0x31ce07384a502f2 0x1bd437b8c4118e1 0x28a2638c3810d7a) (w 0x225c6328c711882 0x1cbc3ad88050faa 0x29743db87c114a2 0xe043da87b90f76)) (q (w 0x13ac07b8aa698cb 0x27dc23c84771416 0x9bc6328bd116f6 0x1c1c386838105d2) (w 0xbe4073830896f7 0x31c6571887918cb 0x2b8c63acc650029 0x192c62b8a9c98ef))))))) (q (q (q (q (q (q (w 0x1d9c3f9883f0dea 0x1f543ec87dd155a 0x318435e831b0406 0x1d9c63882e916fe) (w 0x1f7441f87d90fe6 0x6f41c082cd079e 0xf3c3ea8a5d18ee 0x1a9c63b81bd059a)) (q (w 0x1c341c08b7b0d56 0x317448446a78e0e 0x19d254ec6950e0e 0x17dc242825b0bfa) (w 0x42405a88f706b6 0x1141f7842696f7 0x137420585f7090a 0x124c08285730e3a))) (q (q (w 0x1e8c3b087ed16f6 0x2041b1874f0e56 0x1fd41e781bf0356 0x1f7c3e287f7100a) (w 0x2a7444e889b1132 0x24141018209040a 0x9bc5bf8aa70636 0x227c479838105d2)) (q (w 0x1af4386890111f2 0x2a7616687071212 0x33c25e83e911ed 0x18e43084b7b82f2) (w 0x13b4633824d0d16 0x2dec0a08aa106b6 0x200c47f86bf0896 0x15cc2b885950e9e)))) (q (q (q (w 0x195c329864f0ada 0x1bdc0df81ab0c96 0x1f5444b83cf0dea 0x29743db87c114a2) (w 0xba41888a9d0f6a 0x23e444f88f30702 0x1af4386890111f6 0x2a7616687071212)) (q (w 0x1aac5718c6510e9 0x1a9e35388fd153a 0x6f41c682cd18b1 0x1c343838997133e) (w 0x2bc353899311de 0x31cc43b40af86aa 0xd6c300825b03b2 0xd8c3d187730166))) (q (q (w 0xb2c15c86970102 0x15dc2b883cf143e 0x237c18881bd0ae6 0x57c1748907140a) (w 0x1eec5c287b50f82 0x15b437a8a5d0faa 0x225c1c086bd0dee 0xfa421343558f6e)) (q (w 0x138c205804d0bee 0x15f440184930206 0x1e8c41887ed18da 0x2041b1874f0fc6) (w 0xf3c0d381b90e62 0xb3432b86530c9e 0xd5451385a708fa 0x1af437a86f70ada))))) (q (q (q (q (w 0x241c50289d711be 0x1ed452887c10702 0x20143dc875b0e5e 0x225c52e87d50f76) (w 0x310451343558f6e 0x1f541aa8a350e12 0xd561c0890714ba 0x31ba353c75b0ed1)) (q (w 0x8c43d089cd01b6 0x3fc5bf8bd10596 0xe0418d8209154e 0xf3a118c04d05d2) (w 0x1afc0de823118be 0x80c35e8b7f17a2 0x8c617483810636 0x3fc35e838118d5))) (q (q (w 0x2fb42764a9d809a 0x1bdc5c9856d019e 0x1f543ec8aad0ece 0xb342fb8a9d079e) (w 0x3dc10489ed0462 0x237c35e8aa70636 0x1afc50f8a0513ae 0xba45bf8a3117a2)) (q (w 0x315c4f642318702 0x1d9c3f9883f153b 0xb341e787d90fba 0x1c245138b7b837a) (w 0xd541188a3518b3 0x8c61378381120e 0xc2406482f710ed 0x2b8c43b40c982f2)))) (q (q (q (w 0x1aac06480e706ab 0x31445d340c98462 0x32449481af01b2 0x28b2064c381120e) (w 0x8c61f383ed0b96 0x13416685f71759 0x3260648a1498a3 0x1d9c50a81bd1539)) (q (w 0x1f7441f87d90fe6 0x20d254ec3811712 0x142c0a5857d0eea 0x2abc37b80fb01fe) (w 0x1c2451a86bd154e 0x2f445568a9d144e 0xba45c487d514ba 0x20d60af89070702))) (q (q (w 0xd9c41a89c51251 0x241c4ce80c912ce 0xc3a057c0af142a 0x2a6437a40c9819e) (w 0x20d610486570636 0x6ec1be87c90e8d 0x168a3e4c1b10352 0xd8c390848b0a62)) (q (w 0x1bd42bb85710c9e 0x1edc41f88970dee 0x1a9c5c049c58f76 0x36c4d286a78256) (w 0x3ec102871d0082 0x2dfc553831b081a 0x1f343f589c517a2 0x269c4d088b70f96)))))) (q (q (q (q (q (w 0x1f2e17486bd106a 0x1f243e58c3306f9 0x20d462189a7116e 0x1c3c38389b70d7a) (w 0x180400147c985d2 0x2d3c37b86f50a16 0x1edc3e0889706b2 0x52a001c6bd0f6a)) (q (w 0x2ab41ac86f70a16 0x26945c087ef0f7e 0x2a9c20680fb0242 0x1fb40018bd116fe) (w 0x2043a787730f46 0x6c40d481bb06c6 0x1af441a89a7116e 0x142c05947cb85d2))) (q (q (w 0x1dcc1ac86f70316 0x27143e08b85112e 0xba43da87bb0f6e 0x36c35340b38d7a) (w 0x2a9c07f87a1139a 0x16c61646a7809a 0x1da43df874906b2 0x1f0405349c58ec6)) (q (w 0x5fc0a0805b06b2 0x27145c980cf02f2 0x13424286a7059e 0x2cc5e88b7f134a) (w 0x269c4d088b71226 0x30cc17486bd106a 0x1c1c4db87c90f96 0x21f202dc70f1886)))) (q (q (q (w 0x18e4053c9a90026 0x16c4d540b38c82 0x2cea02dc26f0e1e 0x16c3e4c70f0e0e) (w 0x1f2e2fb89a480b7 0x193c401862b0cea 0x1bdc37a85710b2e 0x1ee43db87f5112e)) (q (w 0x21f616189a71342 0x2e0411e879d0ff1 0x4840fa89a50bee 0x2dfc55387a1139a) (w 0x6ec3a7887d17a2 0x269c4d088b70352 0xba435e88350586 0x20fc62b89a490fb))) (q (q (w 0x1ee43dd875b170a 0x36c3278a4c938b 0x2e4c37a85270a62 0x20f43b488990b46) (w 0x9dc33a4a9d890a 0x1cbc3fa8749047a 0x17dc24286a7153a 0x3ec10289a5009a)) (q (w 0x2f445bf8aa70636 0x1af441a887d138a 0x269c4a889b70586 0x1c1c4d588b71342) (w 0x16c174870f1886 0x1c3c38389b680b7 0x16e3e4805a84ef 0x311a353c497096d))))) (q (q (q (q (w 0x9fa3e4c5910362 0x2e2160c2c100be 0x30f205cc49701f6 0x1a4202dc0af00b6) (w 0x122c56e487d8946 0x225c37a864f0aee 0x16742d187b70ae2 0x203c41b87c91472)) (q (w 0x14d40d888350ec6 0x1342fb823c8f93 0xfd4014845c938b 0x200c241853100ca) (w 0x3fc3d0874f0082 0x1745264065954e 0x4ac3b4874900c2 0xb0c02381bb0916))) (q (q (w 0x1e840fa806480bb 0x18655380fb00ba 0x19602381bb0255 0x11762b8857715b9) (w 0x96c3a4c14b06b5 0x2041b187a30ee6 0x2bc02d8c3484b7 0x1dcc1be800280b7)) (q (w 0x2041b187c70f46 0x19437b85770e62 0x1edc5c287c9112e 0x1af441a87bb14ba) (w 0x12f2001c2e9072e 0x294454e86f70b2a 0x1fbc3f8875b155a 0x8c42fb8485084e)))) (q (q (q (w 0x3ec10289ed009a 0x237c0018aa70636 0x1af41748a0513ae 0x289c3858a35072e) (w 0x27b2001c9b50e22 0x18ac24186750bee 0x1bdc37a864f08ba 0x1fd45c2889700ca)) (q (w 0x237c3dc87bb0f6e 0x8c61618a0513ae 0xace3b180650565 0x18402e862b08b9) (w 0x1bdc37a85710c9e 0x17dc24282b3155a 0xc6c07d820513da 0x237c0018231154e))) (q (q (w 0x1c445138a0513ae 0x28d41cb86bd106a 0x3244da82e90e16 0x225a001c9b50686) (w 0x16a42ea405d8fe6 0x21a2064c20d00c3 0x17a403042318fe6 0x1f843be4061841a)) (q (w 0x11c0c281c50afe 0x49c0928b610a0e 0x29445c28805096e 0x40c24987b50f76) (w 0x241c001899c838b 0xe057805b142a 0x107202dc6530de9 0x17142ec83e7080a))))))))) (q (q (q (q (q (q (q (q (w 0x19d433986130c96 0x2aa2057c75b0fea 0x193c3fe42b38672 0x18ae19c830686fb) (w 0x16a3bec2b311d9 0xe1c3e3c3c91122 0x192c33747c98d7a 0x14c44014a9d8c26)) (q (w 0x12145864aaf8a4e 0x1372586c2c30c4a 0x198a616c6f3152a 0x30ce2ec85df055a) (w 0x25ca61acb3712f5 0x1d9c3f9883f18ae 0xe1c1e787d90fba 0x1c344be8985037a))) (q (q (w 0x318a61ec2cd0e0e 0x20fc3ec87f30ece 0x1af402d4c478fba 0x318600780f498bf) (w 0x2cda631c3390d59 0xacc61e4c6b8d7a 0x1344d24c3d8efa 0x31be41f886e98db)) (q (w 0x44e089858f09d1 0x25b2638cb0b0cdd 0xc61e8c738566 0x1cd44b84c3d8e1e) (w 0x19cc438886910de 0x294425e4971890a 0x31e640d876298ef 0x31ee2498ba109c2)))) (q (q (q (w 0x30f463ec2b312d5 0x311c1e74c3d8006 0x21b263fc2cd037a 0x32064bb80130022) (w 0x320e0de81af1245 0x246457180e71051 0x66c05d8116990b 0x49a643c32b065e)) (q (w 0xc2c19780cf01ee 0x3226179823b0406 0x2cda645c1f70b79 0x2e5a646c6bd070e) (w 0x1fc2647c76514a2 0x8ac1e84c919612 0xe3c1c8872a8457 0x1f5455686f89927))) (q (q (w 0x325e32585d8992b 0x44c2774c99880a 0x326e07e871c8227 0x3276017802d024d) (w 0x327e34986991309 0x278c02685f71911 0xf3c3ec87670f2e 0x285c0de8387059a)) (q (w 0x1c3438389ab141e 0x264c19c86990e1e 0xe1c5d34ca191fa 0x30f465089789947) (w 0x18d43754c3d8006 0x2ae43374ca18d8a 0x23c04282e4994b 0x17b43298aba811f))))) (q (q (q (q (w 0xcce19983069577 0x19ba653c39b0ded 0x1be2654c64f0c2a 0x16f22cbc6730b2e) (w 0x1be2655c6150b56 0x1bca656c5a10cd2 0x1e2c10b4caf8ca6 0x32ce2fb856a9963)) (q (w 0xf4265acc6f0ce5 0x311e16681bd188e 0xc61e82b31305 0x30f61c38c5e8007) (w 0x52c10a878d0ee5 0x3fc14e81e10a16 0x30f437b86f501f6 0x2a9c18d8b4f06b2))) (q (q (w 0x1f5452e87bf155a 0x1af41c082e90796 0x40c2b98c7a8f1b 0xc1c17c883298f7) (w 0x26c22e4cb795c6 0x28e42d1829d0c02 0x2d3c37b86f502da 0x2ab43bb883f0636)) (q (w 0x1f5c3ee8a5d0f7e 0x36429a8ba70faa 0x6f41c082e906d2 0x80c6104cb98d7a) (w 0x2a9c3d98ba09843 0x80c62d89469743 0x2ab418d8c3d0dea 0xba425c880f14ba)))) (q (q (q (w 0x1bda65dc6bd0702 0x10142b6841d00ba 0x32ec24884ef09da 0x24e424283ed0be2) (w 0x31ec5d0894101ee 0x17647486bd0702 0x20cc63dc2f90619 0x33c02e4cbb95d2)) (q (w 0x24b459489451976 0x32dc1b386a90d56 0x252c0de8cb90f1a 0x1c3438389331286) (w 0x24d4453893b0e1e 0x2524159892f11d2 0xe0018931127e 0x32ac2e183f30ff9))) (q (q (w 0xe6432b86f480bb 0x120c1be4cb98d7a 0x1e921bec6750cde 0x32f60f985ad0752) (w 0x329e35e8577194d 0x32fe1ee83df0f49 0x330623984710de5 0x330e0c181850ded)) (q (w 0x143a3a5c74b0215 0x331624a85270ae2 0x331e24a8507096d 0x33260d3818f0249) (w 0x332e16581b9079d 0x333615c83830791 0x333e1ee83d90971 0x151a199c2f30665)))))) (q (q (q (q (q (w 0x12e22a3c7211056 0x166a229c4b708a6 0x1ff2415c4830a62 0x11c42d04cd188a6) (w 0xf943484cd388da 0x113c22684bc99ab 0x11b42398672889f 0x2ba463d884099af)) (q (w 0xbc016812899b3 0x3376293859c99b7 0x32fe65f82e912dd 0x1ffa66fc3871711) (w 0x1c6438e87470ca2 0x338e073887499c3 0x339611b801b0475 0x331c25b84530a8d))) (q (q (w 0x339e5c380128a8f 0x33a61b481b70795 0x19d41be848b0e8d 0x11c0dc812a86fb) (w 0x33b60f985bc99d7 0x33be1cf839d0e8d 0x33c616182cd12a1 0x29a679c5c71361)) (q (w 0x21da67ac6c50d8e 0x33de50380130022 0xa745e1cbc30919 0x1ff267cc66f0cea) (w 0x176655805d0c46 0x27b21cac3950639 0x85c11d4cfb809a 0x33ec0944cfd808e)))) (q (q (q (w 0x8f40ed823a99f7 0x1040fc823c99ff 0x340e0dc872a9a03 0x341618d89370639) (w 0x341e0f88205046d 0x1c745c5c0411715 0xb1c4964d099a0e 0x22ac4a98adc9a17)) (q (w 0x333c56e495992b2 0x97c0f74c9d993a 0x33b62d68cec9a1b 0x814687c3970635) (w 0xb9c1864d1185de 0xf741ec84b49a27 0x345e17c886c9a2b 0x346623684710b35))) (q (q (w 0x346e29e86270db1 0x34763d281e706b5 0x347e49180e70029 0x15120c3c18706b1) (w 0x6e41e845459002 0x31ec00a48018596 0xbe417b88409a43 0x34961748b7e9a47)) (q (w 0x21d2693c2f910e9 0x34a618682f905ee 0x29441fb81f91735 0xbdc4c54d2b9612) (w 0xe3c1e4498b85f2 0x6f41e84d2d8572 0x8ea698c2bf1a5f 0x245456e4d33862e))))) (q (q (q (q (w 0x16b438e4d359146 0x3fc1ca4d378ffe 0x18043a4439585d2 0x34e62d585ba8e93) (w 0x34ee35b83711511 0xbc617884970ead 0x240a69ec0e710f1 0x10342124d3f8b8e)) (q (w 0x350e2d58c8a9a83 0x29ea6a2c4050849 0x15f437b42df85be 0x29ee1f385ca8afb) (w 0x351e49380e710bd 0x352644488130969 0x352e5348a4b0db5 0x353644488130979))) (q (q (w 0x1a426a7c1471989 0x2dba6a8c4a705f2 0x354e35b836b059a 0x6f41668acf0db9) (w 0x317a6aac6b706d6 0xba41cb8b7f1532 0x29b62998a6c9aaf 0x19f418780cf0971)) (q (w 0x356640988490b76 0x109c6adc7f31111 0x357629984850db2 0xba46358a9917a1) (w 0x47c2ce4d5f872e 0x124c2b98be509c2 0xfb46ae4d618a66 0x357631085f3009a)))) (q (q (q (w 0x2b826b1c5331aa9 0x5aa6b2c4850362 0x1e920d1c1430346 0x6ec57045ff8bfe) (w 0x2b146b24ae18916 0xb3454f4d659a76 0x359e179830a953f 0x35362998d4d0db1)) (q (w 0x318a6b4c0e70619 0x31944164c638d32 0x2bb42cd4d6b921a 0x35b655c867295db) (w 0x2f5a6b7c8050f75 0x1b726b8c6290586 0x352624a852d1a92 0x35ce06c81af1725))) (q (q (w 0x17f40a587751005 0xd6405a835706b2 0x16ec33e84b48bfb 0x35de1f685f51aeb) (w 0x177c2ec82ad0449 0x18bc6454d798d2a 0x32f40fc87249917 0x1a0424b83a91006)) (q (w 0x352425a862d0c36 0xfb42fa8b971aee 0x222442488131106 0x2b6a1d4c5330dba) (w 0x1bca65ec12b019e 0x206c55684dd1932 0x354e3108d529933 0x35de36d8abd0cd9))))))) (q (q (q (q (q (q (w 0x1b6a6bdc5730de5 0x18bc6beca571116 0x12145884d7f9916 0x36063b3883a9623) (w 0x2d6c6c1cabd0cdd 0x1bcc55c866c9b0b 0x16ec64884269b0f 0x18846ae83ed0cee)) (q (w 0x313a648c485009a 0x2b3c3714d5d8686 0x1acc35a8802959f 0x1a0426e4d898db2) (w 0x21643de880516fe 0x362e10685d510b6 0x19f45bf8d6f09b9 0x362e2f78d8b0cfe))) (q (q (w 0x363617582ed0e31 0x7dc161862516e5 0x40407e8a5896e7 0xbf417f83e09b1f) (w 0x126424d8a4c9b23 0x350e30e8d428937 0x4aa6c9c67b0de9 0x1ee26cac04101ae)) (q (w 0x64408a4d978f0a 0x82c53a84089b33 0x1d1a204c5d30ba2 0x5b40c480690e7e) (w 0x1e143ed418982d6 0x8341c683cf0ba6 0x2f446b78b6094eb 0xc0c0a983609adf)))) (q (q (q (w 0x1dc618087709b37 0x170a6cecd9b10ee 0xfb42fa8b971632 0x367e1a38af69633) (w 0x368634b84f71519 0x1b6a6d1ca5d0635 0xb1c31483cd14d6 0x369e3fa87da9b4b)) (q (w 0x313a6d4c3cd0cea 0x6ac1e54dab86d6 0x260a6d7c38b1b5b 0x13426d8c96b0d6e) (w 0x2efc1e84db38d1e 0x3dc2b688ba977f 0x8342ef899a9b6b 0x298c2ea4db78406))) (q (q (w 0xbe417b83e09b73 0x36f61858beb1b77 0x312a55fcabf0b8d 0x36fe4c886350c76) (w 0x100a6e0c43b0805 0x27126e1c4d108c2 0x1d6c41e4dc5859a 0x372619c896a9b8f)) (q (w 0x31be2d18c6f0ce9 0x13411e8a8b0251 0x194c5804dcb8bea 0x17b416681bd12e2) (w 0x373640288589603 0x17b4166865314e9 0x373e29f899894eb 0x4926c5c4071b15))))) (q (q (q (q (w 0xcd45e94dd18362 0x12743484bd385ee 0xf3c37885a09ba7 0x1fd43ec883b0ce6) (w 0x17dc09587690ece 0x6f4166804d090a 0x12140db8c6e9bab 0x2f145b44c6f8a6a)) (q (w 0x290a6ebc2cd071a 0x23ba6ecc4930956 0x20440924ddb8692 0x2712408c1af096e) (w 0x377e4278ddd8f3a 0x26326f0c4ab0a7d 0x13fc4774de3880e 0x35ea6f3c9931bcb))) (q (q (w 0x201444b84dd0cf2 0x37a62e8885910aa 0x16fc211822d0ba9 0x2084584875b0f0a) (w 0x194c5764deb903a 0x37be42885d09bdb 0x12da6f8c1bd079d 0x18943374df394a2)) (q (w 0x12142fb86729beb 0x37e656683ce9bef 0x37aa6f7cdef0ce5 0x34126f5c5e70b52) (w 0x22446f84dfb8d02 0x138433c8b369bfb 0x2f4434084e09bff 0x17ac4c644e18206)))) (q (q (q (w 0x378c26e867d0ba2 0x201444c87850ca6 0xe344cb8b631136 0x25ac4cd89950962) (w 0x267c34c86950d2e 0x31a62458c6896c7 0x13426f1c6bb0de5 0xfac20e4e018a9e)) (q (w 0x380e2b9845d139a 0x1172702c6bb15b9 0x194c02d86f90d72 0x382624e84ce9c0f) (w 0x6fc1688cb50b41 0x2d8c3564cb58916 0x1c3438789870e0e 0x20fc62a812a9c17))) (q (q (w 0x21a443787350fe6 0x2bc4cc4c5590e2 0xf3c5d687db07da 0x19cc32986f11336) (w 0x6f4168804918aa 0x371c20e40af890a 0x117429883e90b46 0x194c32b864f139a)) (q (w 0x2eb624285770ae6 0x107433982bd1399 0xf3a62ac75b0fea 0x26626e3c38f057a) (w 0x184c30a8e0d8b8e 0x10743f988690cda 0x14c46e389cd08ba 0x31543ed883d0b46)))))) (q (q (q (q (q (w 0x2eb424285770ae6 0x31564c789891166 0x90a707ca630fdd 0x174c33982030562) (w 0x1fbc3f98a6310d2 0x12bc0924e118b5e 0xcc40f180f70d06 0x78e3b482030426)) (q (w 0x19cc341c2b10495 0x78c2e98a6310ca 0x25ac7088427007a 0x1ae42d7837f071a) (w 0x14c43c587fd1c0e 0x371c2d1872b0e8e 0x263c3ed883d1132 0x12140de88b31312))) (q (q (w 0xf434141e39262 0x1d6c3fa84270ce6 0x3154580893103c6 0x2eb424285710aee) (w 0x23bc0de8b63015e 0x264c387898709f6 0x382c258898d09ee 0x1c344cb8707133e)) (q (w 0x2be4c789891166 0x26620f1cbdd0cd9 0x2bc1f383ed0b96 0x12c427b898d1326) (w 0x2be705870d0e0e 0xf9c1f681e31331 0x2b7435d8d7a8d07 0x266427b8615132a)))) (q (q (q (w 0x115434181e31326 0x26244c7842707ce 0xf44c6866d1166 0xac416689310496) (w 0x32d437c86730722 0x20ec3f98837155a 0x1f7c6e3883d0fea 0xc6a0f1c5a11086)) (q (w 0x87c4b5838d169a 0xe3463e483d8406 0x20f449882cd079e 0x192c329899b0bb6) (w 0x297455687df03c6 0x78e2d088371086 0x2632580c6b91c09 0x78e0f18bad890a))) (q (q (w 0x109c25c8019009d 0x1fd43398683059a 0x226c44c8a510fee 0x1ae43278d7b112a) (w 0x52200cc493090a 0x206c6628b53016a 0x1aec293859b106e 0x52656184b4809f)) (q (w 0x1a0e29883e91056 0x195c15e8d6d0df1 0x13c3fe4bdd871e 0x1d1c39d876f0032) (w 0x124c3418bdd0e56 0x26344ca8993090a 0x6fc47784fb09fe 0x78c0d581bd036e))))) (q (q (q (q (w 0x22cc4c4898f015e 0x1c1c5b1899f132e 0x382c386870f130e 0x1fd452586708033) (w 0xaf437c8899009f 0x2be4cc838f0cae 0x103c4b584e70661 0xf3c2ef837f071a)) (q (w 0x297455687df107a 0xb442d088371086 0x263c0578747037e 0x177a057c8b51166) (w 0x87c19881e389ce 0xcc61bf838d12d6 0x20fc09584b3083d 0x1f643ee87670fe6))) (q (q (w 0x12141688049079e 0x13c3ed44b3837a 0x117432b82bd1b8e 0x264c0de83310966) (w 0x13ec27b840d11de 0x1fac05784b10ae6 0x26244c787ff0ffa 0x265c242899f1166)) (q (w 0x19c2027c99b1332 0x6f4057c3cf1b4e 0x265427d833111de 0x19c44328aad1af6) (w 0x292c594894f058e 0x24c402786b90c9e 0x17ac2fb89991336 0x267c4cb84850be2)))) (q (q (q (w 0x1c3c4c3870716c6 0x263400c8e0b0e1a 0x194c64c899a809f 0x15c435d8aad1af6) (w 0x149c6f344998932 0x12ce2d0859b037a 0x266425a8dbf0755 0x264c2f88527092a)) (q (w 0x29444ca84f7131a 0x12cc41b88390932 0x265c2828571175a 0x261c3838b63133e) (w 0x64705870d0e1e 0x19e419886f68757 0x17dc341899b1262 0x263224cc98d0bd6))) (q (q (w 0x12644ca84930d06 0x1c1c5b1899f132e 0x382c386870f130e 0x126641b8aad0032) (w 0x266c498883d0bbd 0x263420785eb0bee 0x2ab424c899309ee 0x267c45a883714ba)) (q (w 0x1c3c4c3870716c6 0x126600c8e0b0e1a 0x16844c981bd1bc9 0x1c3c4c384991056) (w 0x1c344cb84831c16 0x1f7c16383ce8933 0x2ca44218331129e 0x26644cd89310b46)))))))) (q (q (q (q (q (q (q (w 0x17c42f585f70a62 0x23bc4c68993037a 0x126425884fb09ee 0x2d8c4cf89970906) (w 0x1c3438789870e0e 0xf3a198c0191c16 0x2ab43ef86f90cce 0x168224cc8371086)) (q (w 0x15dc0d58499175a 0xeac198804f0722 0x261c38689970032 0x66383899f0e1e) (w 0x13e398873d00cd 0x30cc198c6350b8d 0x126656685a08757 0x1edc40288971bfd))) (q (q (w 0x11642cd44b38f76 0x1aec56e837d18d2 0x6ac0df86570c9e 0x225c1e786f9166e) (w 0xdf63ec883b10d2 0x19a463486b90de9 0x1be455c8df688b3 0x2a4c2708dda8d07)) (q (w 0x263c1c6837d0f6e 0x17dc16688b31312 0x265425883471262 0x20ae6e48997133e) (w 0x45241ec3390031 0x13bc274819d0176 0x127406784d296c7 0x31444c983e71baa)))) (q (q (q (w 0xd2449888ef18fe 0x20f44b5838d068e 0x64355898d1056 0x1c3c4c38707133e) (w 0x168200cc70d132e 0x18ec200482b890a 0x176a41ec5cb0b8e 0x37342724bad8d2a)) (q (w 0x31f61ba83c898ab 0x29c25f5c0f117d5 0x383264ccb5b071a 0x4f265ac6130c42) (w 0x1c0c5814cc58342 0x2c0e3298bc88e07 0x30c25e4c0f11b79 0x3bc4884c318bca))) (q (q (w 0x35b6292853b09a2 0x168c07b803d1989 0x1fcc41f84e3084a 0x220c444888d1036) (w 0x1cb426e4cc58dba 0x1b64562859a9b7f 0x20fc61184b49b93 0x17ac20384249b9b)) (q (w 0x2c0c6028b5a9bb7 0x2aac2eb4c058c42 0x140435645d780b6 0x2b1656286e29bcb) (w 0x379e31085f117ad 0xb6c12582df00ad 0x37ce6f9883885bf 0x37fe38082af0779))))) (q (q (q (q (w 0x2d02702c0bb15b5 0x4a2705c4850bd6 0x3032706c3cb1706 0x2b1c36e4e11955a) (w 0x124c2998bf0958f 0x35766ae898697e3 0x384e32b864f15b9 0x385630b86b30db5)) (q (w 0x385e2f686550ce5 0x38661c7839115b9 0x265a70dc4fd18c5 0x12f44ca853309f2) (w 0x387600c899d160a 0x16ec70fc6770db1 0x20544098a571112 0x16d425585331486))) (q (q (w 0x290e1f685f10c42 0x4aa5eacbd50dc5 0x19dc2dd49dd93ba 0x17543c288149c43) (w 0x37662da85a91bb2 0x414242820f0839 0x298c3ad84e3181e 0x263c40788151036)) (q (w 0xacc4b588b31312 0x83e2498997080e 0x15be2ba856f15b9 0x15bc6dfcdbf0b35) (w 0x12145c086550096 0x29a440e4655880e 0x184c26e86d91c47 0x19dc38585c50962)))) (q (q (q (w 0x644ce87850baa 0xacc4b5820d09b2 0x12c2712c4070bde 0x389441084dd0e16) (w 0x12d41f384d91c4b 0x14cc6ec8999041e 0xacc4b5820d080e 0x124c00c899d0bde)) (q (w 0x14044cb84ff1326 0x12d41f38e249c4f 0x14cc6ec8999041e 0x136400c899d0b22) (w 0x17bc159896b041a 0x265a107c493080e 0x37b2107c20f0e22 0x267c25886b1090a))) (q (q (w 0x265c26c8019133a 0x30b26ecc7110e16 0x37646b684910ca6 0x1c2c4cf84b10d62) (w 0x83c4c98711132e 0x136400c899d1c4e 0xb34547420f880e 0x12c61c68dd70ca6)) (q (w 0x261c6d582b312d6 0x2a3e00c899d041e 0x10742ca8ad50ff1 0x3bc26b83e7103e) (w 0x35b429d84911222 0x1c244cb8485059a 0x13fc6d58a8f133e 0x101c2f78019133a)))))) (q (q (q (q (q (w 0x3be292820f130e 0xe342cac6530bad 0x265c384899f0d62 0x267407789930a66) (w 0x101c2f7820d0032 0xacc4b5820f130e 0x21643fb865481df 0x19dc33c85d51bde)) (q (w 0x175e24284070bde 0x3314441867d1b71 0x189c30b85d70dba 0x263c24282cd17aa) (w 0x1c244cb88b31312 0x3bc6d58a8f133e 0x25ac10685ef080e 0x267410789870566))) (q (q (w 0xfa42d845d78032 0x175425a810507de 0x298c40984e3181e 0x101c44188891036) (w 0x6fc1e845b18926 0xfa456e86558596 0x36bc5bf84b50712 0x214c3ef87bd14a2)) (q (w 0x1acc35a85d510b6 0x16c436e8b430cee 0x175c27f89930926 0x267c38489971b56) (w 0x83c4c380ef151e 0x263c10685ef080e 0x644ce88b31312 0x14fa077c2b312d6)))) (q (q (q (w 0x290a107cc0109fe 0x13fc4cb89930926 0x266400c899d0a02 0x3bc4cd820f1802) (w 0xe240df8adc81df 0x83e1e483d11b5e 0x1ac436c8abd1681 0x3bc55a89948b63)) (q (w 0x1f7c10740ef91de 0x21c429485370d66 0x175e33a8bd517ae 0x3be477834901dd) (w 0x5e240fc6b50db9 0xd4462740c38186 0x303c71186dc90a7 0x214c49848598d6a))) (q (q (w 0x2e7a077c8ef01de 0x29a43ca485386a2 0x3be077898c9487 0x2a3e02d86531949) (w 0x2f7c3a38d8d063d 0x8ec0fc81f30596 0xe243de879d0472 0x2fb45684ab58716)) (q (w 0x34cc0944ad581e6 0x21c45a0c7350f3a 0x1340de84850cea 0x8c42134c0f859a) (w 0x14b456e42318cea 0x34c06d8718998b 0xc5c3a381271a67 0x2d0411d8cff0372))))) (q (q (q (q (w 0xe2c1c487350f3a 0x14242a0814c9adb 0x53624b80b9096e 0x53438c81f91b9d) (w 0x1d8c3b4872f1b8a 0xc5c1898d33024e 0x12ac00c899d040a 0x1346b688190716)) (q (w 0x22cc159896b01de 0x5363b7898f1312 0x101424884ef1329 0x12e470e8b0501ee) (w 0x36c1f781270846 0x1c244cb431381de 0x3bc5c981bd062f 0x47c62b83169b73))) (q (q (w 0x36346dc831f01de 0x1e6c52e8b850626 0x1a4c0a6823b0f26 0x20643fc838d133e) (w 0x3bc0268d6d1086 0x262445982b312d6 0x2b8418b414d931e 0x35b4421814d0e8e)) (q (w 0xe241c6838b133e 0x26744598989131e 0x134159896b0032 0x2b9c190414d81de) (w 0x40c6db83178476 0x177a459c995081e 0x8344cd8c578d2a 0x40c20783170406)))) (q (q (q (w 0x3bc02688b509b2 0x1bd26b6c2b312d6 0x32d462d8ca5994a 0x1ac4101820d1336) (w 0xacc4b58019133a 0x36de6b689950d2e 0x332c175865717bd 0x1f6418d86f50626)) (q (w 0x2ab45288b850fee 0x1e543cd879714ba 0x36dc11d83170f26 0x1ac46b689950d2e) (w 0x31fc4cb8709133e 0x26744c4898f029a 0x134159896b0032 0x2de44cb414d81de))) (q (q (w 0x30346f8849d0ada 0x40c55687d9132a 0xc5c3c9879701ee 0x25ac00c899d0476) (w 0x2f1a189c0ef0566 0x169444d84cf0fee 0x10142b687130dee 0x127427b8ac11176)) (q (w 0x22d407b8103132a 0x1ac407782b312d6 0x262600c899d133e 0x49c18e80cf1a25) (w 0x263e02687350f7a 0x1ac44c7889d18b9 0x26241018019133a 0xc4c106899b0d2a))))))) (q (q (q (q (q (q (w 0x264c159896b133e 0xf04077804d029a 0x1a4c45a88b28627 0x3bc4b5804d0626) (w 0x33c09548b38566 0xf9c3ec84d30ece 0x265c0de8c511be2 0x22cc24e84f70e12)) (q (w 0x264c077804d0626 0x32d4607414d829a 0x644ce8709132e 0x5341c6899f01de) (w 0x2b4200cc2b312d6 0x17dc00c40ef81e6 0x1344288858e8033 0x36845608b63033a))) (q (q (w 0x53624e84f70d2e 0xc4e37b8aeb0b39 0x2272459c68109c5 0x6f459b81290e6a) (w 0x661668018916b 0x16724c4cd8d0e8d 0x26560de898f8a66 0x175200cc0191319)) (q (w 0x1ef43c2831f0cfe 0x1752410c8251042 0x1a0433e831f1b2e 0x40c203882109c6) (w 0x6600c8d5c8bab 0x4a2410c19d0229 0x81452c4ad19b02 0x189c47a4a598412)))) (q (q (q (w 0x2f1e27b8ab291eb 0x644988347189d 0x14cc58f8be48033 0x1ab2498ca6914a2) (w 0x212c5ad4b1f89f2 0x2c7e1a38b1e981f 0x2a3a627c3471b55 0x187c36d4c5d8bca)) (q (w 0x13dc2684cb58d66 0xd1c5594ccb893a 0x19ec5e84d1389ee 0x5460a885229abb) (w 0x276050809d0b41 0x2c9a291ce210db5 0x1f8c1fc4b278676 0x5a42d14d6d8e2a))) (q (q (w 0x19ec36d416582ca 0x207e297881e82d3 0x166a69bc5ab1a6d 0x19f42dd4db7890a) (w 0x186c36d4db98972 0x2f8436c4dcf8d66 0x37661b683589baf 0x2bee17c834115f5)) (q (w 0x21f25ddc46b1775 0x7ba43ec6cd0d3a 0x33da6f6c2a70556 0x30b267bc6c90da6) (w 0x15cc6f486770cfa 0x2c541944c2d880e 0x2c5630385c68653 0x2afe34a8abf1865))))) (q (q (q (q (w 0x1baa0a4c1490b35 0x247462446858d0a 0x312617a8360923b 0x87c1798e05065d) (w 0x2b640988b269bd3 0xbcc19780370d5a 0xcbc6f481e3043e 0x78e356821f05e6)) (q (w 0x219c5288b091735 0x2c9e1f685f10ce6 0xcbc0638b650cc5 0xbfc19582af0e02) (w 0xabe3588bfc818f 0x91a380c53b158d 0xf8a055c2430156 0x16409e4b6585fa))) (q (q (w 0x2dfc5b386dc80b3 0x2e4a5b3c2e906d6 0x19a43024b9b837a 0x51c47a4de998d2) (w 0x1b7e168816b0dbe 0x23d62d485e50ba5 0xc8e17483970645 0x194c4418a6311e9)) (q (w 0x381617c886a9bdf 0x37bc36c4e1d83da 0xc8c54c8b369bdf 0x37ba710c103072e) (w 0x16726f7c6210d62 0x17942de4df39be6 0x15dc37b4e238b52 0x388a677ccef0e8e)))) (q (q (q (w 0x18844814e258c42 0x133c07583e09c4f 0x18b44014e2989a2 0xe5c62f4e2b8c36) (w 0x26ac3878a149c5b 0x18846078e249c5f 0x259c3838968981f 0xb1c13b89b49c63)) (q (w 0xbdc4364e339c62 0x319471bc3071c6b 0x312271dc90f1c73 0x39c4924e3d8d92) (w 0x192c3384e3f90ae 0x390e3108d849c83 0x218a722c39718d5 0x2bdc00c4e4795c6))) (q (q (w 0x392e57b8daa9c93 0x1b642cd86651af5 0x1ac4444883b112e 0x3172726c5330ae6) (w 0x349a62ec6b10c42 0x37ca727c30715c6 0x1bd26f9c1b70a6a 0x1b6232ec38f0cba)) (q (w 0x80c47a4e51957a 0xdfc432832b14c6 0x18842f28c5d0cde 0x66c6ff4e538ca6) (w 0x87c2ed832b065e 0x39563148b5a9bff 0x19ba72bc21f065d 0x2ec196485190a2)))))) (q (q (q (q (q (w 0x2e3617e8b8c9cb3 0xede10e83b70655 0xb8e12180ab05c5 0x14ec562cac50b45) (w 0xbe471a4e5b8362 0xbe417b886a9c6b 0x397e1b889129cbb 0x398601b8039065d)) (q (w 0x1b8a6e1cdc309a5 0x29a460f4e639096 0x6dc5624c1f94a2 0x398c5c84ac58a76) (w 0x21246ba4e658a66 0x35d637088891026 0x174272dc4851cb5 0x3156203810318aa))) (q (q (w 0x36a60de84851b51 0x92a733c4a90d21 0x1ac43794e6980ae 0xcbc0cd832a9cd7) (w 0x15e02b82468337 0x15cc59b867909b9 0xfac1f88a4c9cdb 0x39c607988849cdf)) (q (w 0x1ec62f385a90f61 0x5f2739c72d09c9 0x121c2d04e7582a6 0x121c0df85a29cef) (w 0x129408884f2890f 0x15e05580569cf3 0xc1a055c3770e01 0x176a68bcae31a2e)))) (q (q (q (w 0x2cbc62f4e7b8436 0x2be406c8b9c965f 0x30b257cc1b10a6a 0x13a273ec5eb0ca6) (w 0xec2074e7f8d1e 0x2b667308ad8881f 0x193c32b81bb1c05 0x1fd441f866d0b46)) (q (w 0x222c44685770fe6 0x188436c8dc91112 0x6ee2f884850d62 0x35ba701ca690db1) (w 0x179c2de4e818ae6 0x2b8c4204e838b52 0xd1c743cc651d0b 0x3a2e3ec83ce9d13))) (q (q (w 0x286a6f4c66b1bd1 0x2102746c9e91cfa 0x3a3e50580130022 0x1752748c5eb0ba9) (w 0x15540094e938bde 0x8347494e958a92 0x242474bc9ef1d27 0x3a661a383491296)) (q (w 0x28da74bce971295 0x1a545198c9f1d32 0x327e34986971442 0x2d9a74ccb830249) (w 0x10725b3c6b70702 0x374274dc4850bd6 0xd1c56b4dd18206 0x3a76134836495af))))) (q (q (w 0x8da74fc0e51081 0x68409c4ea18f3a 0x20462a088109d47 0x1d62752c6891669) (w 0x3aa65e88ea78f7a 0x33ac4c4c0411311 0x11c4c44eab824e 0x5e40a988409313)) (q (w 0x104601d84109d5b 0x262a038c46500e1 0x1b4467b498b85ea 0x312e4c88c4a99ef) (w 0x34f2671c0ed19c5 0x1a9473c4d3d81e6 0x273601989cc9cf3 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66498742336053757865033852),(4,14942159955973048942596),(8,1053962173398220947),(9,1053962173398220963),(10,123156175143008),(12,1523770),(20,127241951433774327643832325),(39,1582216129874555527191914881269764),(40,9740205143287027277828),(41,9740205152083120300036),(43,101166412513432),(44,65288783417701809146478736),(45,1720444884832018494),(46,7971868418978875625020946746196004),(48,13208332683067693391913),(50,10330613552982870097937),(56,108312365498509),(64,14942214005766452543494),(71,105564995911839),(78,1585320401456734217),(83,1053962173263904832),(85,37783433305411992103944221),(87,33249444896445932046254112),(89,9335119974268373672000),(92,1022564164152757960321387364371),(97,66498816105011255945912468),(99,9076874545743392981139),(100,108202698242202934377373737),(119,1013428677710069917),(132,10256777031044749778962),(133,10256777044239291965458),(137,5152341173534742346508954450313399),(138,819742003801809042),(139,963857191877664914),(140,963870386017198226),(141,3407558715987607596069618431606788),(155,65289853292827638014066824),(164,29319919527918515348176964),(166,76775054655265005635027096),(168,75566055071195379098968221),(172,995415926722871430),(178,12986944721039938265109),(180,1711436585125773363),(195,777463219196383572383053897751),(196,212522434585259103273066868442397856799337966311882756),(201,927846538478362758),(204,1004422576154566802),(205,9076626847213796245663),(209,703177749821822150881258446868),(221,172884213652326751530160130504031968894982),(224,1582186419313723367543556622385158),(226,423332201737907810182867361245913799663636),(233,1013416029299327112),(239,10773348927049614794756),(241,1108012514275680425),(244,124825206662251983023669283),(256,121506639339669),(263,3568263527607189239452275158109090302256349190),(264,13208337187768711438383),(265,10846928735012546469922),(266,10847144907794660253730),(267,10847144912193109418018),(274,819750800968704162),(275,1035927981531660455),(277,96716463916138436466352160),(280,32644834412690426231652360),(288,869289847181066376),(301,15768827496442123310264593983873584913044992463107832351424518),(315,16979574848),(340,9372072020758840697010),(343,14020097521897922068509),(345,183),(352,742796666782169733297973993489),(361,1582186420220897410657437207363590),(362,62266210636771150550663302),(363,510089633756252594936701231238),(364,7600927850414539522182),(367,71333744629233023729246360),(368,7600927858112060326022),(369,7084378482304959717542),(376,15385134050510079746067),(393,38387896215219308503482400),(395,257510268550921167363928932360),(401,11437553315291882373142),(404,855785096552431766),(408,16980467941),(409,1581239),(426,138550814326908),(430,104466155389082),(433,14794640053176776130566),(446,4683329372415758268156425191554804599497293830),(457,1396148323769245737),(458,1396148323769114649),(464,1582186424452580546205703156662278),(465,2555776747748960717202868393869318),(466,7600927858112328761478),(467,2150158270771006118235230364327970),(468,170161456236168507727740851050985552158726),(469,9372085535405611196614),(470,619032286222306828269533659270),(471,9224214310602354712733),(472,140200283398314),(473,9408767324131020636294),(474,9298167914030587977789),(475,77078097627279823683838121),(476,1144019871287689398),(477,1926992330709070757955680296026116),(483,215421214094099937019488895001),(491,10872832067),(496,108312768168070),(497,13355991186),(498,116009349562502),(508,11953868503918762827780),(509,11953940561512800755716),(510,11953940565911115702276),(512,14228750533),(513,15302492357),(516,3991983132060480031314142408507090659457499142),(517,179227241021511),(518,179227241136199),(519,1753287),(520,1884359),(521,14497145016),(538,1058443780578132131),(540,112710814679174),(545,120407396073606),(546,129203489095814),(548,128657491853447),(551,1531270607986597908),(553,1531270608053706772),(556,4259615212480459923099058046636785894653411334),(558,21103644608692609047026881621257224198),(570,14027423888),(579,12986944727637813633041),(582,12396644407632368042000),(583,12752183446),(588,1445708813008764960),(589,2150150844642001512495152994762756),(596,981902380739747986),(600,4685936901222000156713),(601,93998668384932987299938326),(607,125908645748947),(624,103374594981762692249215001),(629,999917878962077846),(632,108203546796935024155746345),(646,837764099160416317),(647,124826092304153396034289690),(651,120409074065542),(657,940942028867007175288410374204),(671,1876180),(674,2150173130585465956269840052797468),(675,462804624196584107695963864745856731414548),(691,1135030266232471708),(693,13577290084191100805168),(695,17614238573116594006839822204813836294),(700,21103644603738431038246131263311314950),(701,9224430487233363329197),(702,7748747065010334078853788828418078),(703,12913288357932669026334),(704,12913288357932668993566),(705,12913288357382577635358),(711,1144037465621479582),(714,38387896246749452221005862),(715,7748791630851305666718559866585121),(719,12986944727088527310875),(728,38388006945228844958449744),(746,31435871731112846156939289),(747,1393943594172605328791641904057861732257103878),(766,234973840395912376422046390803157348393671558875545623),(767,15237560105068705497138),(770,124826092376219787239112746),(789,1499314),(810,11806353092076122742801),(814,14093884496543895527471),(815,13503584176538450182190),(817,139654017663150),(833,314470019017617720927643369513),(834,9335115477817451200710),(835,1860020734655873046),(851,1531274456545263635),(863,16576725078),(879,19084130284057182936906788026898748778550427818125858785361926),(894,1148553159876690098),(896,37783433305411991768399901),(897,9408812373322977763478),(906,14351864145614343290884),(907,3300651862799550348130901652447504217611141126),(908,14499438098204019703812),(909,1058450378587521194),(910,14647012050793696116740),(911,14794586003383372529668),(912,14794766178158820032578),(913,129659803073003585993244677),(914,15089733908562725355524),(915,9335025397028340605076),(916,1715924790516719648),(917,14610172612439680614406),(918,2892119),(919,3481897),(920,14351918195407746891782),(921,3514709),(922,3547417),(925,3252489),(927,3219725),(929,3350797),(930,129660245848911147956273160),(931,14462598659850004201478),(932,3501600854952173199940238378237804597796372498),(933,1744450650320982405170890815881220),(934,129660319644891343849947155),(935,15089787958356128956422),(936,127242468005662085500534803),(937,129661795582611912733114394),(938,126035018195834416413818922),(939,1878068121400131634),(940,1945622115810689074),(941,3481929),(942,3219733),(947,3449113),(949,3121433),(950,1711436586065633340),(951,3219739),(952,1126004372998037667),(954,3350811),(955,3416349),(957,3547421),(958,10200989720),(961,3350817),(962,3481959),(963,3252517),(965,3252519),(966,2576026970004933501017145032802329),(968,3350823),(971,3449129),(972,1062962223612510365),(974,3547433),(975,3186987),(976,51510160895823749418672850371321397252),(978,1860053722890649650),(980,3416365),(982,3481901),(983,3547437),(984,13208332683068834390054),(985,2547993),(987,3449143),(990,3547447),(991,3383611),(992,3416379),(994,3547451),(995,38387896242224961335820336),(996,4685936901222000189488),(997,105560163221545),(999,3350845),(1000,1711437685778513980),(1001,10872832007),(1007,3547457),(1008,3187039),(1010,3219781),(1011,3252549),(1013,3252551),(1017,3449161),(1018,3481969),(1019,3514697),(1021,14352044320389790793794),(1022,14499618272979467206722),(1023,14610298737421724516418),(1024,11806208974137992618001),(1025,15053020595190753755202),(1026,3514711),(1032,309510702520570657603485614100),(1033,3449173),(1035,11806353092076257116185),(1037,3383639),(1039,1711436583984922653),(1040,1004402782663532690),(1041,10872832079),(1043,13892862098),(1044,10872832072),(1045,1585320401457192992),(1046,94568872820780),(1049,92369849565224),(1050,38387896057571878250078249),(1054,16980418772),(1055,3514721),(1056,139648849559678),(1059,126035128867289459990167588),(1060,3449189),(1061,3121509),(1064,1616852746614145072),(1065,135254360006809),(1066,3449191),(1067,125355198398564),(1068,37782510945688660698775612),(1070,89070912028700),(1071,126454710026342),(1073,117658617004118),(1077,105563989098560),(1078,100066430959670),(1081,37783433309914493360767026),(1082,89070643593240),(1083,138549337931900),(1084,116559105376340),(1085,127006882062505),(1086,140202431144114),(1087,56523665410635824920395910),(1088,66498779337624997000790150),(1090,1384596),(1091,14093884498192760496190),(1096,3137857),(1097,1126002722589663386),(1106,1026913082406707240),(1113,1540278906014556182),(1114,2576168106353008928520021565685768),(1117,8191327264458147020934),(1119,539804124335263322077496975523),(1126,12949965645805820968966),(1146,1612349146651205670),(1163,140203505017030),(1166,1053962173263609884),(1176,15385147560759206051860),(1179,1582191373794258791633498526580740),(1194,11437260579116744564777),(1196,425883413369146834369548369936),(1208,2231322577249442506667828598538265),(1220,12961311734125590593937134977552556038),(1221,1466426),(1223,12987070831177568526368),(1226,106390084249006641368277017),(1233,89464348029139844178714632),(1245,12986944727637813633053),(1247,13577290084189959888941),(1248,2150098839976533167854894152990724),(1250,10920801280799883427865),(1252,819684821747048457),(1254,3763523139640452431888),(1256,3023145),(1258,1337628469936914480),(1260,13577290084189959725097),(1262,29319845686869884097691656),(1307,2023608),(1308,1585320400316006429),(1309,103374594981762692249214998),(1310,103374594995273491332653087),(1311,1396170314471628838),(1312,886458763938104537795170590761),(1313,3121449),(1314,16510550185),(1315,8301962670360853979270),(1316,10662569380665836568582),(1317,1876077),(1318,2150158270771006118228631549427716),(1319,1458197),(1320,3416405),(1321,2793793),(1322,1396198901773951026),(1323,3481957),(1324,12961311734122568021084135179107221508),(1325,2629929),(1326,3383607),(1327,2629943),(1328,1445689568937787430),(1329,3383655),(1330,828759099802067089),(1331,14295687321),(1332,3416445),(1333,3121473),(1334,309521885637894506920878243865),(1335,2629917),(1336,1715907196317302816),(1337,119307279974472),(1338,38387195243432161766088736),(1339,11342651540),(1340,14295572633),(1341,1876037),(1342,1396148323769171990),(1343,886458763938104537794700689430),(1344,14295646365),(1345,193140408490553001469529890820),(1346,11946664089),(1347,9408965512754617630815),(1348,14020088513048594579485),(1349,2433305),(1350,9076798002144061595846),(1351,38387896264764402700894256),(1352,1126035161471426738),(1353,3449175),(1354,3137879),(1355,1108012515215204521),(1356,3137847),(1357,12349227080),(1358,1657456070417514544),(1359,11806208974137992650777),(1360,100065961246871),(1361,14295646361),(1362,1139545959749345458),(1363,1396185707433091094),(1364,1507511),(1365,3137895),(1366,3383679),(1367,123314344747336099095494722),(1368,12986944728738130567197),(1369,14497276088),(1370,39553047836504921364108607900427073318759220445190),(1371,14295695507),(1372,3137905),(1373,38387896264763852340985897),(1374,3121521),(1375,139653480751302),(1376,9076770979996407218326),(1377,2892117),(1378,37782916796570231655333917),(1379,37783433305411993916112928),(1380,135254225911961),(1381,16510525593),(1382,2892097),(1383,37782916774043986845630496),(1384,1589788262325731336),(1385,15772459181),(1386,123709555384477),(1387,16577274004),(1388,609131183648982553635815882898),(1389,1499284),(1390,2150158270771006118235229424582662),(1391,14093884496543291498551),(1392,12987070831176964055057),(1393,1507491),(1394,1139545961427255474),(1395,2548009),(1396,1335444),(1397,3137889),(1398,38387896273767753061204048),(1399,14130498728526183006240),(1400,116556689047636),(1401,2535558722512516134796365530431500),(1402,954858789118541908),(1403,1532088),(1404,30528955996469640005132313),(1405,12953264275),(1406,12349284499),(1407,2629933),(1408,2576170576490284032236265043787782),(1409,108203546796935026236383305),(1410,1531271707766587412),(1411,990912329042010260),(1412,3416421),(1413,3023205),(1414,257522057127301517024545808420),(1415,309521886043610277204814233612),(1416,12581165904210785017904),(1417,1607853794636169308),(1418,16040943845),(1419,1873556825594003504),(1420,267425577257171164430682325012),(1421,117110337847453),(1422,125908645748885),(1423,135255031472297),(1424,1711436584052031547),(1425,14020097521898190503981),(1426,96716463916148333144834080),(1427,272377337156035750500678008852),(1428,16980418733),(1429,1062952328209211555),(1430,14497022135),(1431,1715941283929243707),(1432,38388006945223344514359351),(1433,139105066270805),(1434,1458345),(1435,14093884496543493054526),(1436,9224214307853240131738),(1437,9371810715761507786807),(1438,97867944714279),(1439,9297996750854388424749),(1440,8782540868951955669640180626825224),(1441,1711436584052031539),(1442,3579051196402905620505),(1443,116012168552597),(1444,3121493),(1445,37782326356633139330547744),(1446,1720444882952634419),(1447,94905362591999278646181930),(1448,12101532526851584983057),(1449,1540282755446382614),(1450,139653010940059),(1451,13134581738870691110980),(1452,108210298408848792945614889),(1453,1711437685778645052),(1454,13577290084191100600337),(1455,13577290084191100739601),(1456,12617996332616766644249),(1457,609131789255712101706524459157),(1458,109413689352338),(1459,37782732306603249683062825),(1460,11806488200064943972400),(1461,1139531116543770772),(1462,8449599696438547857613),(1463,309521886043776919737882509337),(1464,89464311009554755215458312),(1465,463926290647719977),(1466,1711436585126092860),(1467,940942028867007175288410308644),(1468,1013431976379170966),(1469,623959260079290904059842994201),(1470,4612172442925231693872),(1471,11437445230550093021225),(1472,12101501001654193168392),(1473,2629913),(1474,3514649),(1475,1062962223813861533),(1476,11806208975238712369193),(1477,89464347790447414392070149),(1478,9076653869361651851427),(1479,16980418765),(1480,107598382910852910686052425),(1481,10330505466592283009044),(1482,84628386370159656615223316),(1483,12544240884268099248148),(1484,12544240881519320178708),(1485,84628386370172851560062996),(1486,102762421346442267177754644),(1487,135254360129689),(1488,314466088827954716780368412692),(1489,13134568224771998818340),(1490,2924841),(1491,11806208975238712238105),(1492,1585320401322975264),(1493,2695489),(1494,15973802150),(1495,137455463973027),(1496,1337604827618082848),(1497,257511175503540295367609548808),(1498,139654956302432),(1499,257522660409556646080314417160),(1500,1445708812874547232),(1501,15369609357),(1502,12953469097),(1503,257511175429753319072771342344),(1504,74357461157846844609806505),(1505,1947311891813782304172406491709446),(1506,11843273600171703156777),(1507,14430150840),(1508,972894629849669766),(1509,1581234),(1510,12986944727638283100185),(1511,14056905430107817787460),(1512,11437373172956055093273),(1513,609131183612026006846336811142),(1514,37782916828102027123327024),(1515,37783433354957086570020912),(1516,10921224649951651635208),(1517,37783433282889047305846804),(1518,4685941420765888389167),(1519,1582191373794443236556237485244420),(1520,1531291499445788692),(1521,11843201542577665228825),(1522,12544348973407935283220),(1523,267426484283635822124312633364),(1524,1441187619047546912),(1525,972894630655230105),(1526,1728660),(1527,118761551593620),(1528,37783433305408145155653652),(1529,99135754568056224639754248),(1530,19647258394216945212899336),(1531,1532052),(1532,215421214167891416914088689689),(1533,12953395348),(1534,14020088513049399885853),(1535,14020088499303021502493),(1536,15503917240),(1537,2941225),(1538,314474552747736240610469290044),(1539,139099764162604),(1540,5152341173534668555024111376777366),(1541,1148555359436816562),(1542,1720444885033271358),(1543,4686036001307274739748),(1544,842270998464348323),(1545,842269898952695948),(1546,9076770979996205047831),(1547,837765198806908986),(1548,9076798002144061571095),(1549,1540278907021344790),(1550,1531291499445788740),(1551,15385147558010427047996),(1552,1108012515214614567),(1553,7140254960792178717257078313394245),(1554,828759099801927719),(1555,7221379649562506696173300260044821),(1556,9076770979996205891679),(1557,1062978716488278179),(1558,38387453524891685003911241),(1559,13208364209916567396390),(1560,1612358492500041766),(1561,1144049560987689158),(1562,945850874260566779743449890870),(1563,106113342079004),(1564,12101501001654193168409),(1565,106179065807071620372715647736749119029252),(1566,1720444883556638779),(1567,99139259715155799662886937),(1568,11806353092076256960537),(1569,16979329088),(1570,628911624699342232474026844185),(1571,29319587400945799063216153),(1572,137451705688218),(1573,1053962173263855674),(1574,1507475),(1575,837762447812599869),(1576,29319144656570032031342617),(1577,628941244451833947163961139225),(1578,2231322579063310946032723608133657),(1579,15503769766),(1580,631425586937355033823144124441),(1581,135255433724015),(1582,4686036001307274756144),(1583,1720444883556614203),(1584,954852741670437013),(1585,1769655),(1586,12349317267),(1587,609137229680181815514968457366),(1588,2150175605558518093897894350536710),(1589,14093884482798926413883),(1590,864726315578892297),(1591,267426484136003316141269581853),(1592,1607845547359404080),(1593,12885426230),(1594,1008907482473668704),(1595,1878051627853185044),(1596,2810137),(1597,1212563),(1598,11806479192865823391789),(1599,29319587400945799197433881),(1600,1053962173263822902),(1601,1008892082800304153),(1602,101165069565980),(1603,609131183648982553635815882901),(1604,49187115527853026433245666383111593992),(1605,107599010100150317097525289),(1606,14093884482798926438459),(1607,10367525083570372157460),(1608,309516445619334247870651244569),(1609,119688341966159519812812806),(1610,1445725306757038142),(1611,135255433986159),(1612,38388006945207401595723808),(1613,982950687764291910316884803588),(1614,3791507817615253956627998588333557120564887568),(1615,2023550),(1616,139103993372892),(1617,11806488200064876650521),(1618,38387896273773801045999664),(1619,1720444883153936415),(1620,13577375654233758277680),(1621,1603340298196131876),(1622,945892580172066512957593755680),(1623,1720444884832018526),(1624,14647174191377277050914),(1625,13577290080341199290409),(1626,1711436585058664493),(1627,12349407272),(1628,210015244214319),(1629,11275501608),(1630,1261108503125368840),(1631,1860086709849972795),(1632,210015244730447),(1633,1720444884831445023),(1634,170158797617887948390144828080598986915846),(1635,1531276106215890964),(1636,10330604558978157584404),(1637,120960709206164),(1638,11806208974139200757801),(1639,186922681524244),(1640,7971828805501675551770195547144212),(1641,193520556695584),(1642,9224480020230516654214),(1643,202317119479856),(1644,17046863998),(1645,153933775577095),(1646,12986944728738533384224),(1647,11806488200064876781609),(1648,151100326310065394000640701755082638671876),(1649,89070979162136),(1650,10920940892388331929605),(1651,584378428746855199988344184989),(1652,11806353092076257107997),(1653,10330469437794794242065),(1654,13134568226422339739683),(1655,65139919988403118505392991128179048454),(1656,105564659392553),(1657,129755257798720),(1658,1139548708125802560),(1659,138002401026172),(1660,4103484135794055753126263623747241438097833990),(1661,84634105090506087773446166),(1662,402943173672859391269022351191967524921361),(1663,10920940892388331905032),(1664,89464348029139843910148101),(1665,980472087565787576298069237766),(1666,51509167028041400470556865141441429508),(1667,89464347821974261319671843),(1668,540417582215828345356596821566431277760518),(1669,774711499246936104),(1670,801736952550572195),(1671,11437553315291882471462),(1672,11437553315291882397731),(1673,14430150825),(1674,186923151433795),(1675,12349521974),(1676,193520556802127),(1677,1711436586065502285),(1678,8377412629528074147432745471860762),(1679,1008895386972848156),(1680,123156175159392),(1681,17047117950),(1682,11437445230550361497641),(1683,98417163567128),(1684,10201759768),(1685,126034354072502717410082821),(1686,11806488200064943906857),(1687,11806353092076122800153),(1688,96717644530287597777657881),(1689,118780098020886115820675078),(1690,3164318368661698062457567396986896),(1691,2048768509300306193827614299308036),(1692,13134568228071808999492),(1693,1711436583582261277),(1694,89070979162196),(1695,129752573444120),(1696,812187197062890234389511872520),(1697,13134563722822712401961),(1698,12101960385859286540296),(1699,1035916984737120284),(1700,4612235507615410978876),(1701,1878126947084484668),(1702,37783433354953238614933524),(1703,1022576860345939324725442863133),(1704,137455464046739),(1705,37782658542144952981594137),(1706,37782510945674365168328729),(1707,572013781484757033),(1708,127246231402704786892169284),(1709,3121481),(1710,11437535316287005581337),(1711,4685909891718796730393),(1712,7140255034235639892578951104208921),(1713,37782510914149167776735257),(1714,37782510914153565823148057),(1715,12349530260),(1716,11946664083),(1717,828756900308156444),(1718,1703910595355922394415119149875204),(1719,28412966877252667945926681),(1720,37783433336929492578705449),(1721,84627943648315082530856985),(1722,2535603290470878943056946704973884),(1723,37783433363966486458794044),(1724,1040440377788924066),(1725,14093884496544365551703),(1726,1607853794636169276),(1727,309521885896220999688657412137),(1728,2892057),(1729,1715931938416295984),(1730,38388006954238243303292976),(1731,38387896273773801046261840),(1732,1010273924621906151859196362818),(1733,31133308234815862561234985),(1734,14499438109751106387972),(1735,14456936645532034035208933836733857796),(1736,108314177724550),(1737,1720444884026376243),(1738,10330361346456203501573),(1739,2941239),(1740,819743653069250706),(1741,1126004372997906579),(1742,76171550863545237931008124),(1743,1532073),(1744,122060220833990),(1745,1860020734655873062),(1746,37783433161279211506606112),(1747,3023169),(1748,2190757758041696407941065904357401),(1749,837770694149808189),(1750,11806353092076257116191),(1751,11806353092076122857503),(1752,1135009372893569078),(1753,990910679572963476),(1754,7969961829220125237271),(1755,1585320401457348681),(1756,881516070650823149021578166292),(1757,13221912710),(1758,972894629849628806),(1759,29319919527919614859804742),(1760,15302615237),(1761,1026939476592181396),(1762,10920801290145732263961),(1763,1441221704109383712),(1764,37783433354953239219109968),(1765,250085952602926880966257614870),(1766,71286788699879109189338150113938915401),(1767,1711436585059000380),(1768,84628386433217747979804692),(1769,1126035161202991282),(1770,38386973769913285627551764),(1771,114860497212369227316109332),(1772,777463219196379063835288641562),(1773,12101528030949210136584),(1774,15975209156996300570649),(1775,13171304057792448725017),(1776,1876053),(1777,1720444884026638427),(1778,135255031218329),(1779,37783433323418694569132080),(1780,37726371492467848492218452397408734933237830500358),(1781,103669189516137335135698985),(1782,105015307264163),(1783,4686036001307275001894),(1784,11806353092076257017881),(1785,29319919496391667547873300),(1786,13577299091390623776813),(1787,13577299087540454031401),(1788,1589806406750830624),(1789,51509268469801188855854661134522122244),(1790,14130642845363660521497),(1791,609136321878877335087719268521),(1792,9335038908376978964628),(1793,1878069772278399068),(1794,105565130080320),(1795,519972560238955430832119850388857202802694),(1796,990910679707459780),(1797,13577375654783446949961),(1798,19647332235236435579551752),(1799,2941257),(1800,1860056473481756734),(1801,2576140869556192473976841217114118),(1802,208915598762044),(1803,13577267552995535872041),(1804,21103644591356310488466182758950109190),(1805,15101239479),(1806,105565130121280),(1807,1711436585126092892),(1808,314473645795045031920724656153),(1809,1603340847884836900),(1810,1603350193733672996),(1811,1026904286313685016),(1812,8117540287063797284998),(1813,123315045777658493968957506),(1814,1720444883556589623),(1815,116556554731584),(1816,94566456721452),(1817,864785694911856689),(1818,12215279670),(1819,101167284764726),(1820,101167284854838),(1821,101167284011036),(1822,139100973129882),(1823,1026909785482362908),(1824,1657456061760274480),(1825,38388006954236044078710832),(1826,14093884482798926389303),(1827,117660093399126),(1828,1507386),(1829,101163458895933),(1830,15495837047794686419029),(1831,12349276184),(1832,1661896990164615260),(1833,4989928379747691804517591103086640),(1834,1711437685778251821),(1835,74357461130824696754151574),(1836,74355948497810652570755219),(1837,37782916796566383028838425),(1838,12886368320),(1839,7084252354570109820987),(1840,1107986675685277831),(1841,1607853793696514108),(1842,2535568626940816239309221714796604),(1843,75566940505900969258008722),(1844,828759099802058896),(1845,1720444885033402462),(1846,115465033918153988346789950),(1847,17614319690372887953074616393892249606),(1848,14295572637),(1849,1589822351347335190),(1850,8117409651884117090444),(1851,12986944728737324990481),(1852,999917328065290387),(1853,1108016365720379555),(1854,572013784035156041),(1855,9076798002144061472947),(1856,314466089639728553464204509209),(1857,13134568225872584187940),(1858,139650325954686),(1859,139650326044798),(1860,139649319411838),(1861,1891547581784653856),(1862,8412679137757714219105),(1863,1144042962843959422),(1864,3800421132487614578713),(1865,3800421132487614603289),(1866,8634089657922559262883),(1867,76772988219047902739619865),(1868,1445673074249875476),(1869,12101528036446298488900),(1870,9224430485583491866778),(1871,1144003376062832766),(1872,15975348768584749072420),(1873,7969822186296669536289),(1874,2023593),(1875,1400686560898859058),(1876,302086991478316143573624832025),(1877,25577148472198889723119323250354501733581555138566),(1878,628940037776863938931837796478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17826b4c2f91ad1 0xcf40f145e18d2a 0xede34f83b683c7 0x30aa34fc5e71721) (w 0xbb405c4b918c6e 0x1b063608d4e8173 0x2c0a615c6b51a91 0xaec70b4b038bca)) (q (w 0x2ffe1b88bfe8577 0x46a45fc301117d 0x1a94089411b914e 0x1a9611480028227) (w 0x126a69ac91b1a69 0x3c5e9449b87ba 0x35261ec8d6c97a7 0x3882562c3771589))) (q (q (w 0x11c422e4d4f8d7a 0x15e6238857888bb 0x37ea6b6c02f1b1d 0xc452c43dd87ba) (w 0x15be238856e94b3 0x384a634c46d18d1 0x179c7324d8f88e6 0x31e35180c69bf7)) (q (w 0x2622709c3d91cdd 0x17dc5864989805a 0xb7e1a682de961b 0x25c2670c47319c1) (w 0x11c42a349718bee 0x33e666b8cf88a8f 0xdf26f4c46d1bd1 0xda436f437d8ae6)))) (q (q (q (w 0x191421e86488dbf 0x1fac329840a8c8b 0x16742cd80a30e56 0x2d4c0c68473005e) (w 0x20fc6118b37053e 0x222440984b5111a 0x206c249857309ba 0x1b744418aad1af6)) (q (w 0x312a324c5330d62 0x308e36786cb0d9a 0x2e20f1c6a303c5 0x345e940b981a6) (w 0x312e2f88c9097a7 0x2c32648c3751b49 0x3644084b0d83ee 0x151e66785469023))) (q (q (w 0x116267cc03119f1 0xbcc71a445988da 0x1b7e35b86de9b4b 0x12e270bc20318b5) (w 0x399640c8e21949e 0x7e416582b917bd 0xc845b8823b05d6 0x1343de879d16fe)) (q (w 0x2d8c6e14e6f841a 0x2ad47374eaf893a 0x8ea55ac20d009a 0x1ecc1904bb19762) (w 0x17d44d14e6f8252 0x3ac61808c109347 0xc5a5d2cba51745 0x33c5fb4eb394b2))))) (q (q (q (q (w 0x3ade63283549d6b 0x3ae65a289290672 0x210c3678a871055 0x2d0451a8c9f0032) (w 0x3ae44c1838d0702 0x31fc4b8837f0c96 0x17dc166804d037a 0x1fa42448d4092e3)) (q (w 0x36c699810317be 0x1d9c3f9812b0252 0x1f641068209040a 0xb3402683cf1762) (w 0x47c7594d418bee 0x151a759c0d301b6 0x1a045a686f50c9e 0x2ab4528831b0cf6))) (q (q (w 0x8ec3c9879514ba 0x3aee29f8a2c9d73 0x1ecc18e4ebd83f2 0x1ece49b8d8d024e) (w 0x108c09381030819 0x1e743cd87f9170a 0x17dc0268ebd138a 0x1ecc1f7820d13da)) (q (w 0x8243a787470fda 0x6e40d78eb31d72 0x28d41c68d41034e 0x237c4eb89830e12) (w 0xb3402684ab140a 0x27b44b88a270bee 0x1fb652481c28f67 0x1b524b8c69b0bb1)))) (q (q (q (w 0x292666a84450886 0xcac0f782a70779 0x1a646f2419b8336 0x124c5ed42a78672) (w 0x15cc18943bd8a82 0x1b8a5edc53b036e 0x37963168d418a6e 0x205c708ce110fa9)) (q (w 0x28bc1c6897e9d67 0xd8c3b0810a9d73 0x3afe17a8a809d7b 0xd82305c60b0e35) (w 0x21b238dc6d302ae 0x1b444494ec181ce 0x3b0e1a18ae29127 0x375a762c0e710da))) (q (q (w 0xc326ebca5114d2 0x1bca71ace351d8a 0x2c3a379c6f7053e 0x12f2587c62f03ee) (w 0x5c41474ec58a66 0x2c361f68b0c82e3 0x31c2763c8690cdd 0x18ec6404c718ca6)) (q (w 0x3b263648ca10dd6 0x34aa353c0d30d4d 0xbd42bd4d2b81b6 0x1b4c28b8b388af7) (w 0x1b1c375451782ae 0xbd41844b398c7a 0x5f405480729d97 0x39f44a5407382f2)))))) (q (q (q (q (q (w 0x2fce0258bf29d9b 0x3b3e4c2870912f9 0x3b464db8709135d 0x3b4e471870911a5) (w 0x108276ac70912d1 0x2c243fb85c30cca 0xfc411e87950f36 0x103a022c1f9008a)) (q (w 0x18842e147f789f6 0x17cc2fb89e89daf 0xa1c16b83be9db3 0x994180800d1bda) (w 0x30d661a897c9db7 0x24e44a08ecd128d 0x18fc0094ecd9286 0x190431c80129dbb))) (q (q (w 0x26dc73e89b29dbf 0xefa770c9af134a 0x1b440cb83ad1bda 0x4c1d283b31126) (w 0x145c180806f00da 0x3b721d6c265001a 0x17c44a24edd8c6e 0xb344a14ee39db2)) (q (w 0x379e2428de69dcb 0x251a773cedd0519 0x31764a2894b18ba 0x3460982dd05a9) (w 0xb763298e4285ab 0x22fa758c21b1d61 0x3428b806f075a 0x3ba61808a80875b)))) (q (q (q (w 0xeb4775c2d7050d 0x324a776c00d04ca 0x2cf418d4cb19962 0x9941d6828c9ddf) (w 0x21a42cb83ce9de3 0x31fc4a245978fb2 0x240c4f48a111446 0x3b43d989069de7)) (q (w 0x26d450a82b317ee 0x3bd6233817a8f67 0xd741b2819319ee 0x1ecc4a482d5029e) (w 0x3bc476f830105ae 0x145c13283ad1dd2 0x9941d68287001a 0x99411181ee8f67))) (q (q (w 0x1c247794cf78602 0xdfc7588bf701da 0xc0413286cf06be 0x14b43a9879a9def) (w 0x2de46c7823b0ada 0x27a47798ca5009a 0x3fc0818a1b1db2 0x1ac450888d7139e)) (q (w 0x330c6c74b799206 0x1b641e786f50a5a 0x1edc53487d5112e 0x3bce35887b514ba) (w 0xc6c190868116f1 0x2fdc07681151de6 0xd74345844b0282 0x28bc75c8771117e))))) (q (q (q (q (w 0xb9404b8ef71db6 0x184c10182a1011e 0xa1c14681ef0562 0x273c46b8a1112fe) (w 0xeb47738301001e 0x3ba4006851704ca 0x33dc7768eb10f66 0x63c70883ce96f3)) (q (w 0x290c6724e118302 0x1d3c2968d8d1b12 0x195c7088d8f0e8e 0xbc1668ca508e6) (w 0x39943ce823a9b13 0x24244f783ed009a 0x35342be4e6581da 0x21144798aad0206))) (q (q (w 0xd8c2dd80ed1062 0x11cc32b83d90862 0x39946528e111b12 0xc6c1908681005e) (w 0x33c31082cd0be6 0x1144f14431947e 0x38440818bdf139a 0x3b4190865711fa)) (q (w 0x270c50b89f1194a 0xb342f985cf0862 0x36e450b40458c42 0xd8c02886570836) (w 0x70c3bf87810e76 0x10c601681210302 0x338417684970e99 0x3b42968909034e)))) (q (q (q (w 0x15f606789db142e 0x141c6c78ccf1385 0x10c42be86f71986 0x19bc1e78599005a) (w 0x8ec6728cd70cea 0x1fd43ea88970db2 0x29445848a690e5e 0x1ee43dd8a5d0f6e)) (q (w 0x17cc0af80450f6a 0x1160678621059a 0x13411d8a8b024d 0x29445848db88863) (w 0x1341f6823b0f2a 0x23b43c0c9730afb 0x33c022897901da 0x2b40f7817f0406))) (q (q (w 0x188416685f303b2 0x119c0a08287012e 0x22fc1ae86af0896 0x21c04283bf0ee2) (w 0x2de467b8eed0602 0x9941d68ee90f66 0xb92022c00d0a2e 0x21e14381ef0542)) (q (w 0xeb41328301008a 0x25f2022ceed1d62 0x1c2447689731896 0x25e40078e370692) (w 0x3ba43d98b7919ee 0x14407d83189517 0x202439d871d1b1a 0x70a18cc02d1016))))))) (q (q (q (q (q (q (w 0x1440c0873b0efe 0x1d4617680b90ea2 0x1cdc02881210641 0x219443487510e2a) (w 0x12b418c848d0cea 0x1ef41e78a3f0b76 0x1d32256c02d0fbe 0x1eec028849701f6)) (q (w 0xc6439d871d1b1a 0x19d4246880b1012 0x14601684ad10e2 0x17cc0fc83f71dad) (w 0x2e43c181c2895b 0x6042468ce1101a 0xc8433a866f005e 0x1e4c3cb8a5d10d2))) (q (q (w 0x12b40288bb10476 0x14f431082cd0be6 0x1232028c5330a5a 0x8ec67286750632) (w 0x212452e879d10d2 0x17cc0288845109e 0x14cc29e8621059a 0x2b40bf80cf1372)) (q (w 0x7640af8203050e 0x1e6a028c525012e 0x13411d84b90e66 0x302c24887091202) (w 0xfb40c0c0cf01da 0x1494299805102fe 0x14610182cd0be6 0x279c6f88a5317c9)))) (q (q (q (w 0x70e16689e311ee 0xfb40c08b110975 0x188416685f300a2 0x33c60584910406) (w 0x2e6c5c18df080a3 0x70c0288a0f11fa 0x124406780ed0e12 0x3ba41668c0b17ee)) (q (w 0x2b40f783650282 0x2de43d98a8b050e 0x1b3c1af83b3075a 0x34022830104ca) (w 0x145c45f837f008b 0xacc1134051801a 0xc0402881ef1bda 0x224c0a782d5117e))) (q (q (w 0x145c00983ad04ca 0xec462e4051801a 0x7bc6f682b1044e 0xdfc1328301050e) (w 0x70e076830e8303 0x3b8c2428dd7162d 0x1c244a189390a66 0xc3418cc93f019e)) (q (w 0x33dc1438edb0562 0x1ecc18080510302 0xb5445f8ee71dd2 0xeb41328893029e) (w 0x3428b80130c26 0x26dc72989b280a3 0xec41118325064e 0x312c4d243258602))))) (q (q (q (q (w 0xd244788709135e 0xc9476d83071356 0x3b9c77487b31362 0xac4449814f00a2) (w 0x7bc45f83ad050e 0x99400685170026 0x3414382d70602 0x24ca16bc3ad04ca)) (q (w 0xb5402882d71dd6 0x145c0098893029e 0xa341d68265001a 0x89a028c265075a) (w 0xa1c0f782d78542 0x8a413283ad0602 0xa1c1588c5c864b 0x24cc497894b071a))) (q (q (w 0xd74367814f05aa 0x9941d68ee70ee2 0xc943d9800d0a2e 0x1ecc1928180864f) (w 0xeb428b82651dce 0x3bd20c0c00d064e 0x60416a828d029e 0xeb41938c130326)) (q (w 0x3bac028800d04ca 0x6060068265075a 0x6020c9cc711c45 0x2de44d841818566) (w 0x145c13283ad1dce 0xb560c08eed001a 0xfdc02087230f35 0x27ba192c1f919ca)))) (q (q (q (w 0x1ac1928bdf0862 0x282450b87470e7e 0x1b3c48489db11c6 0xe341c4838b0ee2) (w 0x57c2f9804506fe 0x3ba4225826f03b2 0x25c0f782030562 0x2fdc06783070692)) (q (w 0xc047588eed010e 0xb547788265050e 0x1161d680510302 0x25e447685f30f01) (w 0x3ba43098cf7008a 0x3bc40f782030562 0xeb4143818105aa 0xc04183834904ca))) (q (q (w 0x2692022cbf7019e 0x23c4035c5f30afa 0xd2406780451356 0xc1c5fb82b10406) (w 0xc04776828703de 0x9941d68ee90c26 0x2f9a022c2d51de2 0xc6c34089391dc6)) (q (w 0x252c1c68ef3147e 0x33c04380970632 0x2fdc15886130406 0x24bc143828d03de) (w 0x24d44538945127e 0x3bb467b80451266 0x14422581811d62 0xeb47738ee90f66)))))) (q (q (q (q (q (w 0xc04006851704ca 0x1461a38ae2808b 0x3cc26b86ab0611 0x31f45358b2285ab) (w 0x14cc567431986ea 0x13e4207432586ea 0xeb65e3840e864f 0x288a1d8c7071415)) (q (w 0x2e5a1d9ca2b1d1a 0x154c00944319586 0x1a542ec45178ac6 0x1c5623b847b0afb) (w 0x1c8e17680fb063d 0x2da43a8ca6b16b5 0x1e0619e82428eff 0x1e0e0db853b159d))) (q (q (w 0x1d1a3cdc3351551 0xad63fe82b5058a 0xdfc1c08c230e09 0x224e19f8af6858b) (w 0x22fe2998b130d3d 0x1b6a2bec57d1405 0xba46874a3f94d2 0x2a2e106832094a7)) (q (w 0xa22588c1bf0e9d 0xbd45424b1390fe 0xd84100830c950b 0x33a258bc2f50122) (w 0x2a1448e4b238702 0x110421b895b06e6 0xc1a542c9a9087e 0x280a5d8c2f3066e)))) (q (q (q (w 0x11ec1624be78bb2 0x452162c479086e 0x19ca08ac4eb094a 0x11e408a4c0b9b4e) (w 0x89208ac4770122 0x1c545014c1383d6 0x2d265a486d898bb 0x31c61f68621096a)) (q (w 0x138208ac11509d1 0x37c43ea8a5d1036 0x33de3548a3699c3 0x3612687ce7d13c1) (w 0x17b41618d898c52 0xbe44134ded8ca6 0x388e5e58e1185ee 0xf9c48e82d513e5))) (q (q (w 0x148c292853b0a66 0x1f5c5848a690dc6 0xb1438483c913f6 0x110421b877f1416) (w 0x2df400c82f5087e 0x35a458942d58c42 0x6416a8377123a 0x190c2f9862116fa)) (q (w 0x244220843713fe 0xb9467b88c9087e 0xb3404482290126 0x26a415989770dae) (w 0x21fc0f745239c46 0x646b482f5104e 0x10dc1bb836b123a 0x10fc04880890882))))) (q (q (q (q (w 0x243c4443f9192 0x339417582ed03be 0x29743cb8b7f046e 0xb141e487d50fb2) (w 0x83421f84b11416 0x1c5450182270bda 0xacc4bb85230b6a 0x8a44de88c50126)) (q (w 0x388c4d482cd19ee 0x225c2cb41df84de 0x2ca44ff88f510aa 0x280c2f6820d0ca6) (w 0xb344bb838d0e2a 0x1c344fd8e231352 0x77c50387071416 0x124c2b98df283bf))) (q (q (w 0x77e15981de844f 0x184c53a8677151d 0x2c5c47d86eb037a 0x12c400c8a850d92) (w 0x25dc1df838d1aae 0x26a416680930122 0x1c344fd81df1c46 0x280c2f687071416)) (q (w 0x3242048c2b30e2a 0x1b8c33a867b0b32 0x297453487f516fe 0x27ec3ea87d70fb6) (w 0x282c16287090792 0x18a416685ed1bda 0x256c1ba82b312ee 0x33dc0ef8091140e)))) (q (q (q (w 0x24662e8e231352 0x317a049c48513c1 0x1b2437541df95de 0x4ce0998306887f) (w 0x2a7a220c61304f5 0x2f45fb452386ee 0x166631486da8b2f 0xc3a38aca59063d)) (q (w 0x21fe07688558682 0x232631385430dc5 0xc7a47ac2cd0791 0x189c371491d83b6) (w 0x2a1627d84ea94eb 0xc2a577c2c71b11 0x24449e83471c22 0x24f6048893c9627))) (q (q (w 0x2da41e482c51415 0x24f46cf8c4e962f 0x172c265840099ef 0x24f41a386ad086e) (w 0x10de49e8ea51626 0x1a5464f805b1405 0x243c481fc8997 0x9c0ee80b70013)) (q (w 0x179471285bb0f4a 0x2444de88c50b52 0xd64444884904de 0x1b6c44187bf06ae) (w 0xba421b89ff0c42 0x367c4c883810d6e 0x33dc1598977127a 0x220c55684cb17ce)))))))) (q (q (q (q (q (q (q (w 0x26441c086b70db6 0x188423b847b1b3e 0xacc4bb843713fe 0x2c5a048ccf7127a) (w 0x33dc15989770d2a 0x2de048895b058e 0x282c384809313f5 0x280c2f282dd17ae)) (q (w 0x1b6c44787df016e 0x33dc21b89ff0c42 0x24e048895b058e 0x10dc4ff85e505a9) (w 0x327c048895b058e 0xacc4bb80930d62 0x80c530409199ee 0x24450185e1016e))) (q (q (w 0x1ac45058c9f058a 0xacc4bb80930cf6 0x37ea048c47708f6 0x188445f40938c42) (w 0x17ac29985b0816f 0x1c414741dd890a 0x256c16d82df0b92 0x27fc0ee86130c52)) (q (w 0x22427d89e1016e 0x317404889a9127a 0x11e46d089f30d62 0xd3434b86ad08ee) (w 0x1c649e80911352 0x31740388d0f13ed 0x26a43858a0a80e3 0x1c444fd40b78122)))) (q (q (q (w 0x2444d480b700e2 0x24675a8be480e3 0xf4200dc01b1505 0x3a6a05bc1bf05a2) (w 0x1e2c64941fd880e 0xb5600e8a82858b 0xb6e03883b1140d 0xaf430a862308b9)) (q (w 0x11ec5f342dd85a2 0xb7e23b89f70d2e 0x39a21d8cc0b079d 0x25dc1c683b10562) (w 0x26a40de82db0112 0x278424288fb1c46 0x281c38689fb127a 0x144413408980e2))) (q (q (w 0x194c2f580891cf2 0xb6c49e89e105be 0x2264fb847708f2 0x22419e86ab0229) (w 0x1a5c49e847708f2 0x2c2c336408993ee 0x214c04441158d3e 0x22649e89f70d2e)) (q (w 0xb6a16fc33d1659 0x12ca044c0891a1e 0x2242be42db8ae6 0x27ea044c47708f6) (w 0x1c450380890e1a 0x22617d832e80e3 0x10de50f8ccb1429 0x11de51384f9143d))))) (q (q (q (q (w 0x177a23cc5f30b79 0x146c348447b8072 0x132e5a48be48967 0x20aa2beca570b75) (w 0x135a2d8c125182a 0x14cc63845bd87ce 0x18560388a468bc3 0xe9204ac0710129)) (q (w 0x1c460443a580e2 0xb8603882e08f13 0x319a009c0710025 0x1c400847a580e2) (w 0x209e0388ce68023 0x1eca342c0710d09 0x1c477347b380e2 0x23160388e94917f))) (q (q (w 0x3b7a47dc0711db9 0x1c416c493d80e2 0x256e0388b7885b3 0x1120c0c0710301) (w 0x1c428b404580e2 0x145e41084e880e3 0xf2a20fc123083d 0x8ea24cc1bd0932)) (q (w 0x157c0534821967a 0x26461638d2e92ef 0x26a650b87071429 0x1c1c4dec709144d) (w 0x27845da8a3493c3 0x1c443858a2893c3 0x184c292868493e7 0x27de0c681288d0b)))) (q (q (q (w 0x24aa4fdc9f31da1 0x13ba2aeca290aba 0x132a4ffc0370076 0x88c56c44cb8a66) (w 0xffc31f85c89407 0x4400983e0940f 0x52505c3ff0892 0x3822523c0110026)) (q (w 0x2a3252bc6911b22 0x13d4462801107c6 0xbfc5b248c58aaa 0x1296252869094c3) (w 0x2c2e2af854f1d1d 0x5f40c880a903ad 0x282c2e540a982f2 0x29842ef41798d9a))) (q (q (w 0x934143417d843e 0x1b2c348419186b6 0x134a530ca0b03af 0x19842f14b1396c6) (w 0x23162a488c48cc3 0xb7a0b0c16106b1 0xb346fb4b178a02 0x2d266c186da967b)) (q (w 0x177a5b2cacd07a1 0xaf41e44b798446 0x4443a4bb58712 0x3026010818897cf) (w 0x302e0e881c90129 0x173262ec6cf1b35 0x1b340094c678c6e 0x4c5f34ce78d96)))))) (q (q (q (q (q (w 0x33de01e813497cf 0x280a687c0eb19a9 0x3cc3934a03801e 0x66e179819a8e4f) (w 0xf220c3c1870bf9 0x224464645fd8fbe 0x21da448c38719d2 0x20146e640e381c6)) (q (w 0x124c44a889b14a2 0xef635883bc9b07 0x2f6e50a86b117b5 0x2ae0db86b10155) (w 0x6ac2ce4d898ae6 0x29446138b969b23 0x100a5cbc3ed1612 0x306c4674c2788ca))) (q (q (w 0x1caa6e6c02f0066 0x324a6f6c1a50366 0x6d473b4c938596 0x37ee0728cd4836b) (w 0x1672708c37717f9 0x13fc48f4e238786 0x2b7423f859a9c6f 0x22340d581bf107e)) (q (w 0x15cc3e88ac710b2 0x1bbc2e9447f8d62 0x196422e46ef8cee 0x192232ec6f50cba) (w 0x72c09a4e6586ee 0xf9444041cb80aa 0x383e70784229103 0x322a66ec57119b9)))) (q (q (q (w 0xf42734c5a90bd2 0x34b46f683cb1926 0x39de2b98a1c9927 0x7ba73cc51f0951) (w 0x153c4bb4e8d849a 0x257c73e89568a9f 0x1f2616687c892bf 0x24624bbc2cd1bcd)) (q (w 0x4ea6f3c9271cfa 0x33c5cc4e95806a 0xe341c3896a9d37 0x366c34580cc92d7) (w 0x1144364ea582a6 0x192c10185dc9d63 0xc740828a589db7 0x397418641058636))) (q (q (w 0x205433b857c9cbb 0x14cc6c188868afb 0xbd455248158ae6 0x3b7e64b86f49dbb) (w 0x363a773c2bf18f9 0x70a774c6b11a36 0x39f44c04eeb8692 0x36aa776c973157e)) (q (w 0x11241f24ef19d96 0xc41904ef38026 0x307437a4ef5805e 0xbd40998bf6983b) (w 0x3bde53887d08267 0x3562588c1ab1621 0x12141be81490d0a 0x17d41f68349059a))))) (q (q (q (q (w 0x362c493853f124a 0x24641c685730926 0x228c48d89151242 0x1fdc27d890f1c6e) (w 0x210c3ef8be886fb 0x1a1629a85730b3a 0x35660db897912f6 0x33c07282271c8d)) (q (w 0x641a482f50612 0x2ea44f2422799d2 0x1f7441f8ab10ae6 0x89e0db8535044e) (w 0x16fa5f4c1b717d1 0x41433b841503f2 0x39b45a681b50b42 0x2c2441f8a3d166e))) (q (q (w 0x1f7452e881b155a 0x17d45f487d50fae 0x278c2b9853f1422 0x89c4e189f1141a) (w 0x25fa113cd59036e 0xbd477683091d36 0x2ac441c8a510692 0x25e44bd89730ae6)) (q (w 0xdf4113838d12d6 0x2052113c7f709f6 0x24a44908919071a 0x3bda1bec90f1c6e) (w 0x1a1450f441586ee 0x1a160db8535082a 0x1a163428bdb1419 0x25e44c18e6512f5)))) (q (q (q (w 0x20541c68684902b 0x2ec427d822706fa 0x33c76542279dd6 0xdf635e8df30032) (w 0x15cc24983490626 0x14d40db84fb1282 0x24bc49f890b071a 0x89e7758bb1044e)) (q (w 0xc1a342c4610801 0x261c40ac2f50692 0x2bdc4c34a3d872e 0x14d46c18c6b17b7) (w 0x269451e83490ae6 0x26ac48984fb135a 0x3bac5d8822712da 0x355c0998996844f))) (q (q (w 0x28f652f8a528267 0xbd43648dfb0611 0x12e40b184b497d3 0x1f5c3df8a5106b2) (w 0x1af41b483c90faa 0x2b8c5f4899705d2 0x14fc5118ee507da 0x23540998a250d2a)) (q (w 0x124c1a489e71286 0xe3450784fb1432 0xbac38e413392fa 0x29743ef81051926) (w 0x220c44780dd01aa 0x1f441de81b3034a 0x289c1bb8541082a 0x234c4e589f90266))))))) (q (q (q (q (q (q (w 0x250c4be838d141e 0x26bc49184fb1432 0x4167758bb1044e 0x4ce1668df91055) (w 0xc6c14e85391601 0x2d3437c8db7020e 0x206c52e8a3b166e 0x41e2b981b5155a)) (q (w 0x39fa082c4ff0209 0x2842d141638d12 0x1a3c60c831c8143 0x2fdc00c41a585ce) (w 0xc3434481a4836b 0x89e17b8862834b 0xaba112c2250bb5 0x15cc55842af94d6))) (q (q (w 0x12e61068c2e877b 0x1ab251dc349061d 0x30be34b8c198692 0x243a635c57312f6) (w 0x426accbb11dd6 0x360e18181531d3a 0x1bdc20e83e91601 0x20dc41d8aad0fe6)) (q (w 0x1d3c2428aaf1b6e 0x2f74329864f139a 0x121434181ab037e 0x2f761c685f70266) (w 0x22643de878516b1 0xe3432986f9113a 0x270605a89c096b3 0x8342f686ef00b5)))) (q (q (q (w 0x1edc44b87b90f0a 0x36de35f8c188ddf 0x290260cc6951831 0x17b402d86ef1556) (w 0x2f7448c4a418ca6 0x246c45184d9059a 0x362c48c4bdd922a 0x30044934d8b871a)) (q (w 0xd245ee89211b16 0x3bac48f8d59020a 0x290433d8b7e97bb 0x30bc49046ef8dde) (w 0x4147758bdd0ae6 0x194c64a83ce9483 0x2b8c5f44bdd859a 0xda44bd80190d2e))) (q (q (w 0x1f7c41f83cd077a 0x194c37c889d1136 0xd2445881b7059a 0xef46008980877b) (w 0x2bdc4b543bd8692 0xef61a483bd079b 0x4141de80ab1305 0x19dc32e40ab9762)) (q (w 0x120c5318aad0812 0xec43ea84850916 0xb342b98577079e 0x65c0ad43bd8ca6) (w 0x25e463580aa82b7 0x2ae52081051762 0x1af4204c8150031 0xf3c3ea8aad0dee))))) (q (q (q (q (w 0x19761c681b7059a 0x2bdc00c8a3d19d1 0x36dc1c6820d0692 0xf2a32ec65d0ae6) (w 0x2aa157c377055e 0x2ae0828a410cba 0x197624984970211 0x1be437b86bb1b1d)) (q (w 0x2ac775890a947b 0x1f643f98b509483 0x1bd25a8c2d1079e 0xdf2580cd8f1602) (w 0x14d40db83130cf2 0x24fc1a4838d06fb 0x15cc559894097d3 0x24bc520834917d2))) (q (q (w 0x2ae0828bb10156 0x30bc4d68c011dc1 0x2ae05581050692 0x215a1d5c6950755) (w 0x20ca520c2f905ee 0xdac4a74be985ee 0x337c4ce4c2f92ce 0x6dc1574c6b9dce)) (q (w 0xc746da8c0c855f 0xf2a64aca5d155a 0x2a9266fc1b706ee 0x3c451d4d598602) (w 0xd92055c0ab1b17 0x620adc35f02b6 0x22c46de4db79d96 0x36d437b4df381e2)))) (q (q (q (w 0x2dfa6fcc6bd154e 0x29740d24dfb9686 0x1bbe3778b58834b 0x28925accd1f061d) (w 0x38de1c68c010dde 0x38da377c38d0ddd 0x2ec44be81050692 0x2ae05589af1286)) (q (w 0x41616686210efd 0x38de0db83730795 0x2ec405583451a2d 0x86e10d85de9763) (w 0x345e23984710df1 0x37c14e80251839 0x1d7c3b0875d06c6 0x37e68b80b10212))) (q (q (w 0x1bd43b0829d06c5 0x37c25b86790cba 0x3b453b40df9a2e 0x2b8c57e886a8213) (w 0x2b8c57e88788cbb 0x168a53bc3450ec3 0x30760df83cf014a 0xf3c2d1829308b1)) (q (w 0x36462bb8d909c8f 0x37e18d80df0639 0x2bf4571810910b9 0x29dc0554e65868a) (w 0x13ec0b183069cdb 0xdf42b6857310c6 0x2bf41f1810910ba 0xe34055835100a2)))))) (q (q (q (q (q (w 0x12144df41099762 0x24820b1c5f10c4a 0xd4432e49bf9bce 0x42673681090156) (w 0xd440288afd10ed 0x2f9401284b48cbb 0x37c3a386811b1a 0x3bd45b48c1d0526)) (q (w 0x345c44787df14ba 0x1ac44418aad0dea 0x22244098d15071a 0x1f44446883f1b22) (w 0x37e32480258a66 0x92340c69710a5 0x25ca429c38d055e 0x2ec64c0897b1cfa))) (q (q (w 0x4260558a790211 0x526f3c49f1c01 0xd14700cae315fa 0x52084c1090156) (w 0x2102736c2f905ee 0xd1473fcae315fa 0x3a6e1a48e7e868b 0x3a6a74ecacb142d)) (q (w 0x70c49541098212 0x83e15a820e9dc3 0x83a15acaf7133d 0x388c37b420f9b5e) (w 0x151a6d7c6bb0ae2 0x2aba2a3c6790d72 0x15dc6c74e239622 0x2c042bb8cac9ddb)))) (q (q (q (w 0x2ba656cdc7079e 0x1be42c9c2bd0b26 0x28f2703c6531c0e 0x164e6c78b010b26) (w 0x28f629884830b45 0xef21f9c3f30979 0x4aa1decbdd0bda 0x196c3ff4bdd8082)) (q (w 0x80c01e82448cb7 0x29743b3831b0256 0x1052122c7d50fb2 0x248c64184158a82) (w 0x1bd477686f69def 0x3be607d87249ddb 0x1ffa77dc63b0dd5 0x5f46ff4efd8c9e))) (q (q (w 0x37fe0848d2882fb 0x36446d78d8f1679 0x219c44a8c1d0792 0xb345cb87d71072) (w 0x23dc58c86230be6 0x227c479883d1206 0x37fc06781091202 0x2e5e0288ce29633)) (q (w 0x12f416883e91601 0x1f7c52883cf1b8e 0x20dc4218839155a 0x15c42bb88f71752) (w 0x2e5c47381b706fa 0x33c58c88e9068e 0x227c47988f91bfe 0x1df21bec1091202))))) (q (q (q (q (w 0x10345a8477d871a 0x1fac099857308ba 0x193c55787ff1622 0xfb459386570ca6) (w 0xb342938531090a 0x14fc48188f70be6 0x23cc47c8dff019e 0x24043be837d113e)) (q (w 0x2e5c442445d8212 0x2c4422e88e89623 0x1df41be853511ce 0x1a921bec1091202) (w 0xb44656445d8dce 0x2b341e546e7879e 0xdec3e788028efb 0x1ae635e86b90d76))) (q (q (w 0x1f3e6c88e470dea 0x5aa58ccda3101d 0x29be1b983d114de 0xd7c375824d0881) (w 0x13a220c6c905ea 0x36346824b27802e 0x113c1ec8eec96a3 0x2e5e66d84bd17c2)) (q (w 0x2e5a60ecd171601 0x168c66e82f5149e 0x1d9c41f85a30916 0x1f643ee8aad14a2) (w 0x6f41e787d50fae 0x368e166892e995b 0xc4c41b867b0d0d 0x6f42bb8d9101fe)))) (q (q (q (w 0xb40188e6e8d0f 0x1d9c5cb4daf805e 0x1f5c3ec8aad14a2 0x2e5e2d18cdd0faa) (w 0xfa439d8b5100a5 0xa4c60e872b0e8e 0x7418986f50ae2 0x4ac16a84bc983b)) (q (w 0x227444a873514a2 0x24d415e8ba908b2 0x334c66e85a3059a 0xf6460e4459837a) (w 0x345c09584bd17c2 0x2974556873514a2 0x116441b88431072 0xacc59a81bd1b46))) (q (q (w 0x11666568eb505ea 0x20e460eca5117c1 0x36462bb8d910626 0x37fe6cf82cd114d) (w 0x1164052809f13b9 0x32b475a8d911bfe 0x34547764459837a 0x1af41898571147a)) (q (w 0x29443b3883f19b6 0x1f5c3ec87dd155a 0x9643aa49dd8faa 0x1f3c40185b3112a) (w 0x19ac3a7811b126a 0xaf41668a3d0cd2 0xc4c2bb857108e2 0x19ae2d183cf0d7a))))))))) (q (q (q (q (q (q (q (q (w 0x277465188170dae 0x6f406980db0032 0x294c0f0835a8eab 0x24bc08d814b05d2) (w 0xa4c1b182cd0ee6 0x29743df8aad0dea 0x2b6c4428755106e 0x11c406780db01a6)) (q (w 0x1af418985770ae2 0x6f44ee8ca3079e 0x7425e411b8032 0x1cd4528866b0256) (w 0x2e8444e889501f6 0x28f449789350f9e 0xc4c2b88471059a 0x6f41e788170d7a))) (q (q (w 0x277436b82b31946 0x6f422c811b0032 0x22141a38c848cd7 0x168c33584850eab) (w 0x640de89dd1946 0xfa4029466b88b2 0xf6400e82cd1b1e 0xa4c395873b0f9f)) (q (w 0x294437a812b097a 0x210c41c8aad0e6a 0x11c408d866b106e 0x1af418985770ae2) (w 0x640de89dd079e 0x31943e9411b88b2 0x228c457833915c6 0x2774651811b1b5e)))) (q (q (q (w 0x46e22c8019037a 0xb442458bb9079d 0x4aa22cc1bd0527 0x1f743b3883f0142) (w 0x116408d40a18fb2 0xc6c0f28bde8237 0x22543de8757154e 0x24d41748eed113a)) (q (w 0xb3449d88a7125e 0x14c40da86bd057a 0x2b6c25780db0a4e 0x3bb222cc0cf110a) (w 0x336c0da86bd197e 0x1f543ec8aad0ece 0x33c56d8459079e 0x46c2938531037a))) (q (q (w 0x39c419445986fa 0x19ae485892d008a 0x6d4166873b966a 0x1d5e00c82f50a6a) (w 0x39c08086bf19a9 0x22c42c983bd008a 0x6f44b7894d121e 0x164a1decd1705ea)) (q (w 0x31fc1de80ff1372 0x149c2988535037a 0x4940da873b1a2e 0x1f64556876719b6) (w 0xacc3ab83cf0faa 0x184c17a8535037a 0x149400c86c90dd6 0x1c740218938877b))))) (q (q (q (q (w 0x52c095835b04b2 0x22743b987350f8a 0x3bb456e83630e56 0xba45d080ff01f6) (w 0x229c49789351276 0x6f41e78dc7059a 0xba412d42598d7a 0x193c002800712de)) (q (w 0x1bd465c8cdb1602 0x2ab43b38d17194e 0x9643ea87d90f7e 0x1af40de8adb110a) (w 0x1f140a58190800b 0x3bb41b1889d0ee6 0xba45d080ff01f6 0x24b449a893b02ea))) (q (q (w 0xc453892f1216 0xf5a003c6bd06a6 0x30920c8c91501ce 0x1ef40958a53007a) (w 0x644776889d0e6a 0x1441a38e3b1b5e 0xac416682b3000e 0x6f436b83cf1b8e)) (q (w 0x193c64e40078d7a 0x329c37a8cb904b3 0x2ab452887671a2e 0x1c3ea87d70fb2) (w 0xef4002c6bd000a 0x14c429a852508b2 0x4241be811b0a4e 0x1243aa8938800f)))) (q (q (q (w 0x3ad41adc12b00ca 0xb441e787d90ece 0xef600c8535037a 0x1dd4177814b1a39) (w 0x32fc55787ff0e3a 0x36c06984af15b6 0x149c2988535019e 0x193c1ad84598f7e)) (q (w 0x1f6455687670dea 0x6f416883cf0faa 0x1dc03d80750a6a 0x1d9c74540758d7a) (w 0x6f403282cb00ef 0x1c03a83bc86b7 0x123a003c37d0236 0x5cc100890f032a))) (q (q (w 0x25343b8886c8237 0x38f45fb80bd0566 0xe1c00c81958d92 0x1e003837f071a) (w 0x34145a8867b19dd 0x333c2c942019a2e 0x2e5c29286eb0c26 0x1f5c5288daf0d92)) (q (w 0x33743ea8aad1a2e 0x3fc3ee883f147a 0x6f43ec8767024a 0x20fc0de8b96877b) (w 0x31fc4b945938fba 0x1d56159892f0e77 0x1a64197821f1a8d 0xd1c0c88e3b1c0e)))))) (q (q (q (q (q (w 0x1bac309875500a2 0xbd436485930a4a 0x336c3ea8aad1a2e 0x3dc3ee883f147a) (w 0x33c3ec8767024a 0xacc497432f837a 0x21b410f80888eab 0x1d5402883471a8e)) (q (w 0x93435f8365017a 0x184c057827b0ca6 0x26429285730dd6 0xa4c245835b013a) (w 0x4ac09280f7065e 0x1f743d48767107e 0xb1c1e787d70fb2 0x33c17a86c9037a))) (q (q (w 0x33c1de408997ee 0x24e41a38248813b 0x65c1df82ab0546 0x184c13d824d06ca) (w 0x26429284410dd6 0x274149835b0092 0x1ea43b3812b007a 0xb1c1e787d70fb2)) (q (w 0xc4417a86c9037a 0x2265fb80cf0112 0x168c027866504fd 0x1f5406d84590526) (w 0x1d9c66d87d70f52 0x20fc51e82c70fb2 0x6f41b383cb0fba 0x24bc1a38e3a813b)))) (q (q (q (w 0x9641ad878d015f 0x32e451e864f013a 0x329c68b87d714a2 0x1af43ea8aad0dea) (w 0x20fc66e87d90ece 0x6f41b383cb0fba 0x22604480190566 0x38dc04ec0a10b25)) (q (w 0x6f404480d90a6a 0x17cc0c989808113 0x3b24354897f0bb6 0xaa40ab892f060e) (w 0x243c02881eb0c26 0x46c159886d087e 0x38f41638bf7017a 0x28617a86c906be))) (q (q (w 0x36429a82c714dd 0x6471e81410142 0x2241bf838d070e 0x1e1be81bd000e) (w 0x2e9a044c48515f1 0x3641c381bd013a 0x347c186409d8a6a 0xbd449180a1808a)) (q (w 0x64e5718b588237 0x1e5c0cbc9c513cd 0x9661e782498fb2 0x29641908ae70469) (w 0x36c0698123023e 0xd8c52e895484f7 0xdec22987cd101e 0x19ec33c86bd0d72))))) (q (q (q (q (w 0x341410489888547 0x65a1dfc237047a 0x8920cbc89d0f3a 0x18e4308826704c6) (w 0x154c2b18a470d8a 0x1f341bd83530006 0x1bd4325865706c6 0x272c4fc86d70546)) (q (w 0x248c4b0894311a6 0xf22112c69512fa 0x9ec0cb82250492 0x9640d081b9034e) (w 0x289477289cb13f2 0x64c19c897d0dde 0x3a641e741939286 0x306c63c8126832f))) (q (q (w 0x158c77d41278206 0x128c1988a46844b 0x20943de8b508493 0x40c0938c1b0082) (w 0x3b7411282491432 0x272c4fc83ab080a 0x1b244be894311a6 0x34ac5a841278d2a)) (q (w 0x9263c9879514ba 0x29443fa845319f1 0x2d4424b87b50f72 0x271468082371a12) (w 0x288c2f986250492 0x27e43958747024e 0x25f44a188d31396 0x19ec58c8546824f)))) (q (q (q (w 0x8d2131c6f50df2 0x1ef43ce83210242 0x82432b8263113a 0x1b5c3778a25024e) (w 0x9640dc81a704f6 0x250c15f897d1246 0x200a093c9f91396 0x12f43a7850b07ea)) (q (w 0xe4c3d083590dee 0x1efc5568a510bf2 0x1f543eb8a4714ba 0xba429285530ac6) (w 0xc35e83671712 0x69c13d8127132e 0x1b5c12c81a10372 0x248c46989cb13f2))) (q (q (w 0xacc4be8943057e 0x1c1be81090326 0x64e159897c824f 0xd1c63a4235871a) (w 0x8d4093825980a2 0x279a093c0071246 0xf3c3ec87671726 0x3640d78ee504c7)) (q (w 0xbe407a42a39286 0xd1c0af8307110a 0x49c11a82a307eb 0x1e084837d000e) (w 0x49e358837514d9 0x21da151c04519c5 0x44443b437d81ce 0x338c5fb4111971a))))))) (q (q (q (q (q (q (w 0x23ac220c019008a 0x94229c37506d6 0x3bc415188ea804b 0x37c151c3751b56) (w 0xabc4738aa911da 0x239c26c802481bf 0x114c3244025855e 0xabc473802511fe)) (q (w 0x241c06f833911da 0xa8c47340258212 0x1c7432d40df86ee 0x19ec17682eb0dea) (w 0x2ab452e8d050402 0x114e06d8bdc8547 0x122e022837d17ed 0x80616582b90401))) (q (q (w 0x1f64151876708a5 0x2a6465342a38faa 0x1c3894547872a 0x37c422982008ac7) (w 0x297455687df0e6a 0x18460de88371086 0x3a045b08a951699 0x12ac2b146398ae6)) (q (w 0x38fa2b1c6ed0782 0x196e4928963008a 0x3962332cae31ad5 0xdfc75c88570d32) (w 0x1d561c38e488df3 0x240a3bac02f1d79 0x3adc49449558a7e 0x12f41f48eec93bb)))) (q (q (q (w 0x20fc24388891026 0x1ac41c38571111a 0x14cc3e88883155a 0x2bdc00c8387181a) (w 0x214c4768adb019e 0x1f444418aad11ee 0x227c47980df0c92 0x14cc37683c10212)) (q (w 0x1d547258a6c87d3 0x37c21f4c6b107d2 0x121e1ad82330b26 0xce4476838d0049) (w 0x1b5c1e086ed0212 0x1dd4094402587d2 0x200469786a70466 0x22243ef87351026))) (q (q (w 0x14cc32487d1111e 0x39c7584233837a 0xddc186894d121e 0x24bc17a823306ea) (w 0xe3c1c8896b12ea 0x164c6204233871a 0xc34067866b06b6 0x49c1b5801905ea)) (q (w 0xce411982af14da 0x49e29986b1068e 0x114119cd6910d9 0x92157c94d121e) (w 0x962b183e9024e 0x3d2093c1f71d71 0x49a1f4c0bd0956 0x55c0b981951d92))))) (q (q (q (q (w 0xbd4186837f1c7a 0x24bc71e830d07d2 0x2bdc1a383391306 0xdfc376801905ea) (w 0x158c012838d070e 0x49e1e086ed0212 0xf0437681091c9d 0xbdc63f882882af)) (q (w 0x55c093830705f2 0x20fc5d488f682af 0x33a40db85350fba 0x6564748b1111ce) (w 0x121f4c4311751 0x149403a85270a62 0x1d6575882a800b 0x13cc2b688290dee))) (q (q (w 0x2e8407b83e310c6 0xbdc71d80cf0c72 0xc3c344868f05f2 0x6f404e83070566) (w 0x6435e8157032a 0xf04376810915ee 0xfa447b4157824e 0x241c255883d1206)) (q (w 0xf043768109004a 0xc340678535036e 0x31a42d1419585ea 0x2d3c65386f50c02) (w 0x2ab4360883f0726 0x1f543ee8a5d0f7e 0x1af4174836919d2 0x6dc29a81950032)))) (q (q (q (w 0x23a4479889f024e 0x55c19c88ed068e 0x6561e086ed0212 0x1ecc47581f712a9) (w 0x12ac17a830d19c6 0x940ca88e70ac6 0x4240ab834711d2 0x23da1f4c3c10dda)) (q (w 0x15c42f18c691a8a 0x8bc116864b0c9e 0x329c37a86f70406 0x297455687f314a6) (w 0x23cc44f87d50fb2 0x20d437789050d2a 0xa32117c6bd05d2 0x154c038893d04ce))) (q (q (w 0x23ac352807182ee 0x8bc1e78b890342 0x241c16684ab19c6 0x239c1f48d290032) (w 0x940938563032a 0xce4476834711d2 0xf04376810902ae 0x80401384bc832b)) (q (w 0x1d9452e8aad14a2 0x164c0958df10ec6 0x9e1ad81bd090e 0x205c6f8827312cd) (w 0x14c449482a30916 0x33c1ad80270a6a 0x28142b182f5061a 0x275c46f861119ba)))))) (q (q (q (q (q (w 0x49c19c8983037a 0x8060128157032a 0x1bd41018c5b1461 0x29745568a5316fe) (w 0x1af434b8c410faa 0x287c100801905d2 0x49c01289830c72 0x8060ca81570672)) (q (w 0xcba117cda31be1 0xd1c11785930a6a 0x33c1ad82010672 0x55c09382f5061a) (w 0x31dc3b2422f832a 0x121c013812b07b2 0x1d5a013c1bd1b5e 0xd4c40b8df104e6))) (q (q (w 0xd6c1178027077a 0x158c17a830d019e 0x9e1008195024e 0x2ab429385311dd9) (w 0xb346f887d50b26 0x8061ad88af12de 0x1d9c529822d0255 0x31043ea87d914ba)) (q (w 0x49c2b180cf0402 0x6435e81bd0672 0x8060ca8157004e 0x8be0ca81271881) (w 0x1c7c63487730e91 0x12bc2ff84588547 0x4ac65f82a30b46 0x337407d8205045a)))) (q (q (q (w 0x294c66086f508a6 0x1d9c41f8aa70726 0x1f7452e87bf155a 0x151c11787d50fb2) (w 0xc34173873b1b5e 0x6435e809d0402 0xce40938563004e 0x9e0ca81bd02ae)) (q (w 0x227439a801b0255 0x371c5d48a3d0dce 0x6e0de82930b26 0x1bd409587cf0979) (w 0x20e4556873514a2 0x15c400d88371086 0x1cc439b83cf0626 0x6f414985931b8e))) (q (q (w 0x2f84561801a8403 0x14d434382010d76 0x6e49d8935114e 0x1d9c09580491271) (w 0xb1c1e787d9077a 0xc34067801b0cd6 0x25240de856305ea 0xd1c013892f004a)) (q (w 0x55c0ca81270672 0x8041b380048037 0x42425580cf0f1a 0x49c2b183c10dda) (w 0x229c0128949037a 0x151c35e893b126a 0x6404e8339125e 0x55c1a381950036))))) (q (q (q (q (w 0x55c1a38cbb004e 0x3e40cb4005804e 0x1411a401b81a6 0x1a2c2538d82804b) (w 0x2a473a80cd00de 0x2844b0402782a6 0x1c5138ef702be 0xbd40848901004a)) (q (w 0x1bb41e084ab000a 0x1f5c6a58a22813b 0x3b9c1ba80a18632 0x289c358809d057e) (w 0x1401284ab000e 0x96a04ec3c10dda 0x200405a86010a16 0x2d3c1ac8c0d0dea))) (q (q (w 0x1f7c5538393072a 0x223c52e87bf155a 0xba41b586b11106 0x8a477283c88153) (w 0x61c55340b586d6 0x1f5452e87bf019b 0x1b6c29e852d016a 0xba405480b58fa2)) (q (w 0x27e40ec82b312fa 0x57c35889cb11a6 0x42448080251dee 0x289c04e801906d6) (w 0x1bb41e084ab000e 0x297468840f9800a 0xba405a88830152 0x347c56d897d0153)))) (q (q (q (w 0x272c46989f901f2 0x9477b815f0d62 0x641b581091202 0x12ac0038a27013a) (w 0x2d600286ed0782 0x282066c2e90199 0xdac05a8c6b057e 0x289c358809d0032)) (q (w 0x12ac0028025000e 0x2a2003c6ed0782 0x27e4022801906d6 0xacc4be89cb11a6) (w 0x3bdc0af86b112c2 0x4240028901004a 0x35a400a83c10dda 0x9408489011dee))) (q (q (w 0x27600286ed0782 0x1f643b38d7313cd 0x248c64183cf0143 0xf0401281091202) (w 0x347a054c0050dda 0x3b94054815f0f66 0x1404e89610452 0x248c0508ba68153)) (q (w 0x1a940d082628143 0x57c68f8ee500e2 0x240411480190142 0xf0425580250212) (w 0x27451389610dda 0x27605480cf000a 0x1404e8ae91a41 0x28677c8802813b)))))))) (q (q (q (q (q (q (w 0xdd4054ca4b0efd 0xaac60940b5857e 0x147c2ed8e3d06ca 0x1b1c17a8edd0552) (w 0x294c70b86f481f3 0x1f54093ca5d155a 0x1af40abcb8902a7 0x18ec52380f90032)) (q (w 0x289434a85c70c6a 0x8a405a8a270dde 0x1bb4159897d004a 0x1c04e81f71446) (w 0x6e43a34007800a 0x1441fa8b58804b 0x1c4a18109068e 0x1bb41e084ab000a))) (q (q (w 0x1e1018a52800b 0x2f0204ec3ed1445 0x179472140b58d46 0x1c3400240f98ca6) (w 0x65629686dc830f 0x80616f832710f5 0x8b61ed83df0ba1 0x2a22117c53d0ff9)) (q (w 0xdd472a425b86ee 0xa8e0e1892484c7 0x2462154c62d0af1 0x2b8c42b42ab8386) (w 0x18846be8ed68633 0x1404600432f87da 0x4fe02a813e86cb 0x2438e8ded1921)))) (q (q (q (w 0x16b425d80dd01aa 0x204c42485bb0cfa 0x15041bb8889065e 0x17c431083ed04b6) (w 0x2afc1938c008013 0x204c4248db881ab 0x18841f686db1112 0xe1c1b481de81bb)) (q (w 0xcbe16687c683bf 0x96a109c2c50425 0xddc54f82c594d6 0xef61ba8aee86cf) (w 0x2fd21f4c1af0829 0x4921fac1b90092 0x1f2472444158ed6 0x3bac49344319c96))) (q (q (w 0x70c493445986ee 0x2da43eb8a6904b6 0x121e16686b108b2 0xd9c1878ae31a8d) (w 0x10c44c08487120a 0xc1a218caa90d62 0x242c243cc6517d2 0x16c44a8a6904b6)) (q (w 0x10c44978947071a 0x260a218caa90d62 0x10c44a48a310dde 0x3b045fb44319552) (w 0x243c3e480190302 0x604119890e8917 0x243c245836b0032 0x23b41de8367129a))))) (q (q (q (q (w 0x1ac437785ed0ca6 0x6046a38bf68467 0x62245c9270303 0x14b424580cd819a) (w 0x1efc53489650dba 0x1f5c313862914ba 0x1ac45b4877f0faa 0xe344e98a01059a)) (q (w 0x25940c080188917 0x249c245837506d6 0x8cc4c0890506ce 0x8ce35883490672) (w 0x122e6608ab919ad 0x129e023804d1785 0x3312119c2330861 0x1b7470a82d1034e))) (q (q (w 0xe345b48bb50796 0x2fda257c6b11a36 0xdac00c84f38cd6 0x29a413184af0a4f) (w 0xfa444e88950fbe 0x23a4497838d00b6 0x229c35883490672 0x19c2298c93b126a)) (q (w 0x14c44a34547891a 0x8ea119c4310466 0xce44c14531809a 0x8cc4a48a310dde) (w 0x140460c42338862 0x1415988ed0863 0x18aa2b1c38d0466 0x3bac492459385f6)))) (q (q (q (w 0x184c3108d3e8b5b 0xf243eb8a6916b6 0x110447345e3859a 0xdd41b5837711d6) (w 0x16b22f1c5e30883 0x2d6c30986210b8e 0xf243eb8a6904b6 0x10222d6c2cd0d62)) (q (w 0x158c2f185ad06d6 0x158e21880048813 0x195c0c282d10fd9 0x1bd460683c90796) (w 0x220c4478aad0fbe 0x158c47441858d62 0x277a204c2330812 0x129a245c48b0bee))) (q (q (w 0x113e0168123089e 0x113c11d80311961 0xe342f98ced17ae 0x204c3ce8391071e) (w 0xf4440088891092 0x1ac436d888f0fbe 0x88c37c4563859a 0x1a5419c832b0612)) (q (w 0x158a2d6c2fb06fe 0x2f642ed45638c42 0x36145eb864b089e 0x2224409888f0f3a) (w 0x3522ffc6b10db6 0x6437685ad0672 0x16442e78563070e 0x17dc4b945ad800a)))))) (q (q (q (q (q (w 0x223c3ef83d10bfe 0xe3c16686b10db6 0xe3400285910722 0x158c2d6897f1496) (w 0x1a542e780050b22 0xacc1574391871a 0xe3400c839106ea 0x1ac41b38233070e)) (q (w 0x38fc5fb43918812 0x3344928563808a 0x273c4b182b312fe 0x184c310852d0b8e) (w 0x98c68d8b5b0dba 0x1f5c52e87bf14d2 0xd9c16683c90faa 0x2e946e240cd8d62))) (q (q (w 0x15e40d389cc84c7 0x1fcc60683cf0846 0x223c4448aad0fbe 0x69c00d45ad9106) (w 0x14b43ff8add0e3a 0x120424485ad0db2 0xfb4131823103e6 0x329432b864f009a)) (q (w 0x6e35882cd0be6 0x69c0dc8b510e8d 0x1f7c3ce83cf1a02 0x16b6441888f14ba) (w 0x1c7407d82ed0639 0x297458484ad19da 0x17fe2f987d50fae 0xf3c0d381b90e9d)))) (q (q (q (w 0x14b43ff88030bfe 0x22ac2d68d1b0db2 0x17cc166894d12a6 0xf641ef85ba8c23) (w 0x1e3c10b85ad0c73 0x113c11d80310102 0x33b433a81a70372 0x204c42487f5079e)) (q (w 0x222444587df0f3a 0xb340028591111e 0x33f424642178be6 0x1ffc3c888090bfe) (w 0x164400d88030ffa 0x14b468d864f000a 0x329432b82170db2 0x12b43ec87970d62))) (q (q (w 0x19d43eb8b0919da 0xb342f987db0fea 0x6c77a88ae8037 0x1f5c52e8b090c72) (w 0x2fda00dc5f30faa 0x22ba0c8c0450322 0xbc0168031062e 0x6e469a81911dd2)) (q (w 0x14b400d83cf034e 0x184410b8d1b0db2 0x17cc652864f0cae 0x6e3588367059a) (w 0x646492856312c5 0xd9c0c886210035 0x25bc3fe401b8d62 0x12340c788090642))))) (q (w 0xb4023804d094e 0x1b6411d86750a5a 0x1e5c3fa8c0d1a36 0x1f6c52e8aad14d2) (w 0x193c3ea87d70fb2 0x63e3588ca50cae 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66498742336053757865033852),(2,123153825833025),(3,1396207702229082167),(4,11419342024592990282200983685003875201016519696390),(8,128657491853459),(9,128657491853475),(10,123156175143008),(12,1523770),(13,20828483699388096346096295313709260023225133637657),(18,970568567251504534098876243974),(19,37222846487515946744272974856313798803),(20,127241951433774327643832325),(34,102815948365981),(39,1582216129874555527191914881269764),(40,1384611),(41,9740205152083120300036),(43,101166412513432),(44,65288783417701809146478736),(45,1720444884832018494),(46,7971868418978875625020946746196004),(48,13208332683067693391913),(50,10330613552982870097937),(53,31903662649164755300810218908927860756),(56,9335047891933377831061),(57,8117486221324723634324),(58,1724931989905678368),(59,1265547233580154912),(64,14942214005766452543494),(67,475422778667898030369612628108),(68,3726679198787327729689),(71,105564995911839),(72,12544628211978800373842),(73,37782732347153240260419644),(74,95668115996806),(78,8412724156710349512773),(80,144294678971646624732147990875790345551876),(83,1053962173263904832),(84,69215689208917934054236208),(85,9371954901325375021183),(87,100059182333980),(89,9335119974268373672000),(90,8523251547150365376681),(91,1441205211435073553),(92,15237393441090730926099),(97,66498816105011255945912468),(99,8818584099914440294547),(100,108202698242202934377373737),(102,2576175530366135140564459013349401),(106,1144041314314887352),(110,309521885896220992542704369684),(111,6789086434992314621976),(113,9297888682611179692156),(119,1013428677710069917),(124,4686036001307274739760),(130,38388006913682204204130345),(131,4605583022172660402325919531788770072858959878),(132,139653010686105),(133,10256777044239291965458),(136,5111776351606322749727233556013180),(137,628941247846624910751009652919),(138,272379453477299949089772404809),(139,963857191877664914),(140,963870386017198226),(141,1008909132478808092),(147,1022612829910598193041780465719),(153,29319919442339125969362976),(155,65289853292827638014066824),(159,65288783422205408773832849),(164,29319919527918515348176964),(166,76775054655265005635027096),(168,75566055071195379098968221),(169,794831862682088222460341608503),(171,40878446421478251242000820131296813097),(172,995415926722871430),(173,75565907348601459046580370),(176,6368978701026023118460197177401373),(177,13577258555143807836205),(178,12986944721039938265109),(180,1711436585125773363),(184,8707655931443618734229),(188,1148555909394112725),(190,74357461166855143443325097),(192,8486344542155004755996),(194,518611431217482212378118684140299020861446),(195,139096744435777),(196,212522434585259103273066868442397856799337966311882756),(199,240217343096000674670149166666132644539361796401971225),(200,1026923526088917020),(201,15033172022),(202,14020088513048997437500),(203,19647332181193240051105812),(204,1004422576154566802),(205,628947895979266974345510305955),(209,703177749821822150881258446868),(210,124829782202474916273963063),(218,1212474),(221,172884213652326751530160130504031968894982),(224,1582186419313723367543556622385158),(225,12349317273),(226,423332201737907810182867361245913799663636),(229,55616823408919120069165201),(233,1013416029299327112),(235,1148553160681996466),(238,38388006945228294799925321),(239,38387195094810075058143261),(241,15503646889),(244,124825206662251983023669283),(254,12101528036447238037572),(256,127008694001833),(263,3568263527607189239452275158109090302256324614),(264,13208337187768711438383),(265,172876403687308263373659493583087598698502),(266,10847144907794660253730),(269,1108012515215089827),(274,1139548160047816861),(275,117659757854806),(277,96716463916138436466352160),(278,1612349146718330947),(279,973058653721300481107919749186),(280,32644834412690426231652360),(281,9298194933431409483841),(282,1008876141962338367),(288,869289847181066376),(290,6511089288745418182652524214034452),(292,35901445769176532592669667027500610193177257836550),(300,123156644995168),(301,14020088513048594620445),(305,267425576998862699805173645337),(315,16979574848),(317,7765097267228011947006065856595022776752176013328),(329,3579082717203660013585),(337,1026921880378703900),(339,15100993689),(340,172884213794315999365151217882030164541446),(341,101165338001436),(343,842273189500649500),(345,183),(346,139650325790778),(349,1657381293090267177),(352,742796666782169733297973993489),(354,11843372712350867529757),(361,1582186420220897410657437207363590),(362,193140409339130255956431208457),(363,1035927981732987047),(364,869292046204256390),(365,11474446824332170084374),(366,2576135921121282398239168083140614),(367,14497013929),(368,869299743725060230),(369,7084378482304959717542),(376,15385134050510079746067),(393,38387896215219308503482400),(395,257510268550921167363928932360),(396,125356674793572),(401,11437553315291882373142),(402,309517654397525855717827125280),(403,15101272263),(404,855785096552431766),(407,38387896242224961335820329),(408,16980467941),(409,1581239),(418,139649319379070),(426,138550814326908),(429,29318849481630058291560465),(430,104466155389082),(433,14794640053176776130566),(434,127008694010009),(435,37783433251352852046258201),(446,1134996177076527228),(456,5111583206361427676238830757208105),(457,1396148323769245737),(458,1396148323769114649),(464,1582186424452580546205703156662278),(465,2555776747748960717202868393869318),(466,869299743993495686),(467,2150158270771006118235230364327970),(468,170161456236168507727740851050985552158726),(469,1144053409077043398),(470,14295818424),(471,9224214310602354712733),(472,33249297322493342369841184),(473,8486529217781098864740),(474,9298167914030587977789),(475,9408668240540568248489),(476,1144019871287689398),(477,1926992330709070757955680296026116),(478,4686036005155766804525),(479,231996578817196462270735971787486914215945648979705860),(483,215421214094099937019488895001),(486,828762395517657151),(491,10872832067),(494,6287752498754880331020211216056324),(496,108312768168070),(497,13355991186),(498,116009349562502),(500,38388006841624610300207129),(505,12544240884268099280916),(506,22065294554938932279296017),(508,11953868503918762827780),(509,11953940561512800755716),(510,11953940565911115702276),(512,14228750533),(513,15302492357),(516,76168525313756282273407000),(517,179227241021511),(518,179227241136199),(519,1753287),(520,1884359),(521,14497145016),(522,1715889051892105236),(527,812112846981141677038440226837),(536,15503990937),(538,1058443780578132131),(539,9298149886439818182740),(540,112710814679174),(543,139104060407995),(544,684615867199627288),(545,120407396073606),(546,129203489095814),(548,128657491853447),(551,462799971472631115473171297037757012189193),(553,10330559509787811454981),(556,8486191393375703801917),(558,626473527795840481834342252585),(570,14027423888),(571,1135026411431264342),(572,13134568224772870971428),(573,135255433986183),(575,95044101629417819400699933778277882118643209216573446),(579,101166345330728),(581,572024228187340841),(582,12396644407632368042000),(583,12752183446),(588,29319919473864323361112089),(589,262469585527588075253608267780),(594,1126035161202704531),(596,981902380739747986),(598,13134644785965663854597),(599,4237577170254507142884398699711748534045974534),(600,4685936901222000156713),(601,1108008118578200754),(604,108202919607636520111366185),(607,125908645748947),(613,37783433354953238615048212),(624,103374594981762692249215001),(629,999917878962077846),(632,108203546796935024155746345),(633,842265492248133660),(646,837764099160416317),(647,124826092304153396034289690),(651,4990007617582793537179848369430674),(657,11806479192864413949977),(659,50779496402600366562410524),(664,89464347903039054343880729),(671,1876180),(674,2150173130585465956269840052797468),(675,7464758663099659460066894753955856),(679,9335106465120168443968),(686,9372085521654668328988),(691,1135030266232471708),(693,13577290084191100805168),(695,2150175607069896720337866078683142),(700,2576128491667288936085706539925510),(701,1126029112211103917),(702,12581233460404688822340),(703,12913288357932669026334),(704,12913288357932668993566),(705,12913288357382577635358),(711,1144037465621479582),(713,1532087),(714,38387896246749452221005862),(715,12550627475),(716,1711436586065297453),(719,12986944727088527310875),(726,34803167515179486879946631891867730130816657989638),(728,479164100594541446194776162767394020990996),(734,990910679572709445),(746,31435871731112846156939289),(747,1393943594172605328791641904057861732257103878),(752,37783433323428041223454793),(753,45943867181336322575245336),(766,1950094376940568624),(770,124826092376219787239112746),(773,1067482317055287474),(778,1013405584475791494),(789,1499314),(796,1603340847951945795),(802,138554371768492),(804,4686035998007800537148),(810,11806353092076122742801),(813,8412557552662201335836),(814,138549807751292),(815,13503584176538450182190),(816,9408947492308324499622),(817,139654017663150),(818,101166612840476),(832,14429790361),(833,314470019017617720927643369513),(834,14832795845),(835,314466089824105922208752459801),(847,13134568225872584286281),(851,1531274456545304595),(860,2576173065970851905684681366274076),(863,16576725078),(879,284375701607084907073009647046406994147816392953593862),(887,572013781887410217),(889,1720444884831944751),(894,1148553159876690098),(896,37783433305411991768399901),(897,9408812373322977763478),(906,421963096293697819982762478461981328277508),(907,3300651862799550348130901652447504217611141126),(908,14499438098204019703812),(909,986392784549593245),(910,14647012050793696116740),(912,14794766178158820032578),(913,1396146123604959251),(914,15089733908562725355524),(915,1139529467410686109),(916,1715924790516719648),(917,14610172612439680614406),(918,2892119),(919,3481897),(920,14351918195407746891782),(921,3514709),(922,3547417),(925,450639493887243335415655374873),(927,3219725),(929,3350797),(930,129660245848911147956273160),(931,14462598659850004201478),(933,1744450650320982405170890815881220),(934,129660319644891343849947155),(935,15089787958356128956422),(936,1445725307763785788),(937,129661795582611912733114394),(938,101163593113663),(940,1945622115810689074),(941,3481929),(942,3219733),(944,116560581828692),(947,3449113),(950,1711436586065633340),(951,3219739),(952,1126004372998037667),(955,3416349),(957,3547421),(958,1589806406750928928),(959,38388006945207401595723824),(960,100617126486182),(961,37782916796561984982482973),(962,3481959),(963,3252517),(964,628947897159993720095179522198),(965,3252519),(971,3449129),(972,1062962223612510365),(973,1499305),(974,3547433),(975,3186987),(976,51510160895823749418672850371321397252),(978,74357571982444069276713110),(980,3416365),(982,3481901),(983,3547437),(984,13208332683068834390054),(985,842268249014116476),(987,3449143),(990,3547447),(991,3383611),(992,3416379),(994,3547451),(996,4685936901222000189481),(997,105560163221545),(1000,1711437685778513980),(1001,10872832007),(1007,3547457),(1008,3187039),(1010,3219781),(1011,3252549),(1013,3252551),(1017,3449161),(1018,3481969),(1019,14564253849),(1021,14352044320389790793794),(1022,14499618272979467206722),(1023,14610298737421724516418),(1024,11806208974137992618001),(1025,15053020595190753755202),(1026,3514711),(1032,37782068178780597851987990),(1033,3449173),(1034,1532057),(1035,11806353092076257116185),(1037,3383639),(1039,1711436583984922653),(1040,732914306728545102716891111432),(1041,10872832079),(1043,71335257415371104779002013),(1044,10872832072),(1045,1585320401457192992),(1046,94568872820780),(1049,92369849565224),(1050,38387896057571878250078249),(1055,3514721),(1056,139648849559678),(1059,126035128867289459990167588),(1060,3449189),(1061,3121509),(1064,1616852746614145072),(1066,12953264276),(1067,125355198398564),(1068,37782510945688660698775612),(1070,89070912028700),(1071,126454710026342),(1073,117658617004118),(1077,105563989098560),(1078,100066430959670),(1081,37783433309914493360767026),(1082,89070643593240),(1083,138549337931900),(1084,116559105376340),(1085,127006882062505),(1086,140202431144114),(1087,12953297049),(1088,8117526748223207784582),(1090,1384596),(1091,14093884498192760496190),(1096,4685909891719199416349),(1097,12953542825),(1106,1026913082406707240),(1113,1540278906014556182),(1114,2576168106353008928520021565685768),(1117,8191327264458147020934),(1119,8449590665596907053196),(1122,74357571995958167096451285),(1124,1711436583045398557),(1126,12949965645805820968966),(1146,1441187619047702569),(1149,1067479020399337635),(1163,140203505017030),(1166,11437229051169701388310),(1176,15385147560759206051860),(1179,1582191373794258791633498526580740),(1182,1139541012483776675),(1196,425883413369146834369548369936),(1197,571984821815220293478453354537),(1199,7895981152509497188396),(1205,837769594772398143),(1208,140203706343622),(1211,309521885785522507104330940457),(1220,1582191373794627758048966672064521),(1221,1466426),(1223,12987070831177568526368),(1224,11806353092076122775577),(1226,106390084249006641368277017),(1233,89464237222574612355031048),(1236,116556689277012),(1245,12986944727637813633053),(1246,140204644991072),(1247,8486466129997081616412),(1248,17613609697087759711067297850243203076),(1250,10920801280799883427865),(1252,819684821747048457),(1256,3023145),(1258,1337628469936914480),(1260,13577290084189959725097),(1262,138550814146588),(1264,8456732768),(1273,12953043040),(1275,10330460425648139870216),(1277,8456503360),(1279,1108004270019068039),(1281,609136322690525066581593317528),(1283,125908377247917),(1285,1053968221517553861),(1307,2023608),(1308,1585320400316006429),(1309,1253524),(1310,1585320400853245984),(1311,1878069772278399036),(1312,15302287460),(1313,3121449),(1314,16510550185),(1315,1053965472738410592),(1316,628949711360244752949959606406),(1317,1876077),(1318,2150158270771006118228631549427716),(1319,1458197),(1320,3416405),(1321,1396185707433091110),(1322,1396198901773951026),(1323,5071211533911136053717542293135494),(1324,1582191373794258791636246970105860),(1325,2629929),(1326,3383607),(1327,2629943),(1328,631423777423040927482622025906),(1329,3383655),(1330,828759099802067089),(1331,14295687321),(1332,3416445),(1333,3121473),(1334,309521885637894506920878243865),(1336,1715907196317302816),(1337,119307279974472),(1338,1711436584052170812),(1339,116559575195732),(1340,14295572633),(1341,1876037),(1342,1396148323769171990),(1343,886458763938104537794700689430),(1344,14295646365),(1345,193140408490553001469529890820),(1346,999917328065044630),(1347,9408965512754617630815),(1349,11437445230550092947478),(1350,9076798002144061595846),(1351,38387896264764402700894256),(1352,1126035161471426738),(1353,3449175),(1355,1108012515215204521),(1357,12349227080),(1358,1657456070417514544),(1359,11806208974137992650777),(1360,100065961246871),(1361,14295646361),(1362,1139545959749345458),(1363,1396185707433091094),(1364,1507511),(1365,3137895),(1366,3383679),(1368,12986944728738130567197),(1369,14497276088),(1370,4828252910062378182784755912204668266573144070),(1371,14295695507),(1373,38387896264763852340985897),(1374,3121521),(1375,139653480751302),(1376,9076770979996407218326),(1377,2892117),(1378,4612172460518827106333),(1379,37783433305411993916112928),(1380,135254225911961),(1381,16510525593),(1382,2892097),(1383,37782916774043986845630496),(1384,1589788262325731336),(1385,15772459181),(1386,123709555384477),(1387,16577274004),(1388,609131183648982553635815882898),(1389,1499284),(1390,2150158270771006118235229424582662),(1391,14093884496543291498551),(1392,12987070831176964055057),(1393,1507491),(1394,1139545961427255474),(1396,1335444),(1398,38387896273767753061204048),(1400,116556689047636),(1401,2535558722512516134796365530431500),(1402,954858789118541908),(1403,1532088),(1405,12953264275),(1406,12349284499),(1407,2629933),(1409,13208440770560342548553),(1410,1531271707766587412),(1411,990912329042010260),(1412,3416421),(1413,9372085528807870210174),(1414,3726679198787327860777),(1415,309521885785355860172880551948),(1416,11342684184),(1417,4990007617582904271696285201252504),(1418,16040943845),(1419,123707340431513),(1421,117110337847453),(1422,125908645748885),(1423,135255031472297),(1424,1711436584052031547),(1425,11806353092076055748637),(1426,96716463916148333144834080),(1427,1582216129874555527191914881294342),(1428,16980418733),(1429,1062952328209211555),(1430,14497022135),(1431,1715941283929243707),(1432,38388006945223344514359351),(1433,139105066270805),(1435,14093884496543493054526),(1436,1139536614571860141),(1437,9371810715761507786807),(1438,13577299087540454170665),(1439,9297996750854388424749),(1440,8782540868951955669640180626825224),(1441,1711436584052031539),(1442,3579051196402905620505),(1443,116012168552597),(1444,37783433363966486458630192),(1445,37782326356633139330547744),(1447,94905362591999278646181930),(1448,534975389966743305964895399206687726419972),(1449,1540282755446382614),(1450,139653010940059),(1451,13134581738870691110980),(1453,1711437685778645052),(1454,13577290084191100600337),(1455,13577290084191100739601),(1456,12617996332616766644249),(1457,609131789255712101706524459157),(1458,1589806406616612896),(1459,37782732306603249683062825),(1460,11806488200064943972400),(1461,1139531116543770772),(1462,8449599696438547857613),(1463,309521886043776919737882509337),(1464,89464311009554755215458312),(1465,463926290647719977),(1466,1711436585126092860),(1467,940942028867007175288410308644),(1468,1108012515215204515),(1469,623959260079290904059842994201),(1470,4612172442925231693872),(1471,11437445230550093021225),(1472,12101501001654193168392),(1473,2629913),(1474,3514649),(1475,1062962223813861533),(1477,89464347790447414392070149),(1478,9076653869361651851427),(1479,16980418765),(1480,1058471818326024355),(1481,10330505466592283009044),(1482,84628386370159656615223316),(1484,12544240881519320178708),(1485,84628386370172851560062996),(1486,102762421346442267177754644),(1487,135254360129689),(1489,13134568224771998818340),(1491,11806208975238712238105),(1492,1585320401322975264),(1493,2695489),(1494,15973802150),(1495,137455463973027),(1496,8486466144290732777526),(1497,257511175503540295367609548808),(1499,257522660409556646080314417160),(1501,15369609357),(1502,12953469097),(1503,257511175429753319072771342344),(1506,11843273600171703156777),(1507,14430150840),(1508,972894629849669766),(1509,1581234),(1510,12986944727638283100185),(1511,14056905430107817787460),(1512,11437373172956055093273),(1513,9076761955202013356184),(1514,37782916828102027123327024),(1515,37783433354957086570020912),(1517,105565464821818),(1520,1531291499445788692),(1521,11843201542577665228825),(1522,12544348973407935283220),(1523,1053962173263577112),(1525,972894630655230105),(1526,1728660),(1527,118761551593620),(1528,37783433305408145155653652),(1529,99135754568056224639950865),(1530,19647258394216945212899336),(1531,1532052),(1532,215421214167891416914088689689),(1533,12953395348),(1534,14020088513049399885853),(1535,1711436584387567645),(1536,15503917240),(1537,2941225),(1538,314474552747736240610469290044),(1539,139099764162604),(1540,1740983784122442582180239336839755547642213425324222423046),(1541,869290396399902854),(1542,1720444885033271358),(1543,4686036001307274739748),(1544,842270998464348323),(1545,819750801170038951),(1546,9076770979996205047831),(1547,837765198806908986),(1548,15503917209),(1549,1540278907021344790),(1550,1878068670753316884),(1551,15385147558010427047996),(1552,1108012515214614567),(1553,140204578537530),(1555,15302434957),(1556,9076770979996205891679),(1557,562999986905186364),(1558,38387453524891685003911241),(1559,9297996777242667491372),(1560,1612358492500041766),(1561,1144049560987689158),(1562,945853897755955137763760128054),(1563,106113342079004),(1564,12101501001654193168409),(1565,106179065807071620372715647736749119029252),(1566,1720444883556638779),(1567,99139259715155799662886937),(1569,16979329088),(1570,628911624699342232474026844185),(1571,29319587400945799063216153),(1572,137451705688218),(1573,37782658542155949037395993),(1574,1507475),(1575,837762447812599869),(1576,29319144656570032031342617),(1577,628941244451833947163961139225),(1578,2231322579063310946032723608133657),(1579,15503769766),(1580,631425586937355033823144124441),(1582,1148522371134759059),(1583,1720444883556614203),(1584,954852741670437013),(1585,1769655),(1586,12349317267),(1587,129207985799341),(1590,864726315578892297),(1591,267426484136003316141269581853),(1592,37783433323425292444385353),(1593,12885426230),(1597,1212563),(1598,11806479192865823391789),(1599,29319587400945799197433881),(1600,1053962173263822902),(1601,1008892082800304153),(1603,609131183648982553635815882901),(1604,49187115527853026433245666383111593992),(1605,107599010100150317097525289),(1606,14093884482798926438459),(1607,10367525083570372157460),(1609,8032626523057476888865985815355398),(1610,68625776815248361142013335962019881010),(1611,135255433986159),(1612,38388006945207401595723808),(1613,982950687764291910316884803588),(1614,3791507817615253956627998588333557120564887568),(1615,2023550),(1616,139103993372892),(1617,11806488200064876650521),(1618,38387896273773801045999664),(1620,13577375654233758277680),(1621,1603340298196131876),(1623,1720444884832018526),(1625,13577290080341199290409),(1626,1711436585058664493),(1627,12349407272),(1628,210015244214319),(1630,1261108503125368840),(1632,210015244730447),(1633,1720444884831445023),(1635,1531276106215890964),(1636,10330604558978157584404),(1637,120960709206164),(1638,11806208974139200757801),(1640,7971828805501675551770195547144212),(1641,193520556695584),(1642,9224480020230516654214),(1644,17046863998),(1647,11806479210458210877469),(1648,240188780588150954005828599833),(1649,89070979162136),(1650,10920940892388331929605),(1651,140204578537635),(1652,11806353092076257107997),(1653,10330469437794794242065),(1654,13134568226422339739683),(1655,65139919988403118505392991128179048454),(1656,105564659392553),(1657,129755257798720),(1658,1139548708125802560),(1659,6789122479188201340937),(1661,84634105090506087773446166),(1663,10920940892388331905032),(1664,89464348029139843910148101),(1665,980472087565787576298069237766),(1666,51509167028041400470556865141441429508),(1667,89464347821974261319671843),(1668,540417582215828345356596821566431277760518),(1669,774711499246936104),(1670,801736952550572195),(1671,75566940483363176556175494),(1673,14430150825),(1674,186923151433795),(1675,210015244378174),(1676,193520556802127),(1677,1711436586065502285),(1679,1008895386972848156),(1681,17047117950),(1682,11437445230550361497641),(1683,98417163567128),(1686,11806488200064943906857),(1687,11806353092076122800153),(1688,96717644530287597777657881),(1689,118780098020886115820675078),(1690,386269332112014665571836854288),(1691,2048768509300306193827614299308036),(1692,13134568228071808999492),(1693,1711436583582261277),(1694,89070979162196),(1696,14020088505352818630716),(1697,13134563722822712401961),(1700,207996898847158477818741964804),(1702,37783433354953238614933524),(1703,38386973832960382815485977),(1704,137455464046739),(1705,37782658542144952981594137),(1706,37782510945674365168328729),(1707,572013781484757033),(1708,1139545959749345443),(1709,3121481),(1710,11437535316287005581337),(1711,4685909891718796730393),(1712,7140255034235639892578951104208921),(1713,37782510914149167776735257),(1714,37782510914153565823148057),(1715,12349530260),(1716,1286291),(1718,1764762774112797123438590556241924),(1719,28412966877252667945926681),(1720,37783433336929492578705449),(1721,84627943648315082530856985),(1722,2535603290470878943056946704973884),(1723,37783433363966486458794044),(1724,1040440377788924066),(1725,14093884496544365551703),(1727,309521885896220999688657412137),(1728,2892057),(1730,38388006954238243303292976),(1731,38387896273773801046261840),(1732,4686035998007800373277),(1733,1745049),(1734,14499438109751106387972),(1735,314470320990737138909272211462),(1737,1720444884026376243),(1738,10330361346456203501573),(1739,2941239),(1740,819743653069250706),(1741,1126004372997906579),(1742,76171550863545237931008124),(1743,1532073),(1744,122060220833990),(1746,1466422),(1747,3023169),(1748,2190757758041696407941065904357401),(1749,837770694149808189),(1750,11806353092076257116191),(1752,1135009372893569078),(1753,990910679572963476),(1754,7969961829220125237271),(1755,12349243450),(1756,881516070650823149021578166292),(1757,13221912710),(1758,972894629849628806),(1759,29319919527919614859804742),(1760,15302615237),(1761,1026939476592181396),(1762,10920801290145732263961),(1764,37783433354953239219109968),(1765,250085952602926880966257614870),(1766,188030850342919),(1767,1711436585059000380),(1768,84628386433217747979804692),(1769,1126035161202991282),(1770,38386973769913285627551764),(1771,15385147566806989971476),(1772,777463219196379063835288641562),(1773,12101528030949210136584),(1774,15975209156996300570649),(1775,13171304057792448725017),(1776,1876053),(1777,1720444884026638427),(1778,14020088501504527933500),(1779,1139531116745236628),(1780,4605269957576641661647759859619637851299495942),(1781,103669189516137335135698985),(1783,4686036001307275001894),(1784,11806353092076257017881),(1785,7969952807730441035830),(1786,13577299091390623776813),(1787,13577299087540454031401),(1788,63476924880561949431312838982076162103),(1789,7708083209994724003471993428434985),(1790,14130642845363660521497),(1792,123157651595360),(1793,1878069772278399068),(1794,105565130080320),(1796,990910679707459780),(1797,13577375654783446949961),(1798,19647332235236435579551752),(1799,13245230659421577183240),(1800,14020088513049399926813),(1801,2150185509078721673959301611405318),(1802,208915598762044),(1804,21103644591356310488466182758950109190),(1805,15101239479),(1806,105565130121280),(1807,1711436585126092892),(1808,1531321735545765956),(1809,17614238568164229386743457244600606726),(1810,1603350193733672996),(1811,1026904286313685016),(1812,8117540287063797284998),(1813,123315045777658493968957506),(1814,1720444883556589623),(1815,116556554731584),(1816,94566456721452),(1817,864785694911856689),(1818,106115087179830),(1820,101167284854838),(1821,101167284011036),(1822,139100973129882),(1823,1026909785482362908),(1824,1657456061760274480),(1826,14093884482798926389303),(1828,1507386),(1829,101163458895933),(1830,15495837047794686419029),(1832,1661896990164615260),(1833,4989928379747691804517591103086640),(1835,74357461130824696754151574),(1837,37782916796566383028838425),(1838,12886114368),(1839,7084252354570109820987),(1840,1107986675685277831),(1841,1607853793696514108),(1842,11342651420),(1843,75566940505900969258008722),(1844,13134644787066249257001),(1845,1720444885033402462),(1846,15033852000),(1848,14295572637),(1849,1589822351347335190),(1851,8486466114052485292127),(1852,963886882651070610),(1853,1108016365720379555),(1854,572013784035156041),(1855,139650326012030),(1857,13134568225872584187940),(1858,139650325954686),(1859,139650326044798),(1860,139649319411838),(1862,97867676278827),(1863,1144042962843959422),(1864,3800421132487614578713),(1865,3800421132487614603289),(1866,7969822186296669536391),(1867,76772988219047902739619865),(1869,17046904958),(1870,1144049555551010900),(1871,1144003376062832766),(1872,15975348768584749072420),(1873,7969822186296669536289),(1874,57430876315705508573118611),(1875,1400686560898859058),(1876,302086991478316143573624832025),(1877,25577148472198889723119323250354501733581555138566),(1878,628940037776863938931837796478),(1879,609135416070086959987015729304),(1881,314474552489441271389002104857),(1882,1531925),(1883,138550814417020),(1884,9371972910221762240575),(1885,138552693194852),(1887,14295720093),(1889,1581219),(1890,12544348973407935168532),(1891,1891572323883745328),(1893,12550865044),(1894,9371981940518412419112),(1895,100064014630966),(1896,105561572769856),(1897,8456503303),(1898,123706601881644),(1899,13134644787616005259300),(1900,15301681193),(1901,127006881472551),(1902,139104731414715),(1903,115461492611721725381394494),(1904,1144015470690549788),(1905,125355600715849),(1906,1008898681950707761),(1907,11806479192865823367209),(1909,1286297),(1911,93698318826725552651952178),(1912,828743703685767229),(1913,1053962173733765266),(1918,119688342114792052418510914)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fd411d844f0ce9 0x2224445879d1026 0x35a41f14217911e 0x14b44ac8d3512b6) (w 0x6e410b8d1b0db2 0x80c0c783cf034e 0x193c32b85d90bb6 0x142c88ca50c96)) (q (w 0x16d43588367059a 0x172c31f8400831f 0x17dc4ab42178b8e 0x12ac34a818f042e) (w 0x64159801b1496 0xe44066837506d6 0x122c20482330b9e 0x24ba00dc6b1059a))) (q (q (w 0xe1c1c680190b26 0xd5c0f08214819b 0x6452982e9031f 0xce43c7892f09e6) (w 0xb440d384870102 0xf241e58657058e 0x1efc55687df0dea 0x1b6c441888f14ba)) (q (w 0x24ec45386b1114a 0x6210ac3e91216 0x192c27985db000e 0xb1c52e8aad0dea) (w 0x1a5436d877f1106 0xce44978a4b0d62 0x173c376821501aa 0x1e00280cd07d2)))) (q (q (q (w 0xfa400383750a4d 0x8cc204801b019a 0x142188232800f 0x171c54e85da8037) (w 0x1c00d8906819b 0x642c989828037 0x322206ac387071a 0x27b210ac7670f2e)) (q (w 0x85e3ec87671ae6 0x12242dd867f1a09 0x2c243ea8a5d07da 0x19d44f685f30fae) (w 0x1f6c3fa8a0513ae 0x1e5c16685f31a02 0xdf449443678fb2 0x259c3d9830d06fb))) (q (q (w 0xbd41b386250723 0xeea1b3c2171252 0xd6437b820501f6 0xba41ca8a53154e) (w 0x85c1b380190d7a 0x275c46f85f31a02 0x1f5455687bf14ba 0xb341e487d90f2e)) (q (w 0x101453d8422842f 0x27b455f85f7009a 0x1f643f98217145a 0xacc4c182cd0792) (w 0x8cc4a4801b01aa 0xe4210bc0070dda 0x8ce17a892903ee 0x34121c8cd01077d))))) (q (q (q (q (w 0x11e42e1867f07ee 0x195c1b143bb8be6 0x1ae41bd86f50f9a 0x2c241dd86230c4a) (w 0xe443c98795155a 0x275c46f83530466 0x34021bdc5f3140a 0xe4c3d087470492)) (q (w 0x275c46f837b0032 0x172124c5f3140a 0x125c353874d0a12 0x82452c8eab0e8e) (w 0x9ec11e82370242 0x34045c281b9034e 0x12ea02ec5f3059a 0x1c6424b82f10b6e))) (q (q (w 0x32e429287471a66 0x8cc00c80030d7a 0x225c680805d03e6 0x1edc5288b090e5e) (w 0x9243da87b90f76 0x6840d781a70372 0x28144eb88df0956 0xacc4c1811d059a)) (q (w 0x17cc10b801b01aa 0x2e4a02ec0071292 0x287c0d289ed019e 0x1bdc5e8856d08ee) (w 0x1d9c00c86bd05d2 0x1f641b38a5d155a 0x164402e83cf0faa 0x3541598983059a)))) (q (q (q (w 0x1c00289490036 0x1e25580071d76 0x96a00dc1a71a05 0x1760d780d9082a) (w 0x259206ac2150fb1 0x3220c0c9270302 0x35a443140c99c1e 0x85e3928e2a834b)) (q (w 0x8ce3db88971dbd 0x2412003c187000d 0x25fa0c3c8ed0dde 0xacc4b942498566) (w 0x16c5558b0284f7 0x28c43bf898085e3 0x241c06f876c86cf 0x1a7c310865c86f7))) (q (q (w 0x2254534837b1612 0xe461a386bd187a 0xe444f68d3b0555 0x1af4003834706f6) (w 0xaae61e889514d2 0x28b44818d3b0545 0x30f444a8a690556 0x22151c007068e)) (q (w 0x61455688f71972 0x23e41bd80df1106 0x1644483889f11e6 0x1c1a38229000a) (w 0x612155c3870d7a 0xd9c5ad82bd0012 0x274c58b84590c42 0x27ac5188a0111b6)))))) (q (q (q (q (q (w 0x164415585011802 0x1c1a38229000a 0x2615183870d7a 0x2448183651455) (w 0x1c1a380050546 0x260038d9f0032 0x6163108dab0db5 0x1f7c5348ca313ba)) (q (w 0xd1c61e889d112a 0x109a151c0190d7a 0x3761f680dd0246 0x1a5473d8c651051) (w 0x3741a389eb1232 0xf2c32586670cd2 0x1f7c3f986f50792 0x220c4478889155a))) (q (q (w 0xd1c6d583e9030a 0x641c386bd000e 0xba41198bd081bb 0x30044c1832708ee) (w 0x37451886950402 0xd1c00285910546 0x641c386bd000e 0xacc257897e81bb)) (q (w 0x227444a87df14d2 0x27f44e788d7187a 0x86c71f88848247 0x28ac34a8c01064e) (w 0x28b46d583e90246 0x367c00c838701ba 0x240038347000a 0x76c1c68212800f)))) (q (q (q (w 0x2ab461886f50062 0xb4415e846d14c6 0x303c07c8d771106 0x194c31086b116b6) (w 0x69c01240098bca 0x34c06d8d36804b 0xfb42f88db90b76 0x14386800681bb)) (q (w 0x1ac44c140059bc2 0x17ac20385d50b2a 0x3e61a38056800f 0x2662091c697163d) (w 0xdac3e441918322 0x33246638c9c8403 0x6bc06c81248427 0x6ce0d983d08467))) (q (q (w 0x2a02152c2a51825 0x1a8c5bc42ab85ee 0xc9e34d866085a3 0x2ce210dc6950435) (w 0xbec1d7437b8aa6 0xe4617e8a0285f7 0x12e2181c3031d49 0xd1c75b43af8bd2)) (q (w 0xefe0228eac8777 0x20d204cc099164d 0x17ac08a43e9873a 0x8d611a8a28822b) (w 0x2162204c5eb1809 0x17d455a44158a52 0xe4635183908863 0x5f2016c02d0131))))) (q (q (q (q (w 0x6fc14940998d46 0x6fe16685fc82fb 0x1d4a149c26502b5 0x63c529444f892a) (w 0xc720c7c2e90d7a 0xd9438944598cf6 0x121e5668ba888ef 0x39e2245c01319a9)) (q (w 0x7dc13140cb8196 0x2ab46c98bd084c7 0x1e2c0c744a794ba 0x63e00d8a5d0f7e) (w 0x395a257c0cb1db9 0x2d225cc3350d46 0x342c1e84509866a 0x241a293c1af153e))) (q (q (w 0xef2087ca1f021e 0x58436e43bd8ca6 0x1e1410185d30cfe 0x22640cd87c514d2) (w 0x77c43a889d112a 0x23bc075838718be 0x194c1668af715b6 0x1ac437683c10bda)) (q (w 0xef206fc0df0d32 0x3cc6b341618bda 0x1447e80df11ce 0xf04153810881bf) (w 0x37e06f81df8dda 0x16a42df884b0db9 0x13f460043bd8bd2 0x1b5c37683c10e26)))) (q (q (q (w 0x37c00288fd120a 0xf0405582a701bf 0x37e06f82290dda 0xa9e47f8e7d11ed) (w 0x1c344808c6309ee 0x164e07588748ac7 0xbcc1c885b78612 0x241c2b18905178e)) (q (w 0x158e00280df11fa 0x158c34c8acb1429 0x2aa06fc00501be 0x1bb41e080df0e1a) (w 0x16da06fc5630452 0x1a6417984f717a6 0x1447e88e918c6 0x61a06fc1df01be))) (q (q (w 0x3cc18741df8b9e 0x15cc09981b711ce 0x13dc48088ff11ee 0x1ab4476838d09fa) (w 0x77e0ef89050d2a 0x239c57b889111dd 0x13dc48088ff1622 0x158e0ef88e909fa)) (q (w 0x80c20385eb0b29 0x1a5c47f805711ee 0x23a460089050d5a 0x77c476838d0d62) (w 0x2f1c15340578ac6 0x15c483870d1202 0x23f42b18c01120a 0x25e202bc0df000a))))))) (q (q (q (q (q (q (w 0xd9450941df8dde 0x1bb41e0810903be 0x77c53b893e83bf 0x77e002805701be) (w 0x13fc06f84b11be5 0x15c0ef80f11de2 0x11dc46e8dbc854f 0x13fc37683c1054e)) (q (w 0x15c0ef80f10dae 0x8f420d8674854f 0x2c243cb87f50b86 0x7dc3eb87d90fb6) (w 0xd9451844778c4a 0x2ac38689830dde 0x1bb41e08229054e 0x2f22055c05701be))) (q (q (w 0x2b5c35640df9152 0x2ac07884ff01be 0x178a02bc05703be 0xd1c47488ed071a) (w 0x1b8a055c3390692 0x37e3eb8a691496 0x77e37683c10e25 0xd24055870d120d)) (q (w 0x23fc08388f6854f 0x23e4479889f09ee 0x41e3ee883f0faa 0x17cc166847711ed) (w 0x1bdc60a88fe86cb 0x23bc3578891154e 0x12c61c68aa50d22 0x130c2b1c93d0dd5)))) (q (q (q (w 0x23ac258868b093e 0x2974556810706ca 0x61c1e786950faa 0x6dc476838d059a) (w 0x3cc2c9830511ce 0x241c1a388e90672 0xd2415389010156 0x15cc64b8682820f)) (q (w 0x13dc47f88f7081e 0x1a5416688ed071a 0xce41a388e9030e 0x349c57243658692) (w 0x2fb4268855f17ce 0x23a40c3869515d2 0xd946f38339068e 0x241c08382a71202))) (q (q (w 0x2a02083c3490156 0x41c48142a78d1e 0x2d1c34841078692 0x171c2e5863b0dca) (w 0x1ba42e34365860a 0xeac1b2840f1996 0xce437681870d2a 0x2ac483834711d2)) (q (w 0xd2447e81070692 0x16a47538b7e8157 0x140558056820f 0x2fcc5d5865480af) (w 0x30b420a86591c32 0x14dc23f40ab880e 0x101c61680ab0cb2 0x133a055c38f0bde))))) (q (q (q (q (w 0x1a2c36886d31416 0x78414a83a6830f 0xb34054897a852b 0x6ce16581b286cb) (w 0x309c20184630515 0x30341c689788517 0xddc2a285070566 0x3b5c5ad86d907d6)) (q (w 0x2ab45848a691956 0x18846e287930f2a 0x284449f8ee30d62 0x27c44e189e3142a) (w 0x34f21c7c591000a 0x247c5fb83a7808a 0x4145be83771326 0xb344ae82b312f2))) (q (q (w 0x284449f81f70c42 0xe3c002847f942a 0x129c76d8320871f 0x15a253c10314ba) (w 0xaf40c7438f871e 0x6143bf8c991106 0x367c72580190546 0x18843cd8979071a)) (q (w 0x285450883470d62 0x15c00288cb13e2 0x63e1c781858452 0x3712151c20301f1) (w 0x3b8c31082cd13aa 0x24fc23f8a0f090a 0x144f18a151422 0xe3408188b4857b)))) (q (q (q (w 0xc1c17b8d3c871f 0xfc4211447f861e 0x3ec2b882168963 0x6f47068eb31932) (w 0x63c15e4217871a 0x326a0c2c18500ae 0x1ec46498129040e 0x223c53187df0e6a)) (q (w 0xef43e883f11106 0x63e0d7804d0d62 0x19642bc8e191819 0xaf65318aad0ba2) (w 0x4a411c82071ad9 0xaf43b187931b2a 0xb2c0c7852f0a86 0x16a40d78bbf0572))) (q (q (w 0x63e203804d0bd2 0x81e17983391635 0x2ae05585731d65 0x298c3ef822b0f61) (w 0x138a115c883111e 0x126c6f5871d01fa 0x207c2dc862d0ffe 0x6bc11586db1b9e)) (q (w 0x8ae20381f303f2 0xe345b88a5b0795 0x22bc0c7897a8473 0x13411c897512de) (w 0xbb438e418f835e 0x207c52e87ff0636 0x223c316861b0faa 0x10c41068c990796)))))) (q (q (q (q (q (w 0x6bc4bd88cf071a 0x8e60c781f303f2 0x8e474988af0455 0x25d20c7c18f0d62) (w 0x11cc23889f518aa 0xf64064896e8457 0x32602685e907b6 0x25f411cc4fd15a9)) (q (w 0x3a4c457890f0156 0x248415581a48157 0x8ac064818f0156 0x2ae02b85e90b52) (w 0x32627b86971d5d 0x200469682a91819 0x1f5444b86db1b9e 0x1ed452e87b714d2))) (q (q (w 0x27941c681031516 0x2ac4dc88c112e6 0x173c20882b30192 0x15c3588185023a) (w 0x18843a88a9e8157 0x37145218b5a831f 0x13dc63141a58c42 0xaa60818e0c8457)) (q (w 0x27d446782171431 0x6840bf42bd92f6 0x135c613817e877b 0x41456a890e8863) (w 0x35e224dc18f09fa 0xe3c4e544e38556 0x25f22a1c9c712de 0x15163588977020a)))) (q (q (q (w 0x280451282171301 0x25ac759421791b6 0x243c2b980f317ee 0x138c491457992fa) (w 0xaf410b8579071e 0x150c0d281f903e6 0x1ac4207818f0936 0x243a0d2c04d0452)) (q (w 0x12740c7810501de 0x3cc6e1421789ee 0x3acc6da8e0c857b 0x85c2a2449b837a) (w 0x15c0c282b3034a 0x81c48c40ab8156 0x63e0c28057031e 0x2ac0c7810512e5))) (q (q (w 0x41673889208157 0x242a0c7c2591245 0x32640d781a595aa 0x85e27e892f114a) (w 0x32640d78ad5124d 0xd1c60089810c42 0x240ef821709fa 0xacc055818500ae)) (q (w 0x2ae1a38c008013 0x85e26780e907c1 0x2482271cab710b9 0x24622a2c2f51502) (w 0xc5a2bcc2f51502 0x18841668ca51842 0x60434a838d0d62 0x15e402685f51d26))))) (q (q (q (q (w 0xdd42a282af0206 0xa3218bc40f06ee 0x100c42e846304ca 0x332c70480eb184e) (w 0x195c2d686d90a4a 0x246c31082cd194a 0xe344518915121a 0x1ac415780ef1db2)) (q (w 0x37c22a2c49d09ee 0x15e61668c391756 0x1e5c09483150475 0x1f543ec8c950ece) (w 0x16b61c68df1062b 0x29743ad84b116a1 0x3dc09487630ed2 0xc4c3a3856d1176))) (q (q (w 0xae41c686b10d0e 0x1342fa85ad0596 0x38a4132828a8597 0xac416585251c12) (w 0x246c02685f50b5a 0x248c4518915121a 0x27fc48789191906 0x101427b8697093a)) (q (w 0x1514540811d0192 0x15c159831705ea 0x641bb8375030a 0x13ca145c00906d6) (w 0xb2e17a8307068e 0xa2c18bc37706ea 0x26004836b0032 0x386c4bf8eb90551)))) (q (q (q (w 0xef4706428b835e 0x386c4bf8eb90206 0x3cc2ab84d7184e 0x1bb427e828b124a) (w 0x27a402b804d1436 0x288c1c782488517 0x13450d86b10516 0x642124c9e900ae)) (q (w 0x9241b5837506ee 0xc2c0758a488323 0x1a641798bd31b3e 0x9261a388d90dda) (w 0x2014145c8b317a1 0x16c44e889b0f7a 0x9244bf8eb90206 0x13f46008a2b080e))) (q (q (w 0x286c358811d0dda 0x2492124c34713d2 0xd1c1798d891636 0x6444a282491446) (w 0xaa650d8057030a 0x1bb41548eb91d65 0x25141248a230ae6 0x286c02b81850322)) (q (w 0x92418b8c4e8493 0x6460c28191128a 0xddc54f82cd0629 0x3bc4928ed9035e) (w 0x13424e84f711b2 0x2492124c9e900ae 0x288c24d8377057a 0x8ac4bf8eb90492)))))))) (q (q (q (q (q (q (q (w 0x236402b86ed009a 0x64424e84f713d2 0x344c4a24249830a 0x61400481910492) (w 0x64655b88768013 0x135a03bc0770251 0x155c2184249984e 0x6840d7892901e6)) (q (w 0x13427e82cd00ee 0x27b450f8103071a 0xe3c16d8d5c8553 0xe3408182a9144e) (w 0x61402682b31306 0x244f68057143e 0xaf61be830e8553 0x25241a380510321))) (q (q (w 0xaa600481850552 0xc565568a5d1bf1 0x2fdc0758c1110ed 0x80c18a801905ea) (w 0x11dc3cb89670476 0x6bc1e787d50fb2 0x23840778929059a 0x1341c684f7093a)) (q (w 0xdf64f685f500ae 0x28b41be8579144d 0x10144c1838d13da 0xaa4004822b0192) (w 0xdf602b811d030a 0x10441be80ab1291 0xaa427b822b0192 0x61402b811d0012)))) (q (q (q (w 0x3261f38e088013 0x30c20c2c21709a1 0x14fc00442178406 0xd9a1bece1b0553) (w 0x586166862902c2 0x281c36886d31901 0x2fdc075886d0ee2 0x1bbc197894d06fe)) (q (w 0x1e5c1328820865f 0x2da407587d910be 0x260402685f717ee 0x58419789eb12ca) (w 0x58617a86b1059a 0xf2c16381af09e5 0x1bd444e87df16d2 0x251c4978653071a))) (q (q (w 0x1a420b0c6b102c2 0x172c26284cd030e 0x13f434a82f517ee 0xa2a0b0c161065f) (w 0x13ca145ca5d1036 0xabc19781810dde 0xdf40b0837506ee 0x586154800900ae)) (q (w 0x33611d82030199 0x3dc1b286bf1581 0x1f5452e8aa717a2 0x260417482cd16d2) (w 0xe1c27e84110402 0x17dc066418186d6 0x3361668695009a 0x1fd406680a912e5))))) (q (q (q (q (w 0xf243ec87db0f2e 0xdac1c38181059a 0x60665181a48153 0xe1c02d889d0fbe) (w 0x8063ea8ba6834b 0x1a5409387d50301 0x2a449781a5128e 0xdf41c384fd0d62)) (q (w 0x2402b81610032 0x40c14540a98552 0xd1c51b86ac82c3 0x1a5c560418189fa) (w 0xaa40c080a8834b 0x61c2d288c48153 0x60624e86910da2 0x282a145c5af0ba1))) (q (q (w 0x181c34882a98da6 0x25f47498a24865f 0xcba1b2c9e71432 0x171c2e584bf0602) (w 0xc0634a85d91af2 0x44c288851b14ad 0x1a6424e89ff1b42 0x250c0ab89608227)) (q (w 0x77a0abc38712fa 0x3ac00a40a98152 0xb7c58e8ada865f 0xdf658e830a86cf) (w 0x287c7498abf1461 0x260c4a489ed081e 0x60617a8180871f 0x24a4100c3150401)))) (q (q (q (w 0x1a5c0c080ef0032 0x260c1c6838f093a 0x2402b86ed0566 0x1450a84fd11c2) (w 0xa8c00341818152 0x27b44c1838d023a 0x1450a84fd05be 0x103c50f8abf1462)) (q (w 0x240c080570dda 0x28540c08d130152 0x1e0ef80a9000a 0x18b42118d5b0db5) (w 0x1b44348400987d6 0x18cc30f88028153 0x114c06987248303 0x177c5d840d39726))) (q (q (w 0x1c3435482a5046a 0xacc17a83cd06be 0x1b241c6837f0dda 0x12744bc41df881e) (w 0x1aac5aa80051176 0xf344588aa10e1a 0xdfc37682b31c7a 0x77e08e81df071a)) (q (w 0x640ef83470ea9 0x77e02b8007070e 0x8d60de85730265 0x28344f1870d141e) (w 0x25f2152c005127e 0x24bc4b9897b046a 0x6f473b8132846b 0x1bb476683650dde)))))) (q (q (q (q (q (w 0xe3675a8dd4870f 0xb6c270872d1055 0xe344a081030ae6 0x1aac12442db837a) (w 0x15840798b1b02fe 0x40c03b81a11906 0x250c7728a19009a 0xbd4159823505b6)) (q (w 0x33820bfc2a50e1a 0x27944f382cd0ae6 0xacc11a817f1272 0xacc4bc417f8e1a) (w 0x92600289e2846b 0x24844878e93124d 0x24840b385a285b7 0x40c24487451432))) (q (q (w 0x8c2a18c35126e 0x345c0958cbd0476 0x2ab43b38797107e 0x1dc3ea87d90fba) (w 0x320c1668bb3079e 0x1342011c04d0d7a 0x11fc186868f0d56 0x3cc2b0838d8956)) (q (w 0xa9476c8023071f 0x6f403a40238e1a 0x25044a18573191a 0x3232011c70d0046) (w 0xb3438689e71bfa 0x64011893913ca 0x77c003805702fe 0xd941c38bb08047)))) (q (q (q (w 0x103c37682b30756 0x33844b940758e1a 0x279c2b982b3059a 0x1d6386807513ca) (w 0x3b320bfcbb112f9 0x1d4207870d0756 0x1c02b80230dda 0x32a44e0402383be)) (q (w 0x2d3c1ac8d0119fe 0x1efc3cb87f5154e 0x1f643ed847714ba 0xb340268b690faa) (w 0x1d617486bd07d2 0x363a152c70d000d 0x1fd42bb857116be 0x4cc1d883eb0b72))) (q (q (w 0x121462887db1766 0x270c5078df1037a 0x141668a111196 0x4ce76c8249009a) (w 0x1b241868d591a1d 0x1a5c24e89ff05ea 0x127476e438789ee 0x64a1dec6970266)) (q (w 0x272c491836900ea 0x1e5c11d80311446 0x13464183cf0fb2 0x10140a64031859a) (w 0x1d9c0188579197a 0x1bb416683cf0fb2 0x13dc3938c83023a 0xc544b94031809a))))) (q (q (q (q (w 0x246467487d50456 0x1c9c4ff803113ce 0x1a5c09984f7093a 0xa941de80191db2) (w 0x15c01181df000e 0x1494064841c8063 0x20fc5468ba9080a 0x1f643ee856d0fe6)) (q (w 0x3b8c2428ba70932 0x24e44a181bd0d2e 0x13dc393890b06d2 0x1449f83870032) (w 0x1c0ef80230e1a 0x284a018c03100ae 0xec42028653157e 0x17dc2428579037a))) (q (q (w 0x9240028a0f059a 0xc438681df0dda 0x44a03ac057000e 0x32627b83390826) (w 0x1e5c3fa80cd12e5 0x1f543ec87db024e 0x2ca40ab850d102e 0x1af4064814d0822)) (q (w 0x1c9c38683870032 0x15c0ef811d0dda 0xc4003807509ee 0x24ba018c0230d2e) (w 0x32448580190402 0x15c3768727070e 0x1c3424e88a903be 0xc4002893f09ee)))) (q (q (q (w 0x283a011c023000e 0x145068a131cfa 0x47412485031802 0xc6011834700ae) (w 0x20ac70582dd0ce5 0x226c44c883f0fea 0x17c4242865300b6 0x2661a3809880eb)) (q (w 0x1af434b8153174d 0x247c69e88848193 0x384a064c21b0192 0x107407d81e10c9e) (w 0x294c5538b4f0dea 0x1efc55687f30ae2 0x1f543ec849914ba 0x121435e8ba706d2))) (q (q (w 0x21e207dc2e90be2 0x44e1a38c6500a2 0x101408980fb123d 0x284c04c89790192) (w 0x270c50781bd00ea 0x1450888cb13e2 0x9246cf80190d7a 0x15c1e082a50062)) (q (w 0x1629f802303be 0x2adc43182f110bd 0xc635e83b315c6 0x129c3ea8ba7031d) (w 0x3bf203aca1912fa 0x103437a8a390fd6 0x3ec2b88aad107e 0x25ec24c87d50fba))))))) (q (q (q (q (q (q (w 0x2e9c4fa89c7119e 0x6f435e889106d2 0x357c0824099890a 0x286a064c3471c76) (w 0x1d406488910132 0xd1c3cd80310b9e 0x25ca018c70d081e 0x27944f3879b1abe)) (q (w 0x15c6cf80190062 0x8c002870d03be 0x26fc4914031800e 0x294c52e87d5174e) (w 0x1a54619407582fe 0xe3c00c836700ea 0x3e4101833115ee 0x474376840f0062))) (q (q (w 0x1c341a381df00ae 0x2f1c0038023000a 0x160028023068e 0x1db2003c4850931) (w 0xbec08b40238d62 0x34bc57f82788063 0xbcc6328ad880af 0x110448340758d32)) (q (w 0x30bc1ba8b3e8133 0xbbc1298b4e8193 0x33043588a0481f7 0x44e35a8194820b) (w 0x1c8208bc53d14e9 0x307c68a86b308aa 0x44c52886dd0dc6 0x2b6c157413394d2)))) (q (q (q (w 0x33ac5c1880082a7 0x385408b8c9c82af 0x294453487670226 0xb341e887d70fb2) (w 0x3ad46cf84f302ae 0x1ad4296844e82ff 0x24c441c898e831f 0x1f6416683d0832b)) (q (w 0x5fc0c681250ece 0x5fe75a8d9f09e6 0x54c0678b9304f5 0x1f643b38d9f09e6) (w 0x5fc148838907a2 0x17433c881082a7 0x5c22d818880bb 0x1dec095816d013e))) (q (q (w 0x1b8c5f088190e6a 0xbc2a080d904b6 0x115c0c4417f80ba 0x5b425e809f002e) (w 0x1cd43bd88130256 0x3640bf888f1112 0x17602e802f0a82 0x29445348be104b5)) (q (w 0x17404fc3d10fae 0x258202ec54101b2 0x1abc624417f9daa 0x29a40b5825b0282) (w 0x54a0c4c5410eee 0x3640c4418d80ba 0x63414883d08313 0xdfc0a981890fae))))) (q (q (q (q (w 0x62612c894282a7 0x252a0c6c1e5063d 0xb1c0a941df868e 0x806159898483cb) (w 0x24c2124c7091245 0x293c0ab4253949e 0x966247896e82af 0x96e29e8633159d)) (q (w 0x9f40168a4f0255 0xe2c17a835f049a 0xdfc3ec87670712 0x9ee1e887d70f52) (w 0x9ec0c987090401 0x272c38489da8327 0x64e002819284f7 0x306c41783db0ff9))) (q (q (w 0xe2c5b081030afe 0x1abc0c942a5800a 0x96c31483250db6 0x7941e887d714d2) (w 0x79404f415382a6 0x27e0a9854101b2 0x19c433784190919 0x151a0a9c079053e)) (q (w 0x9e203cc079053e 0x1ebc38e827d003e 0x64e441888f0172 0x44c65a822f0dc5) (w 0x63c44641938326 0x12f20f2c1810226 0x14f422b831f023e 0x9f413c804f03b6)))) (q (q (q (w 0x222452e87af1026 0x43148883111e 0x45c3fe400185d6 0x64c0008113196a) (w 0xd841af8141049a 0x3b4c31482f504f6 0x76e744892a8003 0x92117c6cf1296)) (q (w 0x69c769801b0002 0x6bc11781bd0372 0x6344394001800a 0x14b406d8d331b1a) (w 0xa9410980250d6a 0x1cd44098b611b9a 0x223c4448a5d1036 0xe240de81b91106))) (q (q (w 0x10cc081849309b2 0xf6c418857f0856 0x2d846e68c1b06c6 0x69c00288831036) (w 0x13641c481bd0372 0xe24000401b8206 0x604f83c506fe 0x7fc35985b30c09)) (q (w 0x1e40c780dd0ff6 0x1e1c3f088090b02 0x19c3a0873d0e7e 0x9e4338801f08a2) (w 0x204c42487f504fa 0x2224445888d0f5e 0xa7c3148883111e 0x7c03340db852e)))))) (q (q (q (q (q (w 0x388206ec27d04f2 0x1ea4409886702a6 0x202439e80dd0f56 0x1b6c3fe87fb0cf2) (w 0x36c0898cb5022e 0xe8c1b082970282 0xbd41a98ed304f6 0x36e1bf822f0c52)) (q (w 0x366c19c8b8d19a9 0x228c45788a7193e 0x63611782f50056 0x105c2bf811f09bd) (w 0x54c03c8c2b160a 0x1cf439f87e11012 0x19bc00f845100ce 0x1fd413e82790ce2))) (q (q (w 0x222c40d87af1026 0x18a4441888f1112 0x7e14b829f0926 0x19c4337841700f1) (w 0x1ea440d886709ba 0x20c406e857f0f4e 0x1fec3908743100e 0x19e14b829f1006)) (q (w 0x25bc12c8d9b0061 0x32d408b8067122a 0x6341d1801f0226 0x18a406d84d90926) (w 0x1408e822f0002 0x69c0d7835306fe 0x27c1e281bd0372 0x7a44458b748003)))) (q (q (q (w 0x81413c87a70f5a 0x7940c982eb03e2 0xd841af8141049a 0x7e76982f504f6) (w 0x2e468485f713dd 0x374126835d0282 0x220c44787af0f3a 0x3a3c22586290db6)) (q (w 0x1b3c36886d313b6 0x1cf42c0801f0d5e 0x1cac3a787471062 0x7e76983630e62) (w 0xc7c06e820504b9 0x1b6c371867b0a7a 0x1ef43d78629196a 0x1cf42bf8b61104a))) (q (q (w 0x20439888310f46 0xc6089810306c6 0x1b3c38d8d9b1ccd 0xc445188e3193e) (w 0xe2400f84d90036 0xd4c1bf80050956 0x6e40d381af05ea 0x404f83c5037a)) (q (w 0x3743a1880c8037 0x19c42fb8451091a 0x223c3d7827d0cde 0x1e200fc88b0fea) (w 0x1ea4433866f0bee 0x200c404874301ba 0x44c65a81170ffa 0xa7c13d8629003e))))) (q (q (q (q (w 0xd4c76983a3052e 0x6bc00280010036 0xf140de81b9034e 0x366c66a4001813e) (w 0x1a74384892311aa 0x218a00dc77105ea 0x1dc400d89211b36 0x366c420401b82fe)) (q (w 0x6c4b4892b0ee2 0x5ec05e88408037 0x1142ad806f077e 0x28a44b4892b1d1e) (w 0x7e36786d10da6 0x32c018cc9f0d21 0x7c1b0801b09b2 0x400281a1037a))) (q (q (w 0xbd41bf809f035e 0x233c56e40018956 0x1400d4067938e 0xc200dc37506ee) (w 0xd8426c80cb000a 0x6c17a837f0956 0xc3200dc37f0002 0x1dc442e403182de)) (q (w 0xd7203cc375121a 0x24ac30a82610062 0x7c4728a2912d2 0xdfc002801b0d9e) (w 0x41ba837705ea 0xdd4135882c8037 0x7e17a8d9b06be 0x2e439a84530e31)))) (q (q (q (w 0x12445f2880f1032 0x34cc17a82cb0d22 0x1d1c64f89531156 0x340ec8095012e) (w 0xe2c00f882d1156 0xddc1e180050712 0x366c0a0801b06ea 0xdfc0008361029e)) (q (w 0xacc4a6401f85ea 0x7e0008375003e 0xf0431f82e502e1 0x20a46478b9a8063) (w 0x112406780310cb6 0xbd464f8cd50106 0x141658d9f0a66 0x6c1ba837717ee))) (q (q (w 0x9a43b88d9b0e36 0xd841af801f04c2 0x6e17a837f0002 0x165c1bf837700f1) (w 0x6c17a837f06c2 0x35a4420401b8002 0x25a4495801f808a 0xddc1ba801b0d9e)) (q (w 0x2822000c0050002 0x65200dc0050e12 0x6f42388375149e 0x25643b88cd48063) (w 0x1ec17a8d9b0062 0x10b4214807f00fa 0x282436788c7085e 0x6c4fc8005193e))))))))) (q (q (q (q (q (q (q (q (w 0xddc06c81948063 0x27e40de80311236 0xdfc00084710036 0x6e1a38e388003) (w 0xb1c6b1805d015d 0x1b7444787df07a2 0x25d44be81bd0a66 0xe0438486b706d6)) (q (w 0x400c82b30706 0xc400282008063 0x600080190702 0x39a40fb8ea1109d) (w 0x27d403340318bd2 0x1b0c367899c80bb 0x1e629a816a80cf 0x2064a48c4713d9))) (q (q (w 0x1c240008a271b3e 0x27e5d482d4812f 0x25e00c8707012d 0x20419c8111091d) (w 0x41bf8709144e 0x450f89830d3a 0x8da040c0970702 0x122a04bc5f303ee)) (q (w 0x1c1c04040af8022 0x32e74989ec8103 0x262452e80b90e29 0x2fd40ab87d50082) (w 0xd8416681411a5e 0x28141bf83bb1292 0xbd41c5838913ae 0x6f40008381133a)))) (q (q (q (w 0x2dc51c8c088083 0x20ec0b684bd1322 0x1d9c3bb8a510fb2 0x36411985350eca) (w 0x27840de80411252 0xe041c4810300ce 0x450288df1306 0x10604082b3000a)) (q (w 0x2ba040c00f1ccd 0x12bc71e40af8892 0x10638380408173 0x172a06dcb0d13d9) (w 0x21dc305801308c6 0x37617a871b0b8e 0x259c06e80db1459 0x31741dd89491b3a))) (q (q (w 0xdfc4c18381133a 0x2d144f640db8566 0xda44ce8d9f1292 0x1044de80db1252) (w 0xe044c140418002 0x402080670566 0x36e46685828083 0x19cc2d0864b150d)) (q (w 0x106383804081bb 0x4464cb838112f9 0x126415804901b5 0x36e0d780d902d5) (w 0x1baa08fc1730619 0x47c71e414f8aba 0x54e17a8a35023f 0x12f405b8a9f013d))))) (q (q (q (q (w 0x204c3eb88390256 0x36c3bc87770ece 0x54c49580d9013f 0x38f421f81410a4a) (w 0xe041c4838b0032 0x28d4504837f130a 0x44f081bd0082 0x25a205bc2b3000a)) (q (w 0xdcc747899f0af6 0x53c2a5855906d2 0x47a06dc6eb1452 0x2d144f7411f85ea) (w 0x47c4958d9f1296 0x1bac4c28381133e 0xdfc59980b701b6 0x40028041146a))) (q (q (w 0x77c57b40b78566 0x25a4719805703ee 0x9341128641145e 0x1c6c1af860b1d1e) (w 0x26141c0801905ea 0x184c599837f0782 0x44f08041146a 0x2dc49582b3000a)) (q (w 0x27a02bc0050082 0xe2c00c8e3d0282 0xdfc4c283810712 0x40208a351412) (w 0x14d406c81bd000a 0x44f080570566 0x98c4f74057800a 0x28bc4b48d9f1296)))) (q (q (q (w 0x182c74782250c82 0xe044cf82f50e36 0x28d4599837f130a 0x184c00280010082) (w 0x14020892b0566 0x128c35584ec813f 0x2d545508e8f15ee 0xbd430582b30c82)) (q (w 0xdcc4cf89691c7a 0x327c386809f06d2 0x28841bf811d00ae 0x40208a35016e) (w 0x2e44cf4057800a 0xdfc25589850702 0x1041598a35193e 0x15c26c80050002))) (q (q (w 0x265407f85828003 0x4cc41f831d1062 0x1f543eb87dd14ba 0x29b41e5867b0d6a) (w 0x400281bd0a66 0xf2c33d8be28083 0x15e00081bd14da 0x15fc4178d3319a1)) (q (w 0x142c0c5860303ce 0x2de0df888e813f 0x24ba05cca710db5 0x33c66988850082) (w 0x1f5c3ee8931107e 0x1c240c481bd0796 0x5a45e840db8002 0x1f543eb8a5d14d2)))))) (q (q (q (q (q (w 0x3fe16386290792 0x62402b801b125d 0x373404f401b8e12 0x2944402835706b2) (w 0x1eec23883df0f82 0xc746b78ea90f6a 0x124c26c810305d2 0xacc00d80da813f)) (q (w 0x27e35b809e8037 0x320c299877d1751 0x448c87091246 0x365c030401b8036) (w 0x11c424c406196fe 0x106000804108da 0x339417682eb1499 0x2dfc70a81170226))) (q (q (w 0x1f6452e8a690f2e 0x17b410687d50fae 0x234c7728a250792 0x36e11489cb13f2) (w 0x17dc066809d0845 0x1fac20689e7009a 0x385408b81130ffe 0x29a43cb87f30fea)) (q (w 0x173c3eb87d90fb6 0x27e477280db0792 0x8a400080411396 0xbd412987d68083) (w 0x358c16680190792 0x4020809d92fa 0x2d0a020c01b0e12 0x33545e880270a4a)))) (q (q (q (w 0x11452e8a691a3e 0xbd44b087d50fae 0x6407f88f50d9e 0x47402b809f11aa) (w 0x1464f80010782 0x6c0008709013a 0x9422940278082 0x8243ff87fd0e3a)) (q (w 0x45c08982ed05d6 0x1d9c5e883211c2a 0x1f5c3ec8a5d14d2 0x243c08188f50faa) (w 0x9c48a88a31236 0xacc00d80010082 0x9e1dd89488037 0x289c5bd801b1252))) (q (q (w 0x1c1c00d80010e12 0x10616283ca8037 0xf2c0208c1d0fad 0x144f040418a82) (w 0x37445c183ca80af 0x2760d78983143e 0x6bc000804113c1 0x336002801b01b2)) (q (w 0x27b206dc621159d 0x1c1c1e580ff890e 0x36406680410a6a 0x6e000801b035e) (w 0x29a418e867b0ed9 0x1063ea87d714ba 0x35b2066ca6b0dc5 0x47e67f823b0416))))) (q (q (q (q (w 0x8ec104802501a5 0x238c2fb804d19fe 0xb3400289db1412 0x1ff440189ef004b) (w 0x1e5c08b8e150226 0x1f5c3ec8a690ece 0x2784091894b11ea 0x276c5048001130a)) (q (w 0x34e2c8801b000a 0x34a091c04d0429 0xad2069c4f918c6 0x6c0008005013e) (w 0x34c51085910402 0x278400d8005068e 0x102a04fc0050b22 0x40c0b080251516))) (q (q (w 0x963f48a5d0002 0xce44f785f70245 0x1ff44018025130a 0x1e5c08981171c2a) (w 0x1f5c3ec8a690ece 0x282400088f50faa 0x34c5108c9f13b6 0x1404f894b059a)) (q (w 0x142c889e10036 0x9443288604804b 0x1a41fd85ab0c3a 0x1ce439f87e50ffa) (w 0x142c00b80531506 0x5f45d484bd17c2 0x5b4558812b1992 0x282406c853500f2)))) (q (q (q (w 0x1f54002801b13b6 0x1d9c3eb8a510eee 0x1f7441f8a3d0fb2 0x76c0de80010796) (w 0x6c0128a290452 0x311c4f74017800a 0x9451480171296 0x25a200bc01b000a)) (q (w 0xfbc1ee401b803e 0x20ec5f284bd19a6 0x1d943b38a5d14a2 0x41ad8b930ec6) (w 0x255a00fc533037a 0x5c00083b518fe 0x39c00f8828804b 0xc5c00b401f819e))) (q (q (w 0x11400f8bf680a7 0x463f8918803f 0x1a400f873a80d3 0x1c2402980250236) (w 0x5c1ba83770002 0x7e00b836b0032 0x1b64012c67708f1 0x7e159801e80a7)) (q (w 0x289c6cf8b7b1291 0x2772034c0010e12 0x462c4079868e 0x641b480791292) (w 0x7e00f801700d2 0x1a6251858b09d9 0x91a00fc707003d 0x173203cc0350072))))))) (q (q (q (q (q (q (w 0xdac488409f91f6 0x16340a840d386ee 0xa3c03680948227 0x28d41ba801a822f) (w 0x6e00f8005002e 0x3a243868c531295 0x1400f80010036 0x46e07388408037)) (q (w 0x24ac1bb870d1469 0x1400f80170036 0x48e622894a8037 0x6c51480011b3e) (w 0x278200dc01f000a 0x24ac0008e890246 0x6c4cf836b06d2 0x6002801f002e))) (q (q (w 0x11fa00bcebf127d 0x7e000801b868e 0x7c091c7091285 0x6400d8016803f) (w 0x6c49f40178702 0x3194113830a8267 0x5060798347178e 0x282c3658dbb0d21)) (q (w 0x127466584d30aa2 0x504454894109ee 0x50607986ed193e 0x3afc00c86b70b31) (w 0xf2c3eb8a690266 0x400b81bd06ea 0x6c4964017804e 0x5e00f8001002e)))) (q (q (q (w 0x3cc1a38da50615 0x5c0008979125e 0x7e75f8018802f 0x19d200bc707002d) (w 0x34f2013c4850bd6 0xedc56d82e30432 0x41e0833d05e6 0x81c49f4133802e)) (q (w 0x5e00b81330002 0x297453484590db5 0x4ce1e587d50fae 0x363438c891d04fd) (w 0x10c06881670e8e 0x29745fa812507ea 0x1d9c3eb87a90faa 0x6bc1b983d10fb2))) (q (q (w 0x283c27b8a188087 0x1bb40008af0829f 0xe241c5804282a3 0x2f1c50c81030266) (w 0x279c4e589f911a6 0x1f5c53486e30e12 0xddc0d782c707a2 0x10e1a381510c52)) (q (w 0x3b3c021870912c1 0x1bb412489e10dda 0xeb42ec89268087 0x19d433885eb0c96) (w 0xd1c3fa8919090a 0x18a416389910fb6 0x247c494890d06ea 0x3344c841338002))))) (q (q (q (q (w 0x171c4b140cd8c52 0x255c72d86130c42 0x5461bb853b019a 0xc7c06782e70615) (w 0x80c50f81031ba2 0x4741a380f9178e 0x29740008a151306 0x26443ec87670faa)) (q (w 0x119c323415386e6 0x5440a9896682af 0x1bb464f80430266 0x48a021c707002e) (w 0x1f5c53486e30a76 0x24b41b986290a4e 0x48e00b80431216 0x10c09187071291))) (q (q (w 0x14ec06640438f36 0x188472d412386e6 0x252409189428267 0x1c24021890b125a) (w 0x337a00bc0170e0e 0x10e1c08bff14d6 0xbd45fb87711a1d 0xdfc1c080190d9e)) (q (w 0x20bc12b87fc82a3 0x167c2c185370092 0xd5c0958cc90b46 0x1efc3b3883f06b2) (w 0xf2c3ea87d90fba 0x2bc40de8485000e 0x232c4f884d913c6 0xe0435b80011386)))) (q (q (q (w 0x6f4578400785d2 0x2f4452e87d50796 0xe041748007141a 0x1b7c1e840078002) (w 0x4ae3108a108093 0x1ddc53487d90091 0x3dc09287650ece 0x6bc1bf8385091e)) (q (w 0x4965348bfe8093 0x392c00c80070469 0x437683471b3e 0x1e0008a15127e) (w 0x33c0a9c885127d 0x2e9a003c001000e 0x25fa0b0cbd114be 0x59e48789730266))) (q (q (w 0x9120b4cc9f0d59 0xba41e383cb0562 0x44be814f0222 0x59c5258e5a8223) (w 0x2ea20b3c90f12e6 0x24844f2816b8a76 0x1f7452e883f17a2 0xe0417483cb0faa)) (q (w 0x320c0b4811102ce 0x344c38483470036 0x46cf8019189e 0x272088c0070dda) (w 0x24a45138369178e 0x6c38481510032 0x23844c183471b3e 0x4443768c9f0002)))))) (q (q (q (q (q (w 0x221204ec007002e 0x276159809d019e 0x3ac6878a910525 0x44617a8bf71d7e) (w 0x1c3768c9f002e 0x59e04e86cf1152 0xc6c31386170529 0x5a60a3853b0dc6)) (q (w 0x29a4485835706b2 0x1f5c0a08a5d0f7e 0x250c0de83cb0faa 0x24ec00b826f0e12) (w 0x252435b836b126a 0xe04174800709b2 0x59c00c809d125e 0x6f40778942802f))) (q (q (w 0x1f7c5d383cb1216 0x5c4a2876d111e 0x1adc1b5892f0702 0x2744a481670032) (w 0x318c003849d09ee 0x58200bc00709ee 0xe0400b894105d2 0x2740b38019125e)) (q (w 0x3bc11c890a81df 0x29743ea88171286 0x24bc174838117a2 0x59c00c836b000e) (w 0x27400b89411292 0x4a406b8a8281df 0x123c07b80491752 0x168c1bf8383014a)))) (q (q (q (w 0x1cd441f88171a5e 0x223c44685750fbe 0x320c29d8bff158e 0x81c384890b1286) (w 0x229c49a893b000e 0x59c00c86b706d6 0x27400b89411292 0x5e383800781de)) (q (w 0x702024c18313ed 0xce4730409d8786 0x35e1798cd5014b 0x26d44a8836f130d) (w 0xe0469240c98192 0x58636186ea8283 0x26c44a881f71265 0x5be01b8e9482cf))) (q (q (w 0x301a0b8c62f16ed 0x3ac5fb4173800a 0x5fe2fa8c8a82fb 0x194c2f6820d14fd) (w 0x25a0c4ca6314ba 0x13dc70440978586 0x26b40818188831b 0x1a6434b89b312da)) (q (w 0x1bd20c4cc9f0d2a 0x63e1cc83570532 0x1450b80011211 0xc543f78c388327) (w 0x101400c89a5072e 0x12740a684f71dba 0x26bc4b688b90d2a 0xf420cac8f1136e))))) (q (q (q (q (w 0xa2a0d3c1b706e6 0x62c37b41b98c9a 0x3a320c5c39b06b2 0x1ef418d83570406) (w 0x202a0dfc2e90f8a 0xde437141c18fce 0x3bac48941db8c52 0x244a0efc6e30a76)) (q (w 0x2bdc4c383710386 0x77e1a481df03cb 0x3b420f2c34903c9 0x77e0f28b5b03be) (w 0x7944d884091349 0x1a544d98709136e 0x79e3568697135a 0x24a084c7070211))) (q (q (w 0x18840ef409383ca 0x124c25a88131112 0x26cc60c84fb135a 0x4244da85330126) (w 0x24e4d283ed135e 0x24c280834903cd 0x1c344da41df9362 0x37844d8809303be)) (q (w 0x24c6c589aa8127 0x77e5e786d88127 0xaa20f2cc6312d9 0x357c4b641e78da2) (w 0x7fe5488a0a83d3 0xc7a05ec0bd06c1 0x14c2100c7590f7a 0x35a443542058bde)))) (q (q (q (w 0x172c1f382308427 0x16a410682008433 0x18fc31b80a68403 0x8ae115896c844f) (w 0x8ac18881950e25 0xe5c18a41958126 0x39f40a689ac8457 0x26dc4d789b30822)) (q (w 0x103a0a6c9a50126 0x53449983ab032a 0x2ac386814c832b 0x310a055c70705be) (w 0x318c0ca414d8b22 0x2ae38380ab029a 0x12e02582cf0475 0x18c413f84570b85))) (q (q (w 0xf841f284ce829b 0x65622480130022 0x4b609680bb1b31 0x30ea030c40700c1) (w 0xd645a78143028a 0x14ec0ed422f8d7a 0x66628e81988463 0x7c60f881f51499)) (q (w 0x16ea0ebc69b03ad 0x5c20fac6210be2 0x5c65348b0903ee 0x8ce250809f07c9) (w 0x327a11ac0171209 0xbe442f4239800a 0x91e54082ab048b 0x3b450980011209)))))))) (q (q (q (q (q (w 0x21240fa424981e6 0x35d4444867704a3 0xfb42f886210dc6 0x94e515853313d6) (w 0x8ce24f84c50465 0x5b212bc6d708b9 0x914183416d835a 0xdbc2cc41ad95c6)) (q (w 0x96635e8ade848b 0x1b6212dc62913b1 0x6b2130c6b50a52 0x14fc12941ad8686) (w 0x1c24512899b06d6 0x6b44d980051466 0x1c1c51842539426 0x26cc0028a3304a6))) (q (q (w 0x1c1c5194253835a 0x98e0d689b3000a 0x26cc00287091465 0x9246654269835a) (w 0x48c06689270a4a 0x28940de83c7143a 0xdac12982bf04d2 0x8d44cd82631462)) (q (w 0x26cc48280051466 0x3361598981035a 0x249a11ac24704a5 0xd5c1ac823502d2) (w 0x1f5c52e87bf14d2 0x28044e988170faa 0x1adc1b5838105d2 0x24144cd82631462)))) (q (q (q (w 0xacc4c081ad1366 0x1c2451240cd819a 0x26cc0028a33019a 0x8e41298acb035a) (w 0x374a066c1ad1366 0x28cc367823905ea 0x3340d689b3000a 0x27ac0268bf482d3)) (q (w 0x26040778103057e 0x28940db8a1d0566 0x2594518837504d2 0x1451986cf0222) (w 0x6b44d981690472 0x33446e8ebf124e 0x26cc11c8acb120a 0x145198707035a))) (q (q (w 0x332077c1ad1366 0x284c0008905102a 0x3360d689b301de 0x422077c2cd1a5d) (w 0x6dc0b541098e1e 0x5ae2998b2082d3 0x14a0d6cb651751 0x912029c88d109a)) (q (w 0x4c13642358d6e 0x22c46d280a48473 0x9166d38d2e814b 0x29645886990149) (w 0xc3a123c0f110a9 0x315c46e42498686 0xec01c8c5684a7 0xe42f7825284c7))))) (q (q (q (q (w 0x262c5e542538076 0x216c3de8a5304d3 0x9ae052820d1862 0x163c73e8a8511a1) (w 0xdc00581d3002a 0x22c01d8035001a 0x171c46c426d91ca 0xe42ee80cd04d6)) (q (w 0x10f433188e50076 0x14ec6e4426b811a 0x238442e86b10c42 0xd3c09e8109039a) (w 0xdc01a81d3002a 0x11ea0e9c00d0016 0x1c2c135427b8076 0x2ccc2f088e084d7))) (q (q (w 0x9ea13ec4930d5e 0x2c4358005193e 0xe04030427b801a 0x9ec173898b019a) (w 0x327c052827d0d22 0x12a44688879000a 0x5421d84fb09fe 0x34005886b0a02)) (q (w 0x9ee29f88d880c3 0x18646184ff00c2 0x4f40b78ce303a9 0x228403087090692) (w 0x22c0418035006e 0x9ac43580051082 0x3720eac00d0016 0x1fd441d8c170d9e)))) (q (q (q (w 0x1da43b3837f0702 0x12140de812900ee 0x2104046808b0106 0x1464f800d0016) (w 0x235203bc0a50206 0x2b0446880770e12 0x2104166803b006e 0x1342fb8005193e)) (q (w 0x7540008af51186 0x34005826b10d6 0x376041808d0116 0x13dc00a807711a1) (w 0x2bd4006800b09fa 0x20c046808b0002 0x17dc0ea804d01ba 0x9ac43582cd1186))) (w 0x6ec00d0016 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(1,66498742336053757865033852),(2,1040449),(3,1148556447806980121),(4,2535603289261842334881037848903688),(8,128657491853459),(9,128657491853475),(10,123156175143008),(11,140192094945305),(12,1523770),(13,11342684244),(15,14295474234),(17,1711437685778587708),(18,13134635782615773552676),(19,13577290083641344991280),(20,127241951433774327643832325),(22,23576857594766550171230217),(24,37782732347126299540922406),(32,97020909164990069909938198),(33,4612122903329330618397),(34,102815948365981),(36,1261042532360593416),(37,10920940906132227276817),(39,1582216129874555527191914881269764),(40,1384611),(41,129359674871228040349032484),(43,8322285633),(44,65288783417701809146478736),(45,1720444884832018494),(46,529870376669163829950157144080),(48,8006810271476941381673),(50,10330613552982870097937),(51,140204577882170),(52,9408947483511224983702),(53,31903662649164755300810218908927860756),(56,9335047891933377831061),(57,8117486221324723634324),(58,7896035226495579562136),(59,2738382817340808054252151037435912),(60,12349415559),(64,75566940505900969258008739),(67,475422778667898030369612628108),(68,3726679198787327729689),(71,105564995911839),(72,12544628211978800373842),(73,12886155328),(74,95668115996806),(75,1333121018059104294),(76,1134990673343651864),(78,12961250901750548473411021536191709190),(79,1031444174590025891),(80,144294678971646624732147990875790345551876),(82,1105974),(83,1053962173263904832),(84,1108014715043799218),(85,9335083944373252522048),(87,9224480051020600803506),(89,9335119974268373672000),(90,8523251547150365376681),(91,1715907196317302825),(92,37783433354935644885319712),(94,9224227823600259997843),(97,66498816105011255945912468),(99,8818584099914440294547),(100,1135012671697289277),(101,76166901892170512041582617),(102,1884262),(105,837755300987019325),(106,6511262604888854292186990041571336),(107,1126035159055089810),(109,37782658519626954911907872),(110,129756130500649),(111,1445781382856671292),(113,9297888682611179692156),(119,11806353092076122742809),(124,11342758040),(125,94905362591999278646140963),(127,11843944670603860738080),(130,210023633379407),(131,302088503152099495923960660009),(132,16980377753),(133,10256777044239291965458),(135,9297983254902872915992),(136,9224480039473648083078),(137,77078245363381793302241437),(138,33249445000048516228841545),(139,71333117394898520592588934),(140,963870386017198226),(141,1144003376331268222),(143,27038940069582819687243708848268124998504821096452),(145,4612122903328390881305),(146,1878069770600275997),(147,1022612829910598193041780465719),(149,1026937271662518356),(150,100066363891861),(153,37782658542149351095115801),(155,65289853292827638014066824),(159,65288783422205408773832849),(160,11437445232199628939305),(164,29319919527918515348176964),(166,7221280614359363798183568682098724),(167,1008925619985760340),(168,631423776832542411700243521591),(169,116558165344296),(171,1135037413930541228),(172,995415926722871430),(173,75565907348601459046580370),(176,140204713017564),(177,13577258555143807836205),(178,12986944721039938265109),(179,8412580083309285474341),(180,12987070831176159076381),(181,14020088499304699232315),(182,703177749821687039593298403340),(183,972878684850651271),(184,126035128849273409461657641),(185,139099764678700),(188,1148555909394112725),(190,14295720083),(191,107599010086637867270250537),(192,123315045777652445849600045),(194,66498890031626627358892166),(195,9261296970277639069883),(196,15238123099549461717017),(197,945881095376892745279219318815),(198,120960709206212),(199,945881095376892745279219318831),(200,1135024216435081340),(201,139652205051969),(202,8634067138275356352716),(203,19647332181193240051105812),(204,122608030015634),(205,628947895979266974345510305955),(209,703177749821822150881258446868),(210,972895731307823254),(211,11806353092075317469213),(214,29319845655362830996996128),(217,11806208974137992650769),(218,1212474),(220,1612347497450889286),(221,172884213652326751530160130504031968894982),(223,1072109877234300210333656506423),(224,2761029),(225,12349317273),(226,423332201737907810182867361245913799663636),(229,55616823408919120069165201),(233,534848433287392426944686178384),(235,1148547113099608242),(237,1711436584051908637),(238,38388006945228294799925321),(239,309521886043808464729033900100),(241,15503646889),(242,118760141226038),(243,1130529414847176891),(244,475423985896288382907845140505),(248,17614096554156082120578501895277133830),(250,13134644785966536532036),(254,12101528036447238037572),(255,75566940577966809700409522),(256,302088503152099492075334344726),(258,89464311009550906924777497),(259,14295687325),(263,3568263527607189239452275158109090302256324614),(264,13208337187768711438383),(265,105563989188672),(266,8539503565254021334581715170172936),(267,1612380484343226469),(268,69214988138075788126060552),(269,127006881947811),(274,1139548160047816861),(275,8744788135112649056320),(277,1022603762377029078334768111671),(278,1612349146718330947),(279,234974296769479821985978733210093401540263387787739140),(280,1711436584387452957),(281,8449568168489692340358),(282,208915598368813),(284,8634058123377506631851),(288,869289847181066376),(290,13614134011299658858521),(291,14295769241),(292,1581204),(296,15532721515548778242116),(297,74224081903657),(299,76473819311015683817668649),(300,1720444882952609847),(301,13577366645383625023529),(304,1711436585126076507),(305,1892487),(308,1581114),(310,76774833195223939740917833),(315,16979574848),(317,14228185188),(337,11342643239),(339,14295916701),(341,14295523485),(345,183),(349,1657381293090267177),(350,1135008272039772188),(352,742796666782169733297973993489),(360,127006882062499),(361,1582186420220897410657437207363590),(363,1035927981732987047),(364,869292046204256390),(365,569517102317941753621516615705),(368,869299743725060230),(384,571997517159864928098424635560),(385,7010605007461678219411),(393,38387896215219308503482400),(396,125356674793572),(401,11437553315291882373142),(403,1148547113099509926),(404,855785096552431766),(407,1008923425392205920),(409,1581239),(418,139649319379070),(426,138550814326908),(434,69521499733056581682929689),(435,125908377067689),(445,1139536614504374429),(446,1031443625975152818),(454,120960574529684),(456,8523359633541422145688),(457,1396148323769245737),(458,1396148323769114649),(464,1582186424452580546205703156662278),(466,869299743993495686),(467,842268248611397716),(468,170161456236168507727740851050985552158726),(470,14295818424),(471,13208364209366676987945),(474,9298167914030587977789),(476,1144019871287689398),(491,10872832067),(496,108312768168070),(497,13355991186),(498,116009349562502),(505,12544240884268099280916),(508,11953868503918762827780),(510,11953940565911115702276),(512,14228750533),(513,15302492357),(519,1753287),(520,1884359),(522,4612122917624860950588),(527,812112846981141677038440226837),(538,1058443780578132131),(539,9298149886439818182740),(540,112710814679174),(545,120407396073606),(546,129203489095814),(548,128657491853447),(570,14027423888),(575,12349317204),(582,12396644407632368042000),(594,1126035161202704531),(598,13134644785965663854597),(601,1108008118578200754),(604,1040432131183288470),(607,125908645748947),(613,37783433354953238615048212),(625,959367886572584988),(629,999917878962077846),(632,108203546796935024155746345),(644,1040435979809603753),(647,124826092304153396034289690),(651,4990007617582793537179848369430674),(657,11806479192864413949977),(671,1876180),(679,9335106465120168443968),(689,9335178522164785946787),(691,1135030266232471708),(693,13577290084191100805168),(695,2150175607069896720337866078683142),(702,12581233460404688822340),(711,1144037465621479582),(713,959355791273533464),(714,38387896246749452221005862),(728,479164100594541446194776162767394020990996),(731,7859141735599112912920),(734,990910679572709445),(746,31435871731112846156939289),(747,1393943594172605328791641904057861732257103878),(789,1499314),(796,1603340847951945795),(802,138554371768492),(804,4686035998007800537148),(815,13503584176538450182190),(817,139654017663150),(818,101166612840476),(832,14429790361),(834,14832795845),(847,13134568225872584286281),(851,1531274456545304595),(889,1720444884831944751),(894,1148553159876690098),(896,37783433305411991768399901),(897,9408812373322977763478),(907,3300651862799550348130901652447504217611141126),(908,14499438098204019703812),(910,14647012050793696116740),(913,1396146123604959251),(916,1715924790516719648),(917,14610172612439680614406),(920,14351918195407746891782),(921,3514709),(922,3547417),(931,14462598659850004201478),(933,1744450650320982405170890815881220),(935,15089787958356128956422),(942,3219733),(944,116560581828692),(947,3449113),(950,1711436586065633340),(951,3219739),(952,1126004372998037667),(955,3416349),(957,3547421),(960,100617126486182),(961,37782916796561984982482973),(964,628947897159993720095179522198),(971,3449129),(972,1062962223612510365),(973,1499305),(974,3547433),(975,3186987),(978,74357571982444069276713110),(980,3416365),(983,3547437),(984,13208332683068834390054),(991,3383611),(997,105560163221545),(1000,1711437685778513980),(1001,10872832007),(1007,3547457),(1010,3219781),(1011,3252549),(1017,3449161),(1018,3481969),(1019,14564253849),(1022,14499618272979467206722),(1023,14610298737421724516418),(1024,11806208974137992618001),(1033,3449173),(1035,11806353092076257116185),(1037,3383639),(1039,1711436583984922653),(1041,10872832079),(1043,71335257415371104779002013),(1044,10872832072),(1045,1585320401457192992),(1049,92369849565224),(1055,3514721),(1056,139648849559678),(1059,126035128867289459990167588),(1060,3449189),(1064,1616852746614145072),(1067,125355198398564),(1070,89070912028700),(1073,117658617004118),(1077,105563989098560),(1078,100066430959670),(1082,89070643593240),(1083,138549337931900),(1084,116559105376340),(1085,127006882062505),(1086,140202431144114),(1087,12953297049),(1088,8117526748223207784582),(1090,1384596),(1091,14093884498192760496190),(1097,12953542825),(1119,8449590665596907053196),(1124,1711436583045398557),(1146,1441187619047702569),(1149,1067479020399337635),(1163,140203505017030),(1199,7895981152509497188396),(1208,140203706343622),(1233,89464237222574612355031048),(1236,116556689277012),(1245,12986944727637813633053),(1247,8486466129997081616412),(1250,10920801280799883427865),(1252,819684821747048457),(1256,3023145),(1258,1337628469936914480),(1264,8456732768),(1273,12953043040),(1277,8456503360),(1283,125908377247917),(1285,1053968221517553861),(1309,1253524),(1311,1878069772278399036),(1312,15302287460),(1314,16510550185),(1315,1053965472738410592),(1316,628949711360244752949959606406),(1317,1876077),(1318,2150158270771006118228631549427716),(1319,1458197),(1320,3416405),(1322,1396198901773951026),(1326,3383607),(1328,631423777423040927482622025906),(1329,3383655),(1330,828759099802067089),(1331,14295687321),(1332,3416445),(1333,3121473),(1337,119307279974472),(1339,116559575195732),(1340,14295572633),(1341,1876037),(1342,1396148323769171990),(1344,14295646365),(1351,38387896264764402700894256),(1352,1126035161471426738),(1353,3449175),(1355,1108012515215204521),(1357,12349227080),(1359,11806208974137992650777),(1361,14295646361),(1364,1507511),(1366,3383679),(1369,14497276088),(1371,14295695507),(1373,38387896264763852340985897),(1374,3121521),(1375,139653480751302),(1376,9076770979996407218326),(1377,2892117),(1378,4612172460518827106333),(1380,135254225911961),(1381,16510525593),(1383,37782916774043986845630496),(1384,1589788262325731336),(1385,15772459181),(1388,609131183648982553635815882898),(1389,1499284),(1390,2150158270771006118235229424582662),(1392,12987070831176964055057),(1393,1507491),(1394,1139545961427255474),(1396,1335444),(1398,38387896273767753061204048),(1401,2535558722512516134796365530431500),(1402,954858789118541908),(1403,1532088),(1405,12953264275),(1406,12349284499),(1411,990912329042010260),(1412,3416421),(1413,9372085528807870210174),(1414,3726679198787327860777),(1415,309521885785355860172880551948),(1417,4990007617582904271696285201252504),(1418,16040943845),(1422,125908645748885),(1425,11806353092076055748637),(1426,96716463916148333144834080),(1429,1062952328209211555),(1430,14497022135),(1431,1715941283929243707),(1432,38388006945223344514359351),(1435,14093884496543493054526),(1437,9371810715761507786807),(1438,13577299087540454170665),(1440,8782540868951955669640180626825224),(1442,3579051196402905620505),(1444,37783433363966486458630192),(1445,37782326356633139330547744),(1449,1540282755446382614),(1451,13134581738870691110980),(1453,1711437685778645052),(1454,13577290084191100600337),(1456,12617996332616766644249),(1457,609131789255712101706524459157),(1459,37782732306603249683062825),(1461,1139531116543770772),(1462,8449599696438547857613),(1463,309521886043776919737882509337),(1465,463926290647719977),(1470,4612172442925231693872),(1472,12101501001654193168392),(1474,3514649),(1475,1062962223813861533),(1477,89464347790447414392070149),(1478,9076653869361651851427),(1479,16980418765),(1480,1058471818326024355),(1481,10330505466592283009044),(1482,84628386370159656615223316),(1484,12544240881519320178708),(1485,84628386370172851560062996),(1486,102762421346442267177754644),(1487,135254360129689),(1489,13134568224771998818340),(1492,1585320401322975264),(1494,15973802150),(1495,137455463973027),(1499,257522660409556646080314417160),(1501,15369609357),(1502,12953469097),(1506,11843273600171703156777),(1507,14430150840),(1509,1581234),(1510,12986944727638283100185),(1512,11437373172956055093273),(1513,9076761955202013356184),(1514,37782916828102027123327024),(1515,37783433354957086570020912),(1517,105565464821818),(1522,12544348973407935283220),(1525,972894630655230105),(1526,1728660),(1527,118761551593620),(1528,37783433305408145155653652),(1531,1532052),(1532,215421214167891416914088689689),(1533,12953395348),(1534,14020088513049399885853),(1535,1711436584387567645),(1536,15503917240),(1537,2941225),(1541,869290396399902854),(1553,140204578537530),(1556,9076770979996205891679),(1560,1612358492500041766),(1561,1144049560987689158),(1563,106113342079004),(1564,12101501001654193168409),(1567,99139259715155799662886937),(1573,37782658542155949037395993),(1574,1507475),(1576,29319144656570032031342617),(1583,1720444883556614203),(1584,954852741670437013),(1585,1769655),(1586,12349317267),(1587,129207985799341),(1590,864726315578892297),(1591,267426484136003316141269581853),(1592,37783433323425292444385353),(1593,12885426230),(1597,1212563),(1598,11806479192865823391789),(1601,1008892082800304153),(1603,609131183648982553635815882901),(1605,107599010100150317097525289),(1615,2023550),(1616,139103993372892),(1618,38387896273773801045999664),(1623,1720444884832018526),(1625,13577290080341199290409),(1626,1711436585058664493),(1627,12349407272),(1628,210015244214319),(1633,1720444884831445023),(1637,120960709206164),(1638,11806208974139200757801),(1641,193520556695584),(1642,9224480020230516654214),(1644,17046863998),(1647,11806479210458210877469),(1649,89070979162136),(1650,10920940892388331929605),(1651,140204578537635),(1654,13134568226422339739683),(1655,65139919988403118505392991128179048454),(1656,105564659392553),(1657,129755257798720),(1658,1139548708125802560),(1659,6789122479188201340937),(1661,84634105090506087773446166),(1664,89464348029139843910148101),(1667,89464347821974261319671843),(1668,540417582215828345356596821566431277760518),(1670,801736952550572195),(1671,75566940483363176556175494),(1673,14430150825),(1676,193520556802127),(1681,17047117950),(1688,96717644530287597777657881),(1692,13134568228071808999492),(1693,1711436583582261277),(1694,89070979162196),(1696,14020088505352818630716),(1697,13134563722822712401961),(1700,207996898847158477818741964804),(1702,37783433354953238614933524),(1703,38386973832960382815485977),(1704,137455464046739),(1705,37782658542144952981594137),(1706,37782510945674365168328729),(1707,572013781484757033),(1711,4685909891718796730393),(1712,7140255034235639892578951104208921),(1714,37782510914153565823148057),(1716,1286291),(1718,1764762774112797123438590556241924),(1720,37783433336929492578705449),(1723,37783433363966486458794044),(1724,1040440377788924066),(1725,14093884496544365551703),(1727,309521885896220999688657412137),(1728,2892057),(1730,38388006954238243303292976),(1731,38387896273773801046261840),(1733,1745049),(1735,314470320990737138909272211462),(1744,122060220833990),(1746,1466422),(1747,3023169),(1748,2190757758041696407941065904357401),(1750,11806353092076257116191),(1752,1135009372893569078),(1753,990910679572963476),(1755,12349243450),(1758,972894629849628806),(1759,29319919527919614859804742),(1760,15302615237),(1761,1026939476592181396),(1762,10920801290145732263961),(1764,37783433354953239219109968),(1765,250085952602926880966257614870),(1767,1711436585059000380),(1771,15385147566806989971476),(1772,777463219196379063835288641562),(1773,12101528030949210136584),(1774,15975209156996300570649),(1775,13171304057792448725017),(1776,1876053),(1777,1720444884026638427),(1778,14020088501504527933500),(1780,4605269957576641661647759859619637851299495942),(1783,4686036001307275001894),(1784,11806353092076257017881),(1786,13577299091390623776813),(1787,13577299087540454031401),(1789,7708083209994724003471993428434985),(1792,123157651595360),(1793,1878069772278399068),(1794,105565130080320),(1797,13577375654783446949961),(1800,14020088513049399926813),(1806,105565130121280),(1807,1711436585126092892),(1809,17614238568164229386743457244600606726),(1810,1603350193733672996),(1811,1026904286313685016),(1812,8117540287063797284998),(1814,1720444883556589623),(1815,116556554731584),(1816,94566456721452),(1818,106115087179830),(1824,1657456061760274480),(1826,14093884482798926389303),(1828,1507386),(1830,15495837047794686419029),(1832,1661896990164615260),(1833,4989928379747691804517591103086640),(1837,37782916796566383028838425),(1838,12886114368),(1839,7084252354570109820987),(1841,1607853793696514108),(1842,11342651420),(1845,1720444885033402462),(1846,15033852000),(1848,14295572637),(1849,1589822351347335190),(1854,572013784035156041),(1855,139650326012030),(1857,13134568225872584187940),(1858,139650325954686),(1859,139650326044798),(1863,1144042962843959422),(1864,3800421132487614578713),(1865,3800421132487614603289),(1867,76772988219047902739619865),(1869,17046904958),(1870,1144049555551010900),(1871,1144003376062832766),(1873,7969822186296669536289),(1879,609135416070086959987015729304),(1885,138552693194852),(1887,14295720093),(1889,1581219),(1890,12544348973407935168532),(1891,1891572323883745328),(1893,12550865044),(1895,100064014630966),(1899,13134644787616005259300),(1902,139104731414715),(1904,1144015470690549788),(1906,1008898681950707761),(1907,11806479192865823367209),(1909,1286297),(1911,93698318826725552651952178),(1912,828743703685767229),(1913,1053962173733765266)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478501 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x75600287091081 0x22a4135c34d00f1 0x2102145c0dd04fb 0x340058005002e) (w 0x1e61a880788527 0xa5643582931142 0x2c06e88a90516 0x3c426b40dd801a)) (q (w 0x374231846709fe 0xd24671816e8517 0x1841668c6f10ba 0x228406e861304a6) (w 0x186006800b10d6 0x237455f81d311b1 0x230c01d848504da 0x23442b9870b11ca))) (q (q (w 0x1c2c472858f09d6 0x10ec045803b006e 0xa2c43c88c300c2 0x2c00a80791152) (w 0x12d2030c8a1001a 0xfb42998c710afa 0x190458688ac82df 0x374309816f11c2)) (q (w 0x9ec461849304a6 0x21e403084fb11a2 0x228403c88a90516 0x186006800b002a) (w 0x312c32282411151 0x22e401c80350dae 0x22e203cc8d90002 0x1e447080010e1e)))) (q (q (q (w 0x2c00a80611bc2 0x9f203cc0dd001a 0x29413180cd1d26 0x119c231818d11a2) (w 0x22c03c8af501ba 0x74e0308083011a 0xb34026825300ed 0x34005886b0526)) (q (w 0x63446881d300ef 0x22c041807915ea 0x3742318467011a 0x184006800b002a) (w 0x1e638880619186 0x1e406ec1d510d5 0x186030800d0016 0x33203cc5cf0821))) (q (q (w 0x177c06641d38bb2 0x9062ed80cc83ab 0x332136c5dd0199 0x1a84066427b8d2a) (w 0x87e10f80cc84fb 0x332111c2230199 0x245c06642218442 0xa4e6bc80cc8517)) (q (w 0x33214bcbad0199 0x30cc066429f9802 0x78e0f180cc854b 0x332063c0c70199) (w 0x173c16b42a992e2 0xad616880cc855f 0x332162c3270199 0x2afc06642cb8722))))) (q (q (q (q (w 0xb4643d80cc859f 0x33216ac5cf137d 0x2d4066421b8436 0xb5e28480cc816b) (w 0x33216ec4b90199 0xc040664127824e 0xb6e2e782da85bf 0x332171c5cf06c9)) (q (w 0x75c06642e7952e 0x33613180cc83af 0x1c44006800b01b9 0x166c15d8e2281bb) (w 0xac41c88671056 0x5424288bd118e 0x98e006800b01ba 0x17143098e511c15))) (q (q (w 0x14cc6258857019a 0x21dc35880dd002a 0x2c38588410e1e 0x39f406642eb801a) (w 0x2c06e801505db 0x1a5c3c442ef801a 0x21d4177886309f6 0x2c385884105d6)) (q (w 0x22c01d800d006e 0x24400c42eb81ba 0xb141318b6714a2 0x11242b684910bf2) (w 0x13ec03484eb09de 0x18401d8039006e 0x1464f8841014a 0x21dc299800110ea)))) (q (q (q (w 0x2c43580dd002a 0xd2409d4039801a 0x2172034c035006e 0x204c41d816901da) (w 0x443a80cf096e 0x37400a853310d6 0x246006800b10ee 0x4d40d08ef10359)) (q (w 0x124c04880690d56 0x14cc166803910c6 0x210443a870710ee 0xbac43580050002) (w 0xdc57a88290802 0x2340458083006a 0x20cc06e801500c2 0x217201cc00d0016))) (q (q (w 0x2c1bb836b003e 0x13fc09b401f801a 0x6dc0de885d10ea 0x5401a80370342) (w 0xd6006800b01ba 0x15b46d0856f10c5 0xac0d685371056 0x37400a803b117a)) (q (w 0x1f7441f800d0016 0x12c01a801f07a2 0x17ec066820d0576 0x1e5c3fa8b3d0cea) (w 0xd41e887d90fb6 0xe405282cd003e 0x54242883304a6 0x7e006800b01ba)))))) (q (q (q (q (q (w 0xec01b84f70349 0x1c2c17688408057 0x37400a801f10d6 0x34005802b10c6) (w 0x1dc43a401f8072 0x7c43b870f0212 0xac43180dd002a 0x20a4006800b0072)) (q (w 0xa5200fc00d0016 0x7c114800d0016 0x77a005c01f04d6 0x18840b786790cfa) (w 0x3629985f107da 0x20a200fc51709dd 0x223c06787351736 0x542b48bff1102))) (q (q (w 0x81c611870910ba 0x1b5c21c844301ae 0x210464f800110f2 0x7a015c00b000a) (w 0x3a4c149403589ee 0x210400382291052 0x327c01a88630dae 0x4740008879000a)) (q (w 0x2c43683e307ca 0x1442080070056 0x1c1c43b402b8dae 0xae00288410056) (w 0xde2bb8cc30b39 0x1d2a01cce35121d 0xdb4117402f805e 0x12e17a8bca8077)))) (q (q (q (w 0xe92030c00b0129 0x2c17040698016 0x20e005843880ef 0xf92045c00b02b1) (w 0x2c222408d8016 0x25600584428123 0x3352052c00b07c1 0x2c6de40cd8016)) (q (w 0x3760058e2881af 0xb62084c00b1491 0x2c68741378016 0x5660058c0a8277) (w 0x6120b4c00b1101 0x2c0a8416f8016 0x446005811082a3 0x8aa08bc00b022d))) (q (q (w 0x2c11941858016 0x127413e86908017 0x994022815a8343 0x43403041a5801e) (w 0x4dc086832883bf 0x19ba115c34b07a6 0x1a42117c27504e6 0x3ec01d423385fa)) (q (w 0x5655b801484a7 0x289a131cddf1745 0xd24700426b8e1e 0x8a400b42739202) (w 0x9ac02b89ae84eb 0xbe453084d280af 0x368401a8b630b16 0x1bf201ac49d0d26))))) (q (q (q (q (w 0x1e46d0803505e6 0xf4201ac693093a 0x248c64187d906ee 0x13419c8207042a) (w 0x17b401a89e705c6 0x250c77280570d26 0x1c2c4d7811d04ea 0x172c0f681fe806b)) (q (w 0xa2c0ea82930df6 0x282a0ffc69303a6 0x172c103c87d03ae 0x291a135c49d060a) (w 0xffc736887d03ae 0x103c24e826b09a6 0xd414f8c6303fe 0xd638589af04ea))) (q (q (w 0x28a40028ec3135d 0xcbc06b41d7806a 0x144d7834303ae 0xb8a01ac0351452) (w 0xd427b89431552 0x1413a8a2881af 0x641cb859483af 0x27ec57b86b10bd6)) (q (w 0x3e44be820303ae 0x47402b80d706ce 0xd40a789e7080e 0xb8c4a140d78956) (w 0x13dc06b8339068e 0x183415240d7806a 0x1a420a7c27b0df6 0x74c0a784bf1cda)))) (q (q (q (w 0x13dc20780d704f6 0x1344d14035806a 0x53e197830a81af 0x74c3cb864b1d8d) (w 0x17d427b840f01ae 0x250c02b862f13ce 0x258413d80351446 0x35e4a189610586)) (q (w 0x26ba0ebcae3029d 0x39b40eb83431dca 0x9ec54881a484d7 0x64367829304fb) (w 0x14514862116fa 0xd0c19c89af12fa 0x39b427b840f00ae 0x9ac06b80351446))) (q (q (w 0x53a06bce6d03ae 0x39b406b83470436 0xa7a06bc4f7081e 0x35c14f414f868e) (w 0x10468080a084d7 0x1e5c40f8dcf1192 0xf2c3eb87d914d2 0x248c641815106ee)) (q (w 0x272c4fc81d90556 0x14514805711a6 0x2fda020c2cd0be6 0x2df400c8041065e) (w 0x15c31089af059a 0x11442268af28083 0x3b9c54f86750e2e 0x1f5c3ca886707a2))))))) (q (q (q (q (q (q (w 0x25841da81f702e2 0x17cc31082cd0082 0xd0c19c89af12fa 0x35c0a7894304d6) (w 0x15c36b88d304f6 0x258202bc0351446 0x25f2020cb730082 0x250c349804118c6)) (q (w 0x15c38589af04ea 0x5201ac0351446 0x39b40eb401580a2 0x28a400289af0686) (w 0xacc1714035806a 0xd601a805709ee 0x52020c69917a5 0x5601a8943068e))) (q (q (w 0x26bc1a18e6d060d 0x5600a8a0f0002 0x17b431482c3151d 0x398c34f40358d62) (w 0x5600a827280af 0xb3a02bc057053d 0x4fa050c29f0fee 0x70424640d783a2)) (q (w 0x1caa09fc44d07f2 0x11e684823b008e 0xfb425d867d03e9 0x31e063826c82a3) (w 0x920e0c34f1591 0xe5c0df40259612 0x1a5c0f489ac837f 0xe5c09341d18d32)))) (q (q (q (w 0x17420ebc96d024f 0x137433e846f08e6 0x1a420fac81b14c6 0x144d340c5818a) (w 0x1c24388826b9412 0x14cc2498dbe84e7 0x14044f889f5002a 0x11bc23684ff09f6)) (q (w 0x2ab4082428b88e2 0x346438588371412 0x1b5c0008533134e 0x269a14ac273002a) (w 0xaee0de8a090e16 0x20dc44b8cd3020a 0x9cc00a881b1526 0x40c1738974820b))) (q (q (w 0x2f1c4fa810509ca 0x9ec238846f075a 0xb1414a89f0858b 0x11bc61c42c58dae) (w 0x39ac15d8cd285b3 0x1fbc3f98aad1076 0x9cc00a847108e6 0xaee384801484e7)) (q (w 0x52170c70d0029 0x13e400a42e389fa 0xbae388801485cf 0x52176c5010029) (w 0x155c00a41cf839e 0xbc62ad801485df 0x5217dc5550029 0x162400a42fd8b0e))))) (q (q (q (q (w 0xc4627a80148603 0x5218ac5490029 0x161400a43178a9a 0x71e0e38014863b) (w 0x159a00ac5a70029 0x16442c743218b22 0xc9e2c88502864b 0x15a2194c5910ac9)) (q (w 0x1644389432f8b22 0x35e1a580d68663 0x1d219ec3751a61 0x1af40c540758672) (w 0x2760c1809c8317 0xa920c1c6bd031d 0x1884029418f8e16 0x94e1b6825280a7))) (q (q (w 0x2b8c18382f91045 0xd4e00289a70686 0xd4e1a987071411 0xd6e4d3800111f1) (w 0x7d6238846f03e9 0x9ae17582bb04d5 0x334a103c49d040d 0x25d40de81031ce6)) (q (w 0x11bc1a18339134e 0x10921aec26b08e2 0x2814237846d04e6 0x1342fb89df06a6) (w 0x344c49d435f93be 0xd7e56588f906be 0x334c16281f5106d 0x109402681211276)))) (q (q (q (w 0x1394502827308da 0x2b2c47c835d020a 0x277c1af89f506a6 0x486238846f04d6) (w 0xb141b385e713f9 0x13940818975140a 0x11c42378353020a 0x24ea082c9f511f2)) (q (w 0x9cc090810505b2 0x27d456588f906ba 0x9ac1a98a0506be 0x39f44fa410593be) (w 0x41464f827b0d2e 0xd6a082c26b13be 0x4144f883430692 0x327c14586ac8243))) (q (q (w 0xa5429988f915da 0x11c4239846d04d6 0x4144f88353140a 0x2e7c02e41f58242) (w 0x19e43588dbf193e 0x11b414a81f511f2 0x1f403d847108de 0x10bc216842900fe)) (q (w 0xd4c50285330242 0x17608289f104d6 0x1ee475800112a1 0xd5c3df87d511e9) (w 0x23b41c082e900fb 0x1adc02888e900ea 0x128c375890706d6 0x8e467381170226)))))) (q (q (q (q (q (w 0x7ac12f826702ee 0xa241478b87049a 0x11447780051212 0x3b400080e710ea) (w 0xabc11082e480eb 0x1fe140806d03de 0xba41c0824d00f9 0xa3203ec6b706d6)) (q (w 0x23b4474807d00fe 0x1fe000804511de 0x1fc082c707120d 0xbdc00289090566) (w 0x39c076800110ea 0x97c030407f80ea 0x45e03881608227 0x23b42e38e2716f9))) (q (q (w 0x241c03f82b10f36 0x144848075022e 0x39c43a804511de 0x3bba03ac0ed0002) (w 0x1fe47682e90702 0x1f403f8a3f0f69 0xdac30982f711da 0x14415988e90d6e)) (q (w 0x39c43a804511de 0x41403a80ed0002 0x1ec00080051212 0x144435407581da) (w 0x44a03ec07501ce 0x1e6403fc08f015a 0x1b1c12b8cf5104e 0x3b403886eb0d8a)))) (q (q (q (w 0x24cc073886b008a 0xa3403682e4815b 0x41621a82670542 0x2eec3cc807f02f5) (w 0x2e4441341138026 0x4140ae8112822f 0x11417b8117011e 0x44c21d84008227)) (q (w 0x26c42e686850b9a 0x21ac05689b50c42 0x1a42056c61301ce 0x26d45f2880f0312) (w 0x154c18b85150a26 0x12ac0564113819e 0xb840f48276815b 0x261c07688f10566))) (q (q (w 0x45e073886b008a 0x5d4147807f0519 0x147c290869080ff 0x7145288be48243) (w 0xee45e886ed0f6a 0x25b4174849306fe 0x14642594161930e 0x1841108d0c8313)) (q (w 0x1b40b08189033e 0x9ec03f812102f6 0x40c32182010226 0xacc4b6811905d2) (w 0x3b4478815f019e 0x111c21d893305ee 0x26d435b849309b2 0x1144c389b1022e))))) (q (q (q (q (w 0x21a089c0e710d6 0x71c0e7806104be 0x355c4b6408782ea 0x261c1598c9f04f6) (w 0x7146ab8220822f 0x40c0cf831f00c2 0x25b408c816105d2 0xa0c0f782030566)) (q (w 0x4840c4817b00da 0x132c18b8087022e 0xdec2e389b50d6e 0x33c26c84930226) (w 0xbdc07688f102be 0x39c4358045130e 0x11d2089c0ad1266 0xb9c0bd801500da))) (q (q (w 0x10ec02281170242 0x21ac17b831d062e 0xa08cc9ad01ce 0x46449940038dae) (w 0x11403880028233 0x1c641f789a48007 0xe541c980650e8e 0x35346eb87b50eca)) (q (w 0xacc4b684cb092e 0xc4da86b70a66 0x22dc06784ab0232 0x7644d080ed11e2) (w 0x39c4358045130e 0x17408980ad1266 0x353453d864280e3 0x33c4da86b700fe)))) (q (q (q (w 0x1a4208cc045130e 0x10ec08c86c70d2e 0x1c404384a3088e 0x21ac17b8113135a) (w 0x21a038c0ad01ce 0x21e073886b05ee 0x26d44d8800d1349 0x21c03f80b3044e)) (q (w 0x1fe03880e710d6 0x26c4158820300d5 0x99c45f828703de 0x33c0bb82f1014e) (w 0x5740bd406b9266 0x23e1428087811e 0xba4083839713f5 0xc0400a40b392da))) (q (q (w 0x2cc110806108ea 0x1244173828700da 0x18240f786910102 0x1144c3843d04ce) (w 0x52030c2271362 0x117c0bd81990d56 0x23c030801308d6 0x21a030c933008a)) (q (w 0x114009882700de 0x99c082828880db 0x1ac08b806100da 0xacc4c386b705ee) (w 0x12ac00189b500e2 0x11449980ad00fe 0x39c43580ed11e2 0x26c4256871880c3)))))))) (q (q (q (q (q (q (q (w 0x19404f88490e8e 0xf9c44483950726 0x1b6424b87b50eca 0x14cc2658dd71a9a) (w 0x1adc159896d00c2 0x1c403f8003136a 0x22dc06784ab015a 0x7644d080ed11e2)) (q (w 0x39c4358045130e 0x1f4183805d1266 0x1ec03a886b05ee 0x32ba001c0e701da) (w 0x2942e540458ae6 0x1b1c36280110026 0x1743954061971e 0x1ae02e87fe80cb))) (q (q (w 0x1d1a036c05d0e61 0x1743a7406f80ba 0x1d602e87fc80e3 0xea203ec05d15b9) (w 0x1746b6407f80ba 0x13e02e804e8103 0x33ba043c05d0bad 0x1740dd408f80ba)) (q (w 0x2ce02e82d2815b 0xb2082c05d0741 0x174107402d80ba 0x44e02e8a4c820f) (w 0x47a08bc05d0301 0x1740f8411980ba 0xee02e803a823f 0x94a04ec05d0139)))) (q (q (q (w 0x174023412180ba 0x17632581d2808f 0xb34163801712d1 0x1f941fc415d800a) (w 0x1ae3f3806a82c3 0x14499417587f2 0x3284112801082ef 0x1a64348417b80c2)) (q (w 0x150402b418185e6 0x189463789e105da 0x3b841b982c70be2 0x1ab202bcc9f1d3a) (w 0x15c517418985da 0xc54747405793de 0xb9c207419985f6 0x6ee1a08760833f))) (q (q (w 0x31320e2cafb10f1 0x2f1447a41c78686 0x73e1b582e90702 0x44a0ecc3851b59) (w 0x143a0a2c145028e 0xec0a2852f0de2 0x840c58d8f009e 0x19fc33e809b1972)) (q (w 0x33b40a685c31b0a 0x35c46bf8b0f1a86 0x18940fb82c30be6 0x2ab43df836f0d62) (w 0x26e60187b0809f 0x6220a2c2e709d1 0xcfc743418b993e 0x28d46b289ee83d3))))) (q (q (q (q (w 0x24ac4cf89f30e1e 0x26dc19f81e915ee 0x7a61a289090002 0x7a450b8ab71d09) (w 0xba45fc41e9868e 0x18bc37141eb8702 0x7d672d89ee83e3 0x80634782f9003d)) (q (w 0x3362107cadb1309 0x1bac5858c67099a 0x2102110c0610c7a 0xb8c155816f0942) (w 0x2424775892a82df 0x62211cc1bd036e 0x62611c8c9f0692 0x6bc49582ef02dd))) (q (q (w 0x8e40c489090326 0x1d7c3ae80e082df 0x1292070c0b10216 0xd2402b410b85f2) (w 0x59426d80e080af 0x30e42d080491682 0xf445cd81291a02 0x1e743f9883f1be2)) (q (w 0x21a443787df0e6a 0xb3424285f110e2 0x33c1074049809a 0x1cd46f88b9b1682) (w 0x38602682cd0fbe 0x6346e584db1441 0x16841f385b90a4a 0x210c61c84271752)))) (q (q (q (w 0x12433a80e10ff2 0x12ac6c58909009a 0x5bc16684850be2 0x59674d819281c3) (w 0x252a070c27701c2 0x28d44f080e103d2 0x62657184e281c3 0x215a051c0a30b35)) (q (w 0x3a8c2ce420f95fa 0x28e051859c8473 0x241a05ec0bf0179 0x5a205fcb610a66) (w 0x3cc1c6424d98f6 0x95e250808c84a7 0x2854310853b0dc5 0xcb212fca11123e))) (q (q (w 0x99e179833b0d32 0x4c409bc1370495 0x4c619d8267021a 0x4c403b83d314c9) (w 0x8ac12141318676 0x77c09c422b8676 0x35e0ac833b01ae 0x8fc02a807707a9)) (q (w 0x56419d8131027a 0x4da02ac22b043a 0xcec02a810d025e 0x4c4115821d01ae) (w 0x1de73e89ec80ab 0x24aa01dc0fb0075 0xcbc0ca40d785aa 0x24604880950106)))))) (q (q (q (q (q (w 0x248449586491251 0x43617982dc81f7 0x4be0a3814300f9 0x39fa098c64b0481) (w 0x2cbc11a4137866e 0x17c174803a8273 0x2124027403b80c6 0x220c44788890f5e)) (q (w 0x2542011c36f0046 0x25a2027c969000a 0x13a02fc00504ea 0x25a2027c2bb05d6) (w 0x255a031c70b12be 0x38c209ec95d001a 0x9ea0acc96702e6 0xd3c0e08bc700c6))) (q (q (w 0x18e002895105d6 0x18c0b9cc9f1595 0x56409e806391d6 0x258c031853e827b) (w 0x2d22031c04f027a 0x56209ec6b30c9a 0x1242b541598dae 0x40ac89670c42)) (q (w 0x17dc166804f037a 0x126031805f125a 0xa920e0cba912ad 0x13c20efc1d3162a) (w 0x2ffc724421d8bda 0x5644b383310686 0x20fc0e0422b809e 0x259c29d888d0383)))) (q (q (q (w 0x18c02781b102b2 0xcc41a186650456 0x1f72115c159009e 0x259c29d85230382) (w 0x24b402781bd02b2 0x8ac385895100be 0x184c6d441c180c6 0x253c06483810b8e)) (q (w 0x5644ab85f71d7e 0xacc0ae804f129a 0x24344a8805f125a 0x1c2c03d895d0382) (w 0x13e031811d0456 0x13c4b1804912ad 0x126115870b12a2 0x13e05a82170655))) (q (q (w 0x16ec69c85a90cbd 0x18e21e840280bf 0x1ee24e831109a1 0x49a05ac53b1799) (w 0x5ec77940c98d7a 0x15846508b6b09aa 0x18944ea89c482b3 0x2a0417b816882bb)) (q (w 0x5640398a0b02aa 0x1584650822501e6 0xb245ae407380c2 0x56635e81be82ab) (w 0x44a0b4c14f1291 0x44e25a8497092a 0x378a0bdc5070b41 0x5ec2d141bf8ae2))))) (q (q (q (q (w 0xbcc5c685b682f7 0x1ac1fe41c1866a 0x3448c406b87b2 0x85e0c48925123e) (w 0x29743ce8723008d 0xe741cf886510e2 0x18a416180350cde 0xd632985ed041a)) (q (w 0x1b8a023c851075d 0x29a46fd40b7816e 0x8963ea87d714ba 0x162018c2bf0061) (w 0x16604281c9033a 0x40403282b90231 0x26a032c0fd0e3a 0x7e404080650416))) (q (q (w 0xbc02685ef03e6 0x3a0c67680b107e2 0x21245cd81291a72 0x373c44788890e6a) (w 0x6f402685f50c36 0x18842b5402f80fa 0x6c456880b480cb 0x19f4128888880fb)) (q (w 0x1ac43108c710db2 0x14cc36c408187da 0x26e20f8ec4810b 0x1a5c27b849d1625) (w 0x3f630381d28163 0x52080c5331c05 0x2541944015825a 0x4661908c650106)))) (q (q (q (w 0x462096c4c90121 0x11fc096411995c6 0x46455b84ab061e 0x4661a18ae305d6) (w 0x2adc43a802b10d5 0x254197412d9b16 0x10c50f40838106 0x2560de81eb1242)) (q (w 0x6b20cec9c9125d 0x24c47841c9859a 0x6dc39486dc83e7 0x241c47388f70d6e) (w 0x4cc4d241f983e6 0x241c04a89828267 0x8ae15582128417 0x8ac48983710265))) (q (q (w 0x4644da809311e2 0x46411385c68267 0x184c72d89a48457 0x154448983710b8e) (w 0x26d409989b10456 0x4ce08c809311e2 0x4ec132808b0349 0x8ae17a8bf70d9e)) (q (w 0x1a4c11581330031 0x702099c1190662 0x10c05c88ed06fe 0x1464f89030c42) (w 0xda40db89070d6e 0x1ab426385ca8173 0x2e447341c1868e 0x9d47388acb0382))))))) (q (q (q (q (q (q (w 0x1464f822b0032 0x2b2c47441c18266 0x1464f81c1000e 0x5c47441c18266) (w 0x27a41c08c50847f 0x2945f7424192fe 0xaac6b4847f0d56 0xd5a121c4ab01e6)) (q (w 0x21841bf805f0532 0x145428880750e0a 0x16ec197867f0a0a 0x192c1f3846116ae) (w 0xdac3c1405f8c72 0x239c1a48bea80eb 0x1efc424805f00ea 0x2d2444188890906))) (q (q (w 0x18842f9876d17aa 0xb340028c9f0a4a 0x370a02fc6b706d6 0xd240788beb0982) (w 0x20a02fc05f1206 0x3c457e830b05ee 0x6402f89070692 0x7e4778890680bf)) (q (w 0x149427f84c90d56 0x2da02fc01900be 0x339a03ac3811496 0x164c2618233140e) (w 0x241c03a88ed15b6 0x149402f8acb0132 0x327c11580190232 0x90c0e08133000a)))) (q (q (q (w 0x1d62928d5480bf 0x24a41b480ff153d 0x1d60de852500ea 0x20e1b580df1645) (w 0x704121807500bd 0x1464f822b0032 0x11a4146405f8266 0x994045832f08ce)) (q (w 0x2fdc0be84c90122 0x22e0de81c880eb 0x18a412d8abd0dc5 0x278c29989ec8123) (w 0xbac03b8a348133 0x33da05bc1e30e16 0x109c07b81cd01c6 0x20743f88b53017e))) (q (q (w 0xc0a05fc5351252 0x2ab4722801900d2 0xf421388770fde 0xf60e681cb026a) (w 0x1a6255832702d1 0x1a40e680c30079 0x2fc5288b99019e 0x52429285351252)) (q (w 0xb3c51685f107da 0x2dc4c182290926 0x86c2b986ed069a 0x27b424284d9081e) (w 0xb0c242815c807b 0x11a034c1f70bea 0x144d640478be6 0x240a05bc697193e))))) (q (q (q (q (w 0x17c02440bf8002 0x30e2fb891880bf 0x1ac40d885730e01 0x28bc00289b081bf) (w 0x3fe1bc817081c7 0xddc29d822519bd 0xb341a388e88267 0x4d61bb8621159e)) (q (w 0x23c42428a4b1589 0x319c024414991ee 0x242400288f082bb 0x7261618df48383) (w 0x706383870f0381 0x2cea04fc09f0091 0x2ba410941cb8702 0x78e0728bfa839b))) (q (q (w 0x1220fccb2b0091 0xa3402442138c7e 0x8ae1328048844b 0x33c2119c26f0c8d) (w 0x281c024424384de 0x9463b880488497 0x122132c8fb0091 0x2b4c02441118222)) (q (w 0x59e137816684cf 0x122135c5630091 0x9bc0ab4227844e 0x2e005804882af) (w 0x1220d2c1a50091 0x884024427384fa 0x9f61d380488443 0x122039c26f00e5)))) (q (q (q (w 0x7e400c404980ea 0xac429280dd1aae 0x25b410680471bde 0x171c07186210c56) (w 0x194c002868b0d1a 0x118c23384ce808f 0x26b474981e480eb 0x146c03c89a51b42)) (q (w 0x11c3048075014e 0x7cc3458a451266 0x11e17182eb000a 0x1084276847d0029) (w 0x49c202840f0fde 0x6428d8515160e 0x1342fb896d03be 0x99c1f381e71416))) (q (q (w 0xa7c2e589a50672 0x24cc0f986af0d16 0x5600282e3029e 0x118c232822b0449) (w 0x133c06e81950daa 0x370403180758d16 0x75a031c68b099e 0x1435784cd15b6)) (q (w 0x75e0ac896c832b 0x3ac43581ef0446 0x641b8819509a6 0x220c44786d10c1e) (w 0xc5417d86d9014e 0x38c31080630a4a 0x26ac1718047002a 0x1a3417580051226)))))) (q (q (q (q (q (w 0x1e92023c6af0d16 0x146c174838114aa 0x282c767840f133e 0x99c12582a503ce) (w 0x27ec14f85cb0672 0x133406e406385c6 0x80c19c8adb0336 0x27bc0e782051d9e)) (q (w 0x1a2c17581e7133e 0x7a44a582cd05c6 0x5740cc419593f6 0x28bc0318195099e) (w 0x297453487970eda 0xb8c3ea87d70fb2 0x285c1bb894b0a46 0x24ac0f489fb1212))) (q (q (w 0x18e357868b008e 0xbbc07982e309a1 0x6560c989aa82bb 0x171a0aec2a702b9) (w 0x75c4db419984ca 0x7ac767419b8d1e 0x140b789091442 0x1adc36d888f0336)) (q (w 0x8ac0ad419b85d6 0x104291894a82b7 0x30c44fd89091256 0xb2c1018a630fbe) (w 0xce46438883111e 0x1884347819b0db6 0xdac72f40418d6e 0x56c00c80410337)))) (q (q (q (w 0x4ec262809f01c6 0x127c347815d05d6 0x1065f6849d0942 0x3a3c0c98525160d) (w 0x184c10983490dc6 0x171c0cf86ad04ce 0x29a43b680e3059e 0xb340e78b250fae)) (q (w 0x252c76786b706d6 0x5bc51a81e9193e 0x2b6c17582e1000a 0x184c44186da813f) (w 0x26dc35885c7024e 0x49c441413b84f6 0x25b409d80e30eda 0x26d44db86b115b6))) (q (q (w 0x9ec17082eb013e 0x4ec0e6819a8277 0x24cc6ab82e1136a 0x27c4db8adb12da) (w 0x4c204fc88505d6 0x317c05b81318406 0x2ab45e8831b0dea 0x1ac40f9888314ba)) (q (w 0xba44db82e1136a 0x244a09dc2eb0396 0x1a420adcd3b0006 0x227462f827b002a) (w 0xbdc071800b02b2 0x3ac0cd886b0eda 0x4ec0ad819502ba 0x1ac4049809f0396))))) (q (q (q (q (w 0xb8417589b5136e 0x5602086908017 0x2c639413b80c6 0x2d2c767400b85d6) (w 0x64c49581370a82 0x5bc04f84ab0006 0x28d40f4894b059a 0xbac00582e1000a)) (q (w 0x21040208bae82b3 0x3c40ae80eb00c6 0x28d464f8159142e 0xb8404f800b000a) (w 0x5746c5813a8017 0xb8451a82f5142e 0x2c00c8005193e 0x10425581648083))) (q (q (w 0x2c7244041800a 0x21240a889a480c7 0x188436c88891026 0x27e2a080cf0d62) (w 0x89a09dc0c10119 0x4ec34885c70da6 0x244c630809f01c6 0x26dc04982f50006)) (q (w 0x18c3548bf70956 0x1044da800b0032 0x52031c2e105d6 0x57418386a9008e) (w 0x24c4da80631356 0x6417a8041136e 0xaec17082eb0016 0x5605f89b08017)))) (q (q (q (w 0x148a020c6cf04e5 0x243c4bf876d14d6 0x32c50f404791da 0x184c3108cf280c7) (w 0x33c2d889ec813f 0x10dc3b3883f093a 0x7ac3ec87dd143e 0x260c48381bd01de)) (q (w 0x12ac005870700be 0x7aa05fc005193e 0x260c4838a1f037a 0x2c05f84f70e0e) (w 0x241c13a8d8b1292 0x6205fcd8b0e0e 0x1464f80670222 0x1c1c02f800a80cf))) (q (q (w 0x1eec5c28cfa8197 0x32c21b810317a2 0xe040de801701e6 0x260c483892905d2) (w 0x19c05f83690e0e 0x5e255800b1b16 0x19e01580eb18f5 0x19c12680f10b25)) (q (w 0x2fe1b581ea80cf 0x902020c2f70081 0x6341f382071aa6 0x10400c80bf1242) (w 0x2a8c47381bd000e 0x19c17b82ab121e 0x19e00580170dae 0x6341038043008d))))))))) (q (q (q (q (q (q (q (q (w 0x1c35b837702be 0x1b5c04a40cb8dae 0x11a04ac37702be 0x1c35b837702be) (w 0x5e454840078dae 0x11e2e582671416 0x1e0658095000d 0x11c003804311d9)) (q (w 0x2c17b8aa3000f 0x19c00b8005193e 0x1464f8006808f 0x2a8c00b800b00ce) (w 0x19e0158874800f 0x1a3c17c80dd09fe 0x1a42003c047000e 0x1b3c020804784ae))) (q (q (w 0x327c003801905ea 0xb3406d4007800a 0x1b5c02f80068083 0x682003c00b002e) (w 0x88c165832b0dfe 0x2a8c56d80eb00ce 0xce41798005193e 0x25637d82a8802f)) (q (w 0x239a003c017000d 0x241a00bc91905b6 0x2ff2031c98300c6 0x29a40a089831b62) (w 0x32e3ea87d714ba 0x101c0048415005d 0x25fc4b9819d0bd2 0x22bc4b7897b11da)))) (q (q (q (w 0x6cc0ec8ccd0d6e 0x32c00b820b1646 0x2a42004c23f002e 0x44033402f8d9a) (w 0x2600480188023 0x32e34581a504ad 0x2411f80d300c5 0x52404589728013)) (q (w 0x34c004853b0106 0xf040058063002e 0x1c1c003823f0032 0x13dc03c8b628013) (w 0x1a42031c49d1996 0x22069c6cf0196 0x1c1c02f800700c6 0x327c01780d30016))) (q (q (w 0x2e2003c2b3000a 0x9d448388e70292 0x34c00c83c1000e 0x327c3838a81005e) (w 0x1e551800b000a 0xbdc17c8d8b00cd 0x3844f74007800e 0x1b5c11080e30013)) (q (w 0xbe00380050782 0x6415980bf1309 0x127c24e80cb1442 0xbc51a816f0d1e) (w 0x1c0028d8b1212 0x27bc5278b9a80c7 0x72c40b87d90ece 0x362c484800b0782))))) (q (q (q (q (w 0x28d41b581e91296 0x2e60028007005e 0x21040d286d100e9 0x6475f817d0092) (w 0x2614017800b0172 0x12600380050566 0x1a4203ac0051a45 0x1d402480dd0a2a)) (q (w 0x1464f800700c6 0x9441bf813280c7 0x6205cc6d304e6 0xaac49580b90086) (w 0x28d403a804900c6 0x7a44a5800b005e 0x1c00282b3130a 0x24ac3578e108093))) (q (q (w 0x29a417a82ab04e6 0x13408181290eca 0x5bc00580bf0032 0xacc4c289ef1d26) (w 0x362c48481e91296 0x28d402484f71442 0x18e0028007005e 0x64031817d0055)) (q (w 0x12427b8a21017e 0x362c48482b3130a 0x1c0178a3502de 0x3ac0844007800a) (w 0x1265e58330805f 0x2ea2031c00b05ee 0x13dc4d28185106e 0x25b46af89ad093a)))) (q (q (q (w 0x26dc0e8802f15b6 0x6c44da853b0032 0x2e02017ce0503e6 0x1340c284050fde) (w 0x26b44d284f70402 0x24cc4b6868f1abe 0x3cc44282b31502 0x7cc0e8802f1226)) (q (w 0x1c00589b70126 0x218a017c01900c6 0x14ec1cb83130ae6 0x21dc6d284f70d7a) (w 0x164c0d880dd1082 0x362c18781890d1e 0x4645e5847f156e 0x64031802f0686))) (q (q (w 0x122017c4ab0016 0xbe005802f05ea 0x2b8c09640498e1e 0xbe457240638092) (w 0x1aa42a7825710d6 0x124017800700c6 0xbdc261869080eb 0x33d4354807515d2)) (q (w 0x12401780070abe 0x1d8c5c9407580c6 0x644d28d57024e 0x2e613586af0d92) (w 0x33c05c86c71521 0x9dc1a3817715d2 0x18c354833912da 0x1d454089130362)))))) (q (q (q (q (q (w 0x1c02481f3005e 0x1a2c023402f8016 0x1aa4355802f01ba 0x36ca017c06300ea) (w 0x1d4355802f060a 0x1c2c435402f80c6 0x3ac017800705ee 0x24cc6c08b92808f)) (q (w 0x121402881b1016a 0x26d44358913134a 0x1c0058bcb03e6 0x11c07980eb019e) (w 0x244a023c02f0e0e 0x1214026807d04a6 0x25b44d689a50206 0x2c0f989b51266))) (q (q (w 0x2b6c4428707000e 0x924023802f1996 0x1c1c0174007808e 0xbc005800700be) (w 0xbe0028165000f 0x451d81c1120d 0x1260db8134808f 0xdac35b807f11ed)) (q (w 0x6d400088f3113e 0x20a202fc00b008e 0x1f4c00c86b700fe 0x2bf47658ef107ae) (w 0x2ba4023805f0692 0x28ec47440478016 0x39740008047110a 0x25e45be8db6808f)))) (q (q (q (w 0x26a4095834915b6 0x1400382cd0b6a 0x2dbc01287d680bf 0x6d2012c2cd01de) (w 0x2c02f88fd1aa6 0x54c00280071352 0x11e72e8007008e 0x27a202fc0070a7d)) (q (w 0x52447340638e52 0x14ec0414075920e 0x44bc8a15123e 0x2ba4033407d80ea) (w 0x1c005807d1ad2 0x2fdc00c8adb1cba 0x397400381930e0e 0x5600a8a1080fb))) (q (q (w 0x1f6023800700fa 0xd2402f8ae9041d 0x11e124804700fa 0x172c414808110ad) (w 0x1c3c42088770a66 0x34f405280030e16 0x1c00580f515c6 0x27b202fc11d008e)) (q (w 0x1fe4d2807d8e1e 0x26a429d83770081 0x6540028275047e 0x2060d8811d1356) (w 0x21d202fcc4d00bd 0x96205ccae3038e 0x2ab434b84fb1852 0x34ec5f8888310c6))))) (q (q (q (q (w 0xf8c046885d06e2 0x3a7c57d86bd10ee 0x2b8c67180b9038a 0x1c005870b0e1e) (w 0x23602f8047019e 0x2e7205cc0071d75 0x2e44f68ba91586 0x2c4948535036e)) (q (w 0x2e602380ed019e 0x2b8c42e89bb1051 0x66c0b5888d107e 0x1c1c00580b90a66) (w 0x17c04681f3005e 0x2e602380e501da 0x97a065cba913c5 0x32c41c8a690a7e))) (q (q (w 0x247c50a853b036e 0x3b405c891f06d2 0x1c1c00380470016 0x17c04681f3005e) (w 0xc02188e68173 0x1c1c05c88fd120e 0x2c04681f3005e 0x392402f8047000e)) (q (w 0xbc6d28bca805f 0x1409b89848087 0x2fc45cf897a80bf 0x243c1bb8af71b62) (w 0x1464f8aa912f2 0x1c005804303e6 0x11c076811d019e 0x11c0728355005e)))) (q (q (q (w 0x1c1c02f81f2811b 0x474017808d0e1e 0x25e400088ec811b 0x10c55480b992da) (w 0xbe003802f011a 0x10e4898b451349 0x65449981f30006 0xd1c023800b0326)) (q (w 0x1c01783490686 0x30438180bc811b 0x24ca05dc6cf0176 0x2c00080030086) (w 0xbc1a18047068e 0x20c05d80188087 0x20429d80f51422 0x1c1c50a80b902be))) (q (q (w 0x21f40cc40819356 0x9f400c8d531422 0xc14040891f1a7a 0x24fc4d583490d56) (w 0x1c1c0218a15068e 0xbc19c8343011a 0x2060058007008e 0x1b3c12880bd0199)) (q (w 0x2fc0cb801906fe 0xb340408a0d0206 0x28544d5893f037a 0xd1c067800b0086) (w 0x2e43548047060a 0xbc19c83490686 0x10e0468707000e 0x239c03a80491205))))))) (q (q (q (q (q (q (w 0x7cc48380030a66 0x234383804311fa 0x2c01783490686 0x42001c047000e) (w 0x1ac451040078026 0x44f1400b943e 0x450a401191ee 0xdbc0014013920e)) (q (w 0x1bcc1bc809c805f 0x192459b859d0146 0x10e29986b10ae6 0x45a023c37901bd) (w 0x3a5c4c2404980e2 0x52c3b7806e80e3 0x1d6068811e80df 0xaa2040c0350005))) (q (q (w 0x222c2f587f51c82 0xb1c31486e317aa 0x14cc001808386ea 0x103c48f8929090a) (w 0x62c56487071232 0x9d4473868106a2 0x244c002892b193e 0x18a414880b2811b)) (q (w 0x17ac0ee805b0ce6 0x27624286b10ca6 0x172c20283e70135 0x2b840d4809d059e) (w 0x204c3fa883f1752 0x239c2428aad0fe6 0x220c444888b111a 0x3ec3e886811232)))) (q (q (q (w 0xf0411488a30a66 0x234385892b0dae 0x63c07e85c68137 0xeb406b809d84f6) (w 0x2341a6870b178e 0xbc02589108147 0x234051891f0136 0xbe04682eb186e)) (q (w 0x12e1758c37042e 0x244c00282bb1255 0x1c1c494408d8096 0x24ac48f8919001a) (w 0x12c489808d000a 0xbe0c4802f124a 0x244c13a80051255 0xbc1a8834d11ce))) (q (q (w 0x7c0f380c4805f 0x13dc24e80b11582 0xd0c489401f8d2e 0x1a42025c92b000a) (w 0x1e427b849d0402 0xbc48586c3002e 0x1e400f408d8d26 0x2444017890b002e)) (q (w 0x24a401881cf124a 0x244c000891f011a 0x242c10680030686 0x243c02588e7005e) (w 0x7fc3f98c3e802f 0xc19e891f0fb2 0x1c1c48989290002 0xbc485870b0576))))) (q (q (q (q (w 0x5e00b804b11ce 0x92018c37502e1 0x961ba862103ee 0x1c1c48989290006) (w 0x5c492870b0576 0x12c473802f1216 0xc9200bc3490672 0x13bc27584a300b2)) (q (w 0x19417589128097 0x1e5c0b8886906ea 0x17cc16189c50f2a 0xbc485800303ee) (w 0x362c48f40599232 0x239c48c82eb001a 0x219c2b5405980b2 0xdd449581710576))) (q (q (w 0x246402c8913000a 0x17cc00186290586 0x20a02cc02f1216 0x246403c8533090a) (w 0x1c2c5658913123e 0x247a032c0030d26 0x1a5c565891903ba 0x1ac455d85731242)) (q (w 0x242c16180651256 0x1960018629005e 0x1e40ee8da1123d 0x15b42b989211232) (w 0x242c16186b11576 0x20e0018629005e 0x1f6c3fa856b1231 0x24ac3858913067a)))) (q (q (q (w 0xb0c03288e70106 0x242c2f680030c52 0x144894065805e 0xaec17580839256) (w 0x67c167406580ca 0xeb4167408d8576 0x2464061856a8137 0x214051c88b0fea)) (q (w 0x24ac358809b123e 0x18a4017890b0586 0x5c14f808d0006 0x26e02c892500ca) (w 0xb0c29980a30dc5 0x234314802f1216 0x1c2c4898375053e 0x16449280650136))) (q (q (w 0x602046c003002e 0x12fc1d681ff012a 0xa7c04d808d123e 0xbc02c892500ca) (w 0x1c1c0414017802e 0x5e00b89290e1e 0x2c24645862f1c3d 0xac2c9402f94d2)) (q (w 0x7c2015c0f101d6 0x1ac4022405986ea 0x1fd465989ee808b 0xb0c31482311116) (w 0x19600181e91296 0x196032870f1469 0x194041c87f002d 0x2b8c08d406585d6)))))) (q (q (q (q (q (w 0x2361a180170492 0x28d4314837903e9 0x23604680030e1e 0x34429581a304b9) (w 0x35240ba879f00da 0xa740f086010fc6 0x72413c82c107f2 0x34040a685c3012e)) (q (w 0x7dc2f9862502c6 0x1ea43bb83730002 0x1f643cb87d71612 0xb0c0d387db0fea) (w 0x14e430c807480db 0x15ac5ca8dc502f6 0x27bc2fb84850116 0x1d9c3cb87f5107e))) (q (q (w 0x69c3ec87db0fba 0xb0c4ed88e306e6 0x6f40f4894b0006 0x15aa03ac08d136e) (w 0x28d4314833d1b4e 0xb0c4f785f700e6 0x1ce00181e91296 0x1cc51780250011)) (q (w 0x26dc0c98075002e 0xc0f4894b011a 0x11445794009823a 0x2e2c12d8717027e) (w 0x23d41e885231b8a 0x1f5c3ca88671002 0xb8451a803106ea 0x2416188e30002)))) (q (q (q (w 0x252c2f9800303ee 0x9600489fb03d2 0x2b6c038c071059d 0xbbc03d8a21081e) (w 0x1c2039c1e901e6 0x19ba038ca21081e 0x1e5c3fa823b0262 0x2a7c31487d90fb6)) (q (w 0xdcc1618c9f13c2 0x6203ac04d0bee 0x26140388bb7003e 0x27bc02685f7023a) (w 0x2a7a00fc0791296 0x1d400f833901aa 0x327c4f785f7009a 0xdcc0f4894b0586))) (q (q (w 0x27ec03980170006 0x9451789fb0326 0x44a004c11d0012 0x8ec6838ce50836) (w 0x2224240879d1026 0x15040ed8091111e 0xdd409e81c3002e 0xc16189e10c52)) (q (w 0x7e10685f70692 0xdcc0db85350359 0x285c00f81c3002e 0x238c56589ef0142) (w 0xc1618c9f13b6 0x7a44a5805f0692 0x2448480650126 0x19402b8092803f))))) (q (q (q (q (w 0xc00f80091212 0xb0c3148cb28013 0x963138d40803f 0xcc202bc6290005) (w 0x17e6c586d70376 0x144d28e7d016d 0x24c02f82ea80cb 0x38ba02fc009000a)) (q (w 0x17e02f8009000a 0x1c64f68e7d143d 0x392202fcd8b00bd 0x37dc4328a5d0646) (w 0x83432980030586 0x252407b810f1306 0x287c34b86810096 0x1e44f6811d1cfa))) (q (q (w 0x144da834f0142 0x26d451682eb0012 0x24c3878009000a 0x24a025c009000a) (w 0x772039c009000a 0x3dc11c405780ae 0x226c5a980cf107e 0x1144098a9317ca)) (q (w 0x279472684930ae6 0x1161a780570a66 0x11202bceeb002d 0x17c02580091566) (w 0x24c1a7829f069e 0x1ca022c009000a 0x772022c04505d6 0x12e5398a1f0c52)))) (q (q (q (w 0x2435880770015 0x1d638780728017 0x1ac429986291b91 0x286c51684850ae6) (w 0x40444a407793d2 0x1c40258d7b0c52 0x1dc05086530016 0x1cc1a7800300ea)) (q (w 0x2402284fb05da 0xde402b400b80be 0x2522022c0030c92 0x27b40388b0d007a) (w 0x7cc001804509b2 0x452022c11d000a 0x2c340b4804b8ca6 0x287c27d89ed090a))) (q (q (w 0x15e02280030c4a 0x29cc1a48ab313c9 0x11602b8045001a 0x15e13885771bd1) (w 0x4740f9804505d5 0x2c02f8009000a 0x47438781f28017 0x2e004800b000a)) (q (w 0x2a022c5330dc5 0x50c024400b8576 0xd64370824f028e 0x1adc3e1888906ae) (w 0x17e5d780a48093 0x18a4598857305d5 0x24cc11f800880e3 0x22039c34302ee)))))))) (q (q (q (q (q (q (w 0xd2403940758e16 0x2a0400b4077996e 0x22e079801680f7 0x2364d2801f1369) (w 0x4ba008c0111349 0x2561ab8dd9049e 0x26e10f869915b1 0x2db2009c0131369)) (q (w 0x1f5c63e40a185f6 0x482051c2bf0062 0x2c6174803b02da 0x1be0c1806f06b1) (w 0x2ce1a581e30631 0x2205bc3790105 0x211c43340b985fa 0xdd431281630be2))) (q (q (w 0x24fc00d825e8177 0x2ec43381f714d2 0xaec1ba89e302c6 0x284400189a90e0e) (w 0x6e29f80050012 0x27b205ec4c50b99 0x19cc33784850c52 0x30600d89aa817f)) (q (w 0xb5a00dc01b1c5d 0xd1c03940c385e6 0x3161ec817480e7 0x1e0a032c065193d) (w 0xdb401d40cb86ee 0x1261b780488077 0x252038c36f00e1 0x1b2c004409586da)))) (q (q (q (w 0x3463668008819b 0x22069c7070011 0x1bb433140098576 0x35e076801681ab) (w 0x5a06dc0e7002d 0x57c07a401781d2 0xab458a80d481bb 0x37e13d81d503a6)) (q (w 0x2e664f80b90289 0x21aa070c3970271 0x98c4d240e381b6 0x37844d881670c4a) (w 0x7cc00189330486 0x38c17c80dc81cb 0x3941a38051060e 0x37672e80930956))) (q (q (w 0x13dc0a780691265 0x26c400180dd0182 0x38e0f982e1134a 0x26c40f980690005) (w 0x26a072c9a505c2 0x26e179821f018e 0x26c4b68d5f17b5 0x103c072893300e6)) (q (w 0x24c13b80e3135a 0x3aba063c2e103e6 0x1944d684f718c6 0x269406380791cfa) (w 0x9dc06e80c105c2 0x353c4b640658126 0x3b740c08203130e 0x39f413d84bf03aa))))) (q (q (q (q (w 0xb8c4d289ad081e 0x194055806109ee 0x9dc06e80c103e6 0x1754151893280cb) (w 0x13fc478896d1d26 0x13dc4d689a50bd6 0x2ae15980dd0182 0x27e032809f1369)) (q (w 0x171426a860702ad 0x1cc70e830a818f 0x5e05a801701c7 0x75443580eb01c5) (w 0x103c3e589330436 0x37406084ff09ee 0x5a071c0ab04f6 0x19b4435886f107e))) (q (q (w 0x23c4114821b013e 0x121403289b509fe 0x192c07182e3134a 0x2ac13d81d503a6) (w 0x37406084f7081e 0x17140638212802f 0x3540688a0b014e 0xa4c17f86910c1a)) (q (w 0xab4032800f0942 0x13dc20781d303aa 0x2ac13d80dd0182 0x357c06880a6801f) (w 0x261c1ff86070d22 0xb7c2e585c7097e 0x26b415a81ed12da 0x74c17184ff11e2)))) (q (q (q (w 0x103c055827b03aa 0x27e06e80c109ee 0x27c4358b1d001d 0x3e06e80c1002e) (w 0x21c200bc08b1b6d 0x23412181f71bba 0x13fc47889a50006 0x26c406e80c105c6)) (q (w 0x5a04fc065001e 0x29f2063c2350462 0x22c1368db70406 0x20fc33680b50c96) (w 0x222c4468a5d0fea 0xc03980c71106 0x27c49982d112da 0x38c00789b10c42))) (q (q (w 0x13fc47884f7081e 0x26942428065136a 0x2ac06e80c105c6 0x90c10a8868801f) (w 0x1340018339011a 0x25b416889330bee 0x2ac13d800f0206 0x269420789ad11e2)) (q (w 0x30427b84ff05c6 0x318c007c06501ba 0x149404585bc813f 0x2c2401780ff0b86) (w 0xbe4d181f70f2a 0x6840538515030d 0x127400782f50152 0xa5a053c0dd0182)))))) (q (q (q (q (w 0x329411d864b0406 0x261c06483970f26 0x103c24e80a1014e 0x26c44fd86b101be) (w 0x3c06e80c1005e 0x90c03289b50c52 0x269404f896d0006 0xba04fc1f318da)) (q (w 0x37406089a5009a 0x26d431481f3001e 0xbe001824300ca 0x269402684850431) (w 0x1944da862903e6 0xbc4d880030486 0x2e2017c7cb013e 0x3a4c04089ad093a))) (q (q (w 0x37406089a1116e 0x269403289b503e6 0x2744046407980f2 0x25b410680790476) (w 0x90c007806518c6 0x269402685ed0006 0x25b2017c1f3005e 0x327c13d8699006a)) (q (w 0x26d44d088b7005e 0xbe0f9800300ca 0x3e44d282031d21 0x7cc4b6800f029e) (w 0x3040498d13135a 0x2cb4017893301ba 0x3c049802f00e6 0xbe5718190801f)))) (q (q (w 0x47417c82f700cd 0x52032c30d009b 0x290418680d70116 0x7c4f440158782) (w 0x396c4f440738fea 0x14ec031823080f3 0x2c06981b7145a 0x2e0018005002a)) (w 0x34c00482311459 0x6bc1e887d714d2 0x541b9800b1206 0x2e00182c7000a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,5704785945),(1,44),(2,1040449),(3,1053962173263577153),(4,1032288),(5,15301640257),(6,563005485268770889),(7,1572928),(8,116561118691400),(9,1135023667216056444),(11,117110336864284),(12,1523770),(13,14228095060),(15,13577366641534864564265),(17,314474552636889119889436254214),(18,1711436584387715132),(19,13577290083641344991280),(20,127241951433774327643832325),(21,117108861214785),(22,2804112281281264459785),(23,138552760795260),(24,126035128849273409797201961),(26,2576175535805858561927177872547846),(27,115465402853049207104438303),(28,106115086336028),(29,52174774864004437486456014873999548422),(30,5111645116057187013836058640703573),(32,37782658519626954911850528),(33,63477776521384770808555773746424774662),(34,14020088505352818696252),(35,38388006895679899315707929),(36,571695147480755868290649956702293539815430),(37,38387379733410690221342793),(38,12013019161),(39,7261711762037392076638976929161317),(40,1384611),(41,15790975932580309049380),(42,106115154387097),(43,309054892253168585430609141904712607233997416366907398),(44,14020088501504192290861),(45,1720444884832018494),(46,135253218680934),(47,1126035160867315858),(48,16980599013),(50,9932644377),(51,89070643593281),(52,3726679192188379013145),(53,32040223973972566092587012),(54,2048763550286114379647491600752646),(55,285875019621623328180543839640879980920837996781109254),(56,58335356832398366042677293),(57,128456780612356896880697385),(58,1581182),(59,1376296),(60,564538440830943495730051129369),(61,14295646236),(62,12953026632),(63,8322089024),(64,314474552710676093984982638598),(65,12953264156),(66,14020088513050138386517),(67,170159130148023111424318248252320428457990),(68,3726679198787327729689),(69,14295408668),(71,7951650389209365051915210374381574),(72,37782769200099643506401321),(74,3501383071578177821898116451357111458084290566),(75,1333121018059104294),(76,1135023660840230984),(77,64684837088798797921976422),(78,125907370516582),(81,37782769240623793949745193),(82,13221773458),(86,21104029986856292911396497556418797574),(87,9224480051020600803506),(88,1925026924959332588467635950596960167104655222346650533892),(89,1026926829255204964),(90,12987070831176628543513),(91,869278849111138349),(93,37782658542149351430791204),(94,1062975420436734101),(95,111230473059012173812334637),(96,14228652116),(97,104465886945382),(98,32039855012065095822385156),(99,14020484863903348301869),(101,4612172460517820334109),(102,16846250110),(104,16846119038),(105,2072702),(107,10268876828),(109,10000424988),(112,4686036001304456126509),(130,158475367750253137817556353030),(131,435579043897361967101744708191226041835526),(133,137455464013971),(134,100616656568422),(145,4612122903328390881305),(146,1878069770600275997),(170,13577290084191100575761),(176,14499519186090680950788),(177,13577258555143807836205),(185,14295441534),(191,107599010086637867270250537),(220,1612347497450889286),(223,1720444884026663003),(233,135255903748198),(234,135253219131494),(237,1711436584051908637),(238,38388006945228294799925321),(254,12101528036447238037572),(264,13208337187768711438383),(270,13208440770558261911593),(271,100616656707686),(278,1612349146718330947),(279,13577299091387939397669),(280,1711436584387452957),(281,1135037413930401837),(290,13614134011299658858521),(291,14295769241),(301,13577366645383625023529),(304,1711436585126076507),(308,1581114),(317,2023526),(335,14497022054),(350,1135008272039772188),(373,1581152),(409,1581239),(446,1031443625975152818),(470,14295818424),(505,12544240884268099280916),(519,1753287),(671,1876180),(693,13577290084191100805168),(851,1531274456545304595),(921,3514709),(947,3449113),(950,1711436586065633340),(957,3547421),(960,100617126486182),(974,3547433),(980,3416365),(983,3547437),(991,3383611),(1017,3449161),(1018,3481969),(1033,3449173),(1037,3383639),(1044,10872832072),(1055,3514721),(1060,3449189),(1067,125355198398564),(1090,1384596),(1091,14093884498192760496190),(1097,12953542825),(1285,1053968221517553861),(1329,3383655),(1331,14295687321),(1332,3416445),(1337,119307279974472),(1339,116559575195732),(1340,14295572633),(1352,1126035161471426738),(1357,12349227080),(1359,11806208974137992650777),(1366,3383679),(1378,4612172460518827106333),(1381,16510525593),(1392,12987070831176964055057),(1393,1507491),(1405,12953264275),(1412,3416421),(1414,3726679198787327860777),(1432,38388006945223344514359351),(1453,1711437685778645052),(1485,84628386370172851560062996),(1495,137455463973027),(1502,12953469097),(1515,37783433354957086570020912),(1522,12544348973407935283220),(1591,267426484136003316141269581853),(1605,107599010100150317097525289),(1615,2023550),(1623,1720444884832018526),(1626,1711436585058664493),(1637,120960709206164),(1664,89464348029139843910148101),(1673,14430150825),(1704,137455464046739),(1712,7140255034235639892578951104208921),(1720,37783433336929492578705449),(1723,37783433363966486458794044),(1731,38387896273773801046261840),(1733,1745049),(1735,314470320990737138909272211462),(1773,12101528030949210136584),(1778,14020088501504527933500),(1787,13577299087540454031401),(1797,13577375654783446949961),(1810,1603350193733672996),(1814,1720444883556589623),(1828,1507386),(1832,1661896990164615260),(1833,4989928379747691804517591103086640),(1842,11342651420),(1854,572013784035156041),(1893,12550865044),(1899,13134644787616005259300)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478501 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x56005870f1361 0x36c1bc807905d5 0x18a41a182f90612 0x240c0018015145a) (w 0x215c00589b10166 0x1cc445406380a2 0x18c4a2823100e7 0x1e600a8a2d0006)) (q (w 0x18a435880730109 0x28b403189450006 0x26c45088075002a 0x22c18740158016) (w 0x26c41a18079002a 0x2c4d882eb0016 0x8dc104802c8017 0x13403d4015847a))) (q (q (w 0x344066800680c7 0x9541f98094800f 0x204c44187bf06ae 0x3642a080490dc2) (w 0x12631782e90d6e 0x1ebc14d802d04fd 0x6ac2418097047a 0x32c0488795111e)) (q (w 0xc405180590082 0x18942f983750a66 0x27b4166800303ee 0x30403b8003161a) (w 0xb6007800b0012 0x5fc2e080210189 0x1f5c3d48b0904fe 0x9846f28677020e)))) (q (q (q (w 0x7dc15f8cb50db6 0xb2010c3750c5e 0x5413f40319b16 0x120c3d7879d0716) (w 0x21c065888f0146 0x18bc1ba80210be6 0x23cc00182bf03ee 0x12ac01888ed113e)) (q (w 0x3c004800b005a 0x54533802c802b 0x7dc05d88f6802b 0x2400580150006) (w 0xc44834015801e 0x30200ac077002a 0x54007800100c6 0xafc31780ca8003))) (q (q (w 0x2c00780010006 0x18c00940018012 0x400a89b5023a 0x8403680028043) (w 0x44da88df13ae 0x1dc00a80090016 0x5617c80a48003 0x2010c0db00cd)) (q (w 0x144010400181a6 0x40078e65110a 0xb653c80c08043 0x27b2018c5f118dd) (w 0xb1c31280310196 0x9140b1402d805a 0xb1c1b9890713da 0x1894163802d0196))))) (q (q (q (q (w 0x24000800b01a6 0x1d400780210006 0x8619f80768003 0xb606b808b11f9) (w 0x241a017c33f005d 0x6fc02b40318e1e 0x32bc108866f0cda 0x194c2d485e51c4a)) (q (w 0x298c358800b0c4a 0x22244248883155a 0x106000888b0fea 0x15e712822f16b5) (w 0x15a02cc57100dd 0x189442288651106 0x2c2f280010ca6 0xfdc01f802880af))) (q (q (w 0x2c4024803b03f6 0x220c3df8889072e 0xde43b6888f0ef6 0x150400086b10016) (w 0x12c000402981b2 0xaf201dc00b0c4a 0x13ec483808900a2 0xa7c387803d143e)) (q (w 0xd0c00584850076 0x403b8005001e 0x4002801b00fe 0x3c387802e8077) (w 0x1dc000803b000a 0x4002800f05d6 0x4740218a72805f 0xa41cb80588077)))) (q (q (q (w 0x1efc1b78b3105d2 0x20fc5708883155a 0x43588085111a 0x1a9c134800b0c4a) (w 0xa7c01b803b11ee 0x1400783430082 0x220c55689b91182 0x223441f88891026)) (q (w 0x401786b1010a 0x752014c00b0c4a 0xa7c086821f09ce 0x35841bf89e500b6) (w 0x15417988f7009e 0x20fc01489730d32 0x206c5318aad1026 0x2144418889111a))) (q (q (w 0x2c31289e30132 0x1dc002800f0686 0x401786b10dae 0x3c07082688053) (w 0xde0178001000a 0xbc014800d14ed 0x363a01dc0770016 0x2f5c6bb85770592)) (q (w 0x9a4358836f1662 0x23f405685290a6e 0x3c31280370076 0x12142f88001000a) (w 0xa400688cb1386 0x16a01bc00b005e 0xb241b78577020a 0x35dc6c38aad056e)))))) (q (q (q (q (q (w 0x189432980571ca6 0xee00086b10016 0x30c10f83d30f01 0x25e434c82f30076) (w 0x121400688cb006e 0xd0c00580290be2 0x1dc0008005001e 0x11c00b4029805e)) (q (w 0xd0c47b89e500e2 0x5e002800f048e 0x382c336827b00b9 0x103c00b85f1090a) (w 0x1fd403b86251a26 0xd0c01480c71116 0xbc0008005001e 0x13dc14f40178016))) (q (q (w 0xdfc443805b13ca 0x25cc34c82f3009e 0xde00086b10016 0x26c47680b50071) (w 0x382c14f84f7075a 0x20fc00b8037090a 0x22345318aad0fea 0x91c06388831116)) (q (w 0x3c1a186250052 0xbc0058077000a 0x1400782eb0002 0x2c3403e40178002) (w 0x3c00b800b0036 0x1fa00dc001000a 0x2a014c001000a 0xa4018802f80d2)))) (q (q (q (w 0x14007801b048e 0x3c1758001002e 0x2f9200dc001000a 0x21240678c8b0cfa) (w 0x6444487331d96 0x264011808500a6 0x189446089b913c6 0xd0c35886d703ee)) (q (w 0x2c00b85f30036 0xa60008005001e 0xbc6b880b711f9 0x3c0148485001a) (w 0x6c00086b1000a 0x3600580170be6 0x195c0478d0102c1 0x2fc46088f70906))) (q (q (w 0x3b5c00f825b02aa 0x2ab43ce88490fea 0x220c44788891116 0x342558247018e) (w 0x1400786250686 0x5c2f982c303ee 0x6c358800b0dae 0x8c134400d8002)) (q (w 0x2c00d88c11372 0x4002800f002e 0x14199800e8047 0x35c41bc80390002) (w 0x3c0068023090a 0x2c00b85f3000a 0xbac000801b0d62 0x60008005001e))))) (q (q (q (q (w 0xa002c005001d 0x2e2da80018002 0x17a006c5c70001 0x200bc49f1aa2) (w 0xffc000401b8b92 0xa631d80008047 0x2017c5cb0001 0x282c00040318c6a)) (q (w 0xee29f8000806f 0x1aa01ec0610001 0x274000400b8016 0x1061be8000807f) (w 0xfa000c0bd0001 0x17a01fc343075a 0x74c207849d0216 0x8c1198607000e))) (q (q (w 0x3c002802f001a 0x9ec565803f0006 0xc400b8036800f 0x3601e800d005e) (w 0x5e0148031015d 0x1e13d800d000d 0xea006c03d002d 0x2b8c00a4007800e)) (q (w 0x394200ac33f177a 0xc2200bc01f0c52 0x1a011c2f901b6 0xd400340299c5a) (w 0xd0457d8a9a805f 0x222c3fa8e0a8063 0x2b8c0118828806b 0x26e40404023867e)))) (q (q (q (w 0x1c01189391182 0x8c04188f68047 0xa409288948047 0x8c49c8893131a) (w 0x26e404088f68047 0x1c4b980231182 0x22c01d40238062 0x18a401a4031861e)) (q (w 0xc429d800303b6 0x8600380230042 0x23fc47e802d1995 0xcc00b802f0a4a) (w 0x298c01c822d043a 0x18a400f81dd10ca 0x1ac43298e7d0006 0x1c01180210bde))) (q (q (w 0xc1bc8090802f 0x5c00fc53b090a 0x1c01180210bde 0x842f7801f0106) (w 0x5e17580070046 0x382c30980150035 0x1c00b807700fa 0x6401488990fea)) (q (w 0x5617580771126 0x219455680291c91 0xc1a182c31bee 0xbac003865300fa) (w 0x260a00ac017002a 0x1d400b80150e1e 0x5e00280158666 0x194007c015001d))))))) (q (q (q (w 0x1ab200dc08b0033 0x5c64f83470082 0x6c0918002803f 0x340004021801e) (w 0x27b401e8baf1522 0x2a7c3ec87671736 0x8400c80cf0056 0x6c1b9801f00ee)) (q (w 0x1340018017193e 0x740054001801e 0x101c6ed81fd0372 0x14942948ccb11fe) (w 0x29a43f980250dc6 0x219c434808b14c6 0x18a42b58ac510ca 0xc16384ab06ea))) (q (q (w 0x23dc2f58485001e 0x34a005c0070002 0x2c483400d802e 0x42000c001001a) (w 0x11444587f5004e 0xb1c06083750c52 0x1c00780030002 0x40068013002a)) (q (w 0x5c0044001802a 0x140b940018002 0x1d80150002 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  intro h28 h44 h56 h58 h59 h64 h66 h82 h90 h94 h100 h113 h116 h122 h124 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3666,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z889 u26 26),Z4122,(R Z889 u26 26),(R Z889 u26 26)⟩,(R (R Z1760 u66 66) u100 100),(R u37 Z2716 37)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3868,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1105,(R u56 Z2023 56),(R u57 Z2928 57)⟩,⟨⟨Z500,Z3953,Z500,Z500⟩,(R u121 Z1279 121),(R u124 Z2268 124),(R u128 Z3246 128)⟩,⟨⟨(R u7 Z710 7),Z4045,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1554,Z2407,Z3472⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3721,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z956,Z4146,Z956,Z956⟩,Z1841,(R u56 Z2764 56)⟩,⟨⟨(R u7 Z341 7),Z3896,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1161 71),(R u121 Z2100 121),(R u121 Z3039 121)⟩,⟨⟨Z551,Z3972,Z551,Z551⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2322 101),Z3324⟩,⟨⟨Z758,Z4065,Z758,Z758⟩,Z1574,(R (R Z2460 u44 44) u64 64),Z3519⟩⟩,⟨⟨⟨Z155,Z3763,Z155,Z155⟩,(R Z1017 u82 82),(R u101 Z1896 101),Z2799⟩,⟨⟨(R u65 Z422 65),(R Z3915 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1194,Z2148,(R u57 Z3124 57)⟩,⟨⟨Z599,Z3991,Z599,Z599⟩,(R u90 Z1432 90),Z2348,Z3375⟩,⟨⟨Z779,Z4084,Z779,Z779⟩,Z1606,(R Z2566 u58 58),Z3591⟩⟩,⟨⟨⟨Z263,Z3820,Z263,Z263⟩,Z1051,(R u101 Z1936 101),Z2843⟩,⟨⟨(R Z465 u26 26),Z3936,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1225,(R (R Z2193 u44 44) u59 59),(R Z3183 u58 58)⟩,⟨⟨Z656,Z4010,Z656,Z656⟩,(R Z1496 u94 94),Z2374,Z3427⟩,⟨⟨(R u1 Z823 1),(R Z4104 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2645 u116 116),Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3690,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z922,Z4130,Z922,Z922⟩,Z1787,(R u101 Z2734 101)⟩,⟨⟨(R u71 Z322 71),Z3876,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1124 u82 82) u94 94),(R u56 Z2030 56),(R u121 Z2938 121)⟩,⟨⟨Z515,Z3959,Z515,Z515⟩,(R (R (R u90 Z1337 90) u94 94) u122 122),(R u37 Z2285 37),(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨(R u7 Z719 7),Z4051,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1558,Z2415,Z3495⟩⟩,⟨⟨⟨Z61,Z3739,Z61,Z61⟩,⟨Z970,Z4152,Z970,Z970⟩,(R u37 Z1873 37),(R u56 Z2768 56)⟩,⟨⟨(R u71 Z362 71),Z3900,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1171 71),Z2112,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z3978,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1388,Z2332,Z3331⟩,⟨⟨Z765,Z4069,Z765,Z765⟩,Z1584,(R u57 Z2490 57),Z3528⟩⟩,⟨⟨⟨Z159,Z3778,Z159,Z159⟩,(R Z1021 u116 116),(R u101 (R Z1904 u69 69) 101),(R Z2805 u120 120)⟩,⟨⟨(R u65 Z430 65),Z3920,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u56 Z1198 56),Z2156,(R u121 Z3138 121)⟩,⟨⟨(R Z620 u5 5),Z3997,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u124 (R u90 Z1436 90) 124),Z2356,Z3385⟩,⟨⟨Z790,Z4088,Z790,Z790⟩,(R (R Z1628 u28 28) u64 64),(R (R (R Z2590 u82 82) u113 113) u116 116),Z3599⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3828,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1058,(R u101 Z1940 101),(R u56 Z2869 56)⟩,⟨⟨Z473,Z3940,Z473,Z473⟩,(R u57 Z1248 57),Z2217,(R u128 Z3198 128)⟩,⟨⟨Z671,Z4016,Z671,Z671⟩,Z1503,Z2379,Z3436⟩,⟨⟨Z833,(R Z4108 u100 100),Z833,Z833⟩,Z1723,Z2651,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,Z4134,Z935,Z935⟩,(R Z1814 u100 100),(R Z2748 u113 113)⟩,⟨⟨(R u71 Z331 71),Z3880,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1137 7),Z2064,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z535,Z3964,Z535,Z535⟩,Z1341,(R u101 Z2304 101),(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨(R u71 Z736 71),Z4055,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1563,Z2435,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3754,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z977,Z4160,Z977,Z977⟩,(R u37 Z1882 37),Z2772⟩,⟨⟨(R u1 Z389 1),Z3906,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1182,Z2126,(R u57 Z3106 57)⟩,⟨⟨Z581,Z3983,Z581,Z581⟩,Z1392,Z2340,Z3336⟩,⟨⟨Z771,Z4073,Z771,Z771⟩,Z1592,(R u57 Z2503 57),Z3545⟩⟩,⟨⟨⟨Z163,Z3784,Z163,Z163⟩,Z1027,(R u37 Z1909 37),(R u56 Z2810 56)⟩,⟨⟨Z441,Z3924,Z441,Z441⟩,(R u56 Z1202 56),(R Z2166 u122 122),(R u121 Z3149 121)⟩,⟨⟨Z629,Z4002,Z629,Z629⟩,(R u124 Z1440 124),Z2362,Z3393⟩,⟨⟨Z801,Z4092,Z801,Z801⟩,(R (R Z1632 u28 28) u64 64),(R Z2615 u59 59),Z3610⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3832,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1077,(R u37 (R u7 Z1973 7) 37),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u90 Z482 90),Z3945,(R u90 Z482 90),(R u90 Z482 90)⟩,(R u57 Z1254 57),Z2221,Z3231⟩,⟨⟨Z683,Z4037,Z683,Z683⟩,Z1510,Z2385,Z3445⟩,⟨⟨Z865,Z4114,Z865,Z865⟩,Z1728,(R u56 Z2659 56),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3715,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z945,Z4140,Z945,Z945⟩,Z1830,(R u56 Z2757 56)⟩,⟨⟨(R u7 Z335 7),Z3884,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1145 7),(R u57 Z2076 57),(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z543,(R Z3968 u100 100),Z543,Z543⟩,(R Z1362 u28 28),(R u101 Z2313 101),Z3319⟩,⟨⟨(R u71 Z746 71),Z4059,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1568,Z2450,Z3512⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3759,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z994 u28 28),(R u101 Z1890 101),Z2788⟩,⟨⟨Z410,Z3910,Z410,Z410⟩,Z1187,(R (R Z2141 u44 44) u58 58),(R u57 Z3116 57)⟩,⟨⟨Z595,(R Z3987 u100 100),Z595,Z595⟩,(R u124 (R u90 Z1424 90) 124),Z2344,Z3352⟩,⟨⟨Z775,(R Z4079 u100 100),Z775,Z775⟩,Z1601,Z2560,Z3577⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3791,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,Z1041,(R u37 Z1913 37),Z2817⟩,⟨⟨Z453,Z3928,Z453,Z453⟩,Z1213,Z2170,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z644,Z4006,Z644,Z644⟩,Z1470,Z2369,Z3405⟩,⟨⟨Z811,Z4100,Z811,Z811⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2641 u113 113) u116 116),Z3616⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3841,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1098,(R u101 (R u71 Z1999 71) 101),(R u57 Z2924 57)⟩,⟨⟨Z494,Z3949,Z494,Z494⟩,(R u121 (R u90 Z1271 90) 121),(R u124 Z2255 124),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z701 u94 94),Z4041,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1520,Z2394,Z3454⟩,⟨⟨Z880,Z4118,Z880,Z880⟩,Z1734,Z2700,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3670,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,Z4123,Z917,Z917⟩,(R (R Z1761 u66 66) u100 100),(R u37 Z2719 37)⟩,⟨⟨(R u71 Z319 71),Z3873,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1112,(R u56 Z2025 56),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z503,Z3954,Z503,Z503⟩,(R u121 Z1280 121),(R Z2271 u100 100),(R u128 Z3247 128)⟩,⟨⟨(R u7 Z713 7),Z4048,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1555,Z2408,Z3475⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z958,Z4147,Z958,Z958⟩,(R Z1842 u44 44),(R u56 Z2765 56)⟩,⟨⟨(R u7 Z343 7),Z3897,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1163 71),(R u121 Z2102 121),(R u121 Z3040 121)⟩,⟨⟨Z557,Z3973,Z557,Z557⟩,(R Z1367 u59 59),Z2325,Z3325⟩,⟨⟨Z759,Z4066,Z759,Z759⟩,Z1579,(R (R Z2461 u44 44) u64 64),Z3524⟩⟩,⟨⟨⟨Z156,Z3764,Z156,Z156⟩,(R (R Z1018 u82 82) u116 116),(R u101 Z1898 101),(R Z2800 u120 120)⟩,⟨⟨(R u65 Z424 65),(R Z3916 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u56 Z1195 56),Z2150,(R u121 Z3132 121)⟩,⟨⟨Z602,Z3992,Z602,Z602⟩,(R u124 (R u90 Z1433 90) 124),Z2349,Z3380⟩,⟨⟨Z780,Z4085,Z780,Z780⟩,Z1609,(R Z2567 u58 58),Z3593⟩⟩,⟨⟨⟨Z264,Z3823,Z264,Z264⟩,Z1053,(R u101 Z1937 101),(R Z2856 u120 120)⟩,⟨⟨Z467,Z3937,Z467,Z467⟩,(R Z1232 u120 120),(R (R Z2194 u44 44) u59 59),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z659,Z4011,Z659,Z659⟩,(R Z1497 u94 94),Z2375,Z3432⟩,⟨⟨(R u1 Z825 1),(R Z4105 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2646 u113 113),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3691,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,Z4131,Z924,Z924⟩,Z1788,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z327 71),Z3877,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1125 u82 82),(R u56 Z2031 56),(R u121 Z2940 121)⟩,⟨⟨Z519,Z3960,Z519,Z519⟩,(R (R u90 (R Z1338 u82 82) 90) u122 122),(R u37 Z2291 37),(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨(R u7 Z720 7),Z4052,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1559,Z2420,Z3501⟩⟩,⟨⟨⟨Z88,Z3746,Z88,Z88⟩,⟨Z971,Z4153,Z971,Z971⟩,(R u37 Z1875 37),(R u56 Z2769 56)⟩,⟨⟨(R u71 Z366 71),Z3901,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1172 71),Z2117,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z3979,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1389,Z2333,Z3332⟩,⟨⟨Z768,Z4070,Z768,Z768⟩,Z1585,(R u57 Z2493 57),Z3530⟩⟩,⟨⟨⟨Z160,Z3780,Z160,Z160⟩,(R (R Z1022 u82 82) u116 116),Z1905,Z2806⟩,⟨⟨(R u65 Z431 65),Z3921,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1199,Z2158,(R u121 Z3142 121)⟩,⟨⟨(R Z621 u5 5),Z3998,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1437,Z2358,Z3386⟩,⟨⟨Z795,Z4089,Z795,Z795⟩,(R (R Z1629 u28 28) u64 64),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3601⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3829,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1060,(R u101 Z1941 101),(R u56 Z2875 56)⟩,⟨⟨(R u90 Z476 90),Z3941,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u57 Z1250 57),Z2218,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z675,Z4034,Z675,Z675⟩,Z1504,Z2381,Z3437⟩,⟨⟨(R u65 Z849 65),(R Z4109 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1724,(R u56 Z2653 56),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3710,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z938,Z4135,Z938,Z938⟩,Z1817,Z2753⟩,⟨⟨(R u71 Z332 71),Z3881,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1139 7),(R u57 Z2067 57),(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z538,Z3965,Z538,Z538⟩,Z1352,(R u101 Z2307 101),(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨(R u71 Z739 71),Z4056,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1564,Z2437,Z3508⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3756,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,Z4161,Z982,Z982⟩,(R u37 Z1885 37),Z2773⟩,⟨⟨(R u1 Z392 1),Z3907,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1183,Z2135,(R u57 Z3110 57)⟩,⟨⟨Z588,Z3984,Z588,Z588⟩,(R u90 Z1421 90),Z2341,Z3337⟩,⟨⟨Z772,Z4074,Z772,Z772⟩,Z1594,(R u57 Z2506 57),Z3572⟩⟩,⟨⟨⟨Z164,Z3786,Z164,Z164⟩,Z1028,(R u37 Z1910 37),(R u56 Z2811 56)⟩,⟨⟨Z444,Z3925,Z444,Z444⟩,Z1203,(R Z2167 u122 122),(R u121 Z3150 121)⟩,⟨⟨Z631,Z4003,Z631,Z631⟩,Z1447,Z2365,Z3395⟩,⟨⟨Z803,Z4093,Z803,Z803⟩,(R u128 Z1641 128),(R Z2616 u59 59),Z3613⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3833,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1087,(R u37 (R u7 Z1974 7) 37),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u90 Z485 90),Z3946,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u121 (R u90 Z1265 90) 121),Z2222,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z685,(R Z4038 u100 100),Z685,Z685⟩,Z1514,Z2388,Z3446⟩,⟨⟨Z868,Z4115,Z868,Z868⟩,Z1729,(R u56 Z2660 56),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3716,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z947,Z4141,Z947,Z947⟩,Z1831,Z2758⟩,⟨⟨(R u7 Z338 7),Z3885,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1146 7),(R u57 Z2080 57),(R u121 Z3036 121)⟩,⟨⟨Z545,Z3969,Z545,Z545⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2316 101),Z3321⟩,⟨⟨(R u71 Z748 71),Z4060,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1569,(R (R Z2456 u44 44) u64 64),Z3514⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3760,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z995 u28 28),(R u101 Z1891 101),Z2796⟩,⟨⟨(R u65 Z415 65),Z3912,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u56 Z1189 56),(R Z2142 u58 58),(R u57 Z3117 57)⟩,⟨⟨Z596,Z3988,Z596,Z596⟩,Z1428,Z2345,Z3353⟩,⟨⟨Z776,(R Z4080 u100 100),Z776,Z776⟩,Z1602,(R Z2562 u58 58),Z3578⟩⟩,⟨⟨⟨Z247,Z3792,Z247,Z247⟩,(R Z1046 u5 5),(R u37 Z1915 37),Z2821⟩,⟨⟨Z455,Z3929,Z455,Z455⟩,Z1219,Z2188,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z647 u69 69),Z4007,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1473,Z2370,Z3408⟩,⟨⟨(R u1 Z814 1),Z4101,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2642 u113 113) u116 116),Z3617⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3854,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1099,(R u101 (R u71 Z2000 71) 101),(R u57 Z2925 57)⟩,⟨⟨Z496,Z3950,Z496,Z496⟩,(R u121 Z1274 121),(R u124 Z2259 124),(R u128 Z3239 128)⟩,⟨⟨(R Z702 u94 94),Z4042,(R Z702 u94 94),(R Z702 u94 94)⟩,(R Z1525 u26 26),Z2401,Z3458⟩,⟨⟨Z883,Z4119,Z883,Z883⟩,Z1735,(R u37 Z2703 37),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3674,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z919,Z4128,Z919,Z919⟩,Z1765,Z2722⟩,⟨⟨(R u71 Z320 71),Z3874,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1118,(R u56 Z2028 56),(R u121 Z2935 121)⟩,⟨⟨Z509,Z3955,Z509,Z509⟩,(R u90 Z1317 90),Z2276,Z3263⟩,⟨⟨(R u7 Z714 7),Z4049,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1556,Z2409,Z3477⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3724,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z964,Z4148,Z964,Z964⟩,(R Z1843 u44 44),(R u56 Z2766 56)⟩,⟨⟨(R u7 Z344 7),Z3898,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1167 71),(R u121 Z2106 121),(R u121 Z3041 121)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z3974,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1372,Z2329,Z3327⟩,⟨⟨Z761,(R Z4067 u100 100),Z761,Z761⟩,Z1581,(R u128 Z2464 128),Z3525⟩⟩,⟨⟨⟨Z157,Z3775,Z157,Z157⟩,(R (R Z1019 u82 82) u116 116),(R u101 Z1899 101),(R Z2801 u120 120)⟩,⟨⟨(R u65 Z427 65),Z3918,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1196,Z2152,(R u121 Z3136 121)⟩,⟨⟨Z605,Z3993,Z605,Z605⟩,(R u90 Z1434 90),Z2351,Z3382⟩,⟨⟨Z782,Z4086,Z782,Z782⟩,Z1614,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3596⟩⟩,⟨⟨⟨Z266,Z3826,Z266,Z266⟩,Z1054,(R u101 Z1938 101),(R u56 Z2862 56)⟩,⟨⟨(R u90 Z469 90),Z3938,(R u90 Z469 90),(R u90 Z469 90)⟩,(R Z1233 u120 120),(R (R Z2195 u44 44) u59 59),(R u128 Z3186 128)⟩,⟨⟨Z664,Z4012,Z664,Z664⟩,(R Z1498 u94 94),Z2376,Z3433⟩,⟨⟨(R u1 Z827 1),(R Z4106 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,(R u101 (R u65 Z1703 65) 101),(R u56 Z2648 56),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3696,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,Z4132,Z926,Z926⟩,Z1791,(R u101 Z2740 101)⟩,⟨⟨(R u71 Z328 71),Z3878,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1127 u82 82) u94 94),Z2033,(R u121 Z2941 121)⟩,⟨⟨Z525,Z3961,Z525,Z525⟩,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R u37 Z2296 37),(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨(R u7 Z722 7),(R Z4053 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1560,Z2424,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3750,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,Z4156,Z973,Z973⟩,(R u37 Z1879 37),Z2770⟩,⟨⟨(R u71 Z368 71),Z3902,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1174 71),Z2122,(R u124 (R (R Z3102 u116 116) u122 122) 124)⟩,⟨⟨Z573,Z3980,Z573,Z573⟩,Z1390,Z2335,Z3333⟩,⟨⟨Z769,Z4071,Z769,Z769⟩,Z1590,(R u57 Z2497 57),Z3531⟩⟩,⟨⟨⟨Z161,Z3782,Z161,Z161⟩,Z1023,(R u37 Z1906 37),(R u56 Z2807 56)⟩,⟨⟨Z436,Z3922,Z436,Z436⟩,(R u56 Z1200 56),Z2161,(R u121 Z3143 121)⟩,⟨⟨(R Z623 u5 5),Z4000,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u124 Z1438 124),Z2359,Z3388⟩,⟨⟨Z796,Z4090,Z796,Z796⟩,(R Z1630 u64 64),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3602⟩⟩,⟨⟨⟨Z287,Z3830,Z287,Z287⟩,(R Z1075 u69 69),(R u37 (R u7 Z1962 7) 37),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u90 Z478 90),Z3943,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u57 Z1251 57),Z2219,Z3211⟩,⟨⟨Z678,Z4035,Z678,Z678⟩,Z1508,Z2382,Z3439⟩,⟨⟨(R u65 Z851 65),(R Z4112 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1726,(R u56 Z2654 56),Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3712,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z940,Z4138,Z940,Z940⟩,Z1819,(R u56 Z2754 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3882,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1141 7),(R u57 Z2070 57),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z540,Z3966,Z540,Z540⟩,Z1355,(R u101 Z2310 101),Z3317⟩,⟨⟨(R u71 Z742 71),Z4057,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1565,Z2439,Z3509⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3757,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z991 u28 28),Z4167,(R Z991 u28 28),(R Z991 u28 28)⟩,(R u37 (R Z1888 u5 5) 37),Z2784⟩,⟨⟨(R u1 Z398 1),Z3908,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1184,(R (R Z2138 u44 44) u58 58),(R u57 Z3111 57)⟩,⟨⟨Z593,Z3985,Z593,Z593⟩,(R u90 Z1422 90),Z2342,Z3339⟩,⟨⟨Z773,Z4077,Z773,Z773⟩,Z1595,Z2541,Z3574⟩⟩,⟨⟨⟨Z184,Z3787,Z184,Z184⟩,Z1032,(R u37 Z1911 37),(R u56 Z2813 56)⟩,⟨⟨Z447,Z3926,Z447,Z447⟩,Z1209,(R Z2168 u122 122),Z3155⟩,⟨⟨Z632,Z4004,Z632,Z632⟩,Z1468,Z2366,Z3397⟩,⟨⟨Z808,Z4094,Z808,Z808⟩,(R Z1653 u94 94),(R Z2618 u59 59),Z3614⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3835,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1094,(R u101 (R u71 Z1988 71) 101),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R Z488 u66 66),Z3947,(R Z488 u66 66),(R Z488 u66 66)⟩,(R u121 (R u90 Z1268 90) 121),Z2250,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z689,Z4039,Z689,Z689⟩,Z1515,Z2389,Z3449⟩,⟨⟨Z876,Z4116,Z876,Z876⟩,Z1730,Z2663,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3718,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z948,Z4142,Z948,Z948⟩,(R Z1839 u44 44),Z2760⟩,⟨⟨(R u7 Z339 7),Z3886,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1148 7),(R u121 Z2093 121),(R u121 Z3037 121)⟩,⟨⟨Z546,Z3970,Z546,Z546⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2317 101),Z3322⟩,⟨⟨(R u71 Z749 71),Z4063,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1571,(R (R Z2458 u44 44) u64 64),Z3515⟩⟩,⟨⟨⟨Z141,Z3761,Z141,Z141⟩,(R Z996 u28 28),(R u101 Z1892 101),Z2797⟩,⟨⟨(R u65 Z418 65),Z3913,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u56 Z1191 56),(R (R Z2143 u44 44) u58 58),(R u57 Z3118 57)⟩,⟨⟨Z597,Z3989,Z597,Z597⟩,(R u124 Z1429 124),Z2346,Z3372⟩,⟨⟨Z777,Z4082,Z777,Z777⟩,Z1603,(R Z2563 u58 58),Z3579⟩⟩,⟨⟨⟨Z259,Z3801,Z259,Z259⟩,(R Z1049 u5 5),Z1931,Z2824⟩,⟨⟨Z458,Z3930,Z458,Z458⟩,Z1220,(R (R Z2191 u44 44) u59 59),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z651 u69 69),Z4008,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1494 u94 94),Z2371,Z3413⟩,⟨⟨(R u1 Z817 1),Z4102,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2643 u113 113) u116 116),Z3618⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3861,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1100,Z2011,(R u57 Z2926 57)⟩,⟨⟨Z497,Z3951,Z497,Z497⟩,(R u121 Z1276 121),(R u124 Z2261 124),(R u128 Z3240 128)⟩,⟨⟨(R Z703 u94 94),Z4043,(R Z703 u94 94),(R Z703 u94 94)⟩,(R Z1526 u26 26),Z2404,Z3469⟩,⟨⟨(R Z885 u26 26),Z4120,(R Z885 u26 26),(R Z885 u26 26)⟩,Z1737,(R u37 Z2710 37),Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3689,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z921,Z4129,Z921,Z921⟩,Z1773,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z321 71),Z3875,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1123 u82 82) u94 94),Z2029,(R u121 Z2937 121)⟩,⟨⟨Z512,Z3958,Z512,Z512⟩,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R u37 Z2278 37),(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨(R u7 Z716 7),Z4050,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1557,Z2414,Z3491⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z968,Z4151,Z968,Z968⟩,(R Z1844 u44 44),(R u56 Z2767 56)⟩,⟨⟨Z360,Z3899,Z360,Z360⟩,(R u71 Z1169 71),(R u121 Z2109 121),(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z3975,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1385,Z2330,Z3328⟩,⟨⟨Z764,Z4068,Z764,Z764⟩,Z1582,Z2483,Z3527⟩⟩,⟨⟨⟨Z158,Z3776,Z158,Z158⟩,(R (R Z1020 u82 82) u116 116),(R u101 Z1901 101),(R Z2803 u120 120)⟩,⟨⟨(R u65 Z428 65),Z3919,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u56 Z1197 56),Z2154,(R u121 Z3137 121)⟩,⟨⟨Z609,Z3994,Z609,Z609⟩,(R u124 (R u90 Z1435 90) 124),Z2353,Z3384⟩,⟨⟨Z788,Z4087,Z788,Z788⟩,(R Z1627 u28 28),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3598⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3827,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1056,(R u101 Z1939 101),(R u56 Z2866 56)⟩,⟨⟨(R u90 Z472 90),Z3939,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1235,Z2205,(R u128 Z3187 128)⟩,⟨⟨Z670,Z4015,Z670,Z670⟩,Z1502,Z2378,Z3434⟩,⟨⟨(R u1 Z830 1),(R Z4107 u100 100),(R u1 Z830 1),(R u1 Z830 1)⟩,Z1712,Z2650,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,Z4133,Z932,Z932⟩,(R Z1813 u100 100),(R u101 Z2746 101)⟩,⟨⟨(R u71 Z330 71),Z3879,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1128 u82 82) u94 94),(R (R Z2060 u100 100) u120 120),(R u121 Z2944 121)⟩,⟨⟨Z529,Z3963,Z529,Z529⟩,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z2299,(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨(R u7 Z723 7),Z4054,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1562,Z2432,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3752,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z974,Z4157,Z974,Z974⟩,(R u37 Z1880 37),Z2771⟩,⟨⟨Z387,Z3905,Z387,Z387⟩,(R u71 Z1175 71),Z2124,Z3105⟩,⟨⟨Z574,Z3982,Z574,Z574⟩,Z1391,Z2339,Z3335⟩,⟨⟨Z770,Z4072,Z770,Z770⟩,Z1591,(R u57 Z2499 57),Z3534⟩⟩,⟨⟨⟨Z162,Z3783,Z162,Z162⟩,Z1025,(R u37 Z1907 37),(R u56 Z2808 56)⟩,⟨⟨Z440,Z3923,Z440,Z440⟩,(R u56 Z1201 56),(R Z2164 u122 122),(R u121 Z3144 121)⟩,⟨⟨Z628,Z4001,Z628,Z628⟩,(R u124 Z1439 124),Z2361,Z3390⟩,⟨⟨Z799,Z4091,Z799,Z799⟩,(R (R Z1631 u28 28) u64 64),Z2594,Z3604⟩⟩,⟨⟨⟨Z293,Z3831,Z293,Z293⟩,Z1076,(R u37 (R u7 Z1971 7) 37),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z479,Z3944,Z479,Z479⟩,(R u57 Z1253 57),Z2220,Z3225⟩,⟨⟨Z679,Z4036,Z679,Z679⟩,Z1509,Z2383,Z3443⟩,⟨⟨(R (R Z859 u82 82) u113 113),(R Z4113 u100 100),(R (R Z859 u82 82) u113 113),(R (R Z859 u82 82) u113 113)⟩,Z1727,Z2657,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3713,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,Z4139,Z943,Z943⟩,Z1824,(R u56 Z2755 56)⟩,⟨⟨Z334,Z3883,Z334,Z334⟩,(R u7 Z1143 7),(R u57 Z2074 57),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z541,Z3967,Z541,Z541⟩,Z1358,(R u101 Z2311 101),Z3318⟩,⟨⟨(R u71 Z745 71),Z4058,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1566,Z2444,Z3510⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3758,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z992 u28 28),(R u101 Z1889 101),Z2786⟩,⟨⟨(R u1 Z405 1),Z3909,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u56 Z1186 56),(R (R Z2140 u44 44) u58 58),(R u57 Z3112 57)⟩,⟨⟨Z594,Z3986,Z594,Z594⟩,(R u90 Z1423 90),Z2343,Z3351⟩,⟨⟨Z774,Z4078,Z774,Z774⟩,Z1597,Z2551,Z3575⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3789,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,Z1038,(R u37 Z1912 37),(R u56 Z2815 56)⟩,⟨⟨Z451,Z3927,Z451,Z451⟩,Z1210,(R Z2169 u122 122),Z3158⟩,⟨⟨Z635,(R Z4005 u100 100),Z635,Z635⟩,Z1469,Z2368,Z3401⟩,⟨⟨Z809,Z4099,Z809,Z809⟩,Z1659,(R Z2619 u59 59),Z3615⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3839,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1095,(R u101 (R u71 Z1997 71) 101),(R u57 Z2923 57)⟩,⟨⟨Z493,(R Z3948 u100 100),Z493,Z493⟩,(R u121 (R u90 Z1270 90) 121),(R u124 Z2252 124),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z696,Z4040,Z696,Z696⟩,Z1516,Z2392,Z3452⟩,⟨⟨Z877,Z4117,Z877,Z877⟩,Z1732,(R u56 Z2666 56),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3719,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z952,Z4145,Z952,Z952⟩,(R Z1840 u44 44),Z2762⟩,⟨⟨(R u7 Z340 7),Z3895,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1149 7),(R u121 Z2096 121),(R u121 Z3038 121)⟩,⟨⟨Z547,Z3971,Z547,Z547⟩,(R (R Z1365 u28 28) u59 59),(R u101 Z2320 101),Z3323⟩,⟨⟨Z754,Z4064,Z754,Z754⟩,Z1572,(R Z2459 u64 64),Z3517⟩⟩,⟨⟨⟨Z152,Z3762,Z152,Z152⟩,Z1002,(R u101 Z1895 101),Z2798⟩,⟨⟨(R u65 Z421 65),Z3914,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1193,Z2145,(R u57 Z3123 57)⟩,⟨⟨Z598,Z3990,Z598,Z598⟩,(R u90 Z1431 90),Z2347,Z3373⟩,⟨⟨Z778,Z4083,Z778,Z778⟩,Z1604,(R Z2565 u58 58),Z3589⟩⟩,⟨⟨⟨Z261,Z3803,Z261,Z261⟩,Z1050,(R u101 Z1934 101),Z2832⟩,⟨⟨(R Z461 u26 26),Z3935,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1222,(R Z2192 u44 44),(R Z3182 u64 64)⟩,⟨⟨Z652,Z4009,Z652,Z652⟩,(R Z1495 u94 94),Z2372,Z3424⟩,⟨⟨(R u1 Z819 1),(R Z4103 u100 100),(R u1 Z819 1),(R u1 Z819 1)⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2644 u113 113) u116 116),Z3619⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3866,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1102,Z2022,(R u57 Z2927 57)⟩,⟨⟨Z499,Z3952,Z499,Z499⟩,(R u121 Z1277 121),(R u124 Z2265 124),(R u128 Z3241 128)⟩,⟨⟨(R Z704 u94 94),Z4044,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1553,Z2406,Z3471⟩,⟨⟨(R Z888 u26 26),Z4121,(R Z888 u26 26),(R Z888 u26 26)⟩,Z1755,(R u37 Z2712 37),Z3665⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
