import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2373421 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2064579) (lf 57349) (lf 57349)) (lf 3422871587) (lf 876611) (lf 141304359002337)) (node (lf 112710479126669) (lf 130303739076749) (lf 51132995624981) (lf 3342661)) (node (lf 47830836387863) (lf 32988906012692) (lf 105785658228184424664121374) (lf 15033491552)) (node (lf 10537353356) (lf 12953575583) (lf 69826572574767) (lf 11543371820))) (node (node (node (lf 872488965) (lf 15034081376) (lf 872488965) (lf 872488965)) (lf 99517413499043) (lf 7315529805) (lf 3326211)) (node (lf 1695919) (lf 12819243183) (lf 531472590289027094) (lf 3277149)) (node (lf 7895918115861830975622) (lf 531454995955236886) (lf 53332622934096) (lf 10201137176)) (node (lf 12819095707) (lf 35738289143840) (lf 974947) (lf 116560312827956))) (node (node (node (lf 882795696314450053) (lf 14362280022) (lf 882795696314450053) (lf 882795696314450053)) (lf 819750800901554310) (lf 778319) (lf 3195157)) (node (lf 14026940553) (lf 62126769446957) (lf 123709622509781) (lf 3342703)) (node (lf 972865490711134344) (lf 101717040857240) (lf 15839297700) (lf 13087506460)) (node (lf 53328528777233) (lf 680003) (lf 8523800663) (lf 12214730806))) (node (node (lf 40133852274697) (lf 15772000427) (lf 101553901283135817486237712) (lf 3195179)) (node (lf 29139004497941) (lf 3557187603) (lf 51133398294557) (lf 12214919222)) (node (lf 18143888236565) (lf 1423172670715166748) (lf 16040943787) (lf 589864)) (node (lf 106113677893785) (lf 1630279) (lf 17181941996) (lf 589891)))) (node (node (node (node (lf 9518817198302440767492) (lf 1695816) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11476967587) (lf 1679555) (lf 141304291885280)) (node (lf 918828891648401540) (lf 1062944631225090188) (lf 46734747664404) (lf 3162443)) (node (lf 47832447049751) (lf 101167217918116) (lf 140202833862871) (lf 2064391)) (node (lf 4228128799) (lf 140200686117047) (lf 17114718443) (lf 123156845821996))) (node (node (node (lf 1409392645) (lf 2064463) (lf 1409392645) (lf 1409392645)) (lf 12148121765) (lf 7315628109) (lf 3227913)) (node (lf 5435957261) (lf 16040452267) (lf 122610110881943) (lf 3244383)) (node (lf 18143619768341) (lf 135802505339063) (lf 141302345490649) (lf 117657945423896)) (node (lf 14966841503) (lf 141300197744817) (lf 1007667) (lf 12080578612))) (node (node (node (lf 319495) (lf 15033368672) (lf 319495) (lf 319495)) (lf 216195324652584968) (lf 1827023) (lf 3227927)) (node (lf 5570207763) (lf 62125695639569) (lf 123159866687700) (lf 3342715)) (node (lf 1269787) (lf 12013887643) (lf 135255903748262) (lf 117658213859356)) (node (lf 53330676293657) (lf 1728707) (lf 17114783959) (lf 12885450816))) (node (node (lf 79791760533807327459983364) (lf 1053937981860438178) (lf 6107603027) (lf 3309873)) (node (lf 46732801155093) (lf 1482931) (lf 51132995575837) (lf 1105987)) (node (lf 33537319477269) (lf 35738356211759) (lf 62129722466349) (lf 14362001448)) (node (lf 123708011454621) (lf 44535120453701) (lf 69826975096895) (lf 1695939)))) (node (node (node (node (lf 1597573) (lf 983112) (lf 1597573) (lf 1597573)) (lf 1351717) (lf 1925327) (lf 3162371)) (node (lf 1187975) (lf 4228259887) (lf 14497259730) (lf 3342667)) (node (lf 87421443301523) (lf 12349513892) (lf 8265145767599913156766) (lf 85772107743256)) (node (lf 4228112407) (lf 17114325167) (lf 1144045712696787118) (lf 139649520484396))) (node (node (node (lf 4630814725) (lf 117661971955796) (lf 4630814725) (lf 4630814725)) (lf 1368103) (lf 14027432077) (lf 3244301)) (node (lf 3288604689) (lf 1450033) (lf 118211661586583) (lf 3309923)) (node (lf 17593863946260) (lf 9076626847213796245654) (lf 1153045214564909216) (lf 16912678936)) (node (lf 53328528793629) (lf 869299194036617376) (lf 2023635) (lf 12214362166))) (node (node (node (lf 1368199) (lf 2064496) (lf 1368199) (lf 1368199)) (lf 26391030824968) (lf 62127843418185) (lf 3244315)) (node (lf 14161240211) (lf 91882494649641645491191824) (lf 6376104027) (lf 10470088732)) (node (lf 10537361555) (lf 11946770586) (lf 8255283307) (lf 16912711708)) (node (lf 87046201075363972919820304) (lf 46734143692805) (lf 16577650871) (lf 13893107776))) (node (node (lf 1155085) (lf 2213825486369090469900) (lf 14430150867) (lf 3309885)) (node (lf 46732801122309) (lf 12282388643) (lf 53332690034775) (lf 1695751)) (node (lf 2213753419977885646860) (lf 69823350956063) (lf 139104127639725) (lf 2064424)) (node (lf 123708011454609) (lf 43985364631620) (lf 572024230804963390) (lf 14362894422)))) (node (node (node (node (lf 1597587) (lf 14228774996) (lf 1597587) (lf 1597587)) (lf 29140078370853) (lf 1053962173398220994) (lf 3252619)) (node (lf 1302663) (lf 7449468967) (lf 1761367) (lf 3342673)) (node (lf 118209782161559) (lf 34638307581975) (lf 53332690051153) (lf 100065759117336)) (node (lf 10805829787) (lf 35738356260913) (lf 62129789829168) (lf 13087703092))) (node (node (node (lf 13221568645) (lf 16913170516) (lf 13221568645) (lf 13221568645)) (lf 10846892702916925472774) (lf 1062963875027648652) (lf 3260687)) (node (lf 10805715085) (lf 62126769446959) (lf 9076798002144061571222) (lf 3211631)) (node (lf 119307817394327) (lf 101717107974297) (lf 1941701) (lf 98966515908636)) (node (lf 18143888220177) (lf 1153027619828400288) (lf 2023543) (lf 13893025846))) (node (node (node (lf 22541666164741) (lf 17047715966) (lf 22541666164741) (lf 22541666164741)) (lf 1342130966160039970) (lf 53331750363153) (lf 3277089)) (node (lf 29139004465171) (lf 105564995960976) (lf 14698569883) (lf 11543830572)) (node (lf 14698143899) (lf 35738221912093) (lf 7449960491) (lf 12214255656)) (node (lf 106113677910169) (lf 117111747289221) (lf 17181941996) (lf 12885819456))) (node (node (lf 9887797121270329483268) (lf 3984766962290204639244) (lf 14430134419) (lf 3350935)) (node (lf 1237015) (lf 1482805) (lf 69825498701855) (lf 14228185172)) (node (lf 88521223397517) (lf 11732696719620923834398) (lf 139104127393965) (lf 105564659515436)) (node (lf 1335331) (lf 630851) (lf 1153061708850118878) (lf 1597552))))) (node (node (node (node (node (lf 286725) (lf 17046683715) (lf 286725) (lf 286725)) (lf 6644097059) (lf 876635) (lf 141304359002305)) (node (lf 95118293049477) (lf 792728653582860428) (lf 51132995510293) (lf 3211591)) (node (lf 47832447000599) (lf 29140413874196) (lf 105785658223678075989245982) (lf 917511)) (node (lf 10738704524) (lf 17114341567) (lf 69826438324271) (lf 13892943916))) (node (node (node (lf 1409359877) (lf 917583) (lf 1409359877) (lf 1409359877)) (lf 11611185315) (lf 6241755205) (lf 3350935)) (node (lf 927837191354318982) (lf 16040468655) (lf 531476438915268630) (lf 3342685)) (node (lf 7896026205551489900678) (lf 531458844581478422) (lf 53332622934048) (lf 10201194520)) (node (lf 14966579355) (lf 35738289045536) (lf 974931) (lf 117659824472116))) (node (node (node (lf 1105927) (lf 16913186902) (lf 1105927) (lf 1105927)) (lf 26940786663461) (lf 909391) (lf 3227925)) (node (lf 14027202705) (lf 62125695672337) (lf 119311441764505) (lf 3252619)) (node (lf 972878685320454294) (lf 105565532897432) (lf 2023663) (lf 10469572636)) (node (lf 53330676293661) (lf 811075) (lf 8523800631) (lf 12214796342))) (node (node (lf 40134926016521) (lf 11745452195) (lf 114912791199888) (lf 3244331)) (node (lf 46731190542357) (lf 3691405347) (lf 53332555767885) (lf 12885426183)) (node (lf 51129505521691) (lf 1423171020843745308) (lf 130857723322538) (lf 647208)) (node (lf 123705863938201) (lf 12027628456416746422278) (lf 2089087) (lf 1597512)))) (node (node (node (node (lf 1106053) (lf 14227767368) (lf 1106053) (lf 1106053)) (lf 12013838499) (lf 1794253) (lf 141304291885248)) (node (lf 253969) (lf 1062946280693858444) (lf 414377900465750036) (lf 3195211)) (node (lf 84022336846697872777953286) (lf 12349513906) (lf 140202833862815) (lf 2064519)) (node (lf 6375612447) (lf 12819292335) (lf 16040943791) (lf 11543642156))) (node (node (node (lf 2483134469) (lf 2064591) (lf 2483134469) (lf 2483134469)) (lf 11611185285) (lf 6241755149) (lf 3326217)) (node (lf 2214731785) (lf 12819226791) (lf 119311441649815) (lf 3277151)) (node (lf 13745439023113) (lf 7010591510958326464662) (lf 141302345490593) (lf 123155503644696)) (node (lf 1318945) (lf 106115288670369) (lf 811091) (lf 16912908340))) (node (node (node (lf 581639) (lf 16913268832) (lf 581639) (lf 581639)) (lf 26391030841380) (lf 1958095) (lf 3277079)) (node (lf 3025491222364862709779) (lf 62126769446929) (lf 123159866687640) (lf 10200743943)) (node (lf 1270064574955216914) (lf 12752142506) (lf 1925227) (lf 123155772080156)) (node (lf 53330676293649) (lf 1613893) (lf 17114783927) (lf 13087801408))) (node (node (lf 79791760605864921497911300) (lf 1417261) (lf 5704933395) (lf 3195197)) (node (lf 29139004465157) (lf 12148170915) (lf 12839366271999406604316) (lf 1597575)) (node (lf 51129505521685) (lf 35738356211743) (lf 1639370194860736556) (lf 15033172008)) (node (lf 106113677861009) (lf 40136939708425) (lf 69826438225983) (lf 14227767363)))) (node (node (node (node (lf 1204359) (lf 2064456) (lf 1204359) (lf 1204359)) (lf 24741763391523) (lf 1794243) (lf 3187075)) (node (lf 1302673) (lf 7449485359) (lf 118761551708356) (lf 3178833)) (node (lf 100615582834835) (lf 1499191) (lf 9371954918371161129118) (lf 10200875032)) (node (lf 6375596055) (lf 17114325151) (lf 62129856716849) (lf 100067638165556))) (node (node (node (lf 2508919334607006007301) (lf 123159530176596) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 25841275035683) (lf 15906480325) (lf 3162383)) (node (lf 5436088337) (lf 35737416622125) (lf 122609976533143) (lf 3178861)) (node (lf 13745371906056) (lf 9076653869361651826838) (lf 9445746397715736690848) (lf 139648178307096)) (node (lf 35736342749209) (lf 1153027620231119024) (lf 2023603) (lf 13087719478))) (node (node (node (lf 1630343) (lf 17046683760) (lf 1630343) (lf 1630343)) (lf 1400875) (lf 62128917192781) (lf 3178785)) (node (lf 945853788618670227) (lf 106114751783085) (lf 8255168603) (lf 327687)) (node (lf 120407060603027) (lf 104465551409306) (lf 7315742763) (lf 139648446742556)) (node (lf 88521357631641) (lf 11953832472922519257092) (lf 8523833451) (lf 116561118134336))) (node (node (lf 24740957888517) (lf 3984766962290204688420) (lf 14698586323) (lf 3326269)) (node (lf 83418980732527781374738436) (lf 12282388627) (lf 69825498701915) (lf 1105999)) (node (lf 3394345040695296950284) (lf 69823216672815) (lf 16980484301) (lf 17046683688)) (node (lf 8264866511433774596240) (lf 40136872591368) (lf 572024230268092478) (lf 15033172035)))) (node (node (node (node (lf 1597603) (lf 14362001487) (lf 1597603) (lf 1597603)) (lf 24741763391493) (lf 1679437) (lf 3260675)) (node (lf 1433735) (lf 7449600047) (lf 47834326425623) (lf 3178845)) (node (lf 118209782145171) (lf 279253416822489110) (lf 53332690051105) (lf 105563317338136)) (node (lf 10805829783) (lf 35738356260897) (lf 62129789599792) (lf 12080185396))) (node (node (node (lf 11074117765) (lf 139652204838996) (lf 11074117765) (lf 11074117765)) (lf 10846928735012479320070) (lf 1695823) (lf 3293455)) (node (lf 11879456909) (lf 35737416605737) (lf 9076770979996205891734) (lf 3244399)) (node (lf 119309428007063) (lf 106115288719513) (lf 1941669) (lf 100066027552796)) (node (lf 35736342732825) (lf 1597507) (lf 8523817079) (lf 116560447045686))) (node (node (lf 40133852209157) (lf 11745468587) (lf 62127843385361) (lf 3211559)) (node (lf 46731190509587) (lf 1466419) (lf 122060489244826) (lf 12080021511)) (node (lf 14698111123) (lf 33538661785629) (lf 4501501009324950700074) (lf 12885426216)) (node (lf 123705863954585) (lf 13758931077) (lf 17181941996) (lf 12885884992))) (node (node (lf 86321394720901) (lf 97318390292621) (lf 14698569875) (lf 3178821)) (node (lf 30238247673875) (lf 29140480991253) (lf 69825364451415) (lf 14362001415)) (node (lf 87971467575436) (lf 11732696719070564040734) (lf 1135037413930401964) (lf 11543273516)) (node (lf 2617548835) (lf 745549) (lf 1153061708850118846) (lf 983107))))) (node (node (node (node (node (lf 286739) (lf 17047249022) (lf 286739) (lf 286739)) (lf 3615787041520735256611) (lf 12175328519692063703106) (lf 141304358772929)) (node (lf 112710479093893) (lf 1062946280693907620) (lf 50583239802948) (lf 3227975)) (node (lf 30238650327059) (lf 32988905898004) (lf 123710025195735) (lf 1106032)) (node (lf 1302559) (lf 106115691372719) (lf 13503521126143666798638) (lf 116559775957036))) (node (node (node (lf 2483101701) (lf 1695856) (lf 2483101701) (lf 2483101701)) (lf 12148056227) (lf 7315497029) (lf 3178761)) (node (lf 1187857) (lf 11745452199) (lf 122610110882003) (lf 3162463)) (node (lf 7896026205551422750854) (lf 105015777091751) (lf 53332622835744) (lf 13892780056)) (node (lf 12819095703) (lf 35738154827808) (lf 974899) (lf 123157382692916))) (node (node (node (lf 73735) (lf 139652339056726) (lf 73735) (lf 73735)) (lf 26940786663433) (lf 1712335) (lf 3277077)) (node (lf 1204243) (lf 35737416572945) (lf 123709622509721) (lf 3187075)) (node (lf 972878684850667656) (lf 105565532881048) (lf 1958055) (lf 13892812828)) (node (lf 35736342700049) (lf 1614019) (lf 7986667575) (lf 16912924726))) (node (node (lf 40134926082057) (lf 15772016811) (lf 1728595) (lf 3309867)) (node (lf 29138736029701) (lf 3691405331) (lf 53332555767837) (lf 12886007872)) (node (lf 51131384569883) (lf 11658630518499183001628) (lf 1941613) (lf 1695784)) (node (lf 106113677893777) (lf 12027664488512300269574) (lf 69827243663423) (lf 1695811)))) (node (node (node (node (lf 1204357) (lf 14362001480) (lf 1204357) (lf 1204357)) (lf 11476983971) (lf 1925325) (lf 141304291655872)) (node (lf 385041) (lf 1433647) (lf 50583239688212) (lf 3244363)) (node (lf 84023517438318590189256710) (lf 101167217918116) (lf 140202699612375) (lf 17046683655)) (node (lf 2080595991) (lf 12819292319) (lf 140203773485231) (lf 11543707692))) (node (node (node (lf 2483200005) (lf 17046683727) (lf 2483200005) (lf 2483200005)) (lf 12148056197) (lf 7315496973) (lf 3178765)) (node (lf 3288473609) (lf 16040583343) (lf 122609976631495) (lf 3318163)) (node (lf 18143619768329) (lf 9076653869361651925158) (lf 141302345441441) (lf 10201464856)) (node (lf 18144022470681) (lf 141300197695665) (lf 679987) (lf 139650057355316))) (node (node (node (lf 1122439) (lf 139653010145376) (lf 1122439) (lf 1122439)) (lf 22542538801160) (lf 1712209) (lf 3326231)) (node (lf 10403111059) (lf 91880723694654925561987088) (lf 123159866671256) (lf 10201653272)) (node (lf 87421711769747) (lf 12752142490) (lf 7449976939) (lf 10469900316)) (node (lf 87045020344130017658339344) (lf 46734412161093) (lf 2023639) (lf 12885491776))) (node (node (lf 84122371432581) (lf 59927477755949) (lf 6107619411) (lf 3244349)) (node (lf 46731190509573) (lf 12148170899) (lf 12839352759550854397980) (lf 589831)) (node (lf 51131384602653) (lf 69823350956087) (lf 16980484331) (lf 917544)) (node (lf 123705863905425) (lf 44535120453641) (lf 572024230805094494) (lf 14228676692)))) (node (node (node (node (lf 1335431) (lf 17046683720) (lf 1335431) (lf 1335431)) (lf 29139809902627) (lf 1925315) (lf 3195139)) (node (lf 1433745) (lf 4228243499) (lf 14295908548) (lf 3211601)) (node (lf 118207768879251) (lf 34638307680295) (lf 9371950412022486253726) (lf 94568200896536)) (node (lf 6375858207) (lf 9371810785588483047582) (lf 62129722499121) (lf 105565196386356))) (node (node (node (lf 9463472261) (lf 14227996756) (lf 9463472261) (lf 9463472261)) (lf 30239321546787) (lf 13758931085) (lf 3211535)) (node (lf 5436219409) (lf 35737416622121) (lf 9076798002144061571270) (lf 3195245)) (node (lf 17593863946248) (lf 9076653868811560468630) (lf 1153045214162190496) (lf 10469310492)) (node (lf 53328528793625) (lf 1153027620231119008) (lf 1728691) (lf 12214403126))) (node (node (node (lf 1122313) (lf 2064504) (lf 1122313) (lf 1122313)) (lf 1342097980676988962) (lf 53331750395921) (lf 3211553)) (node (lf 29138736029715) (lf 106114751766673) (lf 4501428942933745877018) (lf 1105960)) (node (lf 14698127515) (lf 35738221977645) (lf 7449960547) (lf 11543085096)) (node (lf 106113677910173) (lf 11953868503918561476612) (lf 8523833435) (lf 117660629778496))) (node (node (lf 42334217805837) (lf 3984766962290204688396) (lf 14295916691) (lf 3244351)) (node (lf 83418980840614172431630340) (lf 1466531) (lf 69825498701911) (lf 1695879)) (node (lf 3394471143134332141588) (lf 69823216672799) (lf 16980484269) (lf 98967589650476)) (node (lf 8265006124671624773776) (lf 43985364631560) (lf 572022031244836926) (lf 15033983072)))) (node (node (node (node (lf 873787397950718084) (lf 14362992726) (lf 873787397950718084) (lf 873787397950718084)) (lf 29139809902597) (lf 5436448837) (lf 3285391)) (node (lf 1433759) (lf 11879702699) (lf 531476438915366982) (lf 3195229)) (node (lf 118209782210711) (lf 531458844581576742) (lf 53332689952801) (lf 10201096216)) (node (lf 12819112095) (lf 35738356162593) (lf 62129655382064) (lf 12080242740))) (node (node (node (lf 13221601413) (lf 123159664394326) (lf 13221601413) (lf 13221601413)) (lf 12282290339) (lf 663631) (lf 3326223)) (node (lf 14026940557) (lf 62125695672361) (lf 9076798002144061472918) (lf 3285391)) (node (lf 119309428072601) (lf 106115288703129) (lf 1613989) (lf 105563585773596)) (node (lf 53328528777241) (lf 565315) (lf 8121147479) (lf 117659958689846))) (node (node (lf 40134925950981) (lf 11611234467) (lf 62128917192721) (lf 3227943)) (node (lf 46732801122323) (lf 3691421747) (lf 53332555817045) (lf 12080701492)) (node (lf 981871590655615122) (lf 1423172670715232300) (lf 16040960235) (lf 548904)) (node (lf 123708011454623) (lf 14295801989) (lf 2097405) (lf 16913006656))) (node (node (lf 95117487743109) (lf 130303739125925) (lf 8043744303020015894674) (lf 3195205)) (node (lf 47830433718291) (lf 33538661720085) (lf 69825364418591) (lf 14362402902)) (node (lf 10738704538) (lf 12953575607) (lf 1957999) (lf 13087637548)) (node (lf 6644080675) (lf 876621) (lf 1153061708849987774) (lf 1597560))))) (node (node (node (node (node (lf 548883) (lf 647240) (lf 548883) (lf 548883)) (lf 11208532131) (lf 1695949) (lf 141304224555201)) (node (lf 112711552966797) (lf 1062946280693907596) (lf 50583239802900) (lf 3342663)) (node (lf 47832446984211) (lf 101716973740197) (lf 140202833862875) (lf 1106040)) (node (lf 2214846487) (lf 106115691372703) (lf 13503584176538449985582) (lf 117659287601196))) (node (node (node (lf 4630585349) (lf 1695864) (lf 4630585349) (lf 4630585349)) (lf 99517413499013) (lf 5167947789) (lf 3211529)) (node (lf 2214731789) (lf 12819226795) (lf 119311441748167) (lf 3211615)) (node (lf 1253401) (lf 105015777091735) (lf 53332488618016) (lf 116558433779736)) (node (lf 14966579351) (lf 141300197744825) (lf 1007699) (lf 12080513076))) (node (node (node (lf 188423) (lf 15033303136) (lf 188423) (lf 188423)) (lf 26940786647049) (lf 1695943) (lf 3211543)) (node (lf 1543675923) (lf 62126769446953) (lf 123709622493337) (lf 3219847)) (node (lf 972878685320454280) (lf 12819259547) (lf 16040648871) (lf 116558702215196)) (node (lf 53328528744465) (lf 1630403) (lf 2089207) (lf 139650191573046))) (node (node (lf 79790579942186610048679940) (lf 15771984035) (lf 5839167571) (lf 3178801)) (node (lf 46730922074117) (lf 12282405043) (lf 53332555702301) (lf 1597447)) (node (lf 18143888187405) (lf 1564735) (lf 62129722712109) (lf 14227767336)) (node (lf 123705863938193) (lf 963883583311200390) (lf 69826975227967) (lf 1597519)))) (node (node (node (node (lf 1335429) (lf 15033172040) (lf 1335429) (lf 1335429)) (lf 801734203301724323) (lf 1794255) (lf 141304157438144)) (node (lf 9961593105864873607174) (lf 3288719399) (lf 118761551708356) (lf 3260747)) (node (lf 84023517546408279781031942) (lf 12148162724) (lf 122610245099679) (lf 17046757502)) (node (lf 6375596059) (lf 17114325175) (lf 17114718383) (lf 16912842796))) (node (node (node (lf 4630683653) (lf 17047347326) (lf 4630683653) (lf 4630683653)) (lf 810742502000967812) (lf 14027432133) (lf 3195149)) (node (lf 5435957257) (lf 8781505959783715651750) (lf 122609976631447) (lf 3342687)) (node (lf 18143619751945) (lf 9076653869361651925142) (lf 1013431976446263456) (lf 10201530392)) (node (lf 35736342749213) (lf 141300197695649) (lf 549504032302579762) (lf 105565330604086))) (node (node (node (lf 1237127) (lf 983152) (lf 1237127) (lf 1237127)) (lf 26391030841352) (lf 53331750395977) (lf 3195163)) (node (lf 12013723795) (lf 91882494582086001678942224) (lf 1794139) (lf 10469212167)) (node (lf 10671595675) (lf 12752076954) (lf 7315742819) (lf 10469965852)) (node (lf 87046200935750735069642768) (lf 42336097181701) (lf 2023607) (lf 12885549120))) (node (node (lf 79174032212100) (lf 59927477723173) (lf 5839151123) (lf 3277117)) (node (lf 46732801187861) (lf 1499315) (lf 1826911) (lf 1105992)) (node (lf 51131384569877) (lf 69823350956079) (lf 15906726061) (lf 983080)) (node (lf 123708011454617) (lf 44535120437257) (lf 572024230805094462) (lf 14362001475)))) (node (node (node (node (lf 1335443) (lf 14227767375) (lf 1335443) (lf 1335443)) (lf 29140078338083) (lf 1925339) (lf 3227907)) (node (lf 1695889) (lf 4228243495) (lf 14497259716) (lf 3244369)) (node (lf 100615985504407) (lf 34638307680279) (lf 1843297) (lf 98966247473176)) (node (lf 3468267126628559306774) (lf 1581121) (lf 62129789829200) (lf 12080144436))) (node (node (node (lf 11074084997) (lf 14228062292) (lf 11074084997) (lf 11074084997)) (lf 30239724216359) (lf 15906480269) (lf 3244303)) (node (lf 9731940489) (lf 62125695688745) (lf 8191327264458147414166) (lf 3244397)) (node (lf 17593863929864) (lf 106115288719541) (lf 1594332548849745954) (lf 94568469331996)) (node (lf 53330676293663) (lf 1153027620231053472) (lf 16510501042) (lf 12214460470))) (node (node (node (lf 22541129293829) (lf 17046683768) (lf 22541129293829) (lf 22541129293829)) (lf 1342130966160048171) (lf 62128917192777) (lf 3244321)) (node (lf 46730922074131) (lf 97318457409680) (lf 14967070875) (lf 11543085063)) (node (lf 10671579283) (lf 35738221977629) (lf 8255299691) (lf 12080021544)) (node (lf 123705863954589) (lf 14295867589) (lf 1702429936633856090) (lf 123158187999296))) (node (node (lf 9887797112474236461060) (lf 3984766960640735870988) (lf 14698602707) (lf 3277119)) (node (lf 83418980840616371454885892) (lf 1466515) (lf 53332690001951) (lf 14227767303)) (node (lf 3394471141484863324172) (lf 11732417495893667069982) (lf 15906480301) (lf 100067101294636)) (node (lf 8265006124671624741008) (lf 43985364615176) (lf 141304358887615) (lf 917571)))) (node (node (node (node (lf 1089541) (lf 15033172047) (lf 1089541) (lf 1089541)) (lf 29140078338053) (lf 6241787981) (lf 3293443)) (node (lf 1695903) (lf 11879702695) (lf 531476438915366934) (lf 3244381)) (node (lf 6715326495144419672198) (lf 531458844581576726) (lf 53332555735073) (lf 13087473688)) (node (lf 10671579287) (lf 35738289143856) (lf 1007735) (lf 13893009460))) (node (node (node (lf 13221798021) (lf 14362214486) (lf 13221798021) (lf 13221798021)) (lf 12282355879) (lf 647239) (lf 3178773)) (node (lf 10805715081) (lf 35737416605713) (lf 9076798001593970114710) (lf 3309935)) (node (lf 828750302635278472) (lf 105565532897460) (lf 15906414757) (lf 10469531676)) (node (lf 35736342732817) (lf 581699) (lf 8121147447) (lf 123157516910646))) (node (node (lf 22541666230281) (lf 129204227498147) (lf 101553310987325458780586000) (lf 3309863)) (node (lf 15944596496389) (lf 3557187619) (lf 53332555816989) (lf 12214255623)) (node (lf 1286173) (lf 1423172670715232284) (lf 15906726059) (lf 1597480)) (node (lf 88521223381137) (lf 954875284410613892) (lf 2072812) (lf 139650862661696))) (node (node (lf 95118293082253) (lf 130303739125901) (lf 1744981) (lf 3227973)) (node (lf 30238650343447) (lf 32988906012708) (lf 105784551419033653416149022) (lf 15033171975)) (node (lf 87971467575436) (lf 12953575599) (lf 69826572574827) (lf 11543314476)) (node (lf 2886000675) (lf 745539) (lf 1148553160883421374) (lf 2064451))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc7a42dc2c1073d 0xdac42ec49f0b5a 0x7242fc10909ee 0x75c0514415882a) (w 0x1b1433341d783ce 0x1b0c34648618c66 0x218e00484050c2e 0x185a432c2dd0601)) (q (w 0x18d230bc0090c32 0x2404786150d8e 0x219e23d85b68c33 0xbfa434c1c90741) (w 0x188c31e486b8432 0x18f63438623811e 0x1ac31986c50c49 0x7b4051486d811e))) (q (q (w 0x21be23884b483db 0xaec438c1bb0749 0x67c066811e90e7 0x21de2e685b690eb) (w 0x21e627281c30a45 0x12ea43dc2ed0615 0x1b1c345487d88e2 0x23c202863510ff)) (q (w 0x220e0d1815c9103 0x34a442c6010fad 0x2064051488788ea 0x1fb400e48898df2) (w 0x198636386608fdb 0x193a445c5750bb5 0x1394246464f8d8e 0x223e2e484b8911b)))) (q (q (q (w 0x1242448c4670911 0xbac184489388e6 0x225e1c2832a912b 0xcca44cc19d0145) (w 0x225c1c283338b66 0xe061c080a2912f 0x226e1c485cb0bf5 0x17fa44ec2dd0605)) (q (w 0x15942ec45478a8e 0x2286110830e913f 0x1e3a451c2a70145 0xdf419748a586aa) (w 0x22a630085dc914f 0x9c413c855304b1 0x154e1c7832e84f3 0xd341a8819d1145))) (q (q (w 0x22ae27a85f09147 0x5021c0c37f0701 0x11c424848ad83c6 0x22c612e8350915f) (w 0x22ce28485c90bf9 0xe4c05148b58c02 0xe2c1a548b78722 0x22ee34584049173)) (q (w 0x176a443c151110d 0x96c45c48bd8c06 0x53c1c6834c9173 0x230645c80a3117f) (w 0x1f5a461c2dd0eb1 0x17c2462c1e103c6 0x17ca463c5a50b52 0x12222cfc5f50b3e))))) (q (q (q (q (w 0xfc22f9c3010b5a 0x127a2fac3f3015e 0x135c28948c988ce 0x2ac1d148cb8346) (w 0xaa41a548cd815a 0x233e2ae8591055a 0x23461a684d70bfd 0xb2c469c45d0b39)) (q (w 0x235e363861491ab 0x184e30986890809 0x28a344c36d073d 0x11cc24a48d9822e) (w 0x23761eb848e91b7 0x3cc30886c50c7d 0x1af433b463f8012 0x23c1bd86778c72))) (q (q (w 0x2386174830891bf 0x238e177837d0699 0xc82472c0e90609 0xfd2473c0470092) (w 0x76c0f648e988ae 0x7b6130828883b7 0x4ca475c3e10a91 0x21c14548ed80ca)) (q (w 0x101430e868e91df 0x1a3e10d82508c3b 0x1782478c3d70a81 0x10d42a048f38af2) (w 0x23de15883b091eb 0x122247cc0e90605 0x21c0c148fb81d2 0x23fe032813691fb)))) (q (q (q (w 0x7240984901837a 0x241602a82509207 0x4c2483c2310495 0x1a3420249098a36) (w 0x242e2df87c68d1b 0x2402486c4570a4d 0xaec1d2490f81c6 0x244e114830e9223)) (q (w 0xe9248ac467090d 0x1b1431949178386 0xa2248cc08f0d26 0x18d4047491b810e) (w 0x247616083a48c6b 0x23a48fc1bd0a4d 0xb36166886190c2 0x248616a82d30145))) (q (q (w 0x248e08185c5063d 0x121a492c4ef097d 0x24a618189278b5a 0xfda495c5650a81) (w 0x24be032892d88ae 0x24c607f80fb0c31 0x4da499c5a7090d 0x16d4249493581d2)) (q (w 0xaac44c4937861a 0xfd244cc331065e 0xb74190493988b2 0x24f62b285de9277) (w 0xc3a49fc2310669 0x1a44202494185d2 0x250e07081368d23 0x125424b84710995)))))) (q (q (q (q (q (w 0x249e4938300928b 0x11dc289494781de 0x16da4a4c4bb097a 0x1b0c314494b8b8e) (w 0x253607d81328c53 0x19fa4a7c1030265 0x1844004467f8d86 0x77c0c146118d8a)) (q (w 0x13c424e495180fe 0x1584134495388da 0x255e07c84b892ab 0x16724acc5a50601) (w 0x119c250495b88ae 0xc0410c88c292bb 0xb7443548c3860a 0xe1c1c280a292bf))) (q (q (w 0xe1e2338484870b 0x1ef24b0c07f02f5 0x242a4b1c5bd0b7e 0x1af431c490b8b76) (w 0x19de33b808e8c73 0x1540a0437986f2 0x12dc2d884bc92cb 0x18cc3628652896f)) (q (w 0x73604781cd097b 0x17344b3c57d0a91 0x25ae2e6854892d3 0x25b637e84ef096d) (w 0x25be29083e90939 0x165a25ec4bd011d 0xa224b8c5ff0afa 0x8c44b549738ade)))) (q (q (q (w 0x13f427d888092eb 0x25e62e684b892ef 0xd2a4bdc5c70bf9 0x15742af85fb0b66) (w 0x25fe077886492fb 0xc024c0c0e91251 0x9841a5498381d2 0x17fa4c3c2ef130b)) (q (w 0x4640a049898b12 0x13c028832a9317 0x13409f498d85de 0x172c19a498f809e) (w 0x264602780510e1e 0x264e17785cf065d 0x26562e8811d065d 0x161434586c70d71))) (q (q (w 0x97c107468b880a 0x265e12e834a84bf 0xd324ccc2310641 0x96c16c499b82a2) (w 0x151e2a3833485b3 0x267605180bb0305 0xc72460c2ef1181 0x13bc2ff499f85ba)) (q (w 0x268e1e185ae9343 0x224d2c5cf0b6d 0x21fc35346158c2a 0x19dc1bb4405880a) (w 0x17b42cc81950592 0xdde2f78599056e 0xb8416f821d0c2d 0x1a9e2e585fe8cef))))) (q (q (q (q (w 0x21fe00488d70c8d 0x127a31cc639011d 0x21d246bc4670206 0x11244654875809e) (w 0xaa615489549197 0x14421f3c3c707cd 0x112428a45118892 0x164622585908a2b)) (q (w 0x144a23ec3c908f9 0x14412045138892 0x48e02781228483 0x49208fc04f023d) (w 0x13c0904125809e 0x118e22284628243 0xf7a037c04d00dd 0xe3c35343df878a))) (q (q (w 0x436023810c92ab 0x117a087c047021d 0x12c1f1445f887a 0xf9602583e487c7) (w 0x1a2033c04500cd 0x1140354069808a 0xf561de83d480d7 0x13fa280c4410a01)) (q (w 0x110428144ff8882 0x161e22185868a07 0xf4a2c2c4430b09 0x10f423043d3877a) (w 0xf0e1e1853688c3 0x42a11cc0490471 0x12411d410b808e 0x14de17588a08477)))) (q (q (q (w 0x7b2450c2ef1171 0x11443641ed8ae2 0x22e622588ce90db 0x217a345c4430d15) (w 0x11c498485f8b8a 0x18863108008919f 0x2230dc61b0011 0x18dc04740098c3e)) (q (w 0x18ce319808e8c3f 0xf0a047c63b011d 0x1b242eb43c38d62 0x18de36286a48baf) (w 0x18ba319c6c50c65 0x1b1c320462f8d8e 0x1906363866a8c77 0x1a72335c6c70cf9))) (q (q (w 0x1b1c35a467d8d8e 0x185636386148d3b 0x1a12352c6c71175 0x1b0c32146858d86) (w 0x192636186488c87 0x186a32ec6c30cb9 0x1ab4004461b8d7a 0x23e356808e8013)) (q (w 0x1932315c6790c55 0x19e4339464d8cf2 0x188633c86208ce7 0x721e2c3c50039) (w 0xf2400e44098812 0xeee1dd801c8793 0x721e3c3c70039 0x1b9c00e44138826))))))) (q (q (q (q (q (q (w 0x1ab63f3801c8cf3 0x72358c7e90039 0x1df400e46b58fc6 0x1b0e3af801c8d7b) (w 0x72362c8050039 0x1fc400e46c78e82 0x1b9e3cc801c8d93 0x723a0c7cb0039)) (q (w 0x1ff400e475f8f66 0x1c7e38f801c8efb 0x723ccc8010039 0x1fe400e47b38fea) (w 0x6600c8418803b 0x1062008c0110831 0x1bac20c401b8036 0xf8e1df83e28833))) (q (q (w 0xf8a1f2c3bf07c9 0x10fc1f243e3887e 0x1ac637a86b087cb 0xeea1f3c44707cd) (w 0x14c1e343bb8dd2 0x19e60218678878f 0x1062356c6f30d59 0x1bbc35a44198dea)) (q (w 0x1af636c86bc8d6b 0x1b12361c6d50d85 0x1b4436346c58e1e 0x1b2637e86c88d8f) (w 0x1b9a368c6f90fd9 0x1b943a046e78dba 0x1be6370875e8dd7 0x1c7a3a0c7070ef9)))) (q (q (q (w 0x1c2c3cc471f8d9a 0x1df638087b28ebf 0x235a00ec7050039 0x1ac405147998b8a) (w 0x12523d9c25b04ba 0x16d417a87cb878a 0x1f9e00c86d08fc7 0xc7a3f4c15b0825)) (q (w 0x16d424a47ed85ba 0x1fd617a83508fe3 0xe04051814f069d 0x4440ab80d28ff3) (w 0x1fe2088c2f708ea 0xd2a3fec2d305aa 0xd32400c2ef071e 0x10cc24a47e98fd2))) (q (q (w 0xb7c1708616900b 0x235e0aa88e29177 0x24c617b82f50825 0x624cdc2f71335) (w 0x264a4d3c2f7130a 0xcec1d88921022e 0x1ab430c49a986fa 0x188c35749ab8776)) (q (w 0x207c37f8618935b 0x33409249af8fe6 0x1d7430c49b1833e 0x18f41f249b38ec6) (w 0x84c126463d887e 0x8d446749b5846a 0x6c00c8740936f 0x26ee27785229373))))) (q (q (q (q (w 0xca4dbc237136d 0x1cc1e8805d0436 0x6c3f349bd81da 0x26fe03288e88fcf) (w 0x270600d80190d8d 0x149a4e1c5650b39 0x115c47f83f70906 0x6c35e49c580ca)) (q (w 0x114c44049c78032 0x272e175875e9393 0x273604786bf0b09 0x1baa4e7c2370639) (w 0x274600d80190022 0x6c00c80110dcd 0x2756235848693a7 0x9424e3c011138d))) (q (q (w 0x71c09b49d780ca 0x1c40c149d980be 0x26e600889b893b7 0x180c2ee49dd8ae6) (w 0x187c34283e293bf 0x22ae2e088aa93c3 0x1a424f1c57f0d49 0xc224f2c4dd09c6)) (q (w 0x139424349e785ce 0x7241d149e981c6 0x4400c86f893d7 0x1d2a4f6c7b90036) (w 0x274a4f7c1c90376 0x274e2b9856d0f3e 0x27c61b783710c3d 0x275a4f9c4f9021d)))) (q (q (q (w 0x11409949f58432 0x444e049f7808e 0x27463e889d09383 0x27e611880f90669) (w 0x23924fdc4e1090d 0x443f349fd8432 0x27fe12982748fcf 0x2102500c56d0bbd)) (q (w 0x8a41844a038b82 0x281e16383a4940b 0x282623484dd090d 0x282e29285930b3d) (w 0xe92506c65d0475 0x28461638a0f8392 0x4400d80190d85 0x285611383109427))) (q (q (w 0x284a50bc23112cd 0x145c2664a138eca 0x166422989e29433 0xf044d149e38b3a) (w 0x110c22085ec9347 0x287611d824e9437 0x17c20e8c4bd03a1 0xf4a50fc1890316)) (q (w 0x11ac24384890846 0x18cc31a867b0c2a 0x11ac43f810e9443 0x145c306487f88ce) (w 0x121a512c5e31447 0x4c2513c46909a2 0xe8a514c1b30326 0x177a515c2c5038a)))))) (q (q (q (q (q (w 0x28be3c88a2d8aea 0x214a518ca2d0ef1 0x28d63ec8a338c06 0x28de1e083bd0911) (w 0x121a51cca2709fd 0x181c4234a3b82da 0x121c21184ea947b 0x1aac27f84671122)) (q (w 0x289c31986390d36 0x187435084ea8d37 0x121c21184889123 0x114c2718520947f) (w 0x20b430187ce9483 0x16401882509487 0x291e49e8598948b 0x115c12782990b35))) (q (q (w 0x1492524c2b700ca 0x16da525c43d0882 0x7245254a4d8792 0x294616383a2949f) (w 0x4da529c5750f15 0x10742464a5580b2 0x110c2cd4a57883e 0x18044234a59887a)) (q (w 0x1f7a52ec85314b7 0x181c4264885910a 0x71409b4a5f8c06 0xc44173834294c3) (w 0xcdc1854a63861e 0x60a533c2e714cb 0x11409a4a698502 0x13742914a6b808e)))) (q (q (q (w 0x29be032824c94db 0x1f32538c12f04a1 0x941274a7393ae 0x28fc4484a758496) (w 0x289e51384871123 0x16744f1845d0c69 0x29de2ba854093c7 0x27c2530c05f14c1)) (q (w 0xd9c49f4a798c2e 0xb8410e8a78927f 0x6440984a7985be 0xdd41b9863494f7) (w 0xaf4163877894fb 0x2a062df879294ff 0x2322541c2b1076d 0x6400e4a858b7a))) (q (q (w 0x2a1e412801b0022 0x15e45434a898ae6 0x17c0dc81369517 0x1f9e40c87e6951b) (w 0x6c00880190ebd 0x246422f4a8f9056 0x27e64fc824e9233 0x93a548c2bb0f1d)) (q (w 0x1da549c25103f6 0x10b61398271085a 0x187a4fcc9f90269 0x1944094a95838a) (w 0xc744db831e952f 0x84c11a824a9533 0x1a3e02c868e9537 0x1b0a54ec4770b6d))))) (q (q (q (q (w 0xe244594a9f844a 0x10f422185969543 0x2a96349845e9547 0xf4a473c8e70dbd) (w 0xef42424a45948a 0x4ac1264aa78782 0x2aa62bf85ee8257 0x2aae15b8237049d)) (q (w 0x2ab60da80ff0269 0x2abe16281c50749 0x18522c1c5830bdd 0x8b41884ab1842a) (w 0x2ad622b87209567 0xe7a55bc0830305 0x16ba55cc2b506de 0x8ea55dc46b05ca))) (q (q (w 0x12455ec08f0cbe 0x92c118832c957f 0x23b40c388fe9583 0x2b1601e83de9587) (w 0x2b1e14c82930495 0x2b260c381930a45 0x16da565c3430621 0x16ba566c47b05da)) (q (w 0xb1c4384acf8aaa 0x2b4e11686bc95a3 0xc4417682eb0452 0xf344404ad58616) (w 0x17b256bc48d1412 0x17ea56cc5c109ea 0xb9430a4adb8b1a 0x3f430c4add85c6)))) (q (q (q (w 0x99c10740fd8202 0x11b423788628203 0xb9c19c833095bf 0xcbc11f88d895c3) (w 0x236619d8385065a 0x4da571c5a90bdd 0x492572c05901be 0x1a143464ae7819e)) (q (w 0x229e17788a695d3 0xc7a575c3ed0b35 0x9a2576c2dd06da 0xbd44cb4aef841a) (w 0x2bc64cd875f132f 0xe82577c2a515dd 0xf12579c36b036e 0x14fc2ef4af587ba))) (q (q (w 0xbac57a4af7892a 0x2bd6186893705da 0x4c257cc2c713ad 0xaf44eb4afb837a) (w 0x2bfe2d38ad895fb 0x1a02580c4570b35 0x3844804b038c42 0x2c1e2d6849e960b)) (q (w 0x2722584c1031246 0x17542f649c988ba 0x124c01c81449617 0x2c362ea88808073) (w 0xe8a587c471091d 0x1272588c36f0572 0x174c5864b1388ce 0x16d40d48994961b)))))))) (q (q (q (q (q (q (q (w 0x6a625b84bb1292 0x148258ac21904a1 0x22044f189c90852 0x72c2c0857f0baa) (w 0xe8c2cf88ab036e 0x27242e985ee962f 0x14742cd4b198b26 0x2c7622b85249637)) (q (w 0x173c58fc23d0669 0x2a4c5064b2185e2 0x31c0854a0d849e 0x2c961088af89647) (w 0xc024acc0e912b1 0x220233bc3050cee 0x237a593c5810afe 0xe941cf82970366))) (q (q (w 0xc02594c24f155e 0x187c30a88bb01aa 0x13c44404b2b8c6a 0x1540a344f189ee) (w 0x4960d38124965b 0x2cbe16281cb0749 0x1852598cadd0641 0x4cc599c0d701ce)) (q (w 0x2cde2d684a0966b 0x47a59ccadd0c69 0x8d430c4b3b834e 0xb744914b3d846e) (w 0x2bc0558524967f 0x2d0e01383d49683 0x2d160f281d50145 0x237a5a3c0d90601)))) (q (q (q (w 0x13944a340ad815a 0x23625a4c357128f 0x13cc29048d98b9e 0x5bc2934b4b89be) (w 0x130c43e4b4d82d2 0x14825a7c1190ba2 0x13cc2914b5188ae 0x3bc48a44df89be)) (q (w 0x2d5616e82fe96a7 0x1ddc5abc2190eb1 0x2d6e19e830a96b3 0x89444a4b5d85da) (w 0x23d621b88f4912b 0x83a45ec5751179 0x2772155c2a70556 0x9024eec8270ada))) (q (q (w 0xdb42f84b5f8b9e 0xccc1954b618b76 0xcce163839e8657 0xd323a2c7451381) (w 0xd5c3ee49c185d2 0x3bc070872696c7 0x2d9e17883c696cb 0x2da6178823d0661)) (q (w 0x12425b5c5070bf9 0x67c0904b6d8982 0x2dc60e488fe96df 0x156e4e485930ab5) (w 0x2dce1e083bd0915 0x2dd622584490bf1 0x2dba5bbc2a704d1 0x85c30b4b6f819a))))) (q (q (q (q (w 0x13c028833096f3 0x2df603d817a96f7 0x12725bfc8cb097d 0x2e0627a88ab0b4e) (w 0x6025c1c45907ed 0x11642924b8582a2 0xf9e02983e6970f 0x2dba5c4c56d0bb5)) (q (w 0xbbc1964b8b8ba2 0x15d41454b8d86fa 0x6a423884cc971f 0x2ddc1a84b91897e) (w 0x5c00684170fd2 0x9a20adc15b05ee 0xdfc1a887e98412 0x2e4e2b885e096ef))) (q (q (w 0x2e5641b84711081 0x156a217c42f08c5 0x64362455b8b2a 0x1ba2cac82f0036) (w 0x1be0a18145017e 0xc0417f80eb1561 0x2e5e22b83f0817f 0x2ce25ccc26106a1)) (q (w 0x21625cdc05f00b2 0x2e7e1aa8b9d945e 0x165641780110b29 0x2e8601e803b0a81) (w 0x271a4dcc8271371 0x297c44249c78f06 0x297e2b68a88910b 0x2a2e3c585711515)))) (q (q (q (w 0x40231ec04b0c79 0xbdc3f1410185ea 0x22665bd88988fc7 0x21fa4d9c6d31365) (w 0xf0456f487f808e 0x19e633c89aa95bf 0x3f24bbc44112ed 0x171458440fd808e)) (q (w 0x2c260248b3c9357 0x13c242ec5c510b9 0x10f44e444f18882 0x2c9e2218b269393) (w 0x2e6a59ec5c11701 0xd5c48b4b81808a 0x289e2208a26922f 0x2b5a34dc4410d35))) (q (q (w 0x10f42ad4ad796e6 0x288651b8a208ab7 0x2c5a1bbca1b06ed 0x11c45b64b1789ea) (w 0x56e009815a96db 0x289a43fc3c110fd 0x10f458c4a27946e 0x2dce0aa84da9633)) (q (w 0x2bb25cdc1550301 0x12f40e74aed8b86 0x2e8e0c38237097b 0x14245d2c4c50a61) (w 0x2ea63158686974f 0x2eae10e82150c2d 0x60a5d6c0650269 0x2ec60f28baf80f6)))))) (q (q (q (q (q (w 0xd325d9c55f0695 0x17c09a4bb582aa 0x17b25dcc1c7176f 0xc3a5ddc5f10536) (w 0x5540bf4bbd844a 0x2f061ee87f0977f 0x8ea1bfc37f069d 0x2f1630a8bc38cb6)) (q (w 0x2f1e2ef857313d9 0x35c4ea4bc99402 0x2f3607484869797 0x22c60aa89311161) (w 0xc2a075c0eb1175 0x2e40444bcf85d2 0x24e25e8c17d0302 0x15dc00d493980c6))) (q (q (w 0xab4140856297a7 0x68446083950556 0x6c1c088b70fea 0x22c417a808700fe) (w 0xaae12e8015001e 0x2f4a3fac1c90e61 0x1fd41d14bd38ade 0x1dac16388468feb)) (q (w 0x88c2bb88f097ab 0x1e9c163875691e3 0x2f66163885097af 0x2f6e1118bd30511) (w 0x9745ed82ab132d 0x3e00a800f1162 0x1852155c6131549 0x60a458caa701ba)))) (q (q (q (w 0x61c4404aa5918a 0xc8c2d2831a97b7 0xc8e0d583a28637 0x2dd25eec4570b2d) (w 0x3ec1904b758b8e 0xd9c2ff40fb85ca 0x2f86063832097bf 0xc725f1c5d110dd)) (q (w 0x2f96223844b12ea 0x34a5f3c1cb0c45 0xc9e0a8899b064e 0x12dc07c89750635) (w 0x111c224844b098a 0x2fae114894097d3 0x111c22484c117c5 0xe543f4834a97c7))) (q (q (w 0x1044185830f0672 0x1fa617480a1013e 0x2fb61348209061d 0x1e0c1aa87e90f3d) (w 0xce418547e98fa2 0xc125f8c2e717df 0x112c5ef4bf38432 0xce41864bdf8892)) (q (w 0x6f44a14bf585ce 0x18542c08bc29287 0x2fe6106824097ef 0xb9c17582410a91) (w 0x16cc22380a10896 0x2ff60e48b1c97f7 0x2ffe11885c70a91 0x3006223844b063a))))) (q (q (q (q (w 0x300e16e88270b7e 0x300c5efc5c717bd 0x2f9458b881c9807 0x10ec601882f06da) (w 0xb7416387e50de2 0x300e41388250b7e 0x265c4cd8ab70d61 0xd5c0d587830e8a)) (q (w 0x1a241ca83a306aa 0x104420385e306da 0xe5c20780a1013e 0x1ac64128313058e) (w 0x1ac4417860116e9 0x1ac64158c031042 0x1ac43cf82db061d 0x8445ff824a96eb))) (q (q (w 0xb1c223844b16ea 0x209c2df8c01104a 0x2c941844b7597be 0xd0c16d8809164b) (w 0x20945f48be50e4a 0x209c2df8313072e 0x14ee29d85de97bf 0x2d8454285d517b5)) (q (w 0x11442c0857f12ee 0x10ec2ce85990166 0x209416387e50de2 0x2074404893d104e) (w 0x209416383a317be 0x2fec184481d86da 0x14bc26383430a76 0xe8c0d5881d1032)))) (q (q (q (w 0xb1c1cb84450892 0x11161b68313104a 0x111440ec60d0bb9 0x1ac43cf8b75105e) (w 0x4c2222c3971056 0xe5c40e46b181d2 0x27ac1b386a7104f 0xb1c224844b0e4a)) (q (w 0x1a9a4bbc8251042 0x209c353c4490896 0x374180482786ce 0x2f6e306888a96eb) (w 0x112422589550fd2 0x209c1cf8977072e 0x28ea413c825058e 0x28b43f4497782d2))) (q (q (w 0x20941638397073e 0x28ee225844912aa 0x93c54985811579 0x20242b280650b32) (w 0x2094378843b0bbe 0x29440d981c517bf 0x25544178a3b0e4a 0x209416384490896)) (q (w 0x112641584450f72 0x2fc075c0eb0609 0x264c19c879f1756 0x57c0ae80c5019a) (w 0x18e431a8659039e 0x1bc421d809f13e2 0xdc41b783670fca 0x152205fc725081e))))))) (q (q (q (q (q (q (w 0x2ac12782310b9e 0x111c22583a5017e 0x209c28b8825058e 0x1a9c41782ef069a) (w 0x2adc3d940bf86ce 0x27c04b81e31336 0xce44c940978dea 0x5741ab80cd0f3e)) (q (w 0x101c3f480970e8a 0xe5c207809f0822 0xbbc1a5834d0d4e 0xd9c4138725017e) (w 0xb1c5578bde812f 0xd9c353882f06e2 0x27e41287b9012e 0x4c45f180e91031))) (q (q (w 0xd144c980f916de 0x2fe093839705f2 0x2fc3cf8a2d17d9 0xd2c04b809f0736) (w 0x11241b382ef069a 0x104422287b9104e 0x60a04bc82b0142 0x2e2c195409f83c2)) (q (w 0xd6c43540a1865a 0x11743128068817f 0x1674128861108ae 0x177441540cd9536) (w 0x5bc0b48522880f 0x104649e859c881f 0x209415e880908ae 0x1f4420386071042)))) (q (q (q (w 0x1e0a04bc82b012e 0x25e4158097145a 0x2d6a203c6070bb9 0x2ddc1a6443b85d2) (w 0x111e1d388e0888b 0x16ba224cb090641 0xeb456a43c38786 0x196604181808897)) (q (w 0x1d9230cc1fb0c31 0x130c57a4097812e 0x1bc631086868d4f 0x72c37ac2cb0749) (w 0x1d96057859a8e4b 0xcc23c1c35510b5 0x11e4193479f85de 0xb1c2dd884e864f))) (q (q (w 0x148c20f85248f67 0x1ee62ba8786883f 0x21423e8ca2d0f09 0x17a41d147e594a6) (w 0x16ec427881117fa 0x2b422f4c7b30392 0x28b43c647b386ae 0x2564404c3550fd3)) (q (w 0x16da410c5bb1033 0x2db441b482585e6 0x16ec42488411042 0x16ec42a85e90b82) (w 0x1d0400589208bd3 0x2672410c097001e 0x9a45c680150756 0x266c0a7882115de))))) (q (q (q (q (w 0xbbc1a5829d11c6 0x1d3a14ec09706fa 0x168c2dc829d13d2 0x1f0c2f487db106e) (w 0xc0a14ec5c30b76 0x20863c683ab8432 0x16941be829d130e 0x170c3e185e90fb6)) (q (w 0xa762dd883701d2 0x1f6c14e84071091 0xa762dd88550bd2 0x20dc07485a50605) (w 0x23d41ef45e98b76 0x15041458827807a 0x21542f482110aea 0x3a4410829d0b76))) (q (q (w 0xa762dd85a5106e 0x16da2f4c47716e5 0x20ae2dc882185de 0x11fc5ca85c30f86) (w 0xa762dd85c1053a 0x26e4417c5050bd1 0x1d3c2ef85710af2 0x23d61aa83570f1a)) (q (w 0x1dba4acc3cb092d 0x1d4214ec5bb053a 0x22943ee499d96c6 0x2dde46584b89477) (w 0x28a0ebc09703ad 0x25c1c040a3812e 0x230604b88c08703 0x76a451c0971145)))) (q (q (q (w 0x25c4a441db812e 0x226604b88989293 0xe1245bc097116d 0x25c4d44385812e) (w 0x6e04b801a9353 0x1ff23fcc0970ff1 0x25c49047fd812e 0x269e04b89a69243)) (q (w 0x4200cc0970031 0x25c46c4011812e 0x2d1604b8b4491b3 0x3a0d4c0970351) (w 0x25c5e9400f812e 0x25e04b8b909717 0x2e4629384d10a05 0x1ee259dcb3b0969))) (q (q (w 0xb045074b958432 0x81e1038240941f 0x1dfa5e9c1951639 0x12ea5efc8131116) (w 0x214a5f1c04f00a6 0x3e40d483e1137e 0x16e440a8065026a 0x215c2de88451216)) (q (w 0xa743ef884d0392 0x133c0c285128353 0x193429184ed021e 0x1a0c34384ef0cfa) (w 0x113c1f083e5012e 0x25141e583f707e6 0x38406a80f908fe 0x13340328b71026a)))))) (q (q (q (q (q (w 0x21340e481a9102a 0x1f7c48581270b72 0x215c2de88450b7e 0x2e7c1804097853a) (w 0x61614e80e90b4a 0x215c2de8b6d1089 0x20ea04bc29d012e 0x1f7c3b98097030a)) (q (w 0x49c17c8345053a 0x2024508884e812f 0x2dc20c2c7db1092 0xb1c4eb83a505fa) (w 0x6a60e4880d107e 0x28b42b2895b0efd 0xe941aa864d8bbe 0x25125f2c1c9058e))) (q (q (w 0xbcc00e894587ba 0x16fc5f287c105e2 0x6a423885b7024e 0x2f960c285bd0b72) (w 0x1ebc5f4c4711041 0x16e45f28bed8faa 0x2f960c285bf0b7a 0xbc417989450ef9)) (q (w 0x1efc41e84710b6e 0x16fc2de85b917ca 0x1d620c2c127030a 0x1da423885bf1056) (w 0x614415c76f0b7a 0x25161088540830b 0x1f125f2c18510a9 0x18f41f94bfb9042)))) (q (q (q (w 0x6a42388bfa97fb 0x2fb42df85bd0b72 0x6a62df85bd0b72 0x2fb63df8be91079) (w 0x16f40c285b90352 0x4d20c2cbe50b7e 0xbbc1c7832f01f2 0x16e43e2881300ca)) (q (w 0x61441541a98b7e 0x20dc40c8854830b 0x294a40cc1850fb6 0x28b42ef877f138a) (w 0x20ae1aa81c90fa2 0x20ac50389831069 0x20ae0c281c90b4a 0x49c17c83450351))) (q (q (w 0x20ac0e48819012e 0x206651687548353 0x3a4180882b86aa 0x6a43b387710b4a) (w 0x86451841a9830a 0x1f7407485a50606 0x6140d487d30eb6 0x271651687888353)) (q (w 0x16941808a3186aa 0x1f5c425883301d2 0x1e320c2c1850352 0x16942ec857510d6) (w 0x1dbc40486010353 0x21540c280970fb6 0x20e45b6884297cb 0x2e542ec4b6d8b7a))))) (q (q (q (q (w 0x25c4548b6c972b 0x2af25b6cbe5030a 0x2af61278049052e 0x15aa5fdc60110a1) (w 0x117c275859d0806 0x19fc34a869f0d6e 0x1dda33fca450cd6 0x29163e286b7945a)) (q (w 0x93c07c82310f3e 0x28fc33f806511da 0xd545308bcd11f6 0x16e416387b30602) (w 0x3a42df85a30b4a 0x19fe1c788b28b47 0x20fc5fd85bf0f82 0x2db42d180970b7a))) (q (q (w 0xd140c2851717ca 0xfca2d1c12705f2 0xf843e6806512b2 0x14242dc84c110de) (w 0x154a3d9c5bd0faa 0x23b407c855385de 0x1f342df87af0b72 0x168c3d987d301d2)) (q (w 0x25c09382f9068a 0x19fa2d1cbe5030a 0x1d643b8867f8c02 0x25c2de87690b7e) (w 0x25e5f285a3030a 0x61642b89df10a9 0x1ece04b85a3853a 0x242c2de8be91089)))) (q (q (q (w 0x21be14e87b30b72 0x276447f81b50c79 0xfdc1e5849496db 0x2ffe032845717cb) (w 0x21be14e886f1075 0x26fa600c5730bb1 0xfda524ca4916da 0x132c032845712b2)) (q (w 0x16e45f48127101a 0x11c45ff49598b7a 0x16fc4ac89630f6a 0xbbc3e049598f66) (w 0x16e441f84710b6e 0x2db63d985bf0b7a 0x106400c801b0789 0x2db25f4c3dd07ae))) (q (q (w 0x16f42dc8bed12b2 0x20e24acc7b30b7e 0x21bc4ac809713be 0x250e54b894290df) (w 0x20542ee8a491469 0x3a42de8097072e 0x21bc14e884d0f66 0x2bf24acc29d10b2)) (q (w 0x29244284b6d8432 0x16f404b89df1026 0x25643d9886f01d2 0x1ecc4ef884a8f67) (w 0x1df23d9c959012e 0x21be00c80110036 0x86412882bd10a5 0x2054032888b0f22))))))))) (q (q (q (q (q (q (q (q (w 0x256614e88590c0e 0x4400c801b0d91 0x1f1455088429493 0x2dac2c48a489543) (w 0x16e44b183891136 0x22ca5f6c6050b7a 0x18146008bed0706 0x18142df85bd1542)) (q (w 0x1ecc04b85a312b2 0x1ece04081828b47 0x277c3b849598146 0x168c04b829d0ee6) (w 0xa761798b66812f 0xcd22d1c4790b6d 0x1502550c38f05de 0x15c44dc4b678ada))) (q (q (w 0x2ffe2c4854897db 0x17f2601c6010bf1 0x25444604c058a1a 0xd54445878c980f) (w 0x2c042f383329813 0xb1c42b88491022 0x18343b78c09109e 0xbfa2f3c8550fb6)) (q (w 0x8643f44c098b4a 0x210447a8c0b9812 0x179c42a88570b82 0x9222f3c7db0ede) (w 0x2c0247ac39f127e 0x1b40a3493f858e 0xb406e8ab0981b 0x2ac62d2830105fe)))) (q (q (q (w 0x145c30788091815 0x2152605c7db0ede 0x179c60588490c02 0x215440481a88bcf) (w 0x6a63ed85e70ede 0x1afa2f3c5170c1d 0x302e2c388098012 0xe7a607c1df0145)) (q (w 0x1c7a608c3690572 0x130c4574c138032 0x2e9e0ed8ba6982b 0x28a60bc119114d) (w 0x305a0ecc1eb03b2 0x1f0c4208c178676 0x16e442b85c30b82 0x306604b872f0352))) (q (q (w 0x306e1ee822b0a81 0x124a1efc8fd07bd 0x180c42a4c1d87ba 0xcaa0d4c1a91832) (w 0x6a42ee4c198a8a 0x21ac51741a990aa 0x1f7c2d2860b173e 0x1e4260fc1a90b76)) (q (w 0x16945cf886b1116 0x307c42c81a90b76 0x1dcc0d485bb0fbe 0x229a60fc1a90b76) (w 0x4642dc8c1f0676 0x1ccc2de88451216 0x242e0d485bb012e 0xcec0ec823f112d))))) (q (q (q (q (w 0x441ed8040912f 0x1c544c3834d02aa 0x84410c805500f6 0x92c12780a30e3e) (w 0x46c118823f047a 0x154c4c8832d132a 0x245c388838f05de 0x242c2dd85b9058e)) (q (w 0x16fc38c85bd0e52 0x1cac39681a9012e 0x22bc39443db812e 0x1c9c0d480970b7a) (w 0x18044454995812e 0x1c6c1aa87310e2a 0x2cc03183f4983f 0x1a0c32a83e5039e))) (q (q (w 0x2ac45b28c218312 0x1c841808a070666 0x16f4365871d0b4a 0xf6c28b80970352) (w 0x265460f872d08fe 0xd1438d890b07b6 0x1e1a1edc09705f2 0xd544218995945a)) (q (w 0x302410c864c983f 0x6a416385bd107a 0x6a42de8c1f1086 0x6a42de8c1f907e) (w 0x2d3c14e85b69847 0x20e214ec471183a 0x23a23e8c3550fa2 0x50414d80550c7a)))) (q (q (q (w 0x6dc0e583331602 0x20d416383a50356 0x1eec08c85bd1016 0x20cc3e881a90b7e) (w 0x1f461ed8c23115e 0x1f543d7829d0fa5 0x16fc2de85b90fa2 0x1f523e8c3db0352)) (q (w 0x23a60d485bd183e 0x19361aa82c70c99 0x193460fc7e50bbd 0x502326c3551462) (w 0x2304611c06d03be 0x28ec385838f15e2 0x464485864d133a 0x2af2578c3db11d2))) (q (q (w 0x1541998a591526 0x6ac0db81cb0282 0x307a55ec2c7140e 0x16fc2d28abd10d6) (w 0x2f0a612c1190352 0x2ac4549824f052e 0x6ac0a080550666 0x6a42df82c7140e)) (q (w 0x2f0e3f986ff108e 0x2142612c119184a 0x4640d485bf157a 0x4645788bc3184a) (w 0x1f463e888e907b6 0x2d62522c3551489 0x16fc2d282ff145a 0x1f4452287c50352)))))) (q (q (q (q (q (w 0x16723e8c1a90b7e 0x29162b2857514fe 0x1f343ec84570bbe 0x1f743e88abd8fae) (w 0x15e452447d18fa2 0x2e4c1c785e116d6 0x16f42dc89630f0e 0x76c29849638c02)) (q (w 0x17e42c7867f0dc2 0x16e41aa89630a12 0x242c30081a90b7e 0x16f45ca8c0883b7) (w 0x76c48586010352 0x2e9a0edc3db0fa2 0x142430084b700a6 0x2bc40278ba695e3))) (q (q (w 0x76c28485f90b1e 0xf6c48585b90c02 0x16f442141db8fa2 0xe3c2a34b598352) (w 0x223e44784b70b6a 0x2d645cac5090232 0x1f443e285b91216 0x6a42df83db03b6)) (q (w 0x1f545ca87ae83b7 0x16e41ed87d103b6 0x6a448585bf0b7a 0xd544b1884283b7) (w 0x30821edc1a90b7a 0xc0407783331562 0x20341ed883f140e 0x23a428b84c71062)))) (q (q (q (w 0x1f5439486fb0fde 0x242c2de80970b4a 0x25521edc1db0352 0xbbc254832d0a8a) (w 0xd1438c8553071e 0xf6c0ed809705f2 0x16e40d485bf1216 0x1f463858c068a8b)) (q (w 0x193451d899d0f8a 0x15160d485bf0a8a 0x16944358a2d0e29 0xfc2326c545012e) (w 0x150414d83cb0c7a 0x15d422b893f1063 0x20cc3c2880b0e4a 0x1a414b824e91d3))) (q (q (w 0x184430a86250c6a 0x20c24b1c6ed0fc2 0x258c22b893f148a 0x20c61638a590e4a) (w 0xf940e783cb0be9 0x15d434186550a82 0x1bfc3c4880f1562 0x3bc06e88310fe6)) (q (w 0x281c199818911d2 0x21ac18085bd012e 0xbfc10a821d0422 0x21ac60f81a90b4a) (w 0x76c2d2864d0986 0x237a2fac54507b6 0x1c24409893f0536 0x6dc0e5833314b2))))) (q (q (q (q (w 0x16fc2dd82c7140e 0x15142fa88510352 0x2af42a2c5f51096 0x1cc22a2c5450fba) (w 0x151426287190cfe 0x16fc04b81db07b6 0x304a0edc1a91216 0x76a1edc0110036)) (q (w 0x1c822a2c90b13be 0x46460c45f59602 0x25c2a287308c9b 0xa76261829c8cab) (w 0x6a42de85451085 0x15447b824e8cff 0xcac44b8231027e 0xcec4c6867f0232))) (q (q (w 0x19540ed890b0712 0x15140d485bf0f8a 0xf945d4806683b7 0x1c4a195c3f107ee) (w 0x1da22a2c1db012e 0x19560ed81a90b7a 0x14842b284ef12e1 0x8441e584830a82)) (q (w 0x3c439282ff0656 0x1d9c3b084570602 0x16942dc829d1056 0x242c3b685bd012e) (w 0x1d6c3b581a903b6 0xe3c2a2865503b6 0xe41e3429d9216 0xe608c84c3169e)))) (q (q (q (w 0x226c19d864d0ed1 0x151414e86030712 0x242c0ed81a90b7a 0x76c0d485bf0eb2) (w 0xa740ed8770853b 0xcae0a880d2853b 0x12ac1fa8055027d 0x131444744ab87c2)) (q (w 0x1c4c3b481190a12 0x6a42de80970b72 0x1d6414e81db1216 0x25e0d485bf03b6) (w 0x176a0d4ca0310ad 0x2ddc06941db9172 0xa7617984790236 0x15161aa82bb073d))) (q (q (w 0x22622d2c13d1131 0x195609e864d83be 0x173c11f838b0669 0x19fc45f80a28cff) (w 0xbbc08988869057 0x215e0a8817a9063 0x2442443c47316e5 0x5f2447c1c306ae)) (q (w 0xbbc08981510caa 0x193609c864c8cab 0x1b405b88571499 0x8fc11e838d0146) (w 0x1934198832f027e 0x46417785cf16f6 0x20aa198c47f0992 0x1936005838d975e))))))) (q (q (q (q (q (q (w 0x29da415c2ef0d86 0x193435e83df87be 0x11fc43582ff0422 0x6dc291485785de) (w 0xbbc32686e6912f 0x19e41e884849133 0x231c05881b70a36 0xcd41b3839f0742)) (q (w 0x16b452686b500a2 0x215c16f82e10c9a 0x173c4158ab91132 0xbbc193482b85de) (w 0x1936177864c864f 0x1b9c1aa8bdb0d79 0x76a326c64d1056 0x129c0edc96b0c1a))) (q (q (w 0x193411e85b71057 0x4642e782ef064e 0xcc409e847f0992 0x19360428182864f) (w 0xbbc385838d0ebd 0x11fc32a84c90232 0x22943d5438d8b9e 0xe7c54887708cab)) (q (w 0x3c59083670caa 0x11fc2648119071a 0xc9e198813d064e 0x2912198c5cf16d1) (w 0x183442985db08ae 0xc9c3b9881510b2 0xe364ed8270864f 0x25440c181390b49)))) (q (q (q (w 0x20c4007875f0106 0xbbc2e788390caa 0x23c00080f28273 0x9e433186650c86) (w 0x72c50d818300e2 0xb7c17081ab036e 0x21ac1d283050b52 0x1f443c782bb0432)) (q (w 0x57c09381391572 0x72c14b88de8003 0x24441cf824b036e 0x442c40718432) (w 0x1eac40e83270ee2 0x281c4294001903a 0x139448687a68273 0xbfa13cc79b0386))) (q (q (w 0x281c42840eb81d6 0x1dc43a883278386 0x440e87ab133a 0xf8c20e8ae88003) (w 0xe1c29085d30baa 0x169627a88ab167a 0x11c025895d0df5 0xefc59e87ee8c1b)) (q (w 0x20c621f89e08cc7 0x301a42bc4f51625 0x207442548998e02 0x22961708b469137) (w 0x187a075cbab01d5 0x27c2474c1af037e 0x23a41d283a1058a 0x6000889a91ef))))) (q (q (q (q (w 0x1f72485c90d0fb1 0x2d443ec4951903a 0x13b4201858492c7 0x2542351c6a30d82) (w 0x7045c340018002 0x2636063863e92e3 0x210a4edc4e516a5 0x8b437549e189ea)) (q (w 0x65f880009407 0x1cda501c2251405 0x20400d4a4586ae 0x16dc23b81831402) (w 0x542e8838b0146 0x19244f84081917e 0x5444b080a294ef 0xb1c58b49618026))) (q (q (w 0x107c15a868a9523 0x12c2514ab18746 0x2ac25e4abd808e 0x2ae41b8825115d3) (w 0xaec2a282191222 0x74c0bd4b1786aa 0x1fbc27a849c967b 0x9425a3c3bf0782)) (q (w 0x113c2904b4f9682 0x2d660e98c0e96a7 0x12823e5c3c90f95 0x24425b4c46f018e) (w 0x8641244b7786aa 0xd5c1d042498576 0x29b62798a6c96f7 0x2ddc47a81ab12c9)))) (q (q (q (w 0x149247ac2bb0432 0xd644884965816a 0x2e5627a849e970f 0x23da5d3c35517e5) (w 0x229407548f79572 0x23de1ab88f701d7 0x1b41e380811641 0x14c05181df0282)) (q (w 0x46414e89490cfe 0x20617788bf0ba2 0x308c051814f1679 0x1c2c59ec75f0106) (w 0xbbc33f8655001e 0x1e3c0078b3c9753 0x23d4177867f0e16 0x174408c829d1752))) (q (q (w 0x207442182ef0002 0x1e8c04087aa853b 0x16da040c001053a 0xd5447a429d88e2) (w 0x1cdc5ed87508cff 0x173c08c867f11eb 0x404087390e92 0x3e4583408185de)) (q (w 0x1e3c33fc67f10d6 0x2302583c4f50caa 0x2c1a460c639014a 0x1eac2e782ef0fa2) (w 0x1f460408001103a 0x173c47a83550cfd 0x20427a87d10e72 0x23da000c2ef0002)))))) (q (q (q (q (q (w 0x20640b86f70fd6 0x20743d58357064d 0xe1a000cbf10002 0x1dc2193c46712de) (w 0x6000867f903a 0x93a23ec4d908f9 0x64424f47d19682 0x6000895091eb)) (q (w 0x1dac37f881f162d 0x22643c44b078fae 0x49c47b874b160e 0x1dac37f87f3103e) (w 0x2fc400087a50fae 0x226629c85de8003 0x11942484b07892e 0x5160268144967b))) (q (q (w 0x2e7415d835500e1 0x1dcc416870d0626 0x1c600087df109a 0x40388bf10f59) (w 0xb7c170863e8003 0x8944cd86f880e3 0x11e41954ba9845a 0x11e45bf80d2975f)) (q (w 0xcae19586f881a7 0x1be2501ca03061d 0x8b454f4b7f845a 0x2f0e11b868a953f) (w 0x89419584790df1 0x4ec3de830f045a 0x8c4253896a8657 0x167c18e857d0b6e)))) (q (q (q (w 0x20aa604c5cd118e 0x16a418e85b70462 0x1441e4482b8b9a 0x173406984bf12d6) (w 0x34c25385b681a7 0x173441585ef0afa 0x16dc23c875e81a7 0x173460484ef01a6)) (q (w 0x207442140d38276 0xc3c116822501a6 0x2732069c0010656 0x167c2e988e70886) (w 0xcfa195cb61118e 0xcfc174800101a6 0x89452640d38002 0xdb4370830f045a))) (q (q (w 0xba45d785cd05d2 0x4ec069836d0f7a 0x1a92069c001067e 0x17542d2868309c6) (w 0x22ac21f83e30ba6 0x129e24c866310ae 0x60c2ef84370111 0x20ae24c84c88b4b)) (q (w 0x2ebc50140d381a6 0x259209dc13b05d2 0x4ec26449658162 0x34e000833f01a6) (w 0x12f209dc2e90b6d 0x5540be44bd8166 0x2d8620e8484939b 0x15143e28bdb0eed))))) (q (q (q (q (w 0x12ac4b34c098f26 0x294422b893f0356 0x6741ca44ab8b9a 0x8c42558850833b) (w 0x20743d58813133e 0x460484c901a6 0x1bc637883e28957 0x2eba255c4ab12a1)) (q (w 0x2f3c2554967822a 0x20743e244ab81a6 0x303e000836d175f 0x12aa609cbcf0f25) (w 0xbdc4b344ab981e 0x19fc255895092cf 0x30665ed87888957 0x43df836d0a8a))) (q (q (w 0x34c5e787a50fae 0x12ac42584ab0ed6 0xbac116877c81a7 0x21ec188830b0957) (w 0x309626188429843 0x8dc19581cb1561 0x8945bf432b9522 0x1754195831c9563)) (q (w 0x231c2cf88290ba6 0x198c55e885f1156 0x2154195c4f506da 0x1dc426187c5184a) (w 0x34c5bfc001103a 0x1e2a069c89b12a2 0x30961b681c314a2 0x309e02380490635)))) (q (q (q (w 0x30a60e18a511069 0x70c615ca5110a1 0x30b41b687c4985b 0x34c000881d0ea2) (w 0x2f9e0db8be6985f 0xd64618cbeb0ea9 0xdb45a487570742 0x1cd40e187670eb2)) (q (w 0x30be0698001185e 0x1f34485c4e51215 0x113c5e14c338fa6 0x2d442e985d5063a) (w 0x17c4463859f0a42 0x16742b48b26889f 0x1f243bc8a7f1602 0x1f645ed8bc38dc6))) (q (q (w 0x1ebc3e6844f09e6 0x113c28e87c90002 0x1f3461981c10362 0x1cf427287af0f92) (w 0x2eaa227c0010fa6 0x25dc4948c3388d6 0x30d6272894701de 0x1f4c39e84e512c5)) (q (w 0x24a4619848692c7 0x242c39e4c3381de 0x2f0c3ec490b8fa6 0x187c61a879517d6) (w 0x13cc48581c10a3a 0x1b8c3e487cf12c6 0xdcc1ba87d30e7a 0x1f3400087af089e)))))))) (q (q (q (q (q (q (q (w 0x34c617875b0fba 0xaec1ac839e889f 0x1efc1b68c191217 0xe8a4b1c7d70002) (w 0x212a5e1c2c5037e 0x1dac069874b12c6 0x226c4a88b7f089e 0x4604875881a7)) (q (w 0x259c558830e889f 0x113c00087bd05d2 0x258e000873b181e 0x1f02227cc0f089d) (w 0x1edc3d886df1522 0x2dfc1b38ba896ff 0x258c22782e9061e 0x113e00087590e76))) (q (q (w 0x3e40a181ab1855 0xcfc3d5836d15da 0x2074227800101a6 0x1a2a4b1c81d0ee2) (w 0xa6418e4b7f89c6 0xf2402881da9753 0xc3c112822d078e 0x17344b382e90276)) (q (w 0x3026113830e83b7 0x1d7a0edc1db12c5 0xba41878225045a 0x29d40344c0f92ce) (w 0x255c18f4c19849e 0x303a4abc2db0b6a 0x1d020edc96303b6 0xc3c3a0c225045a)))) (q (q (q (w 0x16cc4ab496385d2 0x2a445bf832692af 0x17c42ea85d3094e 0x210c4e7859f0886) (w 0xdb46138663118e 0x113c40e883913c2 0x1d420edc67f03b6 0x2eba0edc1db103a)) (q (w 0x2d2413c43278002 0x113c04087a0889f 0x2e1c612408183b6 0x244c0ed83270386) (w 0x21e4277808112ae 0x34c0ed832706da 0x2045ed87868103 0x21e427a81c3170e))) (q (q (w 0xdb4614408183b6 0x2060ed83270102 0xc9c040836d1859 0x19a4167408183b6) (w 0xc9e05a808f1632 0xa4c227cae30639 0xd6427c8327051e 0xe8443c84df0a4e)) (q (w 0x1d9c1b684e50746 0x1d8c3ae86d30eb2 0x40ed81c30102 0x2a40b9408192a2) (w 0x11ac0e0814b0a4e 0x30cc24386510c3e 0x42054c4e501de 0x2e6400c417383da))))) (q (q (q (q (w 0x5f20edc2f702a2 0x266c1a8825b033a 0x26320cec2f702a2 0xbdc4334327846a) (w 0x6860d0815c894f 0x17ba26fc0dd13a9 0x202328cb27161a 0xa72040c0d3115e)) (q (w 0xe52069c5cd05d2 0x2f641cf4395812a 0x1b0422a86228cc7 0x11564e485850d16) (w 0x21543e2832b1085 0x4040881d0ee2 0x20617a85b68003 0xd42195ca01138d))) (q (q (w 0x1d120d0c34b0342 0x68413085df0af2 0x19a62da847308ea 0x124a000c00112a1) (w 0x13d45a8467f8a7a 0x6000889a90cf 0x167a457c35510d5 0x149a4abc4430882)) (q (w 0x26360e583a3016a 0x186244bc4f9112d 0xe844cf80b1051e 0xafc1d240b1873e) (w 0x85c30a86350396 0x273e0318b088c33 0xb43f680c70161 0x440e88588163)))) (q (q (q (w 0x31e10a887e8003 0x27561b383991581 0xef43f588fb0e39 0x13cc2f849e18782) (w 0x215c4f94a918baa 0xf4c1f783eb0a4a 0x185430886470cf6 0xb7c17088fb004e)) (q (w 0x174c51349f38b5a 0xb845ba4a278b4e 0xc0c27189f29583 0x4dc481889d1302) (w 0x1dc24f9c0e90392 0x72409b87f5048e 0x85451047f581d2 0x94074805f00ca))) (q (q (w 0xdc41b787711443 0x1c2441489f30fea 0x72407481370ffe 0x207400087311096) (w 0x177a3fac81d1072 0x13e450549f38af2 0x282e58883a30ca2 0x2c6627184530a4d)) (q (w 0x43a167c861059d 0x1e1df800710ae 0x76c0f680830829 0x7b6007870110de) (w 0x177a380cb410269 0x1fd44a848618ae6 0x254604a81f68feb 0x282e1d182cb1415)))))) (q (q (q (q (q (w 0x4d4098802310d9 0x11744f88649021e 0x149c5e5890d09ea 0xdb40e48b110a46) (w 0x120c1fb4b7586e2 0x160a5b8c06516e2 0x1a4c35286330ba6 0x1a425bfc4610d2a)) (q (w 0x174c2ea83630ce6 0x2a9c2d38b61175f 0x18d4320836296c3 0x2d842f7829317b3) (w 0x26341d189570742 0x2d860e48527112e 0x295c09b83ef16fd 0x149c4c680e3111a))) (q (q (w 0x255c5538b61112e 0x282a44bc1c914da 0x2a9c293889708a6 0x114e0e48a6d12ae) (w 0x1a64167806508c1 0x281c5ba48978c46 0x16ac102498d8392 0x107412b84850b5a)) (q (w 0xb3c44b824507fa 0x4d41d28b33131a 0x199408783631206 0x23c31a86490cde) (w 0xdc41b689f10c72 0x292c5e58aa706de 0x72429184f50a4e 0xd8c3208646848b)))) (q (q (q (w 0x2d409a83a5021e 0xdc41b68245015e 0x148c27a85271796 0x2bc53b40b58392) (w 0x38c0988137021e 0x148c29384f5016a 0xdb40e48bcb1496 0x8042d740b586e2)) (q (w 0x1c4408b330aaa 0x225c2f68135049a 0x18d426e84e30a32 0xd2a003c4811496) (w 0xd641d2420185d2 0x95e56e8a98848b 0x24ca167c28f059d 0x94409784819122))) (q (q (w 0x17c42d385d30baa 0x149e116830e8a33 0xd0c5e748918efa 0xba44898714912f) (w 0x114c2718bae931b 0x13e45ec4a0b8ffe 0x29ac4ab8a0b0be2 0xad416288690392)) (q (w 0x139422942b593d6 0x7245358771056a 0x1dc415d89ea856b 0x1fd440e8731056a) (w 0x2cbc58642b58002 0x23043374453975e 0x23fc230466f86c6 0x204a003c4e3000e))))) (q (q (q (q (w 0x192434c800716e2 0xe9450389f10c46 0x138c229866f165e 0x1e3c3a880b50f8a) (w 0xdb43ff88290e16 0x724535836f06e2 0x114e2e78334800f 0x13940e48a6b0169)) (q (w 0xb9c4894007800e 0xdb400387550eb2 0x8944cd875e800f 0x1d441b38a63045a) (w 0xaec0e483a506b2 0xad439880070ee2 0x43fa881d0f56 0x2d60738a54800f))) (q (q (w 0x178c1cb847f000d 0x1c1088940800f 0xad6018848c800f 0x1eaa337c27f069d) (w 0x11fc3fa8007103a 0x226a003c5e3072e 0x1c2f187f5872e 0x226e1088a62800f)) (q (w 0x1b0a460c1c50c69 0x8863aa82270442 0x27ae112822d0039 0x2c2505c163090d) (w 0x1fc4514a55830e 0x54453bcb8502fa 0x17c032891896c3 0x740098b609233)))) (q (q (q (w 0x23925b0c941044e 0x29e6557898314f2 0x2a3a5b8c0311175 0x5443734b75976a) (w 0x3c0c1817d0106 0x4bc52b891896ff 0x7fc11c4919808a 0xba40078b6097b3)) (q (w 0x267c5d187ec96c3 0x28765498a1c9747 0x76a54ac1b31529 0x185a5c2cb85010e) (w 0x8825edc21b0426 0x1cd43aa8941170a 0x88423d8b72981f 0x11ee39a8941181e))) (q (q (w 0x1bd2612c573138d 0x30a645d8b2b152a 0x23024c1c2dd1305 0xd6434448c18366) (w 0x279c10889d4985b 0x275617385cf0672 0x2dfa4f3c04515d1 0x1d62574c73903c6)) (q (w 0x2fc43e04b7f97e2 0x2bac4184c2f86da 0x2a144ae80ab0bd6 0x4641188843049e) (w 0xcbc19683a501f2 0xba419c85cf13aa 0xdb41b783710f8a 0x2154163870906ce))))))) (q (q (q (q (q (q (w 0x24545d288428bd7 0x13bc0d5816902da 0xf2c1fb881293ab 0x9442b282110a82) (w 0x275425e89e70b3a 0x17bc2f88a1f0b02 0x20a438480070a2e 0xb1c1d1839f0e62)) (q (w 0x8dc0c389e693ab 0x84418e831f04a2 0x25dc5f8830f0f8a 0x27542d485a705d2) (w 0x1cc42f5839f0746 0xe5c30580070a2e 0xb1c3d588290bc6 0x2dd22f5c77110a2))) (q (q (w 0x2a5c50e48fd91fa 0x1c2455789f10cba 0xdb41b782c71052 0x2e9654b89f895d7) (w 0xba42e78aeb0736 0x1eac1b3836d0f8a 0x9bc28c4aeb858e 0x2464097859d0d36)) (q (w 0xd8c3478257143a 0x230454a86410cba 0x6ec1cf80070a2e 0xb1c1d181c50366) (w 0x1c243ff882915d6 0x9bc12842578ee2 0x10845138baf025e 0x16642f7859b0b3e)))) (q (q (q (w 0xe8c0dd82570b02 0xb1c2f58aeb073e 0x1dc43ff882910a2 0x23f212bc0070a2e) (w 0x2c5c0f1878f130e 0x20a438485170e62 0x1f1417783670ea2 0x2884181426f86da)) (q (w 0x27c405a89351176 0x29e41b1ca610736 0xdbc1b8826f01d2 0x1c2441487ff11ee) (w 0x146600389d504df 0x195a240c5a70901 0x279c0e782330c2e 0x210c262898a8467))) (q (q (w 0x8cc0c581871192 0x1544668ba30f8a 0x37417e824b04a2 0x174c2ea848101e2) (w 0xe8c0d585170a32 0x9bc1998731058e 0x20a43ff88f7000e 0x1a6a119c7710e12)) (q (w 0x14662f785f10b02 0x12062e985d50901 0x3a40d981c50a32 0x23dc13783a30466) (w 0x1ffc4148851058e 0x145c12b87710e12 0x178c1cb860b000e 0x95e2e7832c8467))))) (q (q (q (q (w 0x9be0e282cb0745 0x1be2196c2df1851 0x29545aa4115822a 0x17ae57683a110ca) (w 0x23060dd80e30261 0xc7a464ca3f1619 0x9419648fd95ba 0x24d44c5c30111ca)) (q (w 0x275607481bb06ae 0x4c4099839b1315 0xc4244498b81d2 0xc0447285ad065a) (w 0x15942cc432d81d2 0x29560dd8b7a944f 0x14662f88a290a31 0x5da464c5a71191))) (q (q (w 0x6fc1d24427884e 0x1352530c2cb1453 0x123226ac46909c2 0x135459384e9084e) (w 0x1aac4648a390bda 0x46c38f44278c72 0x8c438a8453044e 0x844104824b04e2)) (q (w 0x1ca42138167061e 0x94c391871d0d96 0x135644d824a8237 0x12645b783350462) (w 0x173c38981490236 0x145c1cb83a5037e 0xb1c1b8836f000e 0xd9c177834b1382)))) (q (q (q (w 0x2c9c513411b8e26 0x263244dc4e10bbe 0x46e38b811b06b2 0x36c2358a0b084d) (w 0x92c53a82130c2e 0x4642e883350462 0x1e7436d87970f46 0x22042b385988427)) (q (w 0x245451f84e1164e 0xfac03448c988ce 0x185c1c3895d1526 0x3b406d816b1646) (w 0x1e5c10988c902d7 0x1924314879d0db6 0xfae51687748427 0x1c28b83a50426))) (q (q (w 0x84e5f8875705de 0x27c4109835907d5 0x1b6c1b8836f06da 0xd9c08d8bf10f3a) (w 0x1b9c4f980108427 0xd34051815702b2 0x1dd44c388a1132e 0x84c05281bf170e)) (q (w 0x2fc43ab86dd17ae 0xd9c11982ef0236 0x1924314816a8237 0x166c210845e82af) (w 0x28b43bd41598b32 0x20620b5c8f70432 0xdbc0b589b3043e 0xb8416f830506e2)))))) (q (q (q (q (q (w 0x5ae1ab80ef0602 0x12436982c7049d 0x29840b54213808a 0xc042d48a1b0426) (w 0x46c07783570466 0x28fc44d84868237 0x4520abc46702ae 0x1543bb8141044e)) (q (w 0x8441048a9304e2 0x36c0b3830f0c2e 0x1ef4262842701da 0x145c1d281ab02ae) (w 0x1c641b8836f000e 0x94c4e08149058e 0x23dc3c982e90696 0x27c41b387b10eb2))) (q (q (w 0x3b61b687b70dbe 0xc3c08ac27d0bbd 0x3b20abc2e90696 0x1ddc1ac8b87037e) (w 0x1d6447b879302ae 0x1b7c3d887b706ce 0x3b6119811b06da 0x15941d284bd0b39)) (q (w 0x1c4c163811b8bbe 0x10420abc5170e46 0x2f5c1d2879d097a 0x1c28b815717e2) (w 0x3b41b8836f0466 0x5ae170830082af 0x185434e83f90ad5 0x15fc11d821d0cb6)))) (q (q (q (w 0x1674549824f04a2 0x2c5c25e89e70b36 0x89e1638a59074a 0x284a08dc7630235) (w 0xb043aa898713e6 0x1cd41a681550236 0x2b041778517044e 0xdc41b7836d02ae)) (q (w 0x8cc1b380ed0426 0x15cc1ed411b800e 0x2ed42ef8bb302af 0x274c2ef42278e22) (w 0x1ce41fccbb507d7 0xd9c177822717e2 0x117e5168736844f 0x28b4324c8610655))) (q (q (w 0xbbc1b3845f176a 0x8cc08d822706aa 0x2ed45e4411b81da 0x1dda34ec73b044f) (w 0x1e4c37c8b17156e 0x145c34e82e905ea 0x1c640f186df0f6e 0x1d6434ec73b1336)) (q (w 0xd9c1b680ed0236 0x1942076c233000e 0xf6c2c084cf14ae 0x15e42b885990b3a) (w 0x1c7436585df0aca 0x1c540b481af0e46 0x2f0c485839f0746 0x238208dc713058e))))) (q (q (q (q (w 0xb1c40c489b8e82 0x216e119885b073e 0xd5c464cbf10ee9 0x8cc42d8a2d06b2) (w 0x46e11980ed0236 0x21845008a9d07b5 0x61c2e78a850e52 0x16742c084bd0316)) (q (w 0x1b2c2ef85650b32 0x1c4c16383a30e46 0xbbc00385170e5e 0x152423b83e68317) (w 0xfaa1edc5cf134a 0x1b2e1d181ab139a 0x216e5f887390582 0x216c4648bf115d1))) (q (q (w 0x164457783da90b7 0x2ed40aa838b06a2 0x178c39b8649082e 0x62c42d878305de) (w 0x1c11980ed0236 0x2fe208dc233145a 0x171c5ff418b854a 0xf6e2e585528717)) (q (w 0x267a2a9c5cb1541 0x25c3f6485b812e 0x23262e588208fdb 0x20c245fc2ef117d) (w 0x170442b48318096 0xe6238803890af 0x12f24c6c2f1163d 0x172c2a344bd887a)))) (q (q (q (w 0x267e2628af08a8f 0x89a22ac44308a9 0x2a9c619422797e2 0x28860228a209417) (w 0x1862328c9570ca1 0x174460b461986aa 0x28161748a048ba3 0x89a458c0f11161)) (q (w 0xbf4058422785d2 0xbf610f86188163 0xb041638c310ead 0x289e076839f0c33) (w 0x17c253cc2c70e25 0x1012550ca391266 0x108424584ff077a 0x166c2d385d30baa))) (q (q (w 0x255c2cf85ef0b32 0x188c3578aa0880b 0x245410984050b02 0x3b44ab80070a2e) (w 0xe8c0b4816d035e 0xe8c0df8a2701da 0x1d620b4c0ed0c32 0xd5c077811b10ca)) (q (w 0x3b40b483570666 0x1d412c827482d3 0x27fa03ac3fd0ad2 0x231c18f42598aca) (w 0x1d020c6c18f031a 0x113a0c7c5cd0b46 0x219213ac581046e 0x1692202c0ef06ae)))))))))) (q (q (q (w 0xec140814f072a 0x177c0c1830f02fa 0x1e0c35b428185d2 0x78c34e82810f26) (w 0x178c1cb873b0e32 0x5a408d80ed000e 0x16a418f42818466 0x10421cac187143e)) (q (w 0x309c1d18395097a 0x3b4119828104ea 0xb1c0b480070a2e 0x113e08d87590503) (w 0xe54245c4bd0b39 0x1a7614087128c33 0x1d060b482810e69 0x18644ffc5810b31))) (q (w 0x309c16083a3127a 0x3c55b86c28c33 0xe5c30c8755033a 0x46c0b482810a2e) (w 0x78c22785e301da 0x8cc3a080070d3a 0x1db 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1144037463540572278),(3,1008876143438897217),(4,14942159955973048942596),(7,11611168925),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,89070240825456),(28,64987621946024666032447634),(51,9740061028098951421956),(52,9740205143287027277828),(53,9740205152083120300036),(55,972878684850667652),(56,1703885830812074789711195846787076),(58,6044437859611112135346938745995293),(64,16510501027),(71,14942214005766452543494),(75,974901),(79,106113409425548),(80,57430765657770610398552216),(81,95668115996806),(84,132044513904474659033111606572674298650630),(86,2555776747748813120732280580546566),(88,160626238498441842470970558828871288004614),(90,382828510462550021),(95,238718271061565469),(99,1724210330679367463498384385695748),(102,10323059685930748125403900486127811574508193628164),(105,14430150837),(117,119988322837214792702468102),(118,4686004481606367584280),(125,531454995149824019),(126,1764762774112797123438590556241924),(128,129203757678755),(133,10256632915856673923090),(134,10256777031044749778962),(135,10256777044239291965458),(136,117108659921043),(138,139099832148133),(143,819742003801809042),(144,963857191877664914),(145,963870386419859607),(146,1004420376862843026),(149,1512804170622910521365),(156,9371513478735655673888),(157,16510501045),(162,972878684850667655),(171,9335119983066211352600),(172,101553938307238249435103248),(173,14698250387),(181,32988905766931),(185,76472601789870875411054725),(194,12953043064),(197,12215214247),(198,4686004453566807531547),(199,968373437633699960),(208,981882586711425170),(212,139652339007607),(230,1582186419313723367543556622385158),(232,1947304459941199242945950717706246),(235,1013405584475791494),(236,869290396399902854),(237,981896880563921043),(246,626465367768000083912851431520),(256,12752167082),(259,100067236438181),(265,7583834119),(272,815242252061605928),(275,9334908284742573170742),(281,1134976933005271105),(284,1324083581899038754),(285,1324087980348203042),(288,100067236438178),(290,292760367078309917),(292,2398315445104255746056),(299,855785096552530086),(300,8744526839463178248204),(303,8670771450496058425507),(311,508942496181723153),(314,38387748713306718195802153),(316,6641264762432900202525),(334,135254360367282),(340,131403183644834),(341,2150173129678439523142843855552528),(346,414377897445457925),(358,1582186420220897410657437207363590),(359,2271823009066080390728097823064070),(364,864788446845427856),(382,132042519677083008819631920249563324235782),(397,34088551759894),(401,88515048620080),(403,114345842532034600351768466014761019031556),(405,1139530566183780396),(406,153821754477910777033869305515987261661190),(408,101167352012950),(409,508942496182009897),(433,95040447563071859863846198514641015644844641577238534),(443,21103969179245190470663636960839802886),(444,311984466314865308045613858822),(447,106114617524378),(448,106115691053190),(450,869299743725060230),(451,50583374045252),(453,140203504746662),(454,48362825332466680728993828),(458,4686004453566807547935),(469,238718271061565460),(477,89070240825411),(481,122106009318114567425245218),(482,887298196832829572),(483,109412279795844),(484,950348591616016516),(489,1459208065542299652),(490,1459212463857246212),(493,140200082071702),(495,76472380289325454377328772),(497,21878079559),(498,21878194247),(499,1753287),(501,139102852120628),(508,9334908284194226675764),(514,382841706145816605),(515,16980385985),(516,923326993851793540),(519,436900844995321877),(520,139095804870704),(521,986377388634980484),(522,1058434982672908420),(524,128657491853447),(527,53332622811168),(531,6378258785613565053886764349759076482416901516742730958635014),(534,5435834341092132150764012633718788),(535,14027366544),(541,12953493657),(546,8633945519092231610522),(547,1157531219925573796),(548,160626238498417080042890779954383341879300),(549,1157531219254452268),(553,855784546461073558),(554,2251609938613435822092305500979206),(559,139098690256924),(560,12396716465226405969936),(561,14027423888),(573,999898626031681564),(574,963886882651070610),(576,314473947989597450677443067924),(581,18777536178398127435049539423862718470),(595,16510574739),(597,8264956594971798028384),(603,999917878962077846),(606,237708969987889299084955287558),(618,7084364959403127152678),(623,50583239565331),(632,2150175607069896720337866078683142),(639,12913153249393756520478),(640,12913288357932669026334),(641,12913288357382577635358),(648,1008928926708973726),(649,1144037465621479582),(650,1144036915530088606),(652,11602029752403206760698590134488675464159737020422),(659,12148162693),(667,12148121763),(669,2072741),(674,292768064196681769),(675,77077212251122128662184086),(681,140200014823574),(685,1360499281025226840769628169463433708523732998),(705,4686022498755132506159),(706,1648379043718709294),(707,1648386740300103726),(712,139654017663150),(714,1144042962843959422),(719,69826371108926),(721,135254360080531),(722,9334827208404408336516),(744,118210453495961),(747,1837537925454970970),(755,141304157175905),(756,122060489285789),(757,21103887950557366182356912871427186694),(761,382843355748802580),(762,5608319165645246038040),(774,117655663714311),(776,14351864145614343290884),(777,14352044320389790793794),(778,14499438098204019703812),(779,14647012050793696116740),(781,14794586003383372529668),(782,14794766178158820032578),(783,14610172612439680614406),(784,15089733908562725355524),(785,15089787958356128956422),(788,3252489),(789,3350793),(791,3219725),(793,14351918195407746891782),(794,14462598659850004201478),(795,3187039),(796,14794640053176776130566),(797,3219733),(798,387348603703902224),(799,1703885825068828578298268649308164),(800,3219773),(801,3252501),(804,139102852055084),(806,112710680551557),(807,3219739),(808,172883050800909704340255580229150282219526),(810,1135006073687121981),(812,95118293155973),(814,3252519),(816,3219755),(817,1134942844386508841),(820,9335011884027750875164),(821,3219781),(823,1067457576902541453),(825,3350845),(827,119988322837214792702394374),(828,3286111874179291240596150509764612),(830,3219805),(831,118761551708325),(834,3252551),(836,571992890830938160),(837,33854018603825024037568558),(838,14610298737421724516418),(839,216197523877076997),(840,15053020595190753755202),(845,1947346556249395485340201524527110),(849,1010192926075415579248032071708),(850,14499618272979467206722),(851,64987621946023566655037574),(854,89070240825423),(856,382835107532316694),(858,89070240825416),(859,139100435169324),(862,774708206148550700),(865,89070240825384),(866,1144003375592931454),(867,729668911339962396),(868,963859390498111574),(869,76471199625592710524993584),(872,954852191243370580),(883,810737003167514676),(885,864780198695960640),(888,21763284487978060213174276),(890,508942496047562769),(892,819744202422255670),(896,3579091706258489786385),(911,729666712316706840),(914,508960088569380881),(930,1053962173263609884),(943,138549337931908),(946,508967234253758473),(958,1008895386771816544),(961,508942496181952557),(972,423386199433338905),(975,1107986675685179542),(985,112710680551569),(988,1139541012214628396),(997,959355790870757508),(1000,3579091715055656681489),(1009,117110001942660),(1010,15905718316),(1011,1053962173800874068),(1012,16979525676),(1014,34088551882774),(1016,14295793843),(1018,139653009899585),(1020,7121226932256075022470),(1022,7121240444705097097350),(1024,17114259626),(1026,130306423800013),(1028,13540207406371123019780),(1036,16978903080),(1038,139654957105344),(1040,16510501047),(1042,135254024577171),(1043,116561454334093),(1045,123159866671191),(1047,123709756727453),(1048,324298208920715280),(1067,572010484829167686),(1069,34088551882790),(1070,423386197889835030),(1071,436896996973273119),(1072,2072781),(1073,2150158270771006118228631549427716),(1074,32989040254996),(1075,4685981954812607651913),(1076,436884902144081945),(1077,270245118056177705),(1078,193140408490553001469529890820),(1079,1053965472738410592),(1080,292766964349378585),(1081,2398346970301647265817),(1082,100065961246871),(1083,14430126258),(1084,436900846606229533),(1085,12349513875),(1086,9076770979996407218326),(1087,25692736069540179337207812),(1088,2150158270771006118235229424582662),(1089,1004422574141300882),(1090,1157564200911634496),(1091,122060489269405),(1092,954858789118541908),(1093,17181941933),(1094,436895897662758932),(1095,3578961113415510466589),(1096,8264956594421840887904),(1097,14698610901),(1098,12349513891),(1099,105565331562648),(1100,2072773),(1101,101167217655928),(1102,30240126828564),(1103,17181941869),(1104,12282355885),(1105,801729254693929094),(1106,32988905840659),(1107,1107991623554752662),(1108,17114833121),(1109,572024229395619902),(1110,8302007697010741919880),(1111,292763116193030185),(1112,118780356360881986638880774),(1113,1153061707440644286),(1114,1148557008301646014),(1115,140200551514246),(1116,139654017687730),(1117,14647012061241271173124),(1118,140204712665261),(1119,12282224797),(1120,382841704400756758),(1121,819688121087402004),(1122,725165861937872960),(1123,69825297104947),(1124,17114480823),(1125,139653010940059),(1126,35738288791561),(1127,1582191373794443236556237485244420),(1128,9408947493956786569394),(1129,508966138030718993),(1130,508966138030858257),(1131,120409476751517),(1132,7121267469050499432582),(1133,14698586308),(1134,118761551708365),(1135,311984466277931287501548421126),(1136,12349513892),(1137,12953510042),(1138,382838957232390169),(1139,100063477383175),(1140,119686534126683053747314694),(1141,135255903486023),(1142,328785314464317460),(1143,8707786537483153735837),(1144,117111747092643),(1145,140754468577453),(1146,4353854987594686259231),(1147,314460346467232055938534055942),(1148,382835108740366361),(1149,382851052867067929),(1150,973056536625236998775969464324),(1151,328785314934104084),(1152,3578997135614385790996),(1153,436884899660742676),(1154,75319768064036),(1155,91812442480676),(1156,3579096243393221804052),(1157,292768063659778077),(1158,508960090381426720),(1159,3579051196402905620505),(1160,292766964148150304),(1161,12148162733),(1162,50583374045204),(1163,436884901540003869),(1164,15952460154805162981830930552244609033),(1165,8707786535833684967581),(1166,508942496047669280),(1167,436899746758762521),(1168,869292046472691846),(1169,391847256133091353),(1170,9076766473646993752159),(1171,414377898989232148),(1172,414377898519330836),(1173,13154680941),(1174,508960089106317320),(1175,4169401049958951755801),(1176,120408536825988),(1177,67626139820052),(1178,382835107532316680),(1179,7969952814327645249700),(1180,436889300727308305),(1181,531454996156563478),(1182,2072685),(1183,4169459609948582846505),(1184,1482916),(1185,9297595891453278789657),(1186,15839297573),(1187,436895897126084637),(1188,628947897159993720095179522198),(1189,17114480818),(1190,247711724743057416),(1191,391843405828882440),(1192,8265006132368407511192),(1193,531478088451285062),(1194,140203706269879),(1195,8523472958),(1196,7563948784527613337734),(1197,508966138030923824),(1198,531472590490353686),(1199,270246217769132073),(1200,6420246148357993767059),(1201,12147900536),(1202,53332622581777),(1203,118208037331091),(1204,118210788900975),(1205,130856313733286),(1206,7969885235041178214486),(1207,292183169190877664491053064261),(1208,436900845800628241),(1209,1058441031597719692),(1210,130856313733159),(1211,382851052397142045),(1212,999917878962176150),(1213,140754602934462),(1214,1153061708246114494),(1215,382838957366747165),(1216,414377898519330841),(1217,382838957366747161),(1218,129205368406189),(1219,129205368447149),(1220,1148553160682094782),(1221,1260107812683045085462364045151678619409629190),(1222,1107989974220038294),(1223,101165808427143),(1224,855784546460819582),(1225,104465954168982),(1226,139102582915116),(1227,12752101539),(1228,752166012648308758),(1229,12751970451),(1230,1135012669683114037),(1231,77078356066362032257179798),(1232,1148553160883159135),(1233,67078128689202),(1234,14094360754),(1235,981896881704902803),(1236,7121267466302190198918),(1237,423386197889835033),(1238,12949965645805820968966),(1239,554626153516774707917492453380),(1240,117659959255191),(1241,13904122818233013486354436),(1242,247722721268752392),(1243,1582191373794258791633498526580740),(1244,128657491853432),(1245,122602056810528),(1246,3136275280045185146885),(1247,4169401049959085973529),(1248,12752167066),(1249,130299711848496),(1250,139103254085676),(1251,1053962173263740972),(1252,2292174757820739162940200003551238),(1253,1135006623913361540),(1254,14698152093),(1255,12961453738228705761251635348446978052),(1256,1053962173263904832),(1257,1139541012483833908),(1258,153821754477910777033611019564961776214022),(1259,328789163828871193),(1260,436871705521192977),(1261,436896998315434013),(1262,139104127500408),(1263,17114833089),(1264,116558433640501),(1265,172882219932017626141809767078320173989894),(1266,123314344747336099095494722),(1267,237708063293524588113074257929),(1268,436895898602283033),(1269,99516876472432),(1270,1053962173263822902),(1271,1008892082800304153),(1272,119688341966159519812812806),(1273,16980222125),(1274,2693463351933144473625),(1275,1677885447),(1276,4989943235028162873250335076589576),(1277,409874300838060052),(1278,3136216737648344375321),(1279,572019282331172911),(1280,2072811),(1281,864790646204022848),(1282,12349513901),(1283,508942496047636512),(1284,53332421550100),(1285,119989282180496616283414534),(1286,14646958015296628400136),(1287,4169401045560368406553),(1288,4169401045560368373785),(1289,128657491853352),(1290,101167217877125),(1291,135253218680871),(1292,119311239938145),(1293,69827176611919),(1294,10846928736112460767240),(1295,572024230804463647),(1296,1724197950976484900374946167070729),(1297,141304291393633),(1298,141300130111585),(1300,292766964349378577),(1301,292768063391211537),(1302,2072749),(1303,139654956302380),(1304,9335061360394484817973),(1305,1157564205408174192),(1306,1157564200911765568),(1307,5704802324),(1308,105784551419031454325391380),(1309,1135012670756855861),(1310,1157564205408059488),(1311,46734747738132),(1312,508960090515742797),(1313,1157564200911495232),(1314,6346382558636177530924),(1315,139095805116464),(1316,1053962173935091798),(1317,6510207008),(1318,9076599814069012185220),(1319,53331616079897),(1320,508942496181854240),(1321,139104126631980),(1322,292768064196550681),(1323,46734680629268),(1324,7583948848),(1325,1157565308946219104),(1326,1157564200911765600),(1327,139104127500400),(1328,508942496047538193),(1329,105565264314520),(1330,106115154485426),(1331,12953510069),(1332,1067448230516883613),(1333,2147688455),(1334,572010485097603104),(1335,328785315336847385),(1336,1771072098454263242773),(1337,7083837981071650357273),(1338,26391030841349),(1339,6567820099298134220934),(1340,684609270129762328),(1341,283744370790965268),(1342,118479416146543790589607942),(1343,864785694038827049),(1344,819754096349077556),(1345,1153027620230922289),(1346,544987237797502998),(1347,128657491853424),(1348,1139541013557887088),(1349,1139541012483276844),(1350,184663529318678545),(1351,138554170360012),(1352,572022030372397118),(1353,26391030816776),(1354,119686534126683053747281926),(1355,138541216768009),(1356,19607695129203419520865495694713159684),(1357,247724370804678691),(1358,135254628819122),(1359,99516876472360),(1361,7584186447),(1362,707149263532720192),(1363,6174711875),(1364,4686022498755535527998),(1365,508936997617082376),(1366,436879402505281544),(1367,292766963879583761),(1368,819754649057902646),(1369,12349513861),(1370,684609272277508120),(1371,95118494507141),(1372,571992890830872617),(1373,4501537032622934777875),(1374,64877494984711),(1375,23576045938032255156076560),(1376,46733271146515),(1377,328785314866995220),(1378,116561924366477),(1379,61026049794084),(1380,53332488216599),(1381,864791196161310872),(1382,135254628540563),(1383,4501537039771236974642),(1384,4169256927622238281753),(1385,6678496064539347533868),(1386,12349513772),(1387,144295842330118957532808900163662967341062),(1388,572024230268117079),(1389,9445881518899972260015),(1390,14499438109751106387972),(1391,262469585527588075253608267780),(1392,9076622342513851834518),(1393,572022031244574771),(1394,184665178854596613),(1395,963870387829194903),(1399,128654404575399),(1401,436884902009823263),(1402,7969952807730374017158),(1403,139102516822181),(1404,4169292959168036372505),(1405,436865108451442708),(1406,4169292948172920094745),(1407,572017632325853267),(1408,508967237542551600),(1409,11990680904179520684036),(1410,3578997142212260896793),(1411,16980312277),(1412,1582191373794258791636246970105860),(1413,572022031244836955),(1414,2576170576490284032236265043787782),(1415,118761685950660),(1416,572019279445483552),(1417,531476438915391558),(1418,238717171549937672),(1420,508960089911697440),(1421,4169459609950059102241),(1422,508960090515644448),(1424,104465886896278),(1426,455616644917907340268063236121),(1427,2576145827663652890332513010057222),(1428,20936923122511850815386239543933992966),(1429,106179065827373837923690248959914928029700),(1430,972878685320454153),(1431,436884902009708561),(1432,973056536625205464232729034756),(1433,118780098020886115820675078),(1434,973046562987099060803037364230),(1435,531472589483565078),(1436,1582191373794627758042918418432004),(1437,4990007617582793537179848369430674),(1438,14497259603),(1439,391847256133115929),(1440,53332622319625),(1441,1459212463857246217),(1442,869290396399935622),(1443,963840147165290563),(1444,436895897461628957),(1445,572010485097562141),(1446,436893148413927445),(1447,3579091715055656665105),(1448,508960090515800137),(1449,436900847076089929),(1450,32989040255012),(1451,819684822552518693),(1452,783714856385847430),(1453,106115020243097),(1454,106115020038291),(1455,135801364340898),(1456,99517413433456),(1457,1135012663307706397),(1458,954846687443263509),(1459,139103993102500),(1460,531472589483319315),(1461,9445881518899301408958),(1462,4169292952571235082265),(1463,117658147291287),(1464,119988433544700833395154950),(1465,122060489244829),(1466,9298212967625356886173),(1467,292763115857453088),(1468,982944340424173133789904551940),(1470,720662262378012805),(1471,99516070412328),(1472,1582191373794627758048966672064521),(1473,436889300592893960),(1474,119858378547347),(1475,292758717542432797),(1476,17181941995),(1477,130306759041187),(1478,1107991623554752678),(1479,1139507474359156876),(1480,866596112242180292797012377630),(1481,140754468823213),(1482,4686004472810408919062),(1483,508960089106333764),(1484,129204563058842),(1485,14698127500),(1486,17046683692),(1487,1143983578947231797),(1488,15838847109),(1490,5111776344050278095622945890369561),(1491,292763115857453076),(1492,4353931535042644164655),(1493,119988322805682997972582406),(1494,328785314934104086),(1496,106113409360005),(1497,130307900031154),(1498,120409275383965),(1499,184665178586136593),(1500,436871705521209361),(1501,572024230804963375),(1502,12148162723),(1503,120407261945996),(1504,14295654533),(1506,163424407381511107640194809860),(1507,1139539363216408630),(1508,139102852137014),(1509,50583239335955),(1510,414377900465627161),(1511,1507509),(1512,918828892520923268),(1513,4169401049958616137759),(1514,123151745294385),(1515,98960409002033),(1516,1324083582100373543),(1517,119988322769654200953618438),(1518,508967238280945737),(1519,17180459052),(1520,4353679326865300561939),(1521,1108004270019068039),(1522,959382174720139272),(1523,123616244075262640916799494),(1524,128657491927237),(1525,1482925),(1526,9335119974269178978424),(1527,100617462104217),(1528,12282405017),(1529,270245117720600596),(1530,100617461989529),(1531,21103786620213390110907924569338724356),(1533,141304358772848),(1534,25994598652619354292748296),(1536,17181941965),(1537,9408979023553500029150),(1538,9445881518898898723006),(1539,824253850101948550),(1540,99517749108869),(1541,2555858464787801225028059822866436),(1542,7969822190145161535621),(1543,981884227522199580),(1544,508942496047751215),(1545,101167284011060),(1546,14430150809),(1548,79791760641907464358526992),(1549,129756667682949),(1550,118761551708293),(1551,16979460140),(1552,123157651824736),(1553,7969700589106730508421),(1554,9335119983066211516460),(1555,4161200135),(1557,1134942844386353184),(1558,4685765758937796550685),(1559,6678410475252350459967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2373421,get4 s2373421 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2373421 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fc407685bb0e5d 0x3b42dd85c30f86 0x3b404b85bb0f52 0x8cc2dd885481db) (w 0x218450089b88237 0x6c5264169976a 0x34423e419d8022 0xb9c23f85b70503)) (q (w 0x113e1b389c10b9e 0x63e173818f061d 0x27e450e865d1529 0xf1c4ba447d8626) (w 0x844104822d0496 0x15f409d847914c6 0x17c319869302b2 0x84c52c847d00ca))) (q (q (w 0x49c1cb834b089e 0x145c17380ed058e 0xdbc1b88367000e 0xf9c2a4444f8b9e) (w 0x283230cc57d08fb 0x16642c08a951232 0x3b40d982c70b3a 0x15942ef811a8d3b)) (q (w 0x29444ab82130d3a 0xc4c0038517089e 0x178c0c781a8889f 0x226a0c7c44f0b76) (w 0x63c44b41a990f6 0x63e0768127072e 0x2b8c491444f8ede 0xe64213469d8b86)))) (q (q (q (w 0x2c4400385170596 0x38c51b81bb14d6 0xb2e1b885bb01da 0x11fc213c2810275) (w 0xe941ac88188e83 0x173c3a084990596 0x6ec0c787630eb2 0x5241b680ed089e)) (q (w 0xb2e08d83671382 0xe8c3a0c2c11031 0x3b40c781bb0596 0x218450942cb8236) (w 0x1cd45da85df1766 0x46c0c7836705d2 0x120428c48198596 0x9bc4ab80070a2e))) (q (q (w 0x1b0a240c0ed0b76 0x26cc01d815103f2 0x6ac0d9818302fa 0x303c29589cc8a33) (w 0x11ee39a85dd08f6 0xb041d189ff0a31 0x35c0738a6308f6 0x1cd42ef85650902)) (q (w 0x49c1cb86d30eba 0xb2c08d8007031e 0x113c2dd881904de 0x28dc240418f81da) (w 0x1e4a165c0ed13ee 0x113e50383571326 0x113c3ab876313a9 0x4c45358a3701f2))))) (q (q (q (q (w 0xdb41b8836f068a 0x6ec093839706ce 0x113e076818f01c6 0x295423dca510ead) (w 0x3b40dd818f089e 0x1f0c1778168889f 0xd9c227811b0e9e 0x15143f4416986da)) (q (w 0x63c3d481690ede 0xbbc1fc41698236 0x1ce41b3836d0f26 0xfe60c7811b089e) (w 0x262c098839d14b1 0x8345af832f01f2 0xd2c1a680a1054a 0x11fc4f0836705de))) (q (q (w 0x28607489f7024e 0x1edc3ac83630659 0x63c1cb83450142 0x27841b7837106da) (w 0x3a44fb812708fe 0x1b2a050c0ed07f2 0xb2c074873917ae 0x63c22780ed0142)) (q (w 0xc32050c11b02d2 0x1744e74169845a 0xfe01f83c4831f 0x2a52106c2c51451) (w 0x2cdc49142a58572 0x12c02283f4858b 0xb1608182c48097 0x136a165c3431409)))) (q (q (q (w 0xbdc1e3436390ea 0x157c1a8436f8b6e 0xdbe040836e878f 0x177c4ee815b12c5) (w 0x26921fcc855145a 0xdb43e1844f85de 0x20dc2ef89dd08e6 0x1e0c42a884f0142)) (q (w 0x1ea44278a2d0f1a 0x18521fcc85507f2 0x13d44d5448185be 0x400387268a33) (w 0xfe42dd85e3072e 0x4c005871e8a57 0x3c410f83048d97 0x1fa6050872c843f))) (q (q (w 0x297a40cc0a10ed9 0x1e9a43ac5df105e 0xdc411389e7162a 0x24441cf836706da) (w 0x1d3441185170576 0x14ac40c8c1f1572 0x89e08d87e90142 0x5860b18161090d)) (q (w 0x30bc4858beb0f15 0x1c0c41188f70f4e 0x28411388190fee 0x10d456241638fd2) (w 0xc941948548844f 0xd0c52f88b9176a 0x21d45e785df07ce 0x178c1cb812705d2)))))) (q (q (q (q (q (w 0xfe42dd80070142 0x307a003c0a10e9a 0x1e050800706b2 0x1e9a192c355183d) (w 0x8cc0508325000e 0x2ed2003c3f90b76 0x4c53b432985de 0x10ac03c443585d2)) (q (w 0x524317817102ea 0xd9c1b889c10c6a 0x6ec07183a1016a 0x1db43a68aaf1572) (w 0x9ac381882316c2 0x1db205ac0070142 0x2840dd878b1222 0x2a221b8c0b5000e))) (q (q (w 0x177c1b38bb3176a 0x1db43a682bb073e 0x2d41b882e90f16 0x1db205ac0070142) (w 0x28b43d3878b13fa 0x8cc00380a1016a 0x2392003c3f90b76 0x8844a040b596e2)) (q (w 0xb0415d876c8443 0x168410183208467 0xdc614d85988407 0x220a295c56115dd) (w 0x16862e5895511a2 0x1424459852d096d 0x75c00580530d92 0x27e403287428a5b)))) (q (q (q (w 0xaa430785fa8d93 0x6c0eb89588c1f 0xc2a0ebc26304ce 0x135c44142638686) (w 0x21d62de8b129033 0x206a441ca4f103d 0x16ba44dc43f1626 0x80e5998add0406)) (q (w 0x22e60c881951509 0x3e4468c34507b5 0x29ea4abca851223 0x65447a49598312) (w 0x25d624c860c92c7 0xcba44dc4411135 0x20fa197c0f9068a 0x225a4c5cbfb1166))) (q (q (w 0x264e1cb8897824e 0x13940ba49b38f4e 0x99c293801c82eb 0x2ed40ce49cf85d2) (w 0x172c4cd8861139e 0x5d24e7c2e90696 0x273c3a6817581c6 0x27040a488470392)) (q (w 0x1e9c00382e91322 0xd9c4c589b310a2 0xd0c59287709317 0x49c1748813072e) (w 0x26ce1b388b30c02 0x2ca24e7c8a91085 0xc4c3b882c7152e 0x18044eac8290e12))))) (q (q (q (q (w 0x1c4e788b31366 0x16ac2ad49b386ce 0x21b401384890b4e 0x28dc2818525163a) (w 0x18e43558a09026e 0x27de503876a8ab7 0x1cd44cd891d0441 0x5244fb8175140e)) (q (w 0x13520bac3671382 0x1bfc3b588df052e 0x7140e4839d103e 0xe5c09381750366) (w 0x264c18989b3000e 0xc03541759316 0x156c2818255163a 0x187c31481371412))) (q (q (w 0x23c33286390d56 0x95628685e880d7 0x72426aca070ead 0x1eac3d188b50f4a) (w 0x5d64c5836702ea 0x672286c8b5108d 0x11a4243455b8032 0x72426a87a68c73)) (q (w 0x71437a44d58f4a 0x214400389d48ccb 0x156a355c7ab1326 0x1bd64f9855b8832) (w 0x80a213c4271381 0x1a6c28080e709a6 0x134e08185bd08ce 0x21b42a8855717b9)))) (q (q (q (w 0x4d427880e70406 0x72458c8903140e 0x188c1df86af09a6 0x220c3cc895d0c6a) (w 0x119c00383690206 0x199424c860d1172 0x11fc21342038b7a 0x264c1b385cb0932)) (q (w 0x296c4f4874c884f 0x13bc3cc44d388ce 0x1e9a280c6010bfa 0x14043d488c10406) (w 0x1aac213810306ce 0x1762101c5c702ea 0x18045b5860113a6 0x80c3c983670b96))) (q (q (w 0x13540ba86ab084e 0x60a0bac175084e 0x2e943b8420392a2 0xe641b3899305ce) (w 0x1eac0ba85c90736 0x26b428144d59086 0xd3414088c88a03 0x109c3d5455185ce)) (q (w 0x22d44e7442789aa 0x1a6e49e88d489ab 0x266c1a582091121 0x80c13446ab85ce) (w 0x29345d9827d0076 0x49c18782090bbe 0xd2c4c885cb072e 0x1c17388bf1336))))))) (q (q (q (q (q (q (w 0x264c21384d506ce 0x11944f4420386ce 0x3e42a384bf04fb 0x38c43c84ef0262) (w 0x14362e5850d0e9a 0x1dac07188ff101d 0xd9c26a839b0e96 0x1cd42e586c889ab)) (q (w 0x5d41cd839906ce 0x151c13e85b68a8f 0x109c10185cb09aa 0x80e174899302ea) (w 0x9f62ce84570f35 0x1e943d385df0aca 0x109c1cc87a3116a 0x80e101836702ea))) (q (q (w 0x166c292857d1341 0xa042e3813a89ab 0x80c24c847f1382 0xa044a5454786ce) (w 0x80c23f8499069a 0x2c2443646c986ce 0x35c26a869b08ae 0xc8400f8131026a)) (q (w 0x1e4c37383690206 0xe64177899b05ea 0x22e416d87970f3a 0x16cc3d485bd0f4e) (w 0x1b2445487a50406 0xd9c0ba839b084e 0x40c46041758a8e 0x1ce436482ef0f26)))) (q (q (q (w 0x5d6101854702ea 0x227449a8a210ee1 0x20a407483010736 0x5d416e836b06d2) (w 0xfbc2cd42038f8a 0x19ec08783d30266 0x185430882910c8e 0x23944ac8031065a)) (q (w 0xb7c17088fb147e 0x17fc180857d0b5a 0xd9c459850917f6 0x20a4384817501d2) (w 0x210c2e583130ffe 0x2b60568934821f 0xcb61d2829112b2 0x1c087884b0392))) (q (q (w 0x20a4384817501d2 0x2444098410f8626 0xbe41cb81270736 0x13ac2688956884f) (w 0xdec14883a50392 0x28fc05a86750d3e 0x49c18089270be6 0x1c2417c8007072e)) (q (w 0x119c4b183130ffe 0x5d40748855012e 0x3a40af8427021e 0x2b21bdc20302ea) (w 0x1c2400388710522 0x119c4b181bb1052 0x26743a8810f012e 0xe5c101831306f6))))) (q (q (q (q (w 0x18428040ad82ea 0x260c0ba410f963a 0x27cc12a81ec8407 0x1d2c3c4889d0422) (w 0x1efc101835706aa 0x2b445a817501d2 0x1c19641ed86ce 0x1bfc0ba832d81d2)) (q (w 0xd9c05688b5103e 0x5d40f68a310626 0x7b61b380ad116a 0x5d45358a4b0659) (w 0x1352101c1ed0406 0x1db4087886d08ba 0x941b5836906ce 0x227449a8a091442))) (q (q (w 0x3a41b4836b1106 0x1c05688b50b92 0x80c535839906ce 0x1dda087c1ed02ea) (w 0x23445e341ed91a2 0x3e41a581ed04c2 0x49c1b382f90262 0x20c4f9817283db)) (q (w 0xc0c37c87770422 0x7b416d82ef05ea 0x5ce1b3899b04aa 0x49c0b988d10e75) (w 0x43c09880f905f2 0xe5c101835706aa 0x43e056817501d2 0x1bec0ba89830659)))) (q (q (q (w 0x26520b9c10f1036 0x5d4087817306aa 0x24ac1b8410f815a 0x23941e58211108e) (w 0x16b416e88fb11be 0x3a437f881f0602 0x7240e281b302ea 0x1c087839d0736)) (q (w 0xcd44798aee82e7 0xd342b08b6f1492 0x172c5b585fb0696 0x260c18087bd05b6) (w 0xe6c0b98601116a 0x3a41b38127021e 0x2342087c0ad02ea 0xbe41cb8173824e))) (q (q (w 0x4c407c89830f86 0x21d20f6c17501d2 0x25d4196843f0882 0x5d40f68983012e) (w 0x1adc05641ed821e 0x40c0b9817506aa 0xe5c0f6813101f2 0x5d4074810f05f2)) (q (w 0x1f042b2837083db 0x1efc46f86010bc2 0x1c18082dd0f6e 0x119c4b18975015a) (w 0x5d4074810f012e 0xe741cd81c9038a 0x4840b941c583da 0x142c24c81271336)))))) (q (q (q (q (q (w 0x1d3c42486010bfa 0x2b417c8367072e 0x7240dd8175021e 0x2b60e285cb03da) (w 0x13ac268832f1509 0x17cc51f80b50d3e 0xc0416d892713c2 0xe6c0e285cb015a)) (q (w 0x25d40f681bb0392 0xe5c093810f08ce 0x25c17c836708fe 0x2162056c17501d2) (w 0x43e05680070bba 0x4860dd81390ee5 0x20b438681c90659 0x216209cc007015a))) (q (q (w 0x5ce05680070bbe 0x2ed45d988610b29 0x1d4c0bac36705d2 0x2b4003885902e6) (w 0x1c0568121038b 0x1c0ba88588243 0x28ba0bac173015a 0x5d43a981ed86b2)) (q (w 0x48400380ad10b2 0x29741ce837082eb 0x2d409c832d152a 0x1c3418089830be6) (w 0x2b44018859105a 0x165205ac0e9000e 0x20742b88579105e 0xd5c1aa87530f22)))) (q (q (q (w 0x5cc2b28845016a 0x1eb41cb8859021e 0x4e6056800702ea 0x5cc2b280b5021d) (w 0x2b400381210f5a 0x165419487c6816b 0x1e442b885790206 0x3a41aa85df0262)) (q (w 0xd9c3a981c50f5a 0x4e405a839b10b2 0x21640f680ad000e 0x2b605a8007015a) (w 0x1dc205ac99b1499 0x10d2087c0ad0cc6 0x22a4087412182a2 0x5ce2e282c48273))) (q (q (w 0x5d6056886914b5 0x17740ba83330ed5 0x2b443480ad021e 0xccc429410f8272) (w 0x1c0878773015a 0x266c1c78342821f 0x17fc28485508273 0x22fc5da81d70552)) (q (w 0xc2c1a1838f1002 0x49c38582e9072e 0xb2a0bac5c708fe 0x49c02780510aa6) (w 0x171c52641c5872e 0x3c6048121038a 0x5f20bac2e902ea 0x183a0e2c1810172))))) (q (q (q (q (w 0xd0c1c788010412 0xe5c0938a630616 0xa3c59c41d785d2 0xc7c1d180e7119a) (w 0x4d41df885f0636 0x40c0b988831206 0x172c53588430f8a 0x7240eb85b90b92)) (q (w 0x2492073c0ad1096 0x264405a41d788ca 0x49c1858343071e 0x30240078007072e) (w 0x98a05ac2e901ce 0xba40ba80b50b96 0x2d63d58397024e 0x39e0568a2b1531))) (q (q (w 0x39c0bac21d1139 0x39e16e80e9012e 0x1dc43ff88290f8a 0x23b440941ed816a) (w 0x3a40f683db01f2 0xe5c09383450ee2 0x150205ac0b505f2 0x30ac3b841ed9716)) (q (w 0x2d405687510376 0x1e9c1aa878a816b 0xb164c9810f0407 0x39c07f88cd059d) (w 0x208c3f6893510b6 0x9ac3d387c10fee 0x29ac05683a3058a 0x2b423d42c59326)))) (q (q (q (w 0xb1452887408597 0xb1605a80ad0746 0x1daa167c8a90169 0x1e943f9881f01ce) (w 0x72444b82cf0f7e 0xe8a073c397058a 0xd5439c42c58582 0x29143ba42cf86b2)) (q (w 0xd5c3a64329859e 0x2a2c2ef432d8f4e 0x1db41d182bb065f 0xdc6177838f176a) (w 0xdc452882c50441 0x20fa110c38f1336 0x8842ee84d30a1a 0x2d407382ef071e))) (q (q (w 0xae40354371815a 0x4c41d1826f1592 0x1d8c36984e5122a 0xb1439a80e30ed6) (w 0x2b4110837114a2 0x1c07385dd0c02 0x1aac531406b816a 0x180403581c913de)) (q (w 0xe3c1cb81270bba 0x80a035c0b501ce 0x1ac05a832f04d6 0x39c177838f176a) (w 0x2dbc4684203821e 0x886177838f069a 0x234407c86b10ead 0xe5c093820314a2)))))))) (q (q (q (q (q (q (q (w 0x80e03580e7015a 0x2dac2fe89a71031 0x1cd215cc60111e6 0xcb452882cb06ae) (w 0x1ac08780ad0406 0x1e244c386f48407 0x88445a87a506aa 0x43c1cb8127176a)) (q (w 0xbbc1c785cb016a 0x80c0e4806b01ce 0x27bc15c83288443 0xd3403582030442) (w 0x39c2e582ef071e 0x2462035c0b5021e 0xc3c1088251158e 0x29440d9859d0b32))) (q (q (w 0x17742ef8a5d0aca 0xba441680ad0a2e 0x1ac42c87730576 0x294442940b5800e) (w 0x2b405a884d0392 0x2d6003806b0ee6 0x3c60481210d89 0x1ac00380b50f22)) (q (w 0x29443b940b585d2 0x1d4c0dd80ad10a6 0x2b6003806b016a 0x43c0568b9f0f59) (w 0x672003c00700d6 0x21845008bb51336 0x1ae2e582ef071e 0x2fb2056c9251639)))) (q (q (q (w 0x11cc2ad40b58af2 0x43e081884281cf 0x4861df83c10941 0x676228845b0ca1) (w 0x6ce02d83cf07ed 0x7320c9c1930fd9 0x8941e442038736 0x28040738af68443)) (q (w 0x882073c30f10c2 0x13c0a24221845a 0x4860818120828b 0x17b42cf82911619) (w 0x127408488308573 0x41c37842c5893e 0xb2e2338a85093a 0xcb63bc8a7f13e9))) (q (q (w 0xdfa122c1c30489 0x279a197cb4504b6 0xbbc12b43718312 0xdee3f4872684af) (w 0x22021bfc4f50945 0xc821ccc2c9056e 0x2cd434142438486 0x65441883e300be)) (q (w 0xc844918235046e 0x40c23384a10f32 0x1840e381348737 0xe7610c824a80c3) (w 0xf0603182c9049d 0x641e283c9091d 0xf3e20c801b0022 0x4321edc2c10b39))))) (q (q (q (q (w 0x436190831d0322 0x6461ee822d0a81 0x1baa213c0651269 0x60c0be808302a2) (w 0x5aa21aca3b001e 0x153c2d7416b81aa 0xf5e1eb849688f7 0xe7a268c02f07a5)) (q (w 0xa964f883a1054a 0x279a269c36d0bd5 0x92c1288189052e 0x116429044eb873e) (w 0x143641884a28a03 0x2c9c0e8846913f5 0x2cc0c3858108a2 0x4dc09985990b3a))) (q (q (w 0x236c0084547800e 0x2f422a8ca0107ba 0xcbc0bf457982a6 0x16e6272891e865f) (w 0x160a2f0c1b10a45 0x18cc309850306e6 0x10741e9867b0c6e 0xfbc05780ff004e)) (q (w 0x282449985230b72 0x38c09b8131111a 0x18f2013c4e50b7e 0x6b409840af851e) (w 0x8dc59841ad81fe 0x10761f188310d06 0x12842d6846f0891 0x23b40998059083a)))) (q (q (q (w 0x40c2df8a8d035a 0x11260dc8bb6883b 0x9d22c1c2e91769 0xf2c5b3427586e6) (w 0x183e0a7834c8bd7 0xee41da82d50701 0x198e14d859a8c6f 0x19d659382b90b31)) (q (w 0x2f422f0c4e50bc1 0x245a34dc55102aa 0xae42cd469f858e 0x14944b881b1164e) (w 0x2d2c43384f509ce 0x15c42ef46ab88ae 0xd2a35bc6f50d63 0x762364c37d05de))) (q (q (w 0xd320ecc9a91142 0x1bc600b82f51032 0xd2c1a782f71031 0x17ec2fe86f10552) (w 0x1bd627583a48de3 0x4c36880a10e09 0x1b8237cc0150016 0x22b436346fb8b9e)) (q (w 0x1b7436a84c711ee 0x10c0008ae10df2 0x16ec02686e90de6 0xcd41be86eb07f2) (w 0x54009800b05de 0x13c02885530e1e 0x222407383448df3 0x2c37586cb000e)))))) (q (q (q (q (q (w 0x26c04c80150026 0xdf437c879f0122 0xbbc0278051066a 0x294438243458e16) (w 0x58e00381628df3 0xd1637086fb0689 0x21f2370cb1d0e09 0x1bee029804f0b9a)) (q (w 0x1d0637289df0e15 0x78419f479f86ae 0x5040a283130fd3 0x20661a2804d009e) (w 0x21ac35e88bd0e15 0x24440c81f50daa 0x5400580130132 0x5041a286dd05ba))) (q (q (w 0x1ada0fac04d009e 0x224c35e85b50b62 0x1bac38583550922 0x7d43cf86c703c2) (w 0x2c02780130282 0x7d636e804d002a 0xd6c35bca2d0d79 0x5400580130602)) (q (w 0x17723cfc34505ba 0x1c2c0a28141075e 0x7d4000804d009e 0x1c2a0fac3450b7e) (w 0x16d42d880e781ce 0x177a0fac1f50922 0xd9c1a582690abe 0x1c2c15d83a305d2)))) (q (q (q (w 0x6ac36a8beb0db2 0x2c00986eb0136 0x1340278141002a 0x24544b68522875f) (w 0x51240cc053009e 0x1ada1d7c3af067a 0x1fa436346b786aa 0x1df418984e50fd3)) (q (w 0x4c00581f50da2 0x5141a283af002a 0x206407787e8903b 0xc4c0d58145103a) (w 0x1b441d786dd0efa 0x54009800b03ea 0x1340278141068a 0x1e64081890883eb))) (q (q (w 0x16c44ef8948875f 0x1fa604c8053009e 0x222428d8b3d093d 0x24408183af0262) (w 0xd142df809b0132 0x1fa42e68be28263 0x1b4400386e50e16 0x5400580130df6)) (q (w 0x2d0458e88308df7 0xdfc1ba83730e0a 0x1c2c4ef870f09ea 0x2c009877d068a) (w 0x7dc09a86fd002a 0x1bf408180910356 0x7d436586fb0132 0x7de1a285bf002a))))) (q (q (q (q (w 0x57407089c10db9 0x5400580130d8e 0x15c404447e98132 0x177c044c4370832) (w 0x7dc38587e90306 0x1bec37e81310122 0x4c3be81f50d96 0x7de1b380150016)) (q (w 0x13d42ee86030d89 0x1c3cc86e50e16 0x7dc44986d10ae3 0x1b2c1a286fb0dfa) (w 0x2c009877d03ea 0x1c3a041f7802a 0x27041c186e48e83 0x57c0b7815d0742))) (q (q (w 0x1d0444480f71126 0x4d4011861b0c8a 0xb9428d86c50dba 0x26ac28c8b3f05c6) (w 0x24437480431246 0xd14081809b0132 0x2c009877d0dfa 0x1bf409881f7002a)) (q (w 0x2c009877d0df6 0x3de00a81f50d96 0x2c00985710689 0x2c009877d002a) (w 0x4c600a81f50d96 0x12442da853d061d 0x2640988889092e 0x1c120b7c0910136)))) (q (q (q (w 0x11b456c84550afe 0xdd4290849f0b4e 0xa5c374804309ea 0x2cfc08182dd0642) (w 0x10620fbc3450b7e 0x1441c5889307ae 0x264098888900a6 0x7dc36280910136)) (q (w 0x1b2c07b816f0dba 0x2c009877d03ea 0x232c0be4131802a 0x1b54584824c82df) (w 0x121c108802f025e 0x11945e5830f090a 0x21f425d86d10b6a 0x1ba4379816f0b92))) (q (q (w 0x1b1c0da81c70356 0x12dc2778523037a 0xd1407b8053009e 0x543be81f50d96) (w 0x2f320fbc00b0026 0x21f425d86d108ca 0x54005804f0026 0x17240b743d780a6)) (q (w 0x1b1c0fb86dd07ae 0x13bc29181ab037a 0x13c09886fd096e 0x2c009877d00a6) (w 0x3dc00a81f50d96 0x4c60e3870081ef 0x7d607b84990995 0x1b5431e89bf0e09))))))) (q (q (q (q (q (q (w 0x543be81b5038e 0x7de377800b0026 0x1bcc02185e306f1 0xc8414b81f687af) (w 0x7d41a285bf063e 0x5ba25bc0150d96 0x93c36a43d787ae 0xd1418c83d70522)) (q (w 0x1bcc10e89b687af 0x216c36a83450dd2 0x6d40e381ab07ae 0x1df40de86c70392) (w 0x2274096800b0026 0x5436584b70252 0x173425f43d7868a 0x13c23883d70a7b))) (q (q (w 0x13340fa86fd00a6 0xa3c0fb43d781ee 0x250410889d7049a 0x1b2c0fa86d50dde) (w 0x4b41eb86dd002a 0x4b600a86cb096e 0x1944eb80af0499 0x12fc27786e0815f)) (q (w 0x1df4029804f0b9a 0x11c400a800b0026 0x7d437e86ef025a 0x7de516870a825b) (w 0x4b607b812d0999 0xf5e07b847f0999 0xf5c44484710a79 0x1bf4029804f09de)))) (q (q (q (w 0x264048809b03ea 0x4cc02d86ee87af 0xbc5fe86ee896f 0x4c433c84b70046) (w 0x2eec2f88375062e 0x2c009877d07ae 0x7d42df80150d96 0x4b417282e30b52)) (q (w 0xa7426643d7868a 0x1bf42e482db01ee 0x4c1eb86c503ea 0x4b609680150016) (w 0x2fac35e41f58876 0xba4073429d970e 0x7d409680010b8e 0x1af2073c3450b7e))) (q (q (w 0xb7436a88af03ee 0x2c37580e70dba 0x7d61a280150026 0x7de36c886b0da9) (w 0x5f404381550831 0x273404443d78306 0x2c0f081830bbe 0x28d42ee40898122)) (q (w 0x103c5a684f508ae 0x1df404486c70f3e 0x1bbc00a800b0026 0x3dc09684c30dfa) (w 0x7d41cb80e70dba 0x28b40fb40898e16 0x1b7416e80890e16 0x3da044c34501ce))))) (q (q (q (q (w 0x4fa073c0891056 0x13402786dd067a 0x7844c741f583c2 0x25a458041f7825a) (w 0x1c141ef86d9057a 0x1b540f0805300a2 0x4c00580890efa 0xf7e09686ef002a)) (q (w 0x16d45c983a70695 0x25ac25f85910ac2 0x14c028804f0b9a 0x22f40b788bd0136) (w 0x1bf40fb83df045e 0x7840fa82f901ce 0x4c00a86c7025a 0x29a42ef40e78016))) (q (q (w 0x5be00580910b4a 0x4fc0b78941067d 0xc4c096804d009e 0x19bc0c0416f868a) (w 0x1ac420c81550bbe 0x1b5437c836713e6 0x5400580130dd6 0x1b520fac16f0356)) (q (w 0xbfa0fbc3a30576 0xb741aa8ac105fa 0xda41b58bcf0dba 0x4f40fa86d903ee) (w 0x1bcc021816f0356 0x1b4409680f70dd2 0x1df437586c70112 0x39c00a800b0026)))) (q (q (q (w 0x26ec25f40e7868a 0x39e073870a827b 0x4fc2d981ab0279 0x119436e833d0616) (w 0x1bf4446848501de 0x14c026804f070e 0x1df407384e5025a 0x4c00580890da2)) (q (w 0x75c43c413d802a 0xe1c37e85c9090a 0x13c09e86eb0002 0x4b41a285bf00a6) (w 0x1b443be80e709ca 0x54009800b0112 0x12fc2da8912827b 0x1324029804f0b92))) (q (q (w 0x13bc36a8b870d7a 0x2d240e186dd10f2 0xd142df86eb0002 0x1df4073812d01ee) (w 0x4c00580890da2 0x2d6c09640f7802a 0x8d4086416f81ee 0x10c30e88630c96)) (q (w 0x4361a286e90de6 0x25aa0b7c2e902dd 0x4342a588bd0b22 0x1af437786d5079a) (w 0x1bf41ad870b0062 0x25fc26f8a09113a 0x1b7416e80ef13b6 0x26c029805102de)))))) (q (q (q (q (q (w 0x4b409383450b7e 0x1b443be80e709ca 0x54009800b0112 0x1c2a044c0f7027a) (w 0x118a073c089080e 0x22a436240f78862 0x54009800b0112 0x3b4382410d8e16)) (q (w 0x39c3758007021a 0x43600a800b0026 0x98a073c0e70dc9 0xba409383970626) (w 0x1b1a096c0e7068a 0x5040d581e3053a 0x1b54073804d009e 0x540058089098e))) (q (q (w 0x222409686cd0026 0x24404d8099021a 0x4360c383a0809b 0xc4c1cb833f0289) (w 0x222407086cd098e 0x24404d809912fe 0x5436383570602 0xb74073800b0026)) (q (w 0x2241a2804d0dba 0x14c028838a8123 0xd5435886bc80a3 0x14438784d30e16) (w 0x10c00a800b0026 0x13436e86e90de6 0x14607383450b7e 0x2c00986b70e15)))) (q (q (q (w 0x1b52029c6dd002a 0xd9c29681030486 0x78c1d083a50d96 0xbfc04d804f0356) (w 0x14c26986c505ba 0x1ba407380890122 0x1b742df86f30086 0x2c0098345009a)) (q (w 0x22bc36a400b802a 0xf5c1a282dd0db2 0x39c04880510016 0xfe2005c04d0dba) (w 0x2c38340138b76 0x5659d84ba8017 0x1f2a021c4510365 0xaf42cc404d8016))) (q (q (w 0x1c3e586d0809f 0x14e26383ce80a3 0x72028c00b00a1 0x402986d10142) (w 0x104c20a85e30026 0x14438f83970812 0x38457d40018016 0x13e450f85228027)) (q (w 0x2261ec843880a7 0x177c52f853911b5 0x2661ad8bf28123 0x26e3ec89df10a1) (w 0x902073c9eb061d 0x2c051412d853e 0x4f600583808147 0x22da0a2c00b1145))))) (q (q (q (q (w 0x2c1c2416f8016 0x75e00587f88367 0x1ff20fac00b0811 0x2c1e441f78016) (w 0x98e00584148487 0xf1214ec00b0825 0x2c3f1429f8016 0xe060058920868b)) (q (w 0x29321c2c00b1261 0x2c57a43878016 0xe8600588d88717 0x301a1e2c00b0d4d) (w 0x2c03543c98016 0xfe005803e80d7 0x8821e7c00b16b1 0x2c19742218016))) (q (q (w 0xf5e0058636865f 0x39a005c00b03b1 0x11c443b40e785d2 0x39e0ad80e683b3) (w 0x5c12e800f0341 0x24604888508343 0x308a058c10d0161 0x864275410d894a)) (q (w 0xe721ecc355074a 0x1a540ac439d857a 0x101e09e834c87bf 0x26ba204c29504e1) (w 0xb7c17080ab0046 0xc1412882970312 0x1e0c5bb88af073a 0x2f544e283550432)))) (q (q (q (w 0x104e425876b108e 0x4dc09981b9119d 0x6e6516884a826f 0x177c3a584371549) (w 0x15b4437441586b6 0xb7443585df082a 0x212c209876b0f7e 0x95a20ac1b90f12)) (q (w 0xe7420cc23106fa 0x1dac3c487d70676 0x6e42098415108e 0x10c64eb880e882b) (w 0x1cac4238afd101d 0x1e2420a876b0432 0x10c439544158372 0x10c63c482bd0432))) (q (q (w 0xd6c3a588c51399 0x15fc34688bb05fe 0x17422885dd110a 0x207c12885990b3a) (w 0x86426786ff0fe6 0x203c2ef8565057a 0x10c642387890862 0x1daa21cc40b0d35)) (q (w 0x104c0dc84150862 0xb9c0b441b99096 0x2fc43d241698672 0x20cc003872b0372) (w 0x1056110830e8827 0x171c09d82e908f2 0x62c2fb847c8863 0xa041a683510bba))))))))) (q (q (q (q (q (q (q (q (w 0x171c174813b0862 0x104c42581b90f4a 0x21bc2b985408827 0x8b41ee88db16ce) (w 0x10c642581b90f4a 0x8943be84751295 0x104c1748527061e 0x104e3fa81b90f4a)) (q (w 0xc4223cc5dd1095 0xcf45ae8b5b0956 0x1f5c252c1b90f4a 0x10c43be44ab8826) (w 0x1e9417582ed0863 0x13f40cb44b78372 0x9444d7812f06ea 0x12fe08182bd1536))) (q (q (w 0x37c25f81150f11 0x266c3a5841d0892 0x8240a48431018a 0x40c13a834b069a) (w 0x1fcc40f81d9107a 0x299c3df85bf0dfe 0x1cac3b58a3d110a 0xe9c18782110956)) (q (w 0x1e9442584b70616 0x104c3eb84790372 0x5262ef884a822b 0x1f5c42589df1099) (w 0x15cc0a4441d8826 0xe9c2c141499096 0x1942a344318bba 0x112637f87f3103e)))) (q (q (q (w 0x2a342248a570555 0x16743f9881f01c6 0x3082155c5990afe 0x1cac155874b0862) (w 0x15943c482bd094a 0x21bc26785df145a 0x104c3eb876b1402 0x20cc42581b90f4a)) (q (w 0x211c0a4841d022a 0x53c19741159092 0x5260fb838104f6 0x25ca0dcc4ad07cd) (w 0x2c418f41f784c2 0xb7404b8b550602 0x7140a2817c8163 0xaae58183d4838b))) (q (q (w 0x2c3a197c06507e9 0x119424a43d58986 0x10fc1ea881b093a 0xf561e580970882) (w 0x3e408c87ed0f6d 0x300c1b382ad133e 0x17344168509116a 0x165c303889e855b)) (q (w 0x208c15680a10f9e 0xab6221843d1052 0x120c58082470605 0x286c29088230b52) (w 0xab408a84410886 0xfc41ea88171136 0x10fc197872307ea 0x227a209c097087a))))) (q (q (q (q (w 0x208c49f85971486 0x104c4148443087a 0x205c44d82ad022a 0xcbc39183f107aa) (w 0x1d8c21f843d012e 0x27404981d6855b 0x104e303811487ab 0x4520f4c1e90229)) (q (w 0x180408a441d8c0a 0x110626381148863 0x452221c5290229 0x78c08a41e783ce) (w 0x1126284811483c7 0x45223cc5070229 0x131408a44a58a16 0x12de26081148957))) (q (q (w 0x4520f7c1ef0229 0x77408a44bf8a0a 0x7c60f8811483bb 0x452260c5350229) (w 0x14bc08a44c58a62 0x4562998114898f 0x144a266c5170a21 0x145c26544d38a2e)) (q (w 0x7ce28b81f28997 0x1822264c5170991 0x17041bf45058a2e 0x6362e1818c86ff) (w 0x10e213ac5c304e9 0x6241ca4439945a 0x141e1c785a0872b 0xb12101c1890405)))) (q (q (q (w 0x171416542c58b8a 0x9e0de80268597 0x1d8a284caa30ce9 0x142e4118a59058e) (w 0x1ab45ae89d70e45 0x1e04108822d057a 0x208c44a8a0511c2 0x201c156879d0ec6)) (q (w 0xcf419787228a23 0x1d8c21f843d0a22 0x1f3c40382ad0f3a 0x7bc0a142ad8a16) (w 0x10fe2f1860a887b 0x142e38a80070ef1 0x16da288c50f09b5 0x44000451389b2))) (q (q (w 0x145e4e880190036 0xfe43ed45298ae6 0x3400b822e8a5b 0x14be15688de802f) (w 0x187a298c2ad119d 0xab43464533855a 0x14f615686328a6b 0x18d2047c2ad011d)) (q (w 0xab43114547855a 0x160e15686908ae3 0x18722c8c2ad0d49 0xab430945a1855a) (w 0x170615688808b4b 0x27c22f8c2ad14f9 0xab454c4601855a 0x74615681d08c0b)))))) (q (q (q (q (q (w 0x3f2303c2ad13c5 0xab456b40fd855a 0xde615683788c13 0x2caa309c2ad15bd) (w 0xab4584461b855a 0x187e15689e48c3b 0x2e02166c2ad0599 0xab44744623855a)) (q (w 0x2a615680a88c67 0x2f9a0e6c2ad0399 0xab447b4635855a 0x19161568b0c8c6f) (w 0x63a17ec2ad05f9 0xab4431418f855a 0xdc615683708c97 0x80a15cc2ad0571))) (q (q (w 0xab41cc4203855a 0x19be1568abe8733 0x9a33ac2ad0de9 0xab42754027855a) (w 0x19e615686aa89d7 0xf62152c2ad0549 0xab409b43d9855a 0x2c615680b0826f)) (q (w 0x14ca156c11315c1 0x2e242ad468d8c2e 0x111c1a646919802 0x111617483c7088a) (w 0x6415e88db0ecd 0x28042b9853f0b3a 0x115c2dc85df127a 0x111c57e8734888f)))) (q (q (q (w 0xb2430e44478422 0x275c5728aad049a 0x1dec3aa81bd00ca 0x84406284470e6e) (w 0x1ddc57e8758888f 0x1de457e875a8b73 0x21842bc80188d2b 0x1b0c3b884471402)) (q (w 0xcdc2dc822d044a 0x2bf410883071226 0xbc09944478422 0xb24057861d0206) (w 0x26fc556824d07ee 0x1d54062806513ae 0x16e422386bd0ef6 0xc1c4898211066e))) (q (q (w 0x2be22b822d044a 0x1d9c23a8af70ee1 0x1a540038af900a2 0xc1c4898211015e) (w 0x62057c22d044a 0x2692183ca0110c2 0x38404c433785ce 0x15e626b84d2888f)) (q (w 0x16420e2c1550389 0xd6419945b98ad2 0x1a6e0f483b68d2b 0x1772156c5cf0559) (w 0x28b441c46a58862 0x1aae1cb83428d4f 0x5121e3c3c70bbd 0x1e84174817d0172))))) (q (q (q (q (w 0x2e6353878506aa 0x288a1e3c3c71071 0x177418486ab071e 0x79c1e382690412) (w 0xd4404a8397079e 0xd540bd87a11072 0x25605c86a70f0a 0x2e404a8145177d)) (q (w 0x28a04ac155176a 0x150205cc1dd03e2 0x184c24f4145904e 0x79e11888ea83bb) (w 0x1b420f8c13d0695 0x82644a887b1566 0x9421e3c5dd1071 0xe7a02bc2c900ae))) (q (q (w 0xbc182461386d2 0x28042ca46a78062 0x166c13685968d57 0x1ab604b893a84db) (w 0x1f616a807d0515 0x1ac610e80e51139 0x1d322d1c2ed0b45 0x9641a546b78142)) (q (w 0x13d44b242598bbe 0x1b2e27a87d10d8f 0x93c1268bdb05a1 0x14cc292866707da) (w 0x1cd436581cd0a7a 0x127424f81070632 0x1b3c39f8127072e 0xdd42dd84f51776)))) (q (q (q (w 0x119c35146cd9156 0x107c3228ad90d9a 0x7342b88b1d0a46 0x40c18c87110d96) (w 0xdd4367873f09ea 0x1b361b6873d06e6 0x2d44593842307ed 0x1b3c3a686d188ae)) (q (w 0xaaa36ac73f031e 0xfdc12884230062 0x1b5422c86c70a02 0xc8456c8235031e) (w 0x16b42d3846f08da 0xdd4366849f150a 0x1b3c39f84f50b7e 0x1a2c01880568557))) (q (q (w 0xfdc21186450c96 0x8d40c784550a42 0x424083831d0532 0x167c46385d50ba6) (w 0x1cfc15588ab10ba 0x15e27a85bf0d9e 0x1aec214859d0b09 0x148434186850b22)) (q (w 0x174c24e845507c6 0x167c36385a70baa 0x13d424c8b471156 0x2cc290408b8116) (w 0x22741af82708557 0x15ac30b81fb03fe 0x1acc276848307a2 0x14d4339859d0d42))))))) (q (q (q (q (q (q (w 0x160c34585a10b4a 0x72c05383f70846 0x22c3638b410382 0x11542908525020e) (w 0x424463831d0532 0x2d1c2cf85d310ba 0x22ac2ea8c270932 0x8e2045c4f50b7e)) (q (w 0xfdc0c780670006 0x1914312865f0846 0x22c29e808f058a 0xc7414c84550a42) (w 0x41c2d385d50ba6 0x22ac2cf88c70212 0x16fc6138b4710ba 0xe28c84f50932))) (q (q (w 0x19e2d68317093d 0x181c1af82770599 0x4bc214842b113a 0x19e458e86d1164e) (w 0x2f640fd876d10ce 0x12645a3836d0472 0x17c4320883108da 0x2af4098808f0cbe)) (q (w 0x169c56c837306ea 0xc0338321093e 0x13d408185bf0946 0x153413b82d08117) (w 0x16141af82510ab2 0x1ac406f802d0052 0x19430e88ed0da2 0x190433386bf0116)))) (q (q (q (w 0x20c429e808f15b2 0x169c237846d0be2 0x127c25181310642 0x40c5a38abd00ce) (w 0xdb427a84990b7e 0xa6001837306ea 0x22e0e684ed0a45 0x29e290816d0a49)) (q (w 0x9dc207803307d2 0x199c168808b00e6 0x17c429e861d0cfa 0x13d40c782510d8e) (w 0xc1b9837506da 0x13d43638b4e8067 0xff42ac803280e7 0x11b456c88310b0a))) (q (q (w 0x127c25185a708de 0x2d1c0148319150a 0x1cc04786bf0932 0xdd427a85bf157a) (w 0xae2019c00306e6 0x139c3228591159e 0x148429281cd1696 0x12645a3849b07da)) (q (w 0x161206fc4f5157a 0x16ac56c82050ab2 0x185406f849d0b4e 0x1afc24c8b4700ba) (w 0x37e27a8abd011e 0x22c23080a704ed 0x2b642c283fd0ab2 0x2c4c4a985a70042))))) (q (q (q (q (w 0x37c41882c500d2 0x934125810705a2 0x1a4c35f80330642 0x23c33e86250cce) (w 0xdb403985f10a7a 0x2af4014837306ea 0x16fc27a800300ce 0x86c4da86148043)) (q (w 0x3064019c24705a2 0xb141bf846f0632 0x17c41b684f51062 0xdcc29e86670c4a) (w 0x147c0b840a786ea 0x1e41f880df82ee 0x126c54d8b4306ba 0x94190861501ea))) (q (q (w 0x18ec335862f031e 0x52c5d584670c82 0x96237864f08da 0xac1fb835d01bd) (w 0x1874018821b005a 0xff40458025049e 0x2eac019814b0b0a 0x119c237846d15b2)) (q (w 0x193c29984f50b4e 0x14f4333867d0c82 0x1912012c08f0d7e 0x14942d781cd09ce) (w 0x18541f681fd0a42 0xc640198a75049e 0x9424f849d020e 0x17c429e8667014e)))) (q (q (q (w 0x2d1c1b9837506da 0x13d40338abd0932 0x14940e084ec804b 0x5c427640338a42) (w 0xff401980b30a46 0xf8c34286bb0b0a 0xac10e835d1706 0x52c018821b005a)) (q (w 0x193c320867d0c2a 0xc4310402b9682 0x14045c183fd0d46 0x1ae41f1858512e2) (w 0x11b456c802b0d06 0x127c25185a708de 0x2d0418c8235150a 0xdd41b680250d96))) (q (q (w 0x2d1c014800306e6 0x13d42df8abd0932 0xae2a68584804b 0x1914162842916a5) (w 0x1afc0158ad90b4e 0x940398021011e 0x2d1c001837306ea 0x13d42df8abd0932)) (q (w 0xb1421488668043 0xdcc1ba85a70c8a 0x2af424c8b470006 0x2c72012c4f50b7e) (w 0x12645a38679039a 0x732015c4f5157a 0x272420f852109ce 0x254c57f857f164e)))))) (q (q (q (q (q (w 0x2d1c0158831058a 0xae27a8abd0932 0x11b42d086a10065 0x2a1424f854d0852) (w 0xc642cd85210b3a 0xac36582c908ba 0xdd41b684f50042 0x2d1c014800306e6)) (q (w 0x148a010c5bf0932 0x1b1c20840318556 0xdcc014802b08ba 0xc1b685bf06ea) (w 0x12144b782c48053 0x1db2015c03108ce 0x1eac010c0210052 0x10a434781dc8053))) (q (q (w 0x1e3c0328a930206 0x5243b887310b3a 0xedc1da833d0562 0xc1b683670fba) (w 0x16fc55e84570042 0xce27a8b1d0356 0x15fc01980570e69 0x132c59e403390ce)) (q (w 0x1414019885080af 0x92019c5e30042 0x2b642cd85970d8e 0x84019885108ae) (w 0x40c0de8bac804b 0x1f7419e87310ee2 0x94010800306da 0x10ec3984025979e)))) (q (q (q (w 0x40c098850c8067 0xba4185833d0e62 0xdb427a85bf0fba 0x84001837306ea) (w 0x14d2012c029004a 0x15541f180298d0a 0x89438f40678b5e 0x15c41c40738a4e)) (q (w 0x1cc40818799093e 0x16fc01084f50932 0x1e610c876680af 0x1642033c5e500cd) (w 0xf8c56c86830ba6 0x2b3c56c406780ce 0xf043b8408b8ba6 0x19c2e080a790a2))) (q (q (w 0x21d43ff84e309ba 0xac233808b09ea 0x13d441c8a850632 0x84001837306ea) (w 0xc4c16e85bf11ce 0x734291402b804a 0x2c742c2408b8062 0x100c2368ad9058a)) (q (w 0x1afc20f84ed0c8a 0x17c404781cd0cfa 0xdb41ba83730116 0x11945f2408b89ea) (w 0x11640538319093e 0x1ffc0458b411026 0x49c0af802108fe 0x9418982dd11ce))))) (q (q (q (q (w 0x15c27a80030b7e 0x19e440940038056 0x1ffc001875110a2 0xc4c16e85bf11ce) (w 0x1d12001c021004a 0x177c2b685731126 0x8600184410ea2 0x1cf4015c4130bb9)) (q (w 0x1d343a380ed0117 0x49c00180210ea2 0x20c402188fc8043 0x1d341378547164e) (w 0x217414c84fd09f6 0xdb40b9869d0636 0x40c367873f0b7e 0xc04580210e22))) (q (q (w 0x77c4b040218ea2 0x266c0b783910726 0x23bc06082d88087 0x442bb80891236) (w 0x20c0208b9b03ee 0x28b4428404187ba 0xacc29940898f16 0x294c2ed408b857e)) (q (w 0x29e23f816306aa 0x58a060c38f1769 0x1db206fc47f064a 0x12bc08640ed8432) (w 0x74051828101eb 0x99c13285b712aa 0x2a1c4cd834d0ac2 0x172c1c78801117e)))) (q (q (q (w 0x2d5416d87c10182 0xd5443080ed05fe 0x1c396847f183e 0x29745a4874d10a6) (w 0x30642885dd01be 0x3ac0b384090c65 0x242c5bb8219174e 0x1fdc381876d0466)) (q (w 0x3b623a824281bf 0x1a32086c3550111 0xb7c1708023052e 0x2e9c128824b036e) (w 0x2ddc45785450432 0x1c0c3b68233165e 0x214460f810d0fee 0x2dcc2218490821b))) (q (q (w 0x30441a85dd08e6 0x177c52f810d10a2 0xd5406f40c190a2 0x226060874d0112) (w 0x51a060c36d0161 0x29a06fc1ef0882 0xab2053ca230142 0x1af2086c24b0462)) (q (w 0x4c60b48229044a 0x5262b9856d0031 0x10f20a5c19f09b5 0x15b461241678882) (w 0x35606a861c82db 0x260424682110bd5 0x21ec098417181d2 0x4c619c82e70612)))))))) (q (q (q (q (q (q (w 0x2b4a0b9c7750a16 0xb9c2db4177844a 0x19220cfc5cf0eea 0x5cc3c2819f08e6) (w 0x5ac03441738f1e 0x19ec34086110c56 0x85421283ef07a6 0xa6c12585990b36)) (q (w 0x62429786a7052e 0x67e50380ab0666 0x2da43c28c150f0d 0x1b5c33b8bab1582) (w 0x1e1a0dec0970ef6 0x23240ec84650942 0x3bc2f941dd85de 0x191c08581dd0f0a))) (q (q (w 0x195c0e788a50c2a 0x1e4449f83ed037a 0x166c53a877b033e 0xa5c12582150536) (w 0x62418986d70a5e 0x29fc1998a070156 0x5cc3aa8779012e 0xf7a0cfc77f0e2a)) (q (w 0x5ac50880650c2a 0x92c53a8215033e 0x1b5c29782970536 0x62453f83130ef6) (w 0x1de450380ab0666 0xf0a0cfc75502e6 0x24fc4ad854d0bca 0x3cc03480050192)))) (q (q (q (w 0x8c09781cf1176 0x18a432186770ca6 0x2ae4300853d011e 0x2ac0cf86370142) (w 0x62453f877b0dae 0x25c3aa8333140e 0x1522002c77902e6 0x12442be83e70b62)) (q (w 0x2cc220859b182a 0x1e14118866f0396 0x281c0c483131582 0x1412782971526) (w 0x5cc3aa833314fe 0x1b5c5e287150ef2 0xa5c54983130ef6 0x94410e8333049e))) (q (q (w 0x1d543bc8a7f000a 0x2abc30d408f82e6 0x2a4c14b821d011e 0x624002824f04a2) (w 0x1dec36b8a070666 0x5cc3bc875514fe 0x28421c8094800b 0xbbc03587910656)) (q (w 0xbe43bc832910c2 0x1e2c0b980051476 0x109421083f6800b 0x5b426c89a4811f) (w 0x1417788e30bbe 0xdd427f40058f1e 0x181204ac5ed0bde 0x5dc4a040b38be2))))) (q (q (q (q (w 0x3ce1088a6e8193 0x9320b9c2e517c1 0x5b2016c023005a 0x1dd20cfc5df11b6) (w 0x5de108817716aa 0x1dda0cfc899033d 0x1e3a0bbc00502ee 0xe142db41bd833e)) (q (w 0x7de2bd854083bb 0x15020fdc1a30af1 0x7fe22b81fd9386 0x2d9c43089cd138d) (w 0x15422b83f70796 0x3e4108813f0efe 0xe9c3c587ed113a 0x7843c785dd0826))) (q (q (w 0x816002877706ce 0x1e1c00183830f21 0x3e40a181670986 0xcf456a421b8fda) (w 0x1fb2133c775048f 0x22137c13f01f2 0xd84338822f03f2 0x3c406e801702ee)) (q (w 0xe5c3bd86d70f0a 0x86a004c03705f2 0x1e34133836703c2 0x2401bc0050eee) (w 0x99c137820502be 0x143bb81e106ce 0x259c08086bc8013 0x1ecc03684c9138e)))) (q (q (q (w 0x1e3c09e8413139a 0x216c118800904de 0xee43f680f90286 0x143bb826706ce) (w 0x1522004c03703c2 0x273432440378ac2 0x50e23a82208203 0x5de3c582c70ea9)) (q (w 0x65a0cfc19f0f09 0x3fe07f818d09f2 0x185445882b51139 0x1a943c8420589be) (w 0x86e0cf878b0142 0x2b3a117c3691751 0x8bc4e442678aae 0x217c2cc859d04ce))) (q (q (w 0x1cdc12a878708ce 0x1dec36b82dd080a 0x1e2c05087910b7e 0x86c00287770aca) (w 0x5b4267819f0f1a 0x1dd20bbc1770bbe 0x5b40ad81770192 0x12dc24840c98bbe)) (q (w 0x3243c7417788e2 0x2ce30a80b28193 0x86e3f883dd0689 0x68c266422f83b2) (w 0x10ec3bc41a389ae 0x91c38a42718192 0x1de2123c0c90ef2 0x111213bc0c90056)))))) (q (q (q (q (w 0x9c39b816d02aa 0x1e44001877b0f0a 0x3243bc85dd0c06 0x9dc3c680050eee) (w 0x177c36b81bd048e 0x6d41ba80fe82db 0x5b60b6878e81ff 0x40638a81e10201)) (q (w 0x1de44bf89830e6e 0x1dd40de87850192 0x1e3c002877702da 0x17b427785e882db) (w 0x152c2e9857f138e 0x1e3400287770b7e 0x13bc2f489c6836b 0x160c30f8a4102e2))) (q (q (w 0x28241b08673036a 0x5b40af886101d2 0x5c63c7877b0192 0x1e420dac61d0641) (w 0x1e3413b800313be 0x3243bc80050eee 0xaae13b878e848f 0xb32156c5dd0f1d)) (q (w 0x17bc2cd83730152 0x282449983cd164e 0x243444681b10382 0x180c3c8878b08ae) (w 0x3bc15584e5055a 0x1ddc2df877b0dae 0x1cdc0648779000a 0x6f43c2878f0f1a)))) (w 0x1c18efe 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,729663412842258497),(1,572023679639806007),(2,12282331180),(3,5704785945),(4,477902588161237931882223706156),(5,106115154419865),(7,11611168925),(8,128657491853445),(9,436878302859436054),(10,609131789255712101706524459154),(11,98967590576275),(12,128657491853459),(13,128657491853475),(14,89070240825456),(16,5755956174676348559388),(18,4686017983609290809396),(19,2454411748404514850545819638243334),(20,1472735358306844738),(21,16980123744),(22,22542538678277),(24,53332622934033),(25,138551418593304),(27,1108014714238361766),(28,64987621946024666032447634),(31,108312969625746),(32,7859177761647487066245),(33,1148513023272624275),(37,5369307143),(38,117108861190276),(39,508967238280519721),(40,729663412841750553),(41,4686022498754461663263),(43,5608382222087343497271),(48,436889297707253777),(51,1416257949502596333625059051612359753384583218),(52,9740205143287027277828),(53,140204712583325),(55,972878684850667652),(56,1703885830812074789711195846787076),(57,6678523086136440668184),(58,6044437859611112135346938745995293),(60,954809304048050213),(62,8707732492637753712773),(64,16510501027),(68,7516725301),(69,14610114067294798987270),(71,59928551694344),(72,1745008),(74,7099157834924654560267689219768375),(75,974901),(76,238715522013962260),(77,17113677888),(79,106113409425548),(80,69826572361793),(81,11678236816),(83,628950011599185539733217878069),(84,16118715076226189519397163910822076422),(86,4990005140191114753832524116992032),(87,55919497621687349621104665),(88,19949674379627129561587718),(89,1416257944351127874002426289137878434924511236),(90,1139541012483776632),(92,106114550341728),(95,238718271061565469),(96,38385830035749170777071622),(99,1724210330679367463498384385695748),(100,11543257132),(102,10323059685930748125403900486127811574508193628164),(105,14430150837),(106,10967246628987793886212243917952385028),(111,7859182271293690019936),(115,120408671354992),(117,119988322837214792702468102),(118,117112149655684),(121,743134073442320409),(122,67405547493813114903863429),(123,14026932365),(125,531454995149824019),(126,215421515808933400127878594564),(127,572010482681241625),(128,9334921790593652064280),(133,10256632915856673923090),(134,55315034657855527914381348),(135,1135024757532729367),(136,117108659921043),(138,9445732883617782431840),(141,138546988621889),(143,819742003801809042),(144,531472589282271257),(145,963870386419859607),(146,1004420376862843026),(149,1512804170622910521365),(150,100067437764770),(152,100617461899308),(155,1338775221149233074594139678507012),(156,9408704270435689365651),(157,16510501045),(158,12953575568),(161,117112149811365),(162,129756600500365),(164,139104127500435),(165,999919527893655703),(171,9335119983066211352600),(172,101553938307238249435103248),(173,14698250387),(176,382851050518061083),(177,954832945695694908),(179,7859182271293690134624),(180,100617461899397),(181,32988905807891),(182,11543216172),(183,17114325136),(184,35726491349923002071385961021892296729),(185,531454995149791251),(186,247727119315140613),(187,14430150752),(194,12953043064),(197,12215214247),(198,571991241227755547),(199,180759195041015678651917811721),(200,129756667748485),(201,427876053152079903),(206,172883050800909705851671127187664360685574),(207,139099764326444),(208,119858714222755),(209,122609909063777),(212,12349513848),(214,247715023881969684),(217,106115691372688),(218,19607451713049867542484281890147794948),(220,14967005383),(222,14295597100),(224,94568469405740),(226,14698299549),(230,158470228893074475671022075910),(232,237703832053155936910962720774),(235,869290397003915408),(236,14430150834),(237,981896880563921043),(238,135254628778116),(241,88521223381088),(243,135255902707751),(244,106113677893728),(246,981892482517467299),(247,106113677860960),(248,106114818850960),(249,5940563246247708852321),(250,112710814679172),(251,9298212967625759490212),(253,139652943274081),(254,882795694502051888),(255,7231862329361950122032),(256,12752167082),(257,155998882765956126695959429126),(258,973048679308403792887886921734),(259,100067236438181),(260,116560582058068),(262,292766963879616529),(265,7583834119),(269,1745075),(271,382838957232463877),(272,116010624786578),(275,14228693133),(279,1761493),(281,4362477613),(284,1324083581899038754),(285,1324087980348203042),(288,100067236438178),(289,116009349562500),(290,436884901204434973),(291,139099764351020),(292,2398315445104255746056),(298,140202431144093),(299,104465954168998),(300,76471568655047027172155404),(303,8670771450496058425507),(305,129203489095812),(307,531485786106380338),(310,508967236401602605),(311,55616491349502043032576053),(312,99517346291756),(314,572019278774394921),(315,139099764424748),(316,6641264762432900202525),(318,6641336832673469333552),(320,117661972979867),(334,120407396073604),(335,108312768168068),(338,980486898678050869817567739910),(340,131403183644834),(341,11543511084),(342,17181278252),(348,21103888029793991583204930840321720326),(354,28412966863747366621921296),(357,20106480198176855000641325959204618244),(359,810733699196231725),(382,16118228248874171040719107805424009222),(387,16980328595),(401,88515048620080),(403,114345842532034600351768466014761019031556),(406,475420963065122413234861973529),(407,360328107062009881),(408,101167352012950),(409,508942496182009897),(411,14094360757),(418,14295654532),(433,8191340772506371031191),(439,135254024708228),(440,29016544167688114276597769),(443,21103969179245190470663636960839802886),(444,38083524784854321131028486),(445,954846692409614360),(448,106114751766686),(450,14698307716),(451,1107983375740846212),(453,972894629849899172),(454,48362825332466680728993828),(458,572022027553349663),(460,2292174755704602402217194485432326),(461,19607877717934596599143690807701348358),(462,508935897971236902),(464,869295345343078544),(469,238718271061565460),(471,29319882611912367979831316),(477,89070240825411),(480,508946892819054609),(482,7933059319582954913945),(483,17181605972),(484,100616925061273),(487,95668317429913),(490,106114281889949),(491,1153027619828375712),(492,237704134542932819841810399256),(493,508966136890007597),(497,21878079559),(498,21878194247),(499,1753287),(501,139102852120628),(508,8523808833),(514,382841706145816605),(515,106114818719888),(520,139095804870704),(521,141304224292960),(522,116010624893074),(524,106115221610535),(526,141304358510688),(531,3136275284443231682585),(534,5435834341092132150764012633718788),(535,14027366544),(536,141304359002208),(538,76169410906108198811836469),(540,139102919499933),(541,12953493657),(543,141304157175935),(544,119311307055200),(545,141302211223648),(546,9482693913113416532122),(547,238715522013962265),(548,140202699579488),(549,1157531219254452268),(551,1720503),(553,855784546461073558),(559,139098690256924),(561,14027423888),(572,140202699612256),(573,4501537038671725346866),(574,135255903879334),(576,118779396986073865080848388),(581,18777536178398127435049539423862718470),(594,140202699120736),(595,16510574739),(597,119311441272928),(603,119311441764448),(606,237708969987889299084955287558),(607,122610245099616),(608,1153040265822601312),(610,1153043564894355552),(611,999917878492004448),(613,119311374155873),(614,1004422578033639521),(616,1459208065542299669),(617,1144036915529629793),(618,631423775983721947992003313696),(629,1947272272291325826452564893466648),(632,2150175607069896720337866078683142),(641,12913288357382577635358),(642,141304291885153),(643,77077802474868294448013458),(644,172883050800954275622721548961805894811654),(648,986406529988288666),(649,135254628515995),(650,1144036915530088606),(651,1053962173263904895),(659,12148162693),(660,9335119983066211680383),(661,131403183644839),(662,12885942392),(663,38083487850833777065590790),(664,163424709612943488351884935172),(665,1783450743219552262),(666,1783483732595408962),(667,12148121763),(669,2072741),(674,292768064196681769),(675,1765436344710070278),(680,139102516772997),(681,140200014823574),(685,1108014165824995506),(696,1841997538375368710),(705,1837526928123854914),(707,1648386740300103726),(712,1769972933713297474),(714,1144042962843959422),(719,69826371108926),(721,135254360105107),(722,1751958535203815490),(732,118781131232248614313541677),(744,118210453495961),(747,1837537925454970970),(752,436900846605951005),(755,141304157175905),(760,14462819345579271913478),(762,5608319165645246038040),(771,21103786612795120378584834491535310854),(772,17614238565688349123615164721960976390),(774,117655663714311),(775,104465551319197),(776,14351864145614343290884),(777,292766964819296303),(778,14499438098204019703812),(779,14647012050793696116740),(780,135254292873327),(781,10967348041037323117371441203246055428),(782,163424709428498568361369796612),(783,15053020599040051159106),(785,163424709797464981081071755273),(788,3252489),(793,14610114065644726231046),(794,15089873537195483340806),(795,38385830035745321546653702),(796,50583642480660),(798,387348603703902224),(799,1703885825068828578298268649308164),(804,139102852055084),(805,262470491963644302907209203716),(806,112710680551557),(808,172883050800909704340255580229150282219526),(810,1135006073687121981),(812,95118293155973),(814,3252519),(816,3219755),(817,508950742586228783),(818,508942496047505425),(820,9335011884027750875164),(821,3219781),(823,1992455546986249306128),(826,237704134801187234674385322008),(831,118761551708325),(834,3252551),(836,571992890830938160),(840,1153060609338327218),(842,4169256928722018443293),(845,9445602264932790018144),(847,4169401045559898611741),(850,17114832992),(853,1144053408204423294),(854,30240126844950),(856,247727119315181573),(858,89070240825416),(859,702631366562947100),(865,89070240825384),(866,1144003375592931454),(868,12953510058),(883,810737003167514676),(888,9445881518896952213660),(911,729666712316706840),(914,508960088569380881),(930,1053962173263609884),(943,138549337931908),(946,508967234253758473),(961,508942496181952557),(988,1139541012214628396),(1010,15905718316),(1011,1053962173800874068),(1014,34088551882774),(1016,14295793843),(1024,17114259626),(1026,130306423800013),(1028,13540207406371123019780),(1040,16510501047),(1042,135254024577171),(1067,572010484829167686),(1069,34088551882790),(1072,2072781),(1074,32989040254996),(1077,270245118056177705),(1081,2398346970301647265817),(1085,12349513875),(1087,25692736069540179337207812),(1090,1157564200911634496),(1091,122060489269405),(1093,17181941933),(1094,436895897662758932),(1095,3578961113415510466589),(1098,12349513891),(1102,30240126828564),(1104,12282355885),(1107,1107991623554752662),(1109,572024229395619902),(1111,292763116193030185),(1117,14647012061241271173124),(1121,819688121087402004),(1129,508966138030718993),(1131,120409476751517),(1133,14698586308),(1134,118761551708365),(1137,12953510042),(1139,100063477383175),(1142,328785314464317460),(1144,117111747092643),(1146,4353854987594686259231),(1148,382835108740366361),(1151,328785314934104084),(1152,3578997135614385790996),(1154,75319768064036),(1155,91812442480676),(1157,292768063659778077),(1158,508960090381426720),(1159,3579051196402905620505),(1161,12148162733),(1162,50583374045204),(1166,508942496047669280),(1172,414377898519330836),(1174,508960089106317320),(1175,4169401049958951755801),(1177,67626139820052),(1179,7969952814327645249700),(1180,436889300727308305),(1182,2072685),(1183,4169459609948582846505),(1184,1482916),(1185,9297595891453278789657),(1186,15839297573),(1187,436895897126084637),(1190,247711724743057416),(1191,391843405828882440),(1197,508966138030923824),(1199,270246217769132073),(1203,118208037331091),(1205,130856313733286),(1211,382851052397142045),(1212,999917878962176150),(1213,140754602934462),(1214,1153061708246114494),(1215,382838957366747165),(1216,414377898519330841),(1218,129205368406189),(1219,129205368447149),(1220,1148553160682094782),(1222,1107989974220038294),(1227,12752101539),(1228,752166012648308758),(1230,1135012669683114037),(1233,67078128689202),(1235,981896881704902803),(1240,117659959255191),(1244,128657491853432),(1246,3136275280045185146885),(1247,4169401049959085973529),(1253,1135006623913361540),(1254,14698152093),(1256,1053962173263904832),(1257,1139541012483833908),(1259,328789163828871193),(1260,436871705521192977),(1261,436896998315434013),(1262,139104127500408),(1263,17114833089),(1264,116558433640501),(1268,436895898602283033),(1269,99516876472432),(1270,1053962173263822902),(1280,2072811),(1281,864790646204022848),(1283,508942496047636512),(1284,53332421550100),(1285,119989282180496616283414534),(1287,4169401045560368406553),(1289,128657491853352),(1290,101167217877125),(1291,135253218680871),(1292,119311239938145),(1294,10846928736112460767240),(1297,141304291393633),(1298,141300130111585),(1302,2072749),(1305,1157564205408174192),(1307,5704802324),(1308,105784551419031454325391380),(1309,1135012670756855861),(1311,46734747738132),(1312,508960090515742797),(1315,139095805116464),(1320,508942496181854240),(1327,139104127500400),(1328,508942496047538193),(1329,105565264314520),(1330,106115154485426),(1331,12953510069),(1334,572010485097603104),(1335,328785315336847385),(1336,1771072098454263242773),(1337,7083837981071650357273),(1340,684609270129762328),(1343,864785694038827049),(1344,819754096349077556),(1345,1153027620230922289),(1346,544987237797502998),(1350,184663529318678545),(1351,138554170360012),(1352,572022030372397118),(1353,26391030816776),(1357,247724370804678691),(1358,135254628819122),(1359,99516876472360),(1363,6174711875),(1364,4686022498755535527998),(1365,508936997617082376),(1366,436879402505281544),(1368,819754649057902646),(1370,684609272277508120),(1371,95118494507141),(1372,571992890830872617),(1373,4501537032622934777875),(1376,46733271146515),(1377,328785314866995220),(1379,61026049794084),(1381,864791196161310872),(1382,135254628540563),(1384,4169256927622238281753),(1386,12349513772),(1388,572024230268117079),(1389,9445881518899972260015),(1390,14499438109751106387972),(1395,963870387829194903),(1399,128654404575399),(1401,436884902009823263),(1403,139102516822181),(1404,4169292959168036372505),(1406,4169292948172920094745),(1408,508967237542551600),(1410,3578997142212260896793),(1411,16980312277),(1413,572022031244836955),(1418,238717171549937672),(1420,508960089911697440),(1421,4169459609950059102241),(1422,508960090515644448),(1424,104465886896278),(1427,2576145827663652890332513010057222),(1430,972878685320454153),(1431,436884902009708561),(1432,973056536625205464232729034756),(1443,963840147165290563),(1444,436895897461628957),(1446,436893148413927445),(1448,508960090515800137),(1450,32989040255012),(1451,819684822552518693),(1454,106115020038291),(1457,1135012663307706397),(1458,954846687443263509),(1462,4169292952571235082265),(1463,117658147291287),(1465,122060489244829),(1466,9298212967625356886173),(1467,292763115857453088),(1468,982944340424173133789904551940),(1470,720662262378012805),(1471,99516070412328),(1474,119858378547347),(1475,292758717542432797),(1478,1107991623554752678),(1479,1139507474359156876),(1480,866596112242180292797012377630),(1482,4686004472810408919062),(1483,508960089106333764),(1484,129204563058842),(1486,17046683692),(1488,15838847109),(1491,292763115857453076),(1493,119988322805682997972582406),(1496,106113409360005),(1498,120409275383965),(1500,436871705521209361),(1501,572024230804963375),(1502,12148162723),(1504,14295654533),(1508,139102852137014),(1510,414377900465627161),(1511,1507509),(1512,918828892520923268),(1513,4169401049958616137759),(1519,17180459052),(1524,128657491927237),(1525,1482925),(1527,100617462104217),(1528,12282405017),(1530,100617461989529),(1531,21103786620213390110907924569338724356),(1536,17181941965),(1538,9445881518898898723006),(1541,2555858464787801225028059822866436),(1542,7969822190145161535621),(1544,508942496047751215),(1545,101167284011060),(1546,14430150809),(1548,79791760641907464358526992),(1549,129756667682949),(1550,118761551708293),(1558,4685765758937796550685)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2373421 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c54123802704ed 0x1e3c0e0877504e2 0x1dec36b81bd0f0a 0x1cdc00287770f1a) (w 0x9c623884ca8383 0x1e1c56a81710ee9 0xe9c3c8878b0006 0x6f43c285dd0c06)) (q (w 0x3243bc80050eee 0xaac3c6878f0382 0xe9c1d48008837b 0x1de40de8715055a) (w 0x1de2004c1c10192 0x1e3c0e080c90202 0x25e41b186488203 0x14843c3846509de))) (q (q (w 0x3a43c78915179a 0x115c093847f1432 0x6f63bf8101000a 0xebc3c381710381) (w 0x143bb80e9037a 0x172460241718202 0x1de40b887910c06 0x1e1c004878f0192)) (q (w 0x1ddc07481bd075e 0x1e3c3248101000a 0x163c7819f0f16 0x115c3aa83e5065d) (w 0x19b434282470f16 0x5b4064800506ca 0x4043c781c102be 0x163c782770efe)))) (q (q (q (w 0x221a004c45b0b39 0x14e424740c98886 0x177c4e884730192 0xac50088610bba) (w 0x167415e875a8193 0x177c2b287d908ae 0x9c2080c0c9000a 0x10dc4028497013e)) (q (w 0x6c121409f8866 0x280446d8495060e 0x27c29c816d8aa2 0x27e08080c90bbe) (w 0x32624a8271092d 0x132080c21115f9 0x14fc0a9830f05d6 0x15440b68bd117d2))) (q (q (w 0x54e2ef8a0110c2 0x963c980250f45 0x115c0b8c2bd0821 0x1d9c2ee8413106a) (w 0x27e002809f0fa6 0x15c394419f9016 0x234a0dec73300af 0x10e45f441c18586)) (q (w 0x67c500886102da 0x6760ce859c82db 0xf9c11e8037041d 0x15045f483dd04c6) (w 0x11c423a84730442 0x121201bc2e70b62 0x72c2a3419f89ba 0x13cc5854243836e))))) (q (q (q (q (w 0x185c0848532848f 0x9de1c8834a84e3 0x2cc2155c3830bf5 0x170c1ba85f10c3a) (w 0x2eec0188546855b 0xace0b785fe8063 0x16a42d380670939 0x13d456c82470b3e)) (q (w 0x91e4ad848a80cf 0x28a15ac4f711e9 0xcf40d4423f847e 0x88e11180048353) (w 0x4d215fca2d0009 0x104a09ac1c90206 0xc420e4ca330006 0xb0e19e8b5d13d6))) (q (q (w 0xb3627c89390ae1 0xa4e2ce82930b2d 0xb0450782450e21 0x91404487a6848b) (w 0xb4651185dc848b 0x11cc16cc56d0a51 0x1c42172c337006e 0x140a982c1185a)) (q (w 0xb9438c85df0aea 0x54e1bd872d072e 0x11cc1b6844f0e31 0x15cc00285170f06) (w 0x1cb41cb856d0aea 0x177c0a9871706f6 0x2fac00241538e62 0x1ccc1cb813885cb)))) (q (q (q (w 0xba4388807302a6 0x1ce1748bcf061e 0x1209cc9130009 0x15d400242298452) (w 0xc260a9871a860f 0x177421884130e66 0xc5e14b852e8623 0x1ccc1c78ab509a9)) (q (w 0x1c4c39682c702a6 0x1ce18880730386 0x70c1ab8a790749 0x1cb403987170622) (w 0x1cc035871080e7 0xafa035c1530e66 0x3b44124073873a 0x16dc258896a8637))) (q (q (w 0xcd45b785f50afa 0x8c41be82ef11c6 0x1415e871b073a 0x1c4c0358311145a) (w 0x299c38b43258e5a 0x1ae035871b064a 0x4ea192c219057d 0x277c39781bd08ee)) (q (w 0x6f603587190622 0x6f42ef856d02ad 0x6f615e800482af 0x18fa175c2eb1779) (w 0x1a42016c02d02e6 0x6f42cc41738862 0x14920dec5650aea 0x88424943299722)))))) (q (q (q (q (q (w 0x12110c33d126e 0xb243b241ed83da 0x1ee420985da8657 0x1d7a1aec8430faa) (w 0x285429b835f96ba 0xf7414f4361867a 0x8245ae88950442 0x174c5544209867a)) (q (w 0x1694359856a8443 0x2d4433584d086c7 0x14c0188a09033e 0x13cc2ea83fb0b76) (w 0xa0c002403188d2 0x64e0ca8192833f 0xa0e14c829b10b5 0x1212dc25b0009))) (q (q (w 0x2243ec42999116 0xc01343658f4e 0x35e06b894c86e7 0xb9c0038a650fb1) (w 0x20fc0e485dc86f7 0x7242ed437f8b9a 0x168c566883f14be 0x1f641bf894113d6)) (q (w 0x21441bd87c1000e 0xba40e241c9906a 0x1f9452f83590e9a 0x1a9442981630bbe) (w 0x1cb441a82c30fb2 0x39c52f41c98392 0xe92073c5df0aea 0x39c42842c38466)))) (q (q (q (w 0xb5616a800481cf 0x12115c22b0009 0xa14002428b8516 0xdee2bb8004850b) (w 0x12043c0870009 0xa240024287850e 0x9a613582688513 0x1216bc26b05ad)) (q (w 0x20c002425d84ba 0xdfe2b780048107 0x121d3c26b0af5 0xb4c002426184c2) (w 0x9ee13d800485a7 0x1213fc27f0009 0x14dc002407f80fe 0xebe45080048753))) (q (q (w 0xaa21e1c9870009 0xe0400242a984d6 0xf4e4d380048703 0x2bba1eec26b14fd) (w 0x9ac0ad43df84d6 0xfa6478800482b7 0x121f6c9970009 0xf24002400f801e)) (q (w 0xfde1358a3a8793 0x120edc1db0009 0x9ac32a43fb8cb2 0x100e334800487fb) (w 0x12204c26b0a55 0x2d4002440f9732 0x97e12f8004816b 0xcb2208c26b17a1))))) (q (q (q (q (w 0x9ac378432d84d6 0xf5e1eb8004883f 0x12210cab70009 0x2614002400b8016) (w 0x5e1358016884b 0x120d0c1a10009 0x2e1400240418082 0x1f603e80048853)) (q (w 0x12215cc1b0009 0x9ac22240438086 0x10de5c780048867 0x27a0fbc26b03ed) (w 0x9ac0b6409f84d6 0x161b0800482db 0x67a135c1c50851 0x1c7a0cfc2a70542))) (q (q (w 0x14600c801100a2 0x1ebc3dd80070e31 0x8a418385408543 0x11ac06d8486854f) (w 0x14600d805086c3 0x10a639080071015 0x10e639880071071 0x10c00783fb0539)) (q (w 0xbb409c443d82aa 0x7b611181ec8887 0xbfa016c02d10c9 0x107a222c21505be) (w 0x22bc39e86030706 0x2b3420a441f85ba 0x1ce4174813b0e8a 0x1cd420f88611402)))) (q (q (q (w 0x73209dc45f0b8e 0xafa20ac63d137e 0xac20fc45702e2 0x1d4c3a180a10e7a) (w 0x4ee3a6813b0e6a 0x17343a980210e91 0x1d0a010c74f0b8e 0x344283857d1602)) (q (w 0x16dc2ee8431069a 0x1d3416385cf05de 0x1cd435b8753071e 0x19ba22ac13b0e76) (w 0x114a22cc1b70396 0x47415f8a0107be 0x144c14080d102ba 0xbbc2e7847f0b6e))) (q (q (w 0x1cf447186c906fa 0x1d4409d873b08aa 0x476010873a81a3 0x8b407685b7066e) (w 0xba418780d10e8e 0x100c040413b85d6 0x18fa0aec0d10e8e 0xf7e01182e1025e)) (q (w 0x88c5d388af16ee 0x1cfc367821104a2 0x7e409d873901a2 0x1cf439a874d058e) (w 0x2ddc1ef82508807 0xf7e10c8ba7115e 0x1d0c4ce80650059 0x93c39d802102ba))))))) (q (q (q (q (q (q (w 0x9741078231047a 0x1d34163840307be 0x1b3c0fc873505ea 0x1ce404b80d10e7e) (w 0x1d42010c73d0276 0x173c08e402d857e 0xa940b98752823b 0x49c3a682450cca)) (q (w 0x3b400f88bb0c7e 0x1cfc36785b708e6 0xc1408e80d10e8e 0xbfc17082df05b6) (w 0x34639c82cf0ea2 0xb406882190e69 0x1cf409d87390042 0xaec22283de8043))) (q (q (w 0x256c3a140d186aa 0xb54142411d857a 0x4ee12e82f503e2 0x1594016811d0055) (w 0x1d4401085df0e9a 0xaf430340218e6a 0xa3c148885a805b 0x8208ec2830b32)) (q (w 0x2ef4362415d83d2 0x177c2b9859502b6 0xba429382e51402 0xa5c039417390b2) (w 0x3ac1998a070c66 0x5cc3d688030e1a 0x3bc504407390b2 0x94c49e827283d3)))) (q (q (q (w 0x2e7415e82190d92 0x7c642c81730f5a 0x1f1c0f880730fbd 0x104c582881480e7) (w 0x1f7c00587330532 0x1eb4039835706b6 0x214c3e3885902e6 0x218446b86aa80e7)) (q (w 0x1cc3ef88590042 0x120412141f18f8e 0x2b0410f824b052e 0x86419983a5115e) (w 0xc5a0fcc2bb06aa 0xccc597824b036e 0x49c38683a509d6 0x5cc3d683550432))) (q (q (w 0x1cc42981f10576 0x91608b8b20841f 0x1512107c20f1739 0x15cc0288bb506ce) (w 0x1eb41778a010bbe 0x83c5ce885902e6 0x1f1c039802103e2 0x5b401040738ee6)) (q (w 0x304417e416d86b6 0xb741aa82ff15e6 0x1eb44af8b9c83e3 0x83e3b9807302e6) (w 0xafc0b6c35502d9 0x5cc3d6820f04a7 0x1ca107c85908fe 0x1eb43b9821916aa))))) (q (q (q (q (w 0x2c04034427382e6 0x1aec31385870656 0x94430b86150a96 0x273411a82370b2a) (w 0x227407880dd0496 0x1cc401870d110a 0x1f7c0f08219024e 0x1dcc42982bd06aa)) (q (w 0x1eb41ad802110c2 0x2164107883b02e6 0x2e7442c85dd04e6 0x227409586ac80d3) (w 0x2e72095c215046a 0xb74181820f8432 0x9ce03981730f5a 0x83e0b9820f0f59))) (q (q (w 0x83c17f825310b1 0x1eb416e827301d2 0x1a4399807302e6 0x69457340698ee6) (w 0x1ce4d88351069e 0x2c720b9c1e30041 0x69604b8193072a 0x1ba107c0030ed1)) (q (w 0x171c034406f8226 0x1eec05087c084e7 0x162c1e742838f5e 0xa142b68562850b) (w 0xb0a147c3cf04ca 0xdfc3ee829187fa 0x99414285630356 0xba40f0828f079e)))) (q (q (q (w 0xa1604b8a8084cb 0xa24147c37b0021 0x20c12d822b087a 0x9941e781ab0522) (w 0xdec3f342a585d2 0xfec020828902aa 0xa44041825b0456 0x6ac15280690236)) (q (w 0xba40f08265079e 0xb2a144c1e10fba 0x16743ea84ef08ae 0xaf412a8b731536) (w 0x1f4c43082bf0022 0x15943ed87d91782 0x1d6c2ee85df1446 0x16d43d787c90dc6))) (q (q (w 0xbbc13281e3003e 0xe9200fc28903c2 0x119c162429186aa 0xf6c3d1845708ba) (w 0x1e9c3d082d104aa 0x159411982910f26 0x445b985df09de 0x6ac2da8861057e)) (q (w 0x9941e7828d03c6 0xa2417481e105de 0x60c00fcbc1003e 0x170c3c941e38106) (w 0xd1c5be4255812e 0x1f62144c16f04cb 0x21aa148c2bb07ba 0xa963ad82db07ee)))))) (q (q (q (q (q (w 0x49609f84a90249 0x27343268a010021 0x78c00f82a5027f 0x51a152c2e90f2a) (w 0x25f42ed4125824a 0xb0e2208490828f 0x51e1448603028d 0x440a381fb02f9)) (q (w 0x1eac0a3c9cd0c9a 0xb16174801f054a 0x51e00f81470549 0x1dc2165c4571025) (w 0xabc04d8231073a 0x49456d858d075a 0x28c04280350022 0xd240fd8bb10306))) (q (q (w 0x5f41a3814f02aa 0x78c2d982c5028e 0xbbc17b801f054a 0xa8c5d880a28137) (w 0x129420e869b0556 0xa9400f85b30512 0x2c543b841478136 0x99409e41fb8f56)) (q (w 0x162c4cc854884cb 0xac03482550f8a 0x12ac0a080f90966 0xd428a80a30022) (w 0x60c0a78155010a 0x26c0a38bb102fa 0xbbc2d982db054a 0x60a04dc01f05d2)))) (q (q (q (w 0x49201ac01f006a 0xba41778035067e 0x26c1cb801f05ee 0x1f141608688806b) (w 0x1a41cb83f70112 0x16cc14489888137 0x51e00f813e824b 0x15042ae82b30135)) (q (w 0xec01e807b0022 0x16cc5b98183010a 0x1eac2da8035003e 0xbbc17481e3028e) (w 0x2ec42c581d6807b 0x7c01a81250c16 0x1ee17a81e30552 0xedc1518bb105ad))) (q (q (w 0x1ec0f1801f04ca 0x11f203dc03d0fba 0x118a04dc5b30956 0x103404d81150186) (w 0x9941db812d00f6 0x7c01a803d0fba 0x1672061c2ef05ea 0x158c2b288510596)) (q (w 0xac4061817d0692 0xf43ee8265076e 0x1412061c07b003e 0x30c00f8035024a) (w 0xaf410c8906822b 0x4961d68771055e 0x4b404d8b2d03f5 0x28c09283b10562))))) (q (q (q (q (w 0x78c17a83d51762 0xbbc17487ab00f6 0x1f74428801f04ca 0xf60618115007a) (w 0xd242af8ba102f5 0x4201ec01f007a 0x16d45b98183010a 0x1e603c82fe80f7)) (q (w 0x1ea042c2cb0b35 0x4fc01a801f007a 0x107c35a401f803e 0xbdc3af86c3003a) (w 0x1d7a00ec2f5003e 0xbdc00f801d0d4a 0xac28b403585ea 0x7d4131829d0ebe))) (q (q (w 0x7c00e803500d2 0x1f3200ec2f505ee 0x1c3b3401f8852 0x5dc09140358eb6) (w 0x10e43ee403d8336 0x26e073836480f7 0x1f12061c473066d 0xe2a08ac8430006)) (q (w 0x158a091c441067a 0xdfc21541258316 0x4fe0c18020825b 0xb0a0a3cbb50041) (w 0x1374018417b88e6 0x3a404f80208063 0x1124034409f81c2 0x114024824c8337)))) (q (q (q (w 0x21840a8841083af 0x1eea0f1c00d05ca 0xc420fac2c70d12 0x2f3c0fa833910e6) (w 0x8404d83591072 0xe5c2f18a2303c6 0x78e1728839078e 0x20fac2e90a4d)) (q (w 0x60f181f505d6 0x1e8431b80d1057d 0x20e43f586f70002 0x78e13085628003) (w 0xf0a000c0010ecd 0x1c417f41f5871e 0x96c13b4071860a 0xf1c2ef85e6849b))) (q (q (w 0x26c163895b0aca 0x9563b3880b072e 0x9962db82810699 0x40348431078d) (w 0xf6212ac2551072 0xac414542778576 0xa265bc808a8503 0x16da151c3c90041)) (q (w 0x3d62e485ff01ea 0x1eac00e81c507d5 0xa9612a80070e2e 0xaa6051816f0c1d) (w 0xa9412a82790041 0xa961aa82be84f3 0x29e1cb80a700d1 0x25c16e88e703e1)))))))) (q (q (q (q (q (q (q (w 0x1b7c331852e8557 0x147428d8aa70556 0xb045608725032a 0xafc1aa8783123a) (w 0x29c2f183970136 0x2c6a155c25504f2 0x1c940ca852f0536 0xd543c1891d0582)) (q (w 0xc4c2f18213057e 0x95413c80a70556 0x184a0cac3970136 0xaae5aa82fd0512) (w 0x1f14137c33f04dd 0x5bc1c783cf00da 0x25ec126875f06ce 0x5be00e800f0086))) (q (q (w 0x7c42fe85cb0f89 0xd543c18ac106ce 0x46c2f3806902de 0x1cc438487ff0136) (w 0x1c1cb84ef032a 0x95413c8b490042 0x1c240fc877082df 0xf3c21041958ffe)) (q (w 0x3c021824d0ebe 0x46c0348195003a 0x2d2401083970136 0x954003873104f2) (w 0xd5457982aa8087 0x90c14a842c832b 0x22c1d2839f0396 0xb7c45d86150c62)))) (q (q (q (w 0xe1a045c35505fe 0x20044c6840901ea 0x46400e82a90aa6 0xa34542876912ce) (w 0x191c12183670216 0xa2430a83a5073e 0x8404582170432 0x172c03583131692)) (q (w 0x2b0410f8007014e 0xa541c6408b86aa 0x864597852f0356 0x1d742a28b770576) (w 0x178c5a480210116 0x22e1aa80a70626 0x11402482490da5 0x6dc48e809a808b))) (q (q (w 0xe5c1aa80450116 0x9e40b782bf04aa 0x7145e440458086 0xd5417f8b5505b6) (w 0x10c15f8b490042 0x22e022825504f2 0x1b7a07ac2bf0085 0x11e02380490d5a)) (q (w 0x1c9403b836704b1 0x26c52087830582 0x1844150862d003a 0x2d240108397032a) (w 0xd545608217043e 0x175a024c255008e 0x26c48e8c110c6a 0x28dc3d882fb1346))))) (q (q (q (q (w 0x11c02483ff0802 0x11404580f506aa 0x5bc02180a70bc6 0x9541cb8279012e) (w 0x2741348352808b 0x9aa024c4cd0346 0x8ac020407785ee 0x1dc3af83970083)) (q (w 0x841aa800f0872 0x8ac0cf408b86ae 0x53c04184250146 0x1d7c045801d081e) (w 0x3c206841703b6 0x2761ab802106aa 0x1f1417c839704dd 0x1b421283670626))) (q (q (w 0x22c00e809d03be 0x103420b81db0ebe 0xd541ab8021001e 0x46c020800080db) (w 0x1b43e281f500d2 0x103420b81db0ebe 0xd5c0108355001e 0xc8c0c14001872e)) (q (w 0xd540e28a8f010e 0xd5c010808b003a 0x1dc442882c70002 0x9341e781828083) (w 0xdb45ba8069010e 0x1f14020801d06ce 0xd5404580010546 0x615283570042)))) (q (q (q (w 0x1cba00ec43100d1 0x9540038311008a 0x1b623c80688083 0x448e82bf0ee1) (w 0x21844e680508117 0x6ec3b880211402 0x22e093808b0356 0x3c21080770099)) (q (w 0x6ac10987ff01a2 0x22c5688021140e 0x3e00382550002 0xafc5d3821914e1) (w 0x22c1638a07001e 0x2042007c0890002 0x45aa407793ae 0x22e0e487a68113))) (q (q (w 0x95204ec2550fa5 0x2f407b40a782c6 0x34617a81a0817b 0x63207ac0010665) (w 0x16f45ca40f786ea 0x4ee111813a8217 0x26720b1c5c30729 0x3c196416f886a)) (q (w 0x36006806e8307 0x252037c00f04ed 0x17141cd40958b86 0x65620a81d0831b) (w 0x1a20cfc5cb00d1 0x180c03441a18b92 0x6ee1c780688347 0x1a20e2c5f700d1)))))) (q (q (q (q (q (w 0xe0c03441cb8712 0x76e2c7806883a3 0x1a20f8c39300d1 0x162403441f58722) (w 0x87e20e806883f3 0x1a2124c4a500d1 0x17f4034424d8bf6 0x9a62fc806884b3)) (q (w 0x1452034c5ff00d1 0x178c269426b8bc6 0x9de2f1850484df 0x820a8c1510041) (w 0x534010417982f2 0x53e0a78020829b 0x820aac1550041 0x7840104087810e))) (q (q (w 0x77e0ef802083c3 0x820f2c1e50041 0x1fc01040838106 0x7560ea802080ff) (w 0x820e9c1d30041 0x604010417d82fa 0x860bf80208303 0x5f20afc15f03e5)) (q (w 0x15f4126417f82aa 0x12ec0d3826e83e7 0x1a60dd806884df 0x974068815506a1) (w 0x9e60dd824c84bb 0x902144c2f504b9 0x1f72120c1f50376 0xa361828219057e)))) (q (q (q (w 0x1f7414ac441160d 0xbc011892c8543 0x1b8c1928070805f 0x8ea038c47f0f92) (w 0xe74580823b958e 0xc945aa82bf0522 0x1c406c86150cb6 0x1f7422287cd005e)) (q (w 0x49c3e486e30542 0x8ec1ce402f851a 0x196c2ef82bf037a 0xbfc16f82dd0c2a) (w 0x1f7419287c90dc6 0xbc04e80f101ba 0x9ec1a7402f851a 0xbc3ec40718042))) (q (q (w 0x3662ef87dc805f 0xc1c148821914e5 0x364017871b0fba 0x3660188606805f) (w 0x25e211dc07f0041 0x9ee23884b70336 0x672146c2c1148d 0x16041d18163127a)) (q (w 0xfe416085bb051a 0x11cc227879306da 0x1e5c36d80a104aa 0x6763cd87a7099e) (w 0x55420381e502f9 0x52e0d3814a851b 0x932028c05113a1 0x67c13c41a784e6))))) (q (q (q (q (w 0x54c003825484f3 0xbe017875a82a7 0x13aa12ac15102f9 0x54420342a18c6e) (w 0x4f41f6875f05ee 0xd2a152c07f0106 0x22541af42a984b6 0x92a155c33b02d2)) (q (w 0xaac3d582190832 0xaae3b8833b057a 0xe82157c083027d 0xdec03e42b385de) (w 0x5543af8a8f0456 0xf0c12e88e302a2 0x152212ec1cb05de 0x49613981f9024a))) (q (q (w 0xb060038bc10139 0xb0417b82f50dcd 0xb06174800f072e 0x272a161c19b04b1) (w 0x12ac42142c585da 0xb3e03f80a28597 0xaa2168c14f0699 0x7c416842a983ea)) (q (w 0xed416980b883e3 0x40c19042d18766 0x188c0da42d38b7e 0x21c09f405f80be) (w 0x71c2788194810f 0x115c48683cd0a42 0x1944a741b5925e 0x63607482dd031a)))) (q (q (q (w 0x2a605481930bc1 0x932066c2bd0199 0x9fc1a742f583a2 0x55411d8021027a) (w 0x23fc07e81948477 0x31a07ec9d911da 0x27a4494893300a6 0x38404b837309ca)) (q (w 0xdac24540538026 0x3c05883a506d2 0x9241c040978002 0x1c2063c259076e) (w 0x95a038c381029e 0x6c428141958376 0x7ca0d8c5210d52 0xb3c09f41f386ce))) (q (q (w 0x19d2124c1f10552 0xc443984257858e 0x7c415480a284ff 0xaa600080b083e3) (w 0x1312167c01d0bb9 0x12dc0cd827b007a 0xcec0e583b4807b 0x9320cdc21f03de)) (q (w 0xeda126c27303f2 0x684161427b82ba 0x69e0ed81a68343 0x92612481df03e1) (w 0xb0e07784e51251 0x51a0fcc1f903c5 0x67c03542fb8376 0x7d41038548833f))))))) (q (q (q (q (q (q (w 0xc7a0e2c273038a 0x4740e68189030e 0xbdc124418785ba 0x28a0e6c2890ebe) (w 0xe120e9c1df03a6 0x55412481810106 0x77c05a85de83bf 0x9240088344816b)) (q (w 0x1024034401183be 0x1dc39741df899a 0x7d60d185dc80ef 0x81e42d83270fd9) (w 0x2b607c81290159 0x4a616d825d03e1 0x2ca0bcc179069d 0x16ec16e812b0d62))) (q (q (w 0xecc0f2813c8167 0x2dfc38941f18772 0x197411c80fa8493 0x3ee2a385330c2a) (w 0x18f407d805b07e9 0x12c2dd800301fe 0x96c1a7405b8e26 0x9bc25a40fb8146)) (q (w 0x20c0a8829e8473 0xa2409f849702fa 0x44e089816684bb 0x1f140328275026d) (w 0x9c209bc7ff1026 0xb240044107820e 0x114c0a6823e8013 0x4f41c083b0829b)))) (q (q (q (w 0x5f403f814f0682 0x216a0a7c15d027e 0x19420b3c5f1046e 0x37418140a5814a) (w 0x5e4143423f85c2 0xe0409e80a304b6 0x74a051c1d503ca 0xfca0bcc25d075e)) (q (w 0x143d541d380ba 0x34198803884b7 0x3619d84c30232 0x1a140e386a90651) (w 0x20fa01cc3e50c7a 0x50c2db411981a6 0x71e13982e9061e 0x128212ec0d31019))) (q (q (w 0xf8c02c805f08de 0x16608188ed0266 0x1d7a02fc21100ed 0x110c1d481391782) (w 0x2142137c7ab0273 0x93a138c21115fa 0x1944df857d03ce 0x79e15e8813010a)) (q (w 0x9c44a0428990a2 0x9bc3b882719026 0x150c2db42c98f56 0x10ac09d81e301da) (w 0x78e22082088277 0x1314217809304d5 0x5cc24b8c150982 0x492049c17b0882))))) (q (q (q (q (w 0x2fa41f381258a72 0x5ec2208497182a 0x4960928be88413 0x11c4261867f0789) (w 0x2412135c0031086 0x9ac09180df0422 0x202206fc33d0ee2 0x1d7c02e8587018a)) (q (w 0x8441128251158e 0x159c0c882c5061a 0x2a6c580859d0aca 0x78c15e870908ae) (w 0xcf442882bd01be 0x1dc43e2847f04b6 0x4e202ec7ab1026 0x91c1218a910b72))) (q (q (w 0x16042bf81c3036e 0xb1c384893f14a2 0x24c34a8138818b 0x16fc21f836d018a) (w 0x214439887711026 0x1740e388550fba 0x1f143d588550e62 0xf2c064405d8592)) (q (w 0x11cc4104093925e 0x134179814c818b 0x20c03f81b31642 0x5740be813f16de) (w 0xaf413e407f82ee 0x21ec54f40838eae 0x17453387aa8193 0xcdc0a18a6281bf)))) (q (q (q (w 0xdec2a0412397de 0xb9c06f81228273 0xf5a02ec05d0f56 0x2b45dc40a38146) (w 0xf8431e84710b9a 0x3fc4df80fd1086 0x4ac358814f0006 0xe5c17c877104ea)) (q (w 0x204c02e87090f8a 0x1ac409b40ad8e62 0x2b407087710256 0x1f1402e873110a2) (w 0x55401040ad90aa 0x17340f3877081bf 0x1dc207ec0031086 0x1cc4409812396da))) (q (q (w 0x2b602e80ad10a2 0x4ae0018c151085 0x1d7c1bf82f70275 0x4e209dc12d01a2) (w 0x4e609d8a8f17d2 0x50209dc12b02f6 0x4f40398287016e 0x6429f83d304c2)) (q (w 0x124c0bd81d90702 0x3b417b811111ba 0x4ec111822b0ebe 0x1f1409581ef0882) (w 0x5044d8817c8033 0x7ec1ad8055182a 0x1f143b882bd12be 0x214417c81ef0882)))))) (q (q (q (q (q (w 0x1f1442a812b0032 0x1f7200cc05d015a 0x17400c8309001e 0x1f7400080c080e7) (w 0x17400c87c50e12 0x1cbc00787da8033 0x2de10c8088815b 0x1f841f980650eb9)) (q (w 0x30638e83bd077e 0x1c5c3cd892f0f4d 0xea414f41118eae 0x15c38c412b8886) (w 0xf2c15e81fe80af 0x4443cd87a70eae 0x219404f87608277 0x1ed20a1c00f12be))) (q (q (w 0x1f045ab875915fa 0x4ec0b68143029b 0x50e03982bf08fe 0x7f2069c0d30ed1) (w 0x115c49782bd0796 0x46412e80d3029f 0x53c3e040d38006 0x50c06987590f6a)) (q (w 0x21aa069c073057e 0xb6c09d811982da 0x1ca42e681d902ae 0x1c6418487130006) (w 0x1cc15f847f01a6 0x82c01f87f081a7 0x5b45aa4017802e 0x11fc00b81d90f46)))) (q (q (q (w 0x1f0200bc0030422 0xfe3ac87b515fa 0x84415f80170e32 0x76200bc07301a6) (w 0x50e35a880d05da 0x8942e685a30099 0x2bf441f404d845a 0xc0a1804d0ed2)) (q (w 0xfc11682250422 0x55a01fc211057e 0xfc18480570b9a 0x5e03980d3002e) (w 0x1e6c007802b0f99 0x1360158794807f 0x1db43d3816d12bd 0x1340ce83ea81a7))) (q (q (w 0xb7404f8300809b 0xfc026800f02da 0x5343c9403f88fe 0xfe15f8311007e) (w 0x2b2a026c2c1061d 0x1cc00b803f0056 0x8b40768af68287 0x5c01f8143044a)) (q (w 0xaf403b401780e6 0x1ea4427876f0432 0x1de00b8073057e 0x1dbc15e805f1281) (w 0x1cc42782bf00ee 0x18406a4017802e 0xe408182d3129e 0x26fc0328aad1556))))) (q (q (q (q (w 0x214422b87710d62 0x204c02e87c505ba 0xb4202fc731002e 0x87c17c834103a2) (w 0x186398800f0fba 0x204c030812310a1 0x5c398805d00be 0x10ac09582a680bf)) (q (w 0x68c14c4061860e 0xd0c160830a80e7 0x1de0fa87a70fb2 0x1f0403b82f901a5) (w 0x4ea03bc2bf08fe 0x34e3cd87570202 0x1f3206ac077057e 0x1340fa875b029e))) (q (q (w 0x275c16087cc8203 0x32407682bd0b6e 0xd0c1088225045a 0x9cc06a81f50202) (w 0x1f3203bc077057e 0x230c007809f03ea 0x11fc15f807702da 0x115c49e83da80ef)) (q (w 0x184390871b0e5a 0x1dc139871702ae 0x1c4c08c82be80c3 0x1dc38c806105ba) (w 0x17c167806188fe 0x742ec405f802e 0x2104239813513ba 0x1f6c16081d90b6e)))) (q (q (q (w 0x20443b78065030a 0x1cbc3e1801704e6 0x1fda00bc05f10aa 0xef41df87e1172e) (w 0x14ec026405f802e 0x17c01f802b0f92 0xfe00b871d0ffe 0x7401e81210fdd)) (q (w 0x1ec42df803f00c2 0x5c3fd87ff0e3a 0x88c18d875e802f 0x214449783cb0a82) (w 0x5c3b885cf0856 0x24c3f2403d9026 0xf63b88813007a 0x1dc44098b6d10a1))) (q (q (w 0x1cc402e803d007f 0x8c40798540807b 0xdf41e1833517d2 0x23b407c82ef018a) (w 0x173c409807f01c2 0x13600787dd0ee2 0xdec1bf80c5151d 0xf400b85cf009a)) (q (w 0x1cc402e803f00ba 0x20445b6884e807b 0xde01b8336807f 0x156a026c0c513a5) (w 0x15b402682e70186 0xf42e785df0ae6 0xb043ca404d802e 0x14423980c30b6e))))))))) (q (q (q (q (q (q (q (q (w 0x17e0628a1280a3 0x3941ce8bf7009d 0x11140eb83050122 0xc4c0b5805f0432) (w 0x15b42b985650b9e 0x13423f816d0bbe 0xf42e7806b057e 0x6a026c0c1002e)) (q (w 0xfa411e822304be 0xf200dc47301da 0x251457c403d8182 0x1d5c3ca87a70796) (w 0x7d401b879b0222 0x5c026803d033e 0x15cc2b68050806f 0x67c2e781f5006e))) (q (q (w 0xde00b804d007a 0x13e2b9856d0ab5 0x13401e8037059d 0x11fc129802e806f) (w 0x67c01b800f03ea 0x3e00b804d007a 0x3a00bc7ff0031 0x8f45c640198016)) (q (w 0x42c232844e806f 0xcec2e788a701f2 0xf6007800d1086 0x44c60680370ebd) (w 0xacc0f5803d0882 0x3c00b833b0b9e 0x1e5c02e403790aa 0x1dc434f82a2807b)))) (q (q (q (w 0x4c43ee803d06ca 0x13601b800f002e 0x11043b8863702f1 0x1c243ff87dd009a) (w 0x5c0078131007a 0x4341dd404d806e 0xaec5fa8211044a 0xf43e4824902d2)) (q (w 0xc4c007812700ba 0x92c22c82a0807b 0x21ac1d282df1572 0x1c243ff82190576) (w 0xf41fb802f0ee2 0x5c1898037009a 0x7e200bc00f024e 0x784043801106fe))) (q (q (w 0x7440634011801e 0xf60f78037843e 0x129c0408c1d0539 0x23744f6404d88e6) (w 0x7b410880ed0112 0x10ac0fc8be90a82 0x3c1398441009a 0x16dc5e0829c80a3)) (q (w 0x7441f68473094e 0xbfc02fc2110272 0xc0a030c2dd04e6 0x440308b4d00be) (w 0x204c22b87c505ba 0x24fa008c85104e6 0x179c00080b103e6 0x1dc440980110fba))))) (q (q (q (q (w 0x1ffc384826f04e6 0x4600b88510f8a 0x17e1bd837f151d 0x13401e87dd00a2) (w 0x44007844104e6 0x2f4a008c26f002e 0x204c03183790406 0x8dc1288023040e)) (q (w 0xe7415e889d06b6 0x11fc3b8821910d6 0x1c241cb800f024e 0x1ffc02e885105ba) (w 0x8e00880170f8a 0x1dc201ec7ff00b9 0x1463e287dd016e 0x460088023007a))) (q (q (w 0x4400b8209001d 0xd2a00cc0190023 0x654453811703be 0xcec13982ef018a) (w 0x640e5800f001a 0x3c0cd80170022 0x10aa006c011002e 0x16dc00d812d051e)) (q (w 0x5c13982ef018a 0x91402440198022 0x179c1268259099a 0xbbc06281bb03b2) (w 0x4400b8273001e 0xe7200dc019001a 0x1dc4037820d062e 0xe943c182130312)))) (q (q (q (w 0xbe4119831306ca 0xf400d83f7005e 0x5c008800d0032 0x17341b78238801b) (w 0x32008c00f0986 0x30740084017857e 0x130c2e68471009a 0x83c3ac4011801e)) (q (w 0x6e2ef800c8033 0x22ac15a85810cdd 0x1ef41bb839d0382 0x16b416f82dd0dbe) (w 0x1594048886b0b52 0x940b680190036 0x11fc21d802b0022 0x341cb8017001e))) (q (q (w 0x4600681f50b76 0x3400dca250bb9 0x5ec00740238022 0xb642ef40238046) (w 0x340088023007b 0x11cc10d85b68023 0x1252011c01104e6 0x4411783e7024a)) (q (w 0x13c2ef40498046 0x9cc02485b5009b 0x460118011001a 0x173c02685cf0189) (w 0x1252011c00d0022 0xbc41798bc1053e 0x4600880230b6a 0x115c00b81710edd)))))) (q (q (q (q (q (w 0x44006884f1022 0x36006800f052a 0x1f40af81990a21 0xf5c05183850456) (w 0x33c00a400f88ee 0x9dc00740118976 0xd042e684770b6e 0x9dc4a180a2801f)) (q (w 0x15c00c80250682 0x243c3ab400f801e 0x563d087170f36 0x5e287814b0971) (w 0x8e5b2888d1071 0x4e009810f0f89 0x1e6c3ab89bf0f4d 0x8c0c040498e2e))) (q (q (w 0x602011c3cb044e 0x84401d82ff06b6 0x105c205802303ee 0x47c25c84d7001a) (w 0x11dc2e684a7070a 0x441f0804905b6 0x342db8a19002e 0x3e23b85cd001e)) (q (w 0x8e07482dd0755 0x2f7a007c00f0229 0x2d9439887711202 0xe041f081f10092) (w 0xd0450c80170022 0x173413b800d0b6e 0x4f407d401188ee 0x55411d81e503aa)))) (q (q (q (w 0x4402b80250026 0x102c00783a7001e 0xabc0ee400f882e 0x9d4054401183c2) (w 0x1ffc3e2877110a2 0x1eac02380111072 0x173400784cf001a 0x5fa008c11508ee)) (q (w 0xd6c4a3401383c2 0x960c781fa802f 0x1eac41c80170025 0x3e0078011001a) (w 0x1944ec80d70165 0x1eac409877101d2 0x1c2439887ff0f8a 0x98a008c00d1072))) (q (q (w 0xabc01080d102a2 0x29409e4013951e 0x15341b1402186ce 0x845418b010c0e) (w 0x69413a80130836 0xa9413b88510062 0x1ffc38485bb03c2 0x204c3b8800d1072)) (q (w 0x81404681668027 0x13940f482150152 0x1eac3b880130586 0x20e438487ff0f8a) (w 0x3e008800f001a 0xaf41ce81a50049 0x21443b887ab0ffe 0x1dc410c823f1026))))) (q (q (q (q (w 0x3441c87c50f56 0xf2c497400f801e 0x204c07385410ee2 0x3f407340118452) (w 0x2c72008c7c50022 0x24e4166854702c6 0x160c2c8868507ca 0x16742bf85690a6a)) (q (w 0xaf413a80310b36 0x204c3b880e708ae 0x1f140088731000a 0x3441c87090ffe) (w 0x6d2008c499001e 0x1dc449783990846 0xa4c2cb859d0afe 0x39c018881308ae))) (q (q (w 0x12641cb802701fe 0x20e43ff87090aca 0xaf43b84013801a 0x39c40984570b3a) (w 0x1f140098731000a 0x45400780110aca 0x3402187dc800b 0x4608d87dc801f)) (q (w 0x160068005013a 0x177c183816d00f1 0x343dd87a105ba 0x862ef80048027) (w 0xc1c3d380d30e2d 0x1db410c88f8804b 0x85c02d40278e5a 0x1c4c3b088f908ae)))) (q (q (q (w 0xee16e800d13c2 0x23e444e80f10199 0x47401d8219047e 0x278416e80270382) (w 0x340098025008e 0x1401083070aca 0xb6c5ab8302804b 0x27b40748017051a)) (q (w 0x4c01287190f26 0x84183856d0ae6 0x20c3d34025800a 0x297a013c3070aca) (w 0x3c4325403b82fe 0x15fc11f889d046a 0x1f840de8219073a 0xfc2024c3070ec2))) (q (q (w 0x165c31e8b27077a 0x2c640248457034a 0x70408e818714da 0xc2b285bb072e) (w 0x78401d8307002e 0x4c0138047002e 0xa2009c127060e 0x9e03383e30afe)) (q (w 0x115c2ce82bd0eb1 0x9400987c10f6a 0x140108565060e 0xaf426786068027) (w 0x15cc2b683070fce 0x9d407f85df0aca 0x1fac37b87270ece 0x112c21b4021801a))))))) (q (q (q (q (q (q (w 0x176c0068229028a 0x9d415e80d8804b 0xa63b086ed0fc2 0xfd4486812f0c11) (w 0x15c431e875d0c3e 0x165c14982bd0afe 0xa422b804b0b3a 0x177c2b283070382)) (q (w 0xc2e6815701fe 0xb2001c0e70042 0x9d401882bf127a 0x18345a3801901fe) (w 0x16ec010800300ae 0xc1c012400381ce 0x2ac40a787b48033 0x39c3ac85cd0b46))) (q (q (w 0x9c057814e8043 0x13d442b8c131482 0x1c6401880210f7a 0x1d643dd86df0f62) (w 0x39c17c85bb0006 0x140098019001a 0x12001c0130876 0xe2001c0030036)) (q (w 0x1944df8aad1556 0xabc0e6400588ae 0x14009c73103c2 0x634009400590a2) (w 0x20e43ff8709000a 0xa9409f4005801a 0x7a40d8890c8027 0x144ed84e51416)))) (q (q (q (w 0x20e4384885108ae 0x159c6054005801a 0x9b454d82370037 0x115c15e839d019a) (w 0x227447c80f110a2 0x1410c886b047e 0x1c243ff87711026 0xc3d582dd1072)) (q (w 0xc0fa87c5001a 0x860068838800b 0x39c3b881e70065 0x14001827305ca) (w 0x3c002c00303ea 0x8dc078801a804b 0x227411f8a9b0b3a 0x864148839d04da))) (q (q (w 0x26c3e68457057e 0x1ebc04e875b005e 0x1143ca86e30f92 0x140018025001a) (w 0x902012c2e50037 0x9e0c5820105d6 0x152413481b90b6d 0x8cc042857d05d2)) (q (w 0x9cc013809b0bce 0x143ee801b0006 0x7142ed4005804a 0x2b341f382650292) (w 0x149c18783870b46 0xbac139800d05d2 0xc002801b004b 0xafc002c8550007))))) (q (q (q (q (w 0x28040bf89b88037 0x1cbc011876e804f 0x343d487c3106e 0x9a011c0030036) (w 0x14b40f085df0ae6 0x9c0778302804f 0x14011876f0432 0x6c3e187a905ba)) (q (w 0x6e0068003106e 0x1772011c5cd1539 0x177c4ee81550866 0x2044487852d0032) (w 0x6c0d4872f0ede 0xc00688370a5a 0x21ac05a4019800a 0x68c3ed80ad0002))) (q (q (w 0x1400c82dd0bba 0xc3d487c30ede 0x1f6c1d580728037 0x1dbc00d80ef080a) (w 0x3441b87a905ba 0x6400280030f86 0x6401280048007 0x405340038006)) (q (w 0x662bf8094800b 0x6e16a813d00e1 0xc72012c3d103a5 0xb8c11a83c10be2) (w 0xc0ae8012804f 0x42416581408027 0x58c07b819701f2 0x63c02a819306ea)))) (q (q (q (w 0x214415e839d03f6 0x1cc440987ff02ba 0x23e43b88219047e 0x1f143b882dd0432) (w 0xc3d580131072 0x46c3ca4013801a 0x5d2014c00d013a 0x109c184402d81e2)) (q (w 0x1d6c0b781ab02e6 0xa4002802f0f9a 0x340018013013a 0x57413980368027) (w 0xb5a019c0030063 0x9ec0d3813f0176 0x87c0ae803303a2 0xba009c0130006))) (q (q (w 0x15342b5403382de 0x18442cd808f0d66 0xdac06e8371097a 0xe9404b821506d2) (w 0x2241548301005a 0xb740038001058e 0x1f143ee88130ee2 0x27404d87090ffe)) (q (w 0x1eac0098051001a 0x9c32540138006 0x2e401b40278b22 0x11ac0b280ca805b) (w 0x1fb42f882ad040a 0x25e201bc2dd01de 0x210c25584bf08ee 0x2401b80f9020e)))))) (q (q (q (q (q (w 0x1ffc384856500be 0x204c13a80ef0132 0x2aec5d586a88073 0x174c2a6854f012a) (w 0xa042ce403b86c6 0x9a023c44d017a 0x14241ba81050442 0xdc02384c709de)) (q (w 0x1384274803b0012 0x87410888650132 0xb740778303042a 0xf3400c80268077) (w 0x282c24683610d52 0x12ac01d86391266 0x3bc181821d0932 0x174c23d401985ba))) (q (q (w 0x41c01b402786c6 0x28fc27080270012 0x641ae8467122a 0x4dc39881ef0072) (w 0x87410a885104ea 0x204c04c88650606 0x1f743b880ef05ba 0x20e438487ff0f8a)) (q (w 0x341428003000a 0xbd2004c7ab0026 0x2d8c10f802d03b6 0x3441c897f04e6) (w 0x1dc416e80bf0f8a 0x4c3d580090f8a 0x4e17280098006 0x6c06f805f0515)))) (q (q (q (w 0x5741148019854a 0x6e13f877104e2 0x114454985930571 0x23b419780250a62) (w 0xf9451c881300ca 0x15c434386af00b2 0x39c13a8a8d035a 0x16ec13f801b01c6)) (q (w 0x3441c87ff0e12 0x4421d87c50ee2 0x24001800d1072 0x149c12a83868023) (w 0xbac0b9827305d2 0x7440d082648037 0x87c139800d05d2 0xc541338586804b))) (q (q (w 0x9e2df8c1902b2 0x93c2b383ef07b5 0x138424483190b06 0x2b741b080db0196) (w 0x9c4de81610c2e 0x198434c86c100ea 0x18cc2a385710c52 0x242c5308c11035e)) (q (w 0x119400d8359170e 0x1c54d82e90b6e 0xaf401287dd00f6 0x1ffc3e280130ee2) (w 0x9cc07388390e12 0xc00680090022 0x46001802b0013 0x177c0b9817f05b1))))) (q (q (q (q (w 0x8641ad88f904fe 0x1e5416e875b005e 0x274141809b0142 0xc00482bf0022) (w 0xc00482cf001a 0x2840ad8a028023 0xf4174800d013a 0x3401581c9057e)) (q (w 0xb3c00180090022 0x2154004c0030012 0xc296802b0023 0xc00882cf0012) (w 0xbbc1be81468007 0x260410e80528013 0x1c243d587310ee2 0x24001401189ca))) (q (q (w 0xa941454013801e 0x84410c82b100be 0xcd41188a6f049e 0x3a403288ed01f2) (w 0x1cc400dc8130ee2 0xbbc1be80210f56 0x4c00780030b9e 0x13945538010801f)) (q (w 0x3e006800f1072 0x20e43d5801b04fd 0x34177837d0012 0x1f7400780030b9e) (w 0x186a008c00d02a6 0x85415b887f12ee 0x2144537824f043a 0x4cc07c83350462)))) (q (q (q (w 0xdf454688ff1586 0x1dc45b2806505de 0x1ffc3d5827f1026 0x173c18988390e12) (w 0x44007800d0006 0x3e00681530fba 0x4a418182110031 0xa2441c873101d2)) (q (w 0x204c47f81ab0b9e 0x1dc4006883901d2 0xc2008c7310f56 0x21443b8881316da) (w 0x1eac001800f0022 0x76c01640118e62 0x243c10f8279088e 0x1cc400888130ee2))) (q (q (w 0xc2e788390f56 0x1c4a007c00f001a 0x1143ee4011806a 0x34007807a8027) (w 0x2144155800a801f 0x1f72005c00f0006 0x2c0068029000a 0x2340558a1c800b)) (q (w 0x185432b865b039e 0x3d456081891756 0x95c1d2821d042a 0x1c243ff8771058e) (w 0x5cc04d80330002 0x49c18987ab0026 0x3c006800b013a 0xfbc24440018006)))))))) (q (q (q (q (w 0xa5c2cd8159049e 0x3ac29786970536 0x16b40df81af01ea 0x1dc41638301074a) (w 0x10c04d87090ffe 0x1eac0778b63005e 0x2c04e80050002 0x60018313001a)) (q (w 0xc0068a6700f5 0xc0008bf10002 0xbbc004804c8003 0x1600080030b9e) (w 0x263d084470ecd 0x52005c2bf0001 0x34004802b002e 0x403580050016))) (q (q (w 0x1d6a002c0030b9e 0x7c04d82bf0306 0x173c000806b001a 0x10400287950006) (w 0x992002c00d0002 0x3417785d106fa 0xc00280098b9e 0x22c05082ce800b)) (q (w 0x3e04e8795008a 0xf9c2568a2500d1 0x15f42b285490bb6 0xbbc580859d0b6e) (w 0xa4422b824b0462 0x1143ad87cd0432 0x1404d800b0b9e 0x4e0018001001a)))) (q (q (q (w 0x6f417780230c31 0x92c2ef823105b2 0x2843ad83250522 0x3404d809d0b9e) (w 0x40078013059e 0x2c0028003001a 0x93c1f38a16800b 0x177c1488023037a)) (q (w 0x19407382bf009a 0x2fc40358011003e 0x3453382e70b9e 0x60018001000a) (w 0x2e15f800590aa 0x1cbc3d4876f007e 0x2600180090002 0x173c17782fb0099))) (q (q (w 0xc00080050a5a 0x243ed888f0012 0x2c00087a90ede 0x96403689b88017) (w 0x7460081bb049a 0x1400580090a5a 0x1600180010b9e 0x260028a670005)) (q (w 0x1f6c0038bef0e5d 0x3400088370012 0x1800505ce 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h62 h64 h74 h84 h93 h94 h100 h110 h116 h120 h122 h124 h125 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R (R (R u116 (R (R Z2698 u84 84) u100 100) 116) u120 120) u124 124)
  have u114 := (R (R (R u116 (R (R Z2699 u84 84) u100 100) 116) u120 120) u124 124)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2373421 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4100 u62 62),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u1 Z825 1),(R u37 Z1883 37),Z3293⟩,⟨Z288,Z1121,Z2124,Z3641⟩,⟨Z500,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2406,Z3926⟩,⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R u93 Z1582 93),Z2815,Z4006⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4119,(R u1 Z36 1),(R u1 Z36 1)⟩,Z895,(R u37 Z1908 37),Z3327⟩,⟨(R u71 Z332 71),(R u71 Z1163 71),(R (R Z2194 u44 44) u171 171),Z3746⟩,⟨Z541,(R (R Z1365 u28 28) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3948 u100 100)⟩,⟨(R u71 Z745 71),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 Z2920 57),Z4025⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4144 u124 124),(R Z87 u74 74),(R Z87 u74 74)⟩,(R Z964 u84 84),(R u37 (R u7 Z1973 7) 37),Z3413⟩,⟨(R u71 Z367 71),Z1197,Z2250,Z3825⟩,⟨(R Z594 u74 74),(R (R Z1444 u84 84) u124 124),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3967⟩,⟨Z773,(R u37 (R u1 Z1677 1) 37),(R u57 Z3011 57),(R Z4046 u120 120)⟩⟩,⟨⟨Z159,(R u93 Z1058 93),Z2034,Z3519⟩,⟨Z452,(R u57 Z1245 57),Z2336,Z3906⟩,⟨Z653,(R (R Z1524 u29 29) u62 62),(R u101 Z2742 101),(R (R Z3987 u84 84) u100 100)⟩,⟨Z796,Z1765,(R (R (R Z3210 u94 94) u110 110) u122 122),(R Z4079 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4104 u100 100),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z843 65),(R u101 Z1890 101),(R (R Z3311 u120 120) u124 124)⟩,⟨(R Z296 u69 69),(R Z1127 u94 94),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3661⟩,⟨Z512,(R (R Z1336 u94 94) u122 122),Z2414,(R Z3935 u62 62)⟩,⟨(R u7 Z713 7),Z1586,(R u115 Z2843 115),Z4010⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4128 u62 62),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u114 Z908 114),(R u37 Z1913 37),Z3353⟩,⟨(R u7 Z338 7),(R u71 Z1171 71),Z2203,Z3753⟩,⟨Z547,Z1374,Z2467,Z3952⟩,⟨(R u71 Z751 71),Z1641,(R u57 Z2925 57),(R Z4031 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4150 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z991 u28 28) u148 148),(R u101 (R u71 Z1999 71) 101),Z3425⟩,⟨(R u1 Z396 1),Z1201,(R (R Z2270 u100 100) u124 124),Z3872⟩,⟨Z599,(R u93 Z1490 93),(R u115 (R Z2646 u113 113) 115),Z3972⟩,⟨Z777,(R u101 (R u65 Z1703 65) 101),(R u121 Z3037 121),Z4065⟩⟩,⟨⟨Z163,(R Z1072 u69 69),(R u57 Z2070 57),Z3550⟩,⟨Z456,(R u121 (R u93 Z1268 93) 121),Z2347,Z3913⟩,⟨Z664,Z1558,Z2769,(R Z3991 u84 84)⟩,⟨Z800,Z1819,Z3230,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4111 u100 100) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,Z864,(R u101 Z1896 101),Z3317⟩,⟨(R u71 Z319 71),(R u7 Z1137 7),(R (R (R Z2166 u74 74) u110 110) u122 122),Z3670⟩,⟨Z520,(R (R (R Z1340 u74 74) u94 94) u122 122),Z2430,Z3939⟩,⟨(R u7 Z722 7),(R u93 Z1594 93),(R Z2856 u120 120),Z4016⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4132,(R u1 Z45 1),(R u1 Z45 1)⟩,Z917,(R u101 Z1935 101),Z3375⟩,⟨(R u7 Z342 7),Z1182,Z2211,Z3773⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1391,(R Z2484 u110 110),(R Z3958 u62 62)⟩,⟨Z762,(R Z1653 u94 94),(R u121 Z2937 121),Z4036⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4163 u62 62) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),Z2023,Z3445⟩,⟨(R u65 Z431 65),Z1206,(R u37 Z2278 37),Z3898⟩,⟨(R u93 Z631 93),(R (R (R u93 Z1498 93) u94 94) u125 125),(R u37 Z2708 37),(R Z3978 u62 62)⟩,⟨Z782,Z1727,(R u121 Z3041 121),Z4069⟩⟩,⟨⟨Z247,(R Z1097 u150 150),(R u121 Z2093 121),Z3603⟩,⟨Z460,(R u121 Z1276 121),Z2383,Z3918⟩,⟨(R Z673 u142 142),Z1563,Z2788,(R (R Z3997 u62 62) u84 84)⟩,⟨Z804,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R Z3234 u64 64) u191 191),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4115,(R u65 Z32 65),(R u65 Z32 65)⟩,Z875,(R u101 (R Z1904 u69 69) 101),Z3322⟩,⟨(R u71 Z327 71),(R u7 Z1148 7),Z2170,Z3696⟩,⟨Z529,Z1358,Z2437,Z3943⟩,⟨(R u71 Z733 71),Z1608,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4021⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4138 u62 62),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z940 u51 51),(R Z1957 u110 110),Z3386⟩,⟨(R u71 Z362 71),Z1191,Z2219,Z3820⟩,⟨Z579,Z1423,(R u116 (R u114 Z2579 114) 116),Z3962⟩,⟨Z769,(R Z1658 u94 94),Z2999,Z4040⟩⟩,⟨⟨⟨Z155,(R Z4167 u62 62),Z155,Z155⟩,(R (R Z1049 u5 5) u29 29),Z2029,Z3472⟩,⟨Z446,(R (R Z1233 u84 84) u120 120),(R u101 Z2320 101),Z3902⟩,⟨(R u93 Z641 93),Z1514,(R u37 Z2716 37),(R Z3982 u84 84)⟩,⟨Z790,Z1756,(R (R (R Z3205 u110 110) u122 122) u125 125),(R Z4075 u120 120)⟩⟩,⟨⟨(R Z270 u5 5),(R Z1102 u150 150),(R u121 Z2106 121),Z3613⟩,⟨Z493,Z1288,Z2392,Z3922⟩,⟨Z680,(R Z1577 u29 29),Z2799,Z4002⟩,⟨Z811,(R u37 Z1874 37),(R Z3258 u125 125),(R Z4096 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4101,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z827 1),(R u37 Z1885 37),Z3294⟩,⟨Z290,(R Z1123 u94 94),Z2135,Z3644⟩,⟨Z503,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2408,(R Z3931 u120 120)⟩,⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R u93 Z1583 93),Z2821,Z4007⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4124 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u114 Z897 114),(R u37 Z1910 37),Z3328⟩,⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1165 71),(R (R Z2195 u44 44) u171 171),Z3749⟩,⟨Z544,(R (R Z1366 u28 28) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3949⟩,⟨(R u71 Z746 71),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2921 57),Z4026⟩⟩,⟨⟨⟨Z88,(R Z4145 u62 62),Z88,Z88⟩,Z971,(R u37 (R u7 Z1974 7) 37),Z3415⟩,⟨(R u71 Z370 71),Z1198,Z2253,Z3854⟩,⟨(R Z595 u74 74),(R (R Z1445 u84 84) u124 124),(R u116 (R u115 Z2625 115) 116),(R Z3968 u100 100)⟩,⟨Z774,(R u37 (R u1 Z1678 1) 37),(R u57 Z3012 57),(R Z4047 u124 124)⟩⟩,⟨⟨Z160,(R u93 Z1060 93),(R (R Z2060 u100 100) u120 120),Z3521⟩,⟨Z453,(R u57 Z1250 57),Z2340,Z3909⟩,⟨Z656,(R (R Z1525 u29 29) u62 62),(R (R Z2748 u113 113) u125 125),(R Z3988 u84 84)⟩,⟨Z797,(R Z1788 u51 51),Z3211,(R Z4080 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4105 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z845 65),(R u101 Z1891 101),(R (R Z3312 u120 120) u124 124)⟩,⟨(R u7 Z304 7),(R Z1128 u94 94),(R (R Z2142 u58 58) u170 170),Z3663⟩,⟨Z514,(R (R (R Z1337 u74 74) u94 94) u122 122),Z2418,(R Z3936 u62 62)⟩,⟨(R u7 Z714 7),(R u93 Z1590 93),(R u115 Z2845 115),(R Z4013 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4129 u62 62),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u114 Z909 114),(R u37 Z1914 37),Z3359⟩,⟨(R u7 Z339 7),(R u71 Z1172 71),Z2205,Z3754⟩,⟨Z548,Z1388,Z2471,Z3953⟩,⟨Z758,Z1649,(R u57 Z2926 57),(R Z4032 u62 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4151 u62 62),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 (R u71 Z2000 71) 101),Z3427⟩,⟨(R Z410 u137 137),Z1202,(R (R Z2274 u100 100) u124 124),Z3895⟩,⟨(R (R Z625 u5 5) u29 29),(R (R (R u93 Z1495 93) u94 94) u125 125),Z2700,Z3973⟩,⟨Z778,Z1712,(R u121 Z3038 121),Z4066⟩⟩,⟨⟨Z164,Z1076,(R u57 Z2074 57),Z3599⟩,⟨Z457,(R u121 Z1270 121),(R Z2353 u62 62),Z3914⟩,⟨Z665,Z1559,(R (R Z2778 u50 50) u62 62),(R Z3992 u84 84)⟩,⟨Z801,Z1822,Z3231,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4112 u62 62) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,Z865,(R u101 Z1898 101),Z3318⟩,⟨(R u71 Z320 71),(R u7 Z1139 7),(R (R Z2167 u74 74) u122 122),Z3689⟩,⟨Z522,Z1341,Z2432,(R Z3940 u84 84)⟩,⟨(R u7 Z723 7),(R u93 Z1595 93),Z2869,Z4017⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4133,(R Z61 u130 130),(R Z61 u130 130)⟩,Z918,(R u101 Z1937 101),Z3382⟩,⟨(R u7 Z343 7),Z1184,Z2214,Z3810⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1392,Z2486,Z3959⟩,⟨Z764,(R Z1654 u94 94),(R u121 Z2938 121),Z4037⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4164 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1023,Z2025,Z3469⟩,⟨(R Z436 u74 74),Z1210,(R u37 Z2290 37),(R Z3899 u84 84)⟩,⟨Z632,(R (R u93 Z1499 93) u125 125),(R u37 Z2710 37),Z3979⟩,⟨Z785,(R Z1735 u50 50),(R u57 Z3116 57),Z4070⟩⟩,⟨⟨Z264,(R Z1098 u150 150),(R u121 Z2096 121),Z3604⟩,⟨Z462,(R u121 Z1277 121),Z2385,Z3919⟩,⟨(R Z674 u142 142),Z1571,(R u114 Z2796 114),(R Z3998 u84 84)⟩,⟨Z806,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R Z3235 u64 64) u191 191),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4116,(R u65 Z33 65),(R u65 Z33 65)⟩,Z876,Z1905,Z3323⟩,⟨(R u71 Z328 71),(R u7 Z1149 7),Z2185,Z3742⟩,⟨Z535,(R (R Z1362 u28 28) u155 155),Z2439,Z3945⟩,⟨(R u71 Z736 71),Z1609,(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4022 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4139,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z943 u51 51),Z1958,Z3388⟩,⟨(R u71 Z363 71),Z1193,Z2220,Z3821⟩,⟨Z582,Z1426,(R u116 (R u114 Z2580 114) 116),Z3963⟩,⟨Z770,Z1659,(R u57 Z3000 57),Z4041⟩⟩,⟨⟨Z156,(R u93 Z1051 93),Z2030,Z3500⟩,⟨Z447,Z1235,(R (R Z2325 u110 110) u125 125),Z3903⟩,⟨(R u93 Z644 93),Z1517,(R Z2722 u181 181),(R Z3984 u84 84)⟩,⟨Z791,(R u114 Z1757 114),(R (R (R Z3206 u94 94) u122 122) u125 125),(R Z4076 u124 124)⟩⟩,⟨⟨Z284,Z1105,(R u121 Z2109 121),Z3632⟩,⟨Z496,Z1296,Z2394,Z3923⟩,⟨(R (R Z699 u74 74) u94 94),(R Z1579 u29 29),(R Z2803 u120 120),Z4003⟩,⟨(R u1 Z814 1),(R u37 Z1875 37),(R Z3259 u125 125),(R Z4097 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4102,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z833 u145 145),(R u37 (R Z1888 u5 5) 37),Z3300⟩,⟨Z291,(R Z1124 u94 94),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3645⟩,⟨Z505,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2409,(R Z3932 u120 120)⟩,⟨Z705,Z1584,(R Z2829 u51 51),Z4008⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4125 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u114 Z899 114),(R u37 Z1911 37),Z3351⟩,⟨Z334,(R u71 Z1167 71),Z2197,Z3750⟩,⟨Z545,Z1372,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3950⟩,⟨(R u71 Z748 71),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z2922 57),Z4027⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4146,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z976,(R u101 (R u71 Z1988 71) 101),Z3417⟩,⟨Z387,Z1199,Z2256,Z3866⟩,⟨(R Z596 u74 74),(R (R Z1446 u84 84) u124 124),(R u116 (R u115 Z2627 115) 116),Z3970⟩,⟨Z775,(R u101 (R u65 Z1692 65) 101),(R u57 Z3015 57),(R Z4048 u62 62)⟩⟩,⟨⟨Z161,(R u93 Z1064 93),Z2064,Z3524⟩,⟨Z454,(R u57 Z1251 57),Z2342,Z3910⟩,⟨Z662,(R Z1526 u62 62),Z2753,(R Z3989 u84 84)⟩,⟨Z798,(R Z1791 u51 51),Z3226,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4106 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z849 65),(R u101 Z1892 101),(R (R Z3315 u120 120) u124 124)⟩,⟨(R u7 Z305 7),Z1129,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3665⟩,⟨Z515,(R (R Z1338 u74 74) u122 122),Z2420,Z3937⟩,⟨(R u7 Z716 7),(R u93 Z1591 93),Z2847,(R Z4014 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4130,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u114 Z910 114),(R u37 Z1915 37),Z3372⟩,⟨(R u7 Z340 7),(R u71 Z1175 71),Z2207,Z3756⟩,⟨Z551,Z1389,Z2480,(R Z3956 u120 120)⟩,⟨Z759,Z1650,(R u57 Z2928 57),Z4033⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4152,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),Z2011,Z3430⟩,⟨(R u65 Z424 65),Z1203,(R (R Z2275 u100 100) u124 124),Z3896⟩,⟨Z626,(R (R (R u93 Z1496 93) u94 94) u125 125),(R u37 Z2703 37),(R Z3976 u120 120)⟩,⟨Z779,Z1723,(R u121 (R u115 Z3039 115) 121),(R Z4067 u100 100)⟩⟩,⟨⟨Z178,Z1091,(R u57 Z2076 57),Z3601⟩,⟨Z458,(R u121 Z1271 121),(R Z2354 u62 62),(R Z3915 u100 100)⟩,⟨Z668,Z1560,(R u114 Z2784 114),(R (R Z3995 u84 84) u120 120)⟩,⟨Z802,Z1825,(R (R Z3232 u64 64) u191 191),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4113 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,Z866,(R u101 Z1899 101),Z3319⟩,⟨(R u71 Z321 71),(R u7 Z1143 7),(R (R (R Z2168 u74 74) u110 110) u122 122),Z3690⟩,⟨Z523,Z1352,Z2434,Z3941⟩,⟨(R u7 Z725 7),Z1604,Z2875,Z4019⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4136 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,Z919,(R u101 Z1938 101),Z3384⟩,⟨(R u7 Z344 7),Z1187,Z2217,Z3811⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1393,(R Z2487 u110 110),(R Z3960 u84 84)⟩,⟨Z765,(R Z1655 u94 94),(R u121 Z2944 121),(R Z4038 u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z4165 u62 62) u124 124),Z141,Z141⟩,(R (R Z1044 u5 5) u29 29),Z2026,Z3470⟩,⟨Z443,Z1222,(R Z2299 u173 173),(R Z3900 u84 84)⟩,⟨(R u93 Z635 93),Z1511,(R u37 Z2712 37),(R Z3980 u84 84)⟩,⟨Z787,(R Z1737 u50 50),(R u57 Z3117 57),Z4071⟩⟩,⟨⟨Z267,(R Z1100 u150 150),(R u121 Z2100 121),Z3609⟩,⟨Z464,(R u121 (R u93 Z1279 93) 121),Z2388,Z3920⟩,⟨(R Z675 u142 142),Z1572,(R u114 Z2797 114),Z3999⟩,⟨Z808,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R Z3236 u64 64) u191 191),Z4090⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4117,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z878,(R u37 Z1906 37),Z3324⟩,⟨(R u71 Z330 71),(R u71 Z1158 71),(R (R Z2191 u44 44) u171 171),Z3743⟩,⟨Z538,(R (R Z1363 u28 28) u155 155),Z2444,Z3946⟩,⟨(R u71 Z739 71),Z1614,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4023⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4140,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u115 Z958 115),(R u37 (R u7 Z1962 7) 37),Z3390⟩,⟨(R u71 Z364 71),Z1195,Z2221,Z3823⟩,⟨Z591,Z1432,(R u116 (R u114 Z2583 114) 116),Z3965⟩,⟨Z771,(R u37 (R u1 Z1666 1) 37),(R u57 Z3002 57),Z4042⟩⟩,⟨⟨Z157,(R u93 Z1054 93),Z2031,Z3501⟩,⟨Z450,(R u57 Z1239 57),Z2330,Z3904⟩,⟨(R Z647 u69 69),(R (R Z1522 u29 29) u62 62),(R u101 Z2729 101),(R Z3985 u84 84)⟩,⟨Z794,(R u114 Z1758 114),(R (R (R (R Z3207 u94 94) u110 110) u122 122) u125 125),(R Z4077 u62 62)⟩⟩,⟨⟨Z285,Z1109,Z2112,Z3633⟩,⟨Z497,Z1305,Z2401,Z3924⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R u93 Z1580 93),Z2806,Z4004⟩,⟨(R u1 Z821 1),(R u37 Z1876 37),(R Z3260 u125 125),(R Z4098 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4103 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u65 Z840 65),(R u101 Z1889 101),Z3306⟩,⟨Z293,(R Z1126 u94 94),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3651⟩,⟨Z509,Z1316,Z2411,(R Z3934 u124 124)⟩,⟨(R u7 Z710 7),Z1585,(R Z2832 u51 51),Z4009⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4127 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,Z907,(R u37 Z1912 37),Z3352⟩,⟨(R u7 Z336 7),(R u71 Z1169 71),Z2198,Z3752⟩,⟨Z546,Z1373,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3951⟩,⟨(R u71 Z749 71),Z1639,(R u57 Z2924 57),(R Z4030 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4149 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z982,(R u101 (R u71 Z1997 71) 101),Z3424⟩,⟨(R u1 Z389 1),Z1200,Z2262,Z3868⟩,⟨(R Z598 u74 74),(R u93 Z1485 93),(R u115 Z2639 115),Z3971⟩,⟨Z776,(R u101 (R u65 Z1698 65) 101),(R u121 (R u115 Z3036 115) 121),Z4049⟩⟩,⟨⟨Z162,(R u93 Z1067 93),(R u57 Z2067 57),Z3545⟩,⟨Z455,(R u121 Z1265 121),Z2344,Z3912⟩,⟨Z663,Z1553,Z2757,(R Z3990 u84 84)⟩,⟨Z799,(R Z1813 u100 100),Z3229,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4107 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z859 u113 113),(R u101 Z1895 101),(R (R Z3316 u120 120) u124 124)⟩,⟨(R u7 (R Z317 u5 5) 7),(R u7 Z1135 7),(R (R Z2164 u110 110) u122 122),Z3666⟩,⟨Z519,(R (R (R Z1339 u74 74) u94 94) u122 122),Z2421,Z3938⟩,⟨(R u7 Z720 7),(R u93 Z1592 93),(R u115 Z2850 115),(R Z4015 u62 62)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4131,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z911 u84 84),(R u101 Z1932 101),Z3373⟩,⟨(R u7 Z341 7),Z1177,Z2209,Z3757⟩,⟨Z557,Z1390,(R Z2483 u110 110),(R Z3957 u124 124)⟩,⟨Z761,Z1651,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4035⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4162 u120 120) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),Z2022,Z3443⟩,⟨(R u65 Z427 65),Z1205,Z2276,Z3897⟩,⟨(R u93 Z628 93),(R (R (R u93 Z1497 93) u94 94) u125 125),(R u37 Z2706 37),(R Z3977 u124 124)⟩,⟨Z780,Z1725,(R u121 (R u115 Z3040 115) 121),Z4068⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z1094,(R u57 Z2080 57),Z3602⟩,⟨Z459,(R u121 (R u93 Z1274 93) 121),Z2382,(R Z3916 u100 100)⟩,⟨Z671,Z1562,(R u114 Z2786 114),(R (R Z3996 u84 84) u124 124)⟩,⟨Z803,Z1831,(R (R Z3233 u64 64) u191 191),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4114,(R u65 Z31 65),(R u65 Z31 65)⟩,Z869,(R u101 Z1901 101),Z3321⟩,⟨(R u71 Z322 71),(R u7 Z1146 7),(R (R (R Z2169 u74 74) u110 110) u122 122),Z3691⟩,⟨Z525,Z1353,Z2435,Z3942⟩,⟨(R Z728 u143 143),Z1606,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4020⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4137 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,Z922,(R u101 Z1941 101),Z3385⟩,⟨(R u71 Z361 71),Z1189,Z2218,Z3813⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1421,(R (R Z2511 u50 50) u51 51),Z3961⟩,⟨Z768,(R Z1656 u94 94),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125),Z4039⟩⟩,⟨⟨⟨Z153,(R Z4166 u124 124),Z153,Z153⟩,(R (R Z1047 u5 5) u29 29),Z2028,Z3471⟩,⟨Z444,(R (R Z1231 u84 84) u120 120),(R u101 Z2317 101),Z3901⟩,⟨(R u93 Z637 93),Z1512,(R u37 Z2714 37),(R Z3981 u84 84)⟩,⟨Z788,(R u114 Z1755 114),(R (R Z3129 u29 29) u62 62),Z4072⟩⟩,⟨⟨(R Z269 u5 5),(R Z1101 u150 150),(R u121 Z2102 121),Z3610⟩,⟨Z465,(R u121 (R u93 Z1280 93) 121),Z2389,Z3921⟩,⟨(R Z677 u142 142),(R Z1574 u29 29),(R u114 Z2798 114),Z4000⟩,⟨Z809,(R (R (R Z1844 u44 44) u52 52) u164 164),Z3246,(R Z4095 u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4118,Z35,Z35⟩,Z881,(R u37 Z1907 37),Z3325⟩,⟨(R u71 Z331 71),(R u71 Z1161 71),(R (R Z2193 u44 44) u171 171),Z3745⟩,⟨Z540,(R (R Z1364 u28 28) u155 155),Z2450,Z3947⟩,⟨(R u71 Z742 71),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z2919 57),Z4024⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4143 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u115 Z961 115),(R u37 (R u7 Z1971 7) 37),Z3412⟩,⟨(R u71 Z365 71),Z1196,Z2222,Z3824⟩,⟨(R Z593 u74 74),(R (R Z1442 u84 84) u124 124),(R u114 Z2586 114),Z3966⟩,⟨Z772,(R u37 (R u1 Z1672 1) 37),(R u57 Z3003 57),Z4043⟩⟩,⟨⟨Z158,Z1056,Z2033,Z3505⟩,⟨Z451,(R u57 Z1244 57),Z2333,Z3905⟩,⟨Z652,(R (R Z1523 u29 29) u62 62),(R u101 Z2736 101),(R Z3986 u84 84)⟩,⟨Z795,(R Z1760 u100 100),(R (R (R (R Z3209 u94 94) u110 110) u122 122) u125 125),Z4078⟩⟩,⟨⟨Z287,Z1112,Z2117,Z3635⟩,⟨Z499,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2404,Z3925⟩,⟨(R (R Z702 u94 94) u110 110),(R u93 Z1581 93),Z2808,(R Z4005 u100 100)⟩,⟨(R u1 Z823 1),(R u37 Z1882 37),(R Z3263 u125 125),(R Z4099 u62 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
