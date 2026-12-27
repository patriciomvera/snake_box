import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2446505 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 129205167055019) (lf 1135030266232406172) (lf 3244363)) (node (lf 1140957193) (lf 104465954168998) (lf 15638249700) (lf 3441023)) (node (lf 32437539397651) (lf 140200551866551) (lf 140754200232120) (lf 102266124582956)) (node (lf 15100813457) (lf 14832738445) (lf 3260687) (lf 17047347326))) (node (node (lf 13221568645) (lf 7449468971) (lf 53332690051153) (lf 3318163)) (node (lf 10109040946669330530323) (lf 34638576050203) (lf 68726792478765) (lf 1695751)) (node (lf 121506840682651) (lf 1153025970829459632) (lf 141304224653533) (lf 123157382692916)) (node (lf 3557138469) (lf 663569) (lf 3440925) (lf 16644882534))) (node (node (lf 73733) (lf 3959857203) (lf 7181492323) (lf 3359079)) (node (lf 10537312389) (lf 139100906021037) (lf 1135037413930598572) (lf 17046757502)) (node (lf 6375596055) (lf 125358017388676) (lf 140203706269886) (lf 139650191573046)) (node (lf 1026915284114751620) (lf 1777753) (lf 3457325) (lf 1026915284114751620))) (node (node (lf 95118293082253) (lf 103915996881045) (lf 127558718357668) (lf 3424627)) (node (lf 1253401) (lf 69823216705583) (lf 202317522370640) (lf 94568469331996)) (node (lf 53328528777241) (lf 1925325) (lf 3260675) (lf 2031683)) (node (lf 2617548809) (lf 53332555816989) (lf 3440955) (lf 2617548809)))) (node (node (node (lf 10872733828) (lf 1417261) (lf 69825498701911) (lf 3539277)) (node (lf 10035389081661512712200) (lf 104465886920854) (lf 7315742763) (lf 10200743943)) (node (lf 10604478619) (lf 12819341497) (lf 8389615707) (lf 123156845821996)) (node (lf 2885984291) (lf 647239) (lf 3358995) (lf 2031702))) (node (node (lf 13221798021) (lf 12819243183) (lf 12986944728738600452128) (lf 3473761)) (node (lf 29139004465171) (lf 104466222637226) (lf 8389501005) (lf 1106006)) (node (lf 8117414157133615939732) (lf 1153024871049330848) (lf 1153060608667254972) (lf 138550545711156)) (node (lf 6778429477) (lf 114912791199888) (lf 3359011) (lf 17047683198))) (node (node (lf 204809) (lf 3691405347) (lf 59930162520133) (lf 3506535)) (node (lf 30238247673875) (lf 16980091061) (lf 1957999) (lf 100065759117336)) (node (lf 14966595743) (lf 13826056326) (lf 141304358969569) (lf 12482953274)) (node (lf 6912532515) (lf 6510288921) (lf 3424565) (lf 6912532515))) (node (node (lf 9961593105864873607174) (lf 101167217803412) (lf 1612349146651181126) (lf 3187075)) (node (lf 10330573011789929414664) (lf 11732696719070832476190) (lf 24696963152) (lf 10469531676)) (node (lf 10625756950164884652048) (lf 6241787981) (lf 3350935) (lf 1695830)) (node (lf 19864535048) (lf 68725987057693) (lf 3309887) (lf 19864535048)))) (node (node (node (lf 1409392645) (lf 97318390292621) (lf 69825364418591) (lf 3473751)) (node (lf 14026940553) (lf 12416639129) (lf 16040943787) (lf 11543830572)) (node (lf 18143888236565) (lf 12819308705) (lf 8523833403) (lf 138550008840236)) (node (lf 11476983971) (lf 1695943) (lf 3408153) (lf 126458870415456))) (node (node (lf 319495) (lf 16040452267) (lf 9445746397716005191888) (lf 3228003)) (node (lf 29139004465157) (lf 104466155389082) (lf 59930162339885) (lf 15301927012)) (node (lf 1302559) (lf 1613893) (lf 1720444884832075870) (lf 12214460470)) (node (lf 99517413499043) (lf 1613973) (lf 3408169) (lf 99517413499043))) (node (node (lf 1155085) (lf 1482805) (lf 1603340847750594596) (lf 3408241)) (node (lf 47832447000599) (lf 103915996946589) (lf 7449927727) (lf 13892780056)) (node (lf 12819095703) (lf 5436383241) (lf 17249050873) (lf 16644522042)) (node (lf 56628540137507) (lf 136904298930329) (lf 3359031) (lf 56628540137507))) (node (node (lf 1695889) (lf 34638307581975) (lf 131407277777063) (lf 3416479)) (node (lf 6789122479188201341064) (lf 12819325087) (lf 811059) (lf 123155772080156)) (node (lf 15100813471) (lf 7315628109) (lf 3547567) (lf 15302516836)) (node (lf 32438613270563) (lf 16980386013) (lf 3342663) (lf 32438613270563)))) (node (node (node (lf 4630683653) (lf 8707709974640019669132) (lf 123160269275294) (lf 3440987)) (node (lf 7674638256168252833928) (lf 16711622837) (lf 8389501035) (lf 12214919222)) (node (lf 10478164980977407000588) (lf 17248526497) (lf 208915598884972) (lf 12080144436)) (node (lf 3557072931) (lf 663629) (lf 3522841) (lf 126459138850916))) (node (node (lf 1368199) (lf 11879702701) (lf 9445746396616225063072) (lf 3391845)) (node (lf 99516071190661) (lf 16980091067) (lf 139104127590605) (lf 2031751)) (node (lf 2080595991) (lf 11953940561512599404548) (lf 140754603065566) (lf 125356540198966)) (node (lf 125906229502117) (lf 1540282755513507910) (lf 3522857) (lf 125906229502117))) (node (node (lf 42334217805837) (lf 1387137825643986964) (lf 130307766132901) (lf 3506545)) (node (lf 100615985504407) (lf 1564735) (lf 140203773485231) (lf 126454038577176)) (node (lf 1318945) (lf 1477229061658427400) (lf 3162371) (lf 704579)) (node (lf 127005875298467) (lf 6376087579) (lf 3506487) (lf 127005875298467))) (node (node (lf 1695903) (lf 1396149973036613654) (lf 127558852591782) (lf 3539325)) (node (lf 7969822190145161576584) (lf 17114325175) (lf 141303956054201) (lf 138548935098396)) (node (lf 123705863938193) (lf 14027432077) (lf 3326221) (lf 2031823)) (node (lf 102816082665643) (lf 16980353229) (lf 3457353) (lf 102816082665643))))) (node (node (node (node (lf 1106053) (lf 837765199746654370) (lf 1826911) (lf 3260747)) (node (lf 2214731789) (lf 104465954168982) (lf 16644907238) (lf 3473791)) (node (lf 50031738724379) (lf 140200551866543) (lf 136904768684216) (lf 11543371820)) (node (lf 8264866511433774596240) (lf 15906480269) (lf 3293455) (lf 15033172054))) (node (node (lf 10000375941) (lf 4228243495) (lf 53332689952801) (lf 3375457)) (node (lf 1220629) (lf 11585104751532957909034) (lf 8389501029) (lf 1105999)) (node (lf 121506572230805) (lf 1153025970829459616) (lf 140754468831452) (lf 125356405981236)) (node (lf 3020201989) (lf 6510223377) (lf 3522845) (lf 138553901154406))) (node (node (lf 1677860873) (lf 3557187619) (lf 6913024035) (lf 3408231)) (node (lf 12147990677) (lf 139100906021021) (lf 1067481769849749676) (lf 85772107743256)) (node (lf 6375858207) (lf 1630279) (lf 141304359002361) (lf 12482797626)) (node (lf 1026919682161262724) (lf 6510288983) (lf 3522861) (lf 1026919682161262724))) (node (node (lf 95118293049477) (lf 846777897163456660) (lf 129757741613220) (lf 3539315)) (node (lf 18143619768341) (lf 69823216705567) (lf 24696963180) (lf 98966515908636)) (node (lf 53328528777233) (lf 1925327) (lf 3285391) (lf 16912449603)) (node (lf 19864535076) (lf 68725718605853) (lf 3522875) (lf 19864535076)))) (node (node (node (lf 1089541) (lf 1351139264859291684) (lf 53332690001951) (lf 3359063)) (node (lf 9731940489) (lf 12416639157) (lf 7449960491) (lf 10201653272)) (node (lf 12483526811) (lf 12819341473) (lf 8389615675) (lf 125355869110316)) (node (lf 87650737709102135901454371) (lf 778319) (lf 3178773) (lf 16912449622))) (node (node (lf 1105927) (lf 16040468655) (lf 12986944728738332016672) (lf 3490145)) (node (lf 15944596496389) (lf 104466222637210) (lf 8389500973) (lf 15033171975)) (node (lf 8117414157133615939724) (lf 565315) (lf 139104060407996) (lf 139650057355316)) (node (lf 6778298373) (lf 1810649) (lf 3211559) (lf 139654889193596))) (node (node (lf 84122371432581) (lf 3691405331) (lf 55531981545509) (lf 3539303)) (node (lf 47830433718291) (lf 12684992669) (lf 7449960551) (lf 102264782405656)) (node (lf 10671579287) (lf 126457663250566) (lf 17249067257) (lf 123157785346106)) (node (lf 3691372583) (lf 16711950553) (lf 3473717) (lf 3691372583))) (node (node (lf 1187975) (lf 103366241058964) (lf 1612349146651181094) (lf 3219847)) (node (lf 10330573015638421454856) (lf 11732696719070564040734) (lf 24696946768) (lf 10469629980)) (node (lf 10805829789) (lf 7315529805) (lf 3416479) (lf 15033172047)) (node (lf 19864518664) (lf 68725718491165) (lf 3350935) (lf 19864518664)))) (node (node (node (lf 2483134469) (lf 6936768500368374268044) (lf 105784551419033653416149022) (lf 3490135)) (node (lf 11879587985) (lf 16711622839) (lf 130857723322538) (lf 12080021511)) (node (lf 15944730714125) (lf 17248542881) (lf 8255135803) (lf 139649520484396)) (node (lf 93469629776035) (lf 1827023) (lf 3424537) (lf 16644833376))) (node (node (lf 581639) (lf 12819226791) (lf 8302034753247350751392) (lf 3309923)) (node (lf 10182728842672787832836) (lf 12685107381) (lf 139104127639781) (lf 15435874311)) (node (lf 2214846487) (lf 6778626117) (lf 1720444884832075838) (lf 13893025846)) (node (lf 125905692565667) (lf 14832836757) (lf 3424553) (lf 125905692565667))) (node (node (lf 24740957921293) (lf 1387137825643986964) (lf 1603336999258325028) (lf 3441009)) (node (lf 47832446984211) (lf 139100905971885) (lf 8523735087) (lf 10201251864)) (node (lf 14966579351) (lf 5973254153) (lf 17249050849) (lf 138550948364346)) (node (lf 56628540203047) (lf 136354476007576) (lf 3408183) (lf 56628540203047))) (node (node (lf 1302663) (lf 1396149973036711974) (lf 128108608413863) (lf 3441021)) (node (lf 7969714099905612644488) (lf 17114325179) (lf 203417839222834) (lf 125354795368476)) (node (lf 88521223381137) (lf 100344827939109294114897932) (lf 3383707) (lf 15435874383)) (node (lf 58827831877675) (lf 15101304989) (lf 3375433) (lf 58827831877675)))) (node (node (node (lf 4630814725) (lf 8707709976289488437388) (lf 139652943691934) (lf 3277149)) (node (lf 1543675923) (lf 136901614280857) (lf 7315742765) (lf 12482723847)) (node (lf 10478164982626875768844) (lf 17248493729) (lf 208915598884956) (lf 12080242740)) (node (lf 6778298403) (lf 6510223437) (lf 3244315) (lf 16644866148))) (node (node (lf 1630343) (lf 11879686289) (lf 6913040483) (lf 3424613)) (node (lf 10268876933) (lf 103916399665325) (lf 139104127590573) (lf 16912449543)) (node (lf 4228112411) (lf 15369609413) (lf 140754603065534) (lf 126456051843126)) (node (lf 125905692565637) (lf 1540282755513507862) (lf 3309867) (lf 125905692565637))) (node (node (lf 9887797112474236461060) (lf 1387137825643986964) (lf 128108474179749) (lf 3539313)) (node (lf 86871620378758) (lf 34638576148527) (lf 140203773452463) (lf 16644243480)) (node (lf 53328528793629) (lf 1477229061658411016) (lf 3195139) (lf 15033172035)) (node (lf 127005875364007) (lf 12765696389844770185242) (lf 3522871) (lf 127005875364007))) (node (node (lf 1695919) (lf 11437260579116744491030) (lf 1071984270166769830) (lf 3359103)) (node (lf 7969822190145161560200) (lf 17114325167) (lf 136904835801273) (lf 139648446742556)) (node (lf 15100813469) (lf 15906480325) (lf 3162383) (lf 16912449615)) (node (lf 102815948431523) (lf 14832738461) (lf 3490121) (lf 102815948431523))))) (node (node (node (node (lf 1335429) (lf 1053937981860438178) (lf 53332690034775) (lf 3293515)) (node (lf 5435957261) (lf 101167352037526) (lf 16644907236) (lf 3506559)) (node (lf 10404368998033204142098) (lf 140200551866527) (lf 8523849851) (lf 13892943916)) (node (lf 1335331) (lf 1695823) (lf 3326223) (lf 15301640278))) (node (node (lf 13221601413) (lf 7449600047) (lf 12986944728738600517712) (lf 3408225)) (node (lf 15944596496403) (lf 11585104751532957909018) (lf 7315693645) (lf 1695879)) (node (lf 6936696433977169445004) (lf 1153025970829394080) (lf 140754468831420) (lf 126455917625396)) (node (lf 6778363941) (lf 123709085556881) (lf 3178785) (lf 139653412798566))) (node (node (lf 1677860873) (lf 3557187603) (lf 106993846205060452603936802) (lf 3424615)) (node (lf 12147925125) (lf 12685058221) (lf 1135037413930401964) (lf 94568200896536)) (node (lf 10805829783) (lf 6912925767) (lf 141304359002337) (lf 12482895930)) (node (lf 1368103) (lf 53332287348761) (lf 3375413) (lf 1368103))) (node (node (lf 112711552966797) (lf 103366442524836) (lf 1062977070777794724) (lf 3252619)) (node (lf 84628054144109948558278664) (lf 69823216672815) (lf 202317522370640) (lf 100066027552796)) (node (lf 53328528744465) (lf 15705161932) (lf 3293443) (lf 17046683715)) (node (lf 162730271342600) (lf 68725987057741) (lf 3211583) (lf 162730271342600)))) (node (node (node (lf 872488965) (lf 11068532857727317475340) (lf 69825498701855) (lf 3408215)) (node (lf 14026940557) (lf 101717107974297) (lf 16040960235) (lf 10469212167)) (node (lf 12483543195) (lf 17248542909) (lf 8523833451) (lf 126455380754476)) (node (lf 11208532131) (lf 909391) (lf 3277079) (lf 17046683734))) (node (node (lf 73735) (lf 11745452199) (lf 12986944727638820388896) (lf 3514795)) (node (lf 29139004497941) (lf 855787295844155546) (lf 7315497005) (lf 15033491552)) (node (lf 8117414155484147122316) (lf 581699) (lf 2089087) (lf 102266795671606)) (node (lf 29140078338053) (lf 1777861) (lf 3227943) (lf 29140078338053))) (node (node (lf 79174032212100) (lf 3959840803) (lf 59930162274341) (lf 3285391)) (node (lf 30238650343447) (lf 16980091053) (lf 8523735147) (lf 10201096216)) (node (lf 12819095707) (lf 5436399685) (lf 17249067233) (lf 125356808634426)) (node (lf 6912598055) (lf 15101272217) (lf 3506485) (lf 6912598055))) (node (node (lf 1302673) (lf 1499191) (lf 1612345298024710182) (lf 3375485)) (node (lf 10330573015638421438472) (lf 12819325111) (lf 1007715) (lf 13892812828)) (node (lf 123705863954589) (lf 6241755205) (lf 3449251) (lf 15034081376)) (node (lf 1400875) (lf 12839366271999406604316) (lf 3547567) (lf 1400875)))) (node (node (node (lf 4630618117) (lf 8707709976289488486564) (lf 105785658228184424664121374) (lf 3539287)) (node (lf 14027071633) (lf 136901614297241) (lf 1941613) (lf 12080701492)) (node (lf 51129505521685) (lf 12685090977) (lf 2072701) (lf 100067638165556)) (node (lf 1351717) (lf 1958095) (lf 3473689) (lf 138553498501216))) (node (node (lf 1122439) (lf 16040452263) (lf 9445746397716005191840) (lf 3342691)) (node (lf 99516339658901) (lf 12685107373) (lf 130307900350637) (lf 15436144742)) (node (lf 4228128799) (lf 6778560517) (lf 1720444884831944766) (lf 12214517814)) (node (lf 125906229436579) (lf 14832672917) (lf 3457321) (lf 125906229436579))) (node (node (lf 24740957888517) (lf 169328347856932) (lf 1603340847750348836) (lf 3457393)) (node (lf 47832447049751) (lf 139100905906333) (lf 69826438324327) (lf 123155503644696)) (node (lf 14966841503) (lf 1477229061658427460) (lf 17249018081) (lf 139650460008506)) (node (lf 88859811120685952352403462) (lf 6376104027) (lf 3424567) (lf 88859811120685952352403462))) (node (node (lf 1433735) (lf 1396149973036711958) (lf 130857454854342) (lf 3473789)) (node (lf 7969822190145161576596) (lf 12819292335) (lf 141303956185305) (lf 126454307012636)) (node (lf 10805813401) (lf 14027432133) (lf 3178765) (lf 15436734566)) (node (lf 10994736874783114616866) (lf 139103322218701) (lf 3408201) (lf 10994736874783114616866)))) (node (node (node (lf 10000343173) (lf 1433647) (lf 1843297) (lf 3211615)) (node (lf 1812111379) (lf 16711622809) (lf 68726792478821) (lf 12483354682)) (node (lf 88521223397525) (lf 17248428193) (lf 1711436586065690716) (lf 13893009460)) (node (lf 29140078338083) (lf 794705) (lf 3326235) (lf 138553766936676))) (node (node (lf 1122313) (lf 97318457409680) (lf 7181475939) (lf 3457381)) (node (lf 12147957909) (lf 139100906021045) (lf 130307497500845) (lf 16912539772)) (node (lf 6375596059) (lf 125907840311429) (lf 140754602934462) (lf 16644489270)) (node (lf 125906229436549) (lf 1540279456911376406) (lf 3391789) (lf 125906229436549))) (node (node (lf 9887797121271134789636) (lf 169328347742228) (lf 129757943210180) (lf 3359091)) (node (lf 100065759912070) (lf 34638576148511) (lf 1076488969238724782) (lf 138548666662936)) (node (lf 53328528793625) (lf 12175328519692063703106) (lf 3227907) (lf 15301640259)) (node (lf 819750800901554310) (lf 1810525) (lf 3359035) (lf 819750800901554310))) (node (node (lf 927837191354318982) (lf 105015777091735) (lf 130857387475110) (lf 3383707)) (node (lf 1269787) (lf 17114325151) (lf 140754200363224) (lf 98967589650476)) (node (lf 10805780625) (lf 13758931085) (lf 3211535) (lf 16913129596)) (node (lf 129204227498147) (lf 16980353181) (lf 3539273) (lf 129204227498147))))) (node (node (node (node (lf 1335431) (lf 1053944579064430763) (lf 69825498701915) (lf 3342667)) (node (lf 5436088337) (lf 855785096552431766) (lf 1925227) (lf 3539327)) (node (lf 102815008792731) (lf 9371806279240076607646) (lf 8389615723) (lf 11543429164)) (node (lf 2617548835) (lf 663631) (lf 3490065) (lf 15435874390))) (node (node (lf 11074183301) (lf 11879702695) (lf 12986944728738600517664) (lf 3440993)) (node (lf 29138736029715) (lf 11585104749883086422042) (lf 7315693613) (lf 704519)) (node (lf 8117288054694580748428) (lf 1153025970560958624) (lf 140754468700348) (lf 16644472884)) (node (lf 3557072901) (lf 123159329751244) (lf 3277089) (lf 16913465468))) (node (node (lf 139273) (lf 3959873587) (lf 1876069) (lf 3457383)) (node (lf 1237015) (lf 12685058205) (lf 1135037413527748780) (lf 98966247473176)) (node (lf 12819112095) (lf 98531217821735768159698950) (lf 17249067261) (lf 13893058618)) (node (lf 3691307043) (lf 5973401625) (lf 3391797) (lf 3691307043))) (node (node (lf 918828891648401540) (lf 103366442524820) (lf 1892455) (lf 3449251)) (node (lf 10330573015638421454868) (lf 69823216672799) (lf 202317522370640) (lf 102265050841116)) (node (lf 10625473221738958618640) (lf 5436448837) (lf 3326211) (lf 704591)) (node (lf 162730271342600) (lf 53332555702301) (lf 3277119) (lf 162730271342600)))) (node (node (node (lf 1409359877) (lf 1351139264859242508) (lf 69825364451415) (lf 3424599)) (node (lf 11879456905) (lf 136901614297269) (lf 15906726059) (lf 10470088732)) (node (lf 1286173) (lf 12819308721) (lf 8523833435) (lf 16644407340)) (node (lf 11476967587) (lf 1712335) (lf 3375385) (lf 125359358771296))) (node (node (lf 188423) (lf 12819226795) (lf 123710025212065) (lf 3539297)) (node (lf 29138736029701) (lf 103366643761306) (lf 68726792429613) (lf 15301640199)) (node (lf 8117414157133615890572) (lf 811075) (lf 69826438225983) (lf 12214362166)) (node (lf 55528894341157) (lf 1810629) (lf 3375401) (lf 55528894341157))) (node (node (lf 83572078723204) (lf 3959840787) (lf 1603340847750594628) (lf 3375473)) (node (lf 47830836387863) (lf 16980091037) (lf 8523735143) (lf 10201194520)) (node (lf 14966579355) (lf 4765294601) (lf 141304224751841) (lf 126456320278586)) (node (lf 6912663591) (lf 16711884953) (lf 3522869) (lf 6912663591))) (node (node (lf 1433745) (lf 34638307680295) (lf 1612349146650951718) (lf 3391869)) (node (lf 101715631349909) (lf 12819325103) (lf 1007667) (lf 10469687324)) (node (lf 10805829785) (lf 5167947789) (lf 3482023) (lf 15301640271)) (node (lf 32438747504683) (lf 15101305037) (lf 3342661) (lf 32438747504683)))) (node (node (node (lf 2483200005) (lf 8707709976289488486540) (lf 140202833862815) (lf 3359067)) (node (lf 14027202705) (lf 12416622745) (lf 7315742821) (lf 12214255623)) (node (lf 10478164982626875818004) (lf 17248526521) (lf 1711436586065690716) (lf 102266661453876)) (node (lf 3020202019) (lf 1712209) (lf 3490073) (lf 139653010145376))) (node (node (lf 1237127) (lf 16040583343) (lf 9445746397715736690848) (lf 3375461)) (node (lf 10537345173) (lf 12685107357) (lf 139104127639725) (lf 2031623)) (node (lf 6375612447) (lf 55530505150469) (lf 1720444884026638398) (lf 123157516910646)) (node (lf 99517413499013) (lf 120960776175764) (lf 3506473) (lf 99517413499013))) (node (node (lf 42333143932933) (lf 169328347856916) (lf 130307766132933) (lf 3482023)) (node (lf 84023517438318590189256710) (lf 9298010295745849426076) (lf 140203773485287) (lf 125354526933016)) (node (lf 8191210140627843104918) (lf 1477229060987322376) (lf 1157564759124410592) (lf 1695811)) (node (lf 100617059360931) (lf 6241869851) (lf 3473719) (lf 100617059360931))) (node (node (lf 1433759) (lf 1396146124410372118) (lf 130857454854310) (lf 3506557)) (node (lf 7969822186296669536392) (lf 12819292319) (lf 141303956185273) (lf 16644276252)) (node (lf 10805813393) (lf 15906513101) (lf 3244301) (lf 2031695)) (node (lf 96218878664867) (lf 139103322218653) (lf 3424585) (lf 96218878664867)))) (node (node (node (lf 11074084997) (lf 4228243499) (lf 53332690051161) (lf 3277151)) (node (lf 1812127763) (lf 1116994424628740248) (lf 59930565189677) (lf 1105987)) (node (lf 88521223397517) (lf 855787295642878112) (lf 208915598770268) (lf 12080300084)) (node (lf 55528357404707) (lf 6510223377) (lf 3375389) (lf 139653278580836))) (node (node (lf 1677795333) (lf 3691421747) (lf 6778806307) (lf 3539301)) (node (lf 99516339626117) (lf 103916399599773) (lf 139104127393965) (lf 17046683655)) (node (lf 4228112407) (lf 15369543813) (lf 1153061708313116862) (lf 138550679928886)) (node (lf 810742502000967812) (lf 12617996333166656798742) (lf 3440941) (lf 810742502000967812))) (node (node (lf 86321394720901) (lf 103916265447573) (lf 129757943210148) (lf 3391859)) (node (lf 100066162565254) (lf 69823216705591) (lf 1144045712696787118) (lf 139648178307096)) (node (lf 18143888220177) (lf 1695949) (lf 3252619) (lf 15435874371)) (node (lf 1035923583015338118) (lf 68725987057755) (lf 3391803) (lf 1035923583015338118))) (node (node (lf 1187857) (lf 855785096552431766) (lf 136904835916005) (lf 3408255)) (node (lf 32437673631771) (lf 105015911309487) (lf 140754200363192) (lf 100067101294636)) (node (lf 15100813465) (lf 15906611405) (lf 3244303) (lf 17046683727)) (node (lf 129205167038635) (lf 139103053652125) (lf 3195211) (lf 129205167038635))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eb61cd83e70859 0x1f23d7c4f104e5 0x171a0b6c17902da 0x174413a41798ce2) (w 0x42b485668f63 0x1ed628585188f67 0x14923dbc56d0b91 0xfc429147b98592)) (q (w 0x157433286008f77 0xd923dec00106ba 0x8fc12b47bf87f2 0x1f0e12082548f83) (w 0x172c3e2c6570c79 0x157e2af855c8f8f 0x19ac2be47c98002 0x1f2e00080690ab6))) (q (q (w 0x45c02a810101fe 0x19f42e8411b8236 0x1f3e33e86408f9b 0x14023e8c28f09fd) (w 0x1f5614a87d3879e 0x95a3ebc6710cdd 0x1edc33947d98482 0x1f760d482548fb7)) (q (w 0x13ca3efc29b0fa5 0x1f22b5c56b0cbe 0x95232fc1710302 0x68412a47e1835e) (w 0x1f961f484268fc7 0x15a603485690b09 0x18410d45858be2 0x11ac27882768be3)))) (q (q (q (w 0x1fa6061826a8fcf 0x19762b9865d09e5 0x19b23f5c0bd04d1 0xbe429e47ed8cfa) (w 0x171c33885908fdf 0x173a3f8c0e90b8f 0x6f400445cf8ae2 0x12e41b247f3836a)) (q (w 0x1fde333860e8feb 0x199c2ea47f98d02 0xff429545d58d02 0x1fd23fec4bb0ff7) (w 0x102421347f58966 0x200626784e28fff 0x200e2b9860b0775 0x1a02402c0270011))) (q (q (w 0x19ea403c6450cce 0x1fcc134467b8cfa 0x176e2b885da9013 0x2f4405c2c904cd) (w 0x19163338644901b 0x14c4407c67b0c9d 0x1f5c328481189c6 0xec61d884629027)) (q (w 0x19be33786710c49 0xf3c2814815884e 0x18ae316862a902f 0x149a40cc47f09fd) (w 0xeb4230481b87fa 0xa140a880da903b 0x19ac2ff481f8502 0x2086034835d0afa))))) (q (q (q (q (w 0x17462e8867d0b1d 0x193a411c2df0a69 0x1f342d748258cfa 0x9aa414c277104f) (w 0x19ec311482b8fe6 0x13f2417c531105b 0xa3c280483188fe 0x1ca42a887269067)) (q (w 0x20de05e83b6906b 0x2241cc2c90a4d 0x199c31d483b8d3a 0x20f616282648c77) (w 0x2241fc6910011 0x1ae400448418d2a 0x16f633885bc9087 0x18e2422c56d0c4d))) (q (q (w 0x211e32886398ce2 0x13ac10785bd0ca1 0x19d432b85c09093 0x168e2b885a28b83) (w 0x1f2425c56f0b95 0x213e114884d828e 0x14ea428c2f100f9 0x21562a3885385f2)) (q (w 0x215e0bf83d101f1 0x96242cc5510a01 0x195c33a485b847e 0x83c2e0851890bb) (w 0x217e17c82828b83 0x1462430c50b0a35 0x9aa431c505095e 0x219e16988658362)))) (q (q (q (w 0xa0a434c2cd0a4d 0x2094320486b85da 0xbec17e807c8c83 0x21b633d866c904b) (w 0xf5c214486f8a6a 0xb3c29343d787b2 0x149a214c3fd07b3 0x14d2438c3fd0586)) (q (w 0xbbc42848738812 0x15cc2ee82a490a3 0x21d6204871e8ae7 0xc16181830500f9) (w 0xd9243bc5430a4d 0x14ac43cc4b7097e 0xbfc154487b87fa 0x17fe2ff835c85ff))) (q (q (w 0x138243ec4950a55 0xa7442c487f899e 0xbfe0fc82fe9103 0x9d2441c4ef0a35) (w 0x6a43cd488585be 0x1f1c12a48878e4e 0x222e27785349113 0xaa2446c5110545)) (q (w 0x123426f82370462 0x223e3338672846f 0x90412d87db0a31 0x224e28285189123) (w 0x114244ac3a309d5 0xbec29d48978876 0x226e3e6866c9133 0x1f23f6c7ed0bb9)))))) (q (q (q (q (q (w 0x19a42c5489d81b2 0x2ce00080b30ab2 0x15662c0864d0bcd 0xaaa2c5c2b304c9) (w 0x19f430545e785da 0x227e0e781e68c17 0x1462450c1cf03c5 0x1152451c45109da)) (q (w 0x21bc28c48a58352 0x1e32437c50b05be 0x73c13948a781a2 0x22ae1ce83589153) (w 0x862456c2410fc5 0x1142457c2c103fe 0x18f4458c51d09da 0x172c2b6856f0ce6))) (q (q (w 0x18b42cb456d8b92 0x22ce0a5810c8b2f 0x180a45ac0650435 0x186c2b1c35d0ac6) (w 0x68e0d181ea8c07 0x4ba30dc33b08c5 0x154429448b780ca 0xf4428048b9859a)) (q (w 0x12407648bb852a 0x18e42d848bd82c2 0x16d432b8594917f 0xd72461c0ed1183) (w 0xe7421646018c02 0x231e2a78796918b 0x13fa2d9c6670b65 0x154427f48c98532)))) (q (q (q (w 0x15be2b785b49197 0x53c08648cd9142 0x23460618266919f 0x99a469c7c704b5) (w 0xa743e948d5817a 0x23662e380ec91af 0x94e12081a904a6 0x16622bec57d00d1)) (q (w 0x199c2c945718ae2 0x236e25185188b33 0x231245ec3c91179 0x199c31388c58792) (w 0x217431e45938b26 0x21760b0842c8c7b 0x1f246ec4a3089d 0x9d246fc23b0472))) (q (q (w 0x204c27548e181a2 0x16d2472c51911c7 0x6a442d45b59096 0x33406487ca9097) (w 0x4052816891cf 0x1994334855d0b4a 0x1576034857f0af6 0x23a622084430f79)) (q (w 0x1474475c63d08a1 0x10b2476c4ef09e2 0x8cc42648ef8c4e 0xd62426c2850506) (w 0x8fc13b48f1873e 0x3b42e3825691e7 0x228445f845091eb 0xa3c14148a18876))))) (q (q (q (q (w 0x23e60d481ea91ef 0xd7247dc2bb04d5 0xfa428d46078c0e 0x183a47fc50b11fb) (w 0x182c2f9460f908a 0xd54480c3b9108b 0x241606880e89207 0x5ce0308173025d)) (q (w 0xee2483c5050a69 0x90412d4405880a 0x1724447851a9213 0x223e34e807c8b93) (w 0x1f8a485c39d09d5 0x15b412a490d847e 0xbd403e490f91da 0x31c14342f585ee))) (q (q (w 0x172628285c8850f 0x244612c85b503c5 0x244e15a82f30649 0x1d2c3aa84090e91) (w 0x245e11f88a8922b 0x11ea48cc1a90e15 0x19342c0447b8992 0xba42ac80688b03)) (q (w 0x31c01e80f28ab3 0x2476282851a9237 0x247e0e784cf08dd 0x24861c9838f086d) (w 0x1ec2491c4c909d1 0x249616c87b18cfa 0x1692493c4d70a75 0x11f22d2c57b0cd2)))) (q (q (q (w 0xd341dc49298992 0x1694034492b884a 0x104420788208b4b 0x24be0d486d6925b) (w 0x223a498c1ff0551 0x1f6c12e488f8e8e 0xdfc1c082169267 0x42af859a926b)) (q (w 0x7f40c9455f820a 0x24de0fd82a88b37 0x11142b385eb0c69 0x13c412c45678002) (w 0x13c4228463588a2 0x213e049884e9273 0x178a2eec67d0bb9 0x19e415285e38bda))) (q (q (w 0x156e2ad80009277 0x1f2249ec0d10e91 0x24fe1228243034e 0xeea2c0c58100d1) (w 0x48c084494181a2 0x13e01a804e8247 0x106206ec03701b9 0xe4c20d44198726)) (q (w 0x137e1ca84de8837 0x13720eec03903b9 0xe40ef44dd872a 0x37e01b80de83bf) (w 0xe9a06dc03701b5 0xe3c1d443a7871e 0x13601a804c871f 0xd1a06bc02f01ad))))))) (q (q (q (q (q (q (w 0xcac19c40338066 0xd1e1c584148673 0x11121d4c38b0825 0xc40ea4413865e) (w 0x105614e885683ab 0x22ba222c2471109 0xe5411b4857896e 0x221619788e8846f)) (q (w 0x24aa457c02f11cd 0x158400048e78786 0x62b280008ac3 0x1a22b2c57f00d1) (w 0x160c034457b8af6 0x2262c3808880d3 0x62a050c5890141 0x18141ae418b8b52))) (q (q (w 0xdce304837286bb 0xf6a2bfc61707b5 0x18c420943db8c32 0x104e31984128b07) (w 0x13ca2c3c66109e5 0x19f405044f38cc6 0x62e33e818a8143 0x17e22bfc67d0afd)) (q (w 0x195c32345898cae 0x17e632b86548b53 0x184a2fdc62d0bf5 0x18b404446058c5a) (w 0x177e33885de8113 0x161a2fbc6670bed 0x17b42e145878cce 0x16e62f685b88b87)))) (q (q (q (w 0x156a2bdc6690af5 0x19ac2ff455b8cd6 0x16b633285ac8bdb 0x15822c1c6650b05) (w 0x188400045618c9a 0x1a631080688003 0x15e21aec62106b9 0x17ac2ce45798bd6)) (q (w 0xe2419680328b3b 0x17ae35280088067 0xd221a5c3910695 0xec00443498722) (w 0x182635283648bff 0x22309c6c10011 0x1a3c00446178d62 0x188635a80088c33))) (q (q (w 0x22316c6a90011 0x1a2c00446318d32 0x191e35e80088c67 0x2242326c6ad0011) (w 0x8fc13946558a16 0x198611f82748caf 0x3c2331c1a90de5 0x41c156466581be)) (q (w 0x8ec333c85100fa 0x1f2211cc2b50472 0x174a334c243048a 0x8fc330825702f2) (w 0x237c06c82828cd7 0xbb415a8291063e 0x1dac35587ca8ce3 0x52c06f467d8eb6))))) (q (q (q (q (w 0x1a9614c82668d1f 0x72c13946ad8592 0x6940f54891848e 0x24ae036823c91d3) (w 0xce1c485850065 0x13ac2c2c5b30ca5 0x23be2cc88ee9287 0x1c5c4a2c5511071)) (q (w 0x174422249478ea6 0x71c457494981d2 0x25360f787ca9297 0x14f2448c2db1121) (w 0x187c1d4494f8806 0x252e0e5894a92a3 0x254e02483c91155 0x600085bb03e9))) (q (q (w 0x16242ca448b8916 0x255e0d8826492ab 0x9cc4acc5d50a65 0x17f24adc1cb09a6) (w 0x14c107495d8b72 0x257e01f81e680a7 0x25860f884430315 0x7c43e488af0141)) (q (w 0x83c10580550542 0xb7416d8565048e 0x258e02481ea8543 0x2596021816501d9) (w 0x259e203840d1041 0x22ac4b4c5f70d01 0x25b62fb865292d7 0x138a4b7c4cf0a65)))) (q (q (q (w 0x1fe41dc49718992 0xb3c09749738a62 0x11e411a84de92eb 0xa3c132497788ea) (w 0x25ee288896e92f3 0x21ca4bec47f08bd 0x18ac32c497f8a22 0x211e42384e29303)) (q (w 0x163a4c1c0271075 0xd924c2c3bb0c16 0x54406d49878e66 0x13724c4c281050a) (w 0x31c074498b891a 0x71413482850146 0x26360f581e9032a 0xd924c7c1a508a1))) (q (q (w 0x15c44c649918e3a 0x18e42fa498d8b72 0x230e46188f89327 0x26561a184c908e9) (w 0x14c2143c1c5050d 0x6844b1496b92d6 0x24660d08918932f 0x237a4ccc29309fd)) (q (w 0xa4c194832305ee 0x267608082a69337 0x138a4cfc4b30a55 0x133c40849a1901e) (w 0x268e17185349023 0x125e24b843d08a1 0x100c4d2c4cf0a61 0x26a62d681d4934f)))))) (q (q (q (q (q (w 0x1a024c0c98109d1 0x12ec29549ab8b0e 0x11de26484768977 0xb844d6c4d30a65) (w 0x10344d149af8a22 0xe8c04449b18a22 0xcbc32e40898086 0xe341c585309367)) (q (w 0x5a62d28168936b 0x4de09a81370a69 0x169628881411345 0x39a044c1650111) (w 0x268e28881370b4a 0x26de1c3838b0855 0x8940f1844d09c5 0xe34274444d8446))) (q (q (w 0xa2c13349b9870e 0x26cc123872e9377 0x26fe0b1842c937b 0x9924e0c0bf1075) (w 0x66c22849c38516 0xb9c172857c938b 0x27260638282938f 0x57e021815f01d9)) (q (w 0x9d24e5c77d06c9 0x7540f449cd85ba 0x7ac0c381e8939f 0xfc0d581ea93a3) (w 0x9cc4a5827493a7 0x65c0e381e293ab 0x68e01f81a293af 0x27124ecc60b0779)))) (q (q (q (w 0x6d441f49c5887e 0x145a41fc1bd0372 0x4e415249db8952 0xb1c16286e08273) (w 0xfb630183ec93bb 0x180e0ae80cd01d5 0x277e355875b1041 0x20f24f0c1990ab5)) (q (w 0x26b441041b98372 0x1f2241ec5ed138e 0x27324d6c601087e 0x113a4e6c247019a) (w 0x112c32e49e3887a 0x279621e898e8897 0x277a2f8c23b0be1 0xb6c2b249df8ed6))) (q (q (w 0x17544bd49e785ba 0x27a612382df1152 0xa4c17c854b0645 0x27b611d832893d7) (w 0x23824f7c54b09fd 0xb7c123897f0baa 0x26e44b6835893e3 0x9a24f9c3870712)) (q (w 0xb2c37e49f5851e 0xb2c37849f78dc6 0x20bc21249f98e12 0x27ee25588e4905f) (w 0x1224082859d0c0d 0xa9404f82a3054a 0x41611a81dc813f 0x99a244c47908ea))))) (q (q (q (q (w 0x12bc4c7459d858e 0x27f63ed8860931f 0x19ec1dc89950a61 0x1f6c12a49958c16) (w 0x128c0d489ff8a32 0x146440984e09403 0x281620485309407 0x12bc3e286750a31)) (q (w 0x15bc44f4a07931e 0x28263f181a10b96 0x25e413381b11381 0x282e2fc84ea9383) (w 0xd62506c5990c4d 0x283e1dc8845908a 0x224c409c81309c5 0x284e2fc88009423))) (q (q (w 0x2856298880f09c1 0x6e250bc2c70dcd 0x18141dc4a198532 0x18141dd4a1b8c92) (w 0x228250fc5d9143b 0x92c2ad4a21834a 0x129c45042498492 0x32c3e54a23834a)) (q (w 0x127c4f240cf819e 0xa0c0ed889c93cb 0x227614882f50502 0x3b2512c4ef0a65) (w 0x175a01fc03f0156 0x22a42378a278b52 0xa642804a29839e 0x28b614985009457)))) (q (q (q (w 0x28be11681910409 0x28c611982350a75 0x158409f858d01ad 0x42206bc27704e6) (w 0x158615882a9056e 0x20ea2c6c915084d 0x1632519c1bd036a 0x1fd22c6c74b0782)) (q (w 0x6ec0044a358e8e 0x150c2804a378366 0x7ac46080ea9473 0x149251dc0491183) (w 0x17544b74a35946a 0x28fe0b080e6947b 0x22f23dfc7470f7d 0x3444604a418ae2))) (q (q (w 0x149c25b87be9487 0xd143a447bf8a4a 0x291e1e58500948b 0x258a524c1490835) (w 0xd144ec4a4b8b72 0x171406883c713b3 0x293e2da8962949b 0x235a528c3cb09f9)) (q (w 0x293c3f14a538a9e 0x1cb452986cb047e 0x14544a381a1145a 0x153c1f888690e02) (w 0x18142e649478796 0x23262a888c894a7 0xff436580ad0dcd 0x108c1df4a55879e)))))))) (q (q (q (q (q (q (q (w 0x165c302835901d6 0x9dc2eb85d90b12 0x108e1e4834501a2 0x295e13b85d101d1) (w 0x73c02484230e91 0x1d2c465829d0d96 0x232438b823f128e 0x108e2a889990e5a)) (q (w 0x295c52cc1c508f1 0xf643734a5b847e 0x12452d8a55015a 0x1cb434e80d10692) (w 0xf0446487171332 0x13fc14e86cb09fa 0x1d242a884230e9e 0x79c19a894a87b3))) (q (q (w 0x15bc074896506b6 0x17342e585970bf6 0x6a41ce80490792 0x1d1423f874d1096) (w 0x15bc0f444238e86 0x73c464c0490b96 0x1d3c11f82571297 0x251c3a583d90846)) (q (w 0x259650d84688847 0x220250dc2fb09b9 0xa1c0f14881879e 0xbe42cb856f01ce) (w 0x1cb42e685cb0526 0xf140d0842304ba 0x2b416687010e92 0x1b9c0b082c90e2e)))) (q (q (q (w 0x1b2c4a3874b059e 0x260421542879102 0x1d2c3aa8915099e 0x5843a483c5050e) (w 0x251c3a582cf0dce 0x230a143c8810d96 0x260623f874d0092 0x26043a7839d050d)) (q (w 0x2b43a483c507b2 0x1b9c0b082c90e2e 0x1b2c4a3874b059e 0x28ac38b42879102) (w 0x190632084689303 0x15f252ac4670901 0x2714272855b044a 0x194c05380af13aa))) (q (q (w 0x5740b287cd0c72 0x16c42d98423047e 0x7ac38b88c10b5e 0x1404396829901a2) (w 0x1a6c3a18745145a 0x149424a8749078a 0x1d343df8701034a 0x1242a88287146a)) (q (w 0x1d2c1ce88810d96 0x13c44704423928e 0x1f3431c82d908a2 0x5642d785b10646) (w 0x230606888c103d6 0x16e40f281c5103d 0x230439684eb0cb6 0x1241ce842309f6))))) (q (q (q (q (w 0x125451a874d034a 0xa1c3df85250e02 0x1d2444086cb078a 0x1d2c34e855107b2) (w 0x8fc3ee4287928e 0x108e25384e287b3 0x10623dfc39d09d1 0x207e29c853b02aa)) (q (w 0x2306311860b0771 0x22f24a3c1a9112d 0x23bc45e4a35815a 0x23be1d6845c917b) (w 0x297606883c50775 0x297e3a583c30e91 0xd52530c50f0a61 0x10244b380330666))) (q (q (w 0x298e28788208067 0x298a532c2d50a55 0x6c44c14a638a1a 0x15ec2ba805a9307) (w 0x15ee0d081ea8aeb 0xc82533c39d0855 0x152c0b58a6991be 0x27ae14989eb05f2)) (q (w 0x2812535c1d90511 0x133c282835912d2 0x1d2c3aa83c3073a 0x3e42aa854b007a) (w 0xa4c1438753145a 0x25a63a483cf068a 0x1a744b4817d1099 0x1a0a426c2930e8e)))) (q (q (q (w 0xb144e149699426 0x29b62a588d69427 0xefa537c4cf1421 0xd141e18a050ff2) (w 0x133c0638749122a 0x10742a5884d0eaa 0x73c23f874e909b 0x29c647c81e90e9a)) (q (w 0x147a539c4ef0a2d 0x141446d4a758c7a 0x297e2aa8a5e94ef 0x1d52426c84d0e95) (w 0xb444e04a798a96 0x1c041f487170dce 0x11444c7851f0352 0x270632886390fae))) (q (q (w 0x1d4c426850514f1 0x2704275484d850e 0xa1c3a984a309da 0xa1c47287529383) (w 0x109253cc74b073a 0x29f628b8a7b8cde 0xe7425189c114f1 0x21343a7847f0e9a)) (q (w 0x140c3a582870ea6 0xd141ac484d852a 0x21361e7884c9383 0x201e4b7880708dd) (w 0xe844e0896d09d1 0x15544264a7f808e 0x2a060ca8962909b 0x128c3808a190e99)))))) (q (q (q (q (q (w 0x286614387530956 0x21fa3f2c1610fc9 0x19bc28d4a83873a 0x1d4c3aa85050b1a) (w 0x133c4b5458d850e 0x152c3aa89150a0a 0xd1420e82870ea6 0x205640a851a92d7)) (q (w 0x24fe12e893f04ad 0x2a1626984cd1041 0x2a1e24c85070a31 0x140a544c4d109d1) (w 0x128c3a6847f11de 0x25ac3a78a79092a 0x21343658a5f0092 0x1d4c282841d0526))) (q (q (w 0x1d242a58755050e 0x133c1a28972909b 0x15543a5496b881e 0x1274300484d909a) (w 0x238e471851e893b 0x5dc0b582f514d1 0x16361e5858c94bf 0x237c534c1450505)) (q (w 0xfa42c682f90642 0x1d1c34e8a5f0dce 0x1d2c14982870ea6 0x5644268a2d0796) (w 0x2a3620c853c9517 0x1b9c1f4858d14d2 0x1d4c545830b0596 0xf2c3a58293050e)))) (q (q (q (w 0xc2e0ac884d145a 0x29a451683cb1519 0x27ea2c6c84d0526 0x2a2e2828a69873a) (w 0x281a546c2870ea6 0x2a343a54a8f8876 0x2a364268a2d0796 0x2a343aa82f90b19)) (q (w 0x95a185c30b0e02 0x100c53383bb01c6 0x182c2e7862b0a7a 0x193c32d865909de) (w 0xe7425584eb11ca 0x1d4c546875505f2 0x235c36583c1050e 0x28b41e5874b0e92))) (q (q (w 0xe7445e458d909a 0x1b9c1f480ad02c2 0x1634380899b0596 0xf2c365874b0616) (w 0x1a7451688d70782 0x213414387530e8e 0x163625189468617 0x18e445ec93904a9)) (q (w 0x23e42d881791273 0x95a546c4a30352 0x15942ad8669014e 0x2bc3344a918afa) (w 0x972549c25d04aa 0x286438b48d991b2 0xfa44714a958616 0xf2c3a58a97873a))))) (q (q (q (q (w 0xa3c28082870ea6 0x2a54426830b0e2e 0x1c5c4bc82c70dce 0xc2c38b8a330616) (w 0x1c5c1478a469467 0xa0254ac84d0616 0x1d5417c885308e2 0x260c4e14a998a0a)) (q (w 0x27ec38082c51376 0x1d4c54a874b073a 0x2a641858717050e 0xa1c3a98a330902) (w 0x1c5c426828f0fa2 0x2304212430b8616 0x18363eb860c8fa3 0x152c280484d8a2e))) (q (q (w 0x260e01e80fa9183 0x1f4a519c5550fa5 0x133c4b94a958a96 0x2a543aa89150a0a) (w 0x1d4c519874b0786 0x201a54cc345050e 0x11fc2814807899e 0x29e254ec3cf1537)) (q (w 0x1d4c25187550a0a 0x1d3c54e874d050e 0x1d245198a951532 0x128c22a4a338d96) (w 0x95446685ca94f3 0x11c0f448cd847e 0x1b2c14e8a32952b 0xdc41ef86009467)))) (q (q (q (w 0x147a54cc51b0a32 0x146a54ec3e50952 0x2a861ef8a9f8a12 0x2a8e19883dd076d) (w 0x2a960ba80b701e9 0x1424202860d0a35 0x113c4c98354880b 0x264e3eb85188c1b)) (q (w 0x16c2553c3df0a3d 0x6a44504aa98fae 0x13244ac86569557 0x256623c8475038a) (w 0x14624b4c96912dd 0x29142364aad89de 0x1240f485af0f9e 0x28cc185872d039e))) (q (q (w 0x13c449e8276948b 0x7a42d787cd148a 0x1cb40e78a330092 0x92413b493d8616) (w 0xb4616887e8948b 0xd6a3f4c0a50f91 0x9e24b6c4eb12da 0x14ca557c1e9104e)) (q (w 0x20b421349a19342 0x15c434344278a6a 0x9dc278846c905b 0x185430885db0b52) (w 0x289e513846c8b53 0x16a61a285a90779 0x2302558c0d1078e 0x167437348c18532))))))) (q (q (q (q (q (q (w 0x3a407580a302c2 0x1b9c4c985908dcf 0xa1c3a980491432 0x1c5c14c84ef1466) (w 0xf14185872d047e 0x1cb451980d10e96 0x155452346e78616 0x1c5c14c86e71327)) (q (w 0x1d24185872d047e 0x29462aa8a508dcf 0x3aa559c3c5143d 0xd2452c4ab5941a) (w 0x296649e874f0d3a 0x1b9c52c8a1f04ed 0x344528874b078a 0x28cc185872d0e92))) (q (q (w 0x1b9c52c8276956f 0x1cb4519874901a2 0x71c3e54a598616 0x5940f487cb8396) (w 0x17642b7859701d6 0x2adc2058a590bae 0x12452d80af014e 0x29443a583c50692)) (q (w 0x1a7434d87430e8a 0x1d24068893d0e9e 0x2966185872d1466 0x1d2c48a80d11565) (w 0x13fc2aa874913de 0x28cc52c87170532 0x285252dc30b0e5a 0x7141ce834908f6)))) (q (q (q (w 0x141450c8a5b04ee 0x15543aa89150e96 0x1c5c14c84ff13de 0xa1c3a9869d14b2) (w 0x344373893d0e9e 0xc2c3968a330e92 0x13ac2fc859488f7 0x156248ac16501d6)) (q (w 0x299c226852f0816 0x189c470835b09c2 0x1f342b785890bf2 0x3ac2c785950b32) (w 0x1241e3839d122a 0xe74505444d81a2 0x1d4c50cc4a313df 0x1d3c23f874d050e))) (q (q (w 0x17b252cc47b127a 0x145c26683df07ca 0x15642828409142a 0x238413b81cb0afa) (w 0x57452c85d70cea 0x1d141ce8915089a 0x344373869b0e86 0xf1c024830b0e5a)) (q (w 0x1d342518a330e92 0x24f43a7847b08fe 0x5a252cc2870ea6 0x72c0e3855d0156) (w 0x157613b80e901d6 0x26023f8c7f11095 0x196c2dc83cb14e2 0x124185872d09d6))))) (q (q (q (q (w 0x11fc3a684a31466 0x1d4c49e874f08f6 0x29643a58555050e 0x3ac09a88e09303) (w 0x296e06885710bb6 0x1cb4068834d0779 0x28cc3a483c70616 0x197a1a6c6151302)) (q (w 0xc84194875505f6 0x237c14c82c50822 0x6a438087170776 0x4c41a68455034a) (w 0x1cb406887470d3a 0x28cc3a483c70616 0x11ec23f874d0946 0xa1c3a9893d0e9e))) (q (q (w 0x185452c874b0aaa 0x18741a3465f8c7e 0xeec1ea85ed107a 0x113c4f184ed0a2e) (w 0x1a1c32f834d0946 0x1d1430a863f0cf2 0x1cb4068869b0e86 0x28cc3a483c70616)) (q (w 0xa1c3a9847f0e9a 0x26041d0839914b2 0xa1e49e874f08f6 0x15c42ed8a5b0ab9) (w 0x1d144c083a1050e 0x344373869b0e86 0xf1c024830b0e5a 0xa1e52c8a330e92)))) (q (q (q (w 0x2702185c3c10a01 0x18f4449434792aa 0x141c2508518869b 0x12861a283b888f7) (w 0x19a2aec2870ea1 0x19e09481250702 0xe060bb816b00f9 0x159230ec0a904ad)) (q (w 0x51407b45ad8b5a 0x136c44c465f81f6 0xf8420384248d37 0xf8c1f5849c8d3b) (w 0x90c44187c90a32 0x95405480b109de 0xf8c54f424384ba 0x1b9e267846a893b))) (q (q (w 0x1092380c43d1359 0x29c12c4745873a 0x2ac23a3c1a9048a 0x6d41324749839e) (w 0x1241e480ec8ea3 0x1fd63bc87f48ea7 0x10244b284ed12e5 0x2241ec3450786)) (q (w 0x1bb41b248998052 0x1f5c53982548ddb 0x141447e493d82f2 0x25561f4881491fb) (w 0xd2a31ac63b0c69 0x7407c434b88e6 0x13407c447381ea 0x25ce0a580da92cb)))))) (q (q (q (q (q (w 0x14e2431c7d710c5 0x14d24c0c3950726 0x26b64e3857d081a 0x1e524f1c4a3112d) (w 0xb7c4bd4a338aa2 0x128c1a689e294b3 0x26ee16389ba869b 0x25fa52dc4a31421)) (q (w 0x12ac4494a7185be 0x2a7e4b9828294e7 0xfa4216866f0a3d 0xe741e48ab382c2) (w 0x2ae60628008956f 0x1b4a320c64109c1 0xb2c3834abb868a 0x234c44b4abd8dde))) (q (q (w 0x9ea469c4a7035e 0xcd43de427b944e 0x183c1df4a278666 0xe7e1cf842a957f) (w 0x20f2431c8630cfd 0x129c44b483d899e 0x20f438f4ac1835e 0xae454f85e69587)) (q (w 0xb0e161852a958b 0xd22563c2ed0501 0xbb456243498076 0xf7c5428a14958b) (w 0x2b2628284a307ca 0x133426981650065 0x17e431584e1085a 0x19d433b840d0bee)))) (q (q (q (w 0x128c28b8a7d0ce6 0xce1ce83c90a0a 0x1382565c4b30a49 0xeea494c5f91252) (w 0x25cc2f34acd8812 0x2b4641e8788959f 0x1e22043c08709cd 0x63c10244e78786)) (q (w 0x1582102c2ef055e 0xe3a0a5c2b10296 0x1e041b24ad386ea 0x2b5e020889e95ab) (w 0x95c12a80b113c1 0x2b661ce835493c3 0x2b6e06883c5147d 0x149a56ec4b70a49))) (q (q (w 0x197c06f4adf8aa2 0x2b8e2dc81e295c3 0x2b9644f895d06b1 0x2384279c5db09e5) (w 0x2ba60c881de95cf 0xafc09780630c25 0xd2e01c834a95d7 0xd92576c77906c9)) (q (w 0x27744fb4aef8e0a 0x17c616585f093ef 0x199a126c24d12c1 0x143c4b54667856e) (w 0x258616589ea8a1f 0x24b24b3c38b12cd 0xbc067492d8716 0x1f2e01887ca819f))))) (q (q (q (q (w 0x297a4b5c38d1509 0xcac51349eb8596 0x282611f8a08944f 0x131a48ac3a31229) (w 0x2452260c4c106c2 0x71423b44c78086 0x2456148828288ef 0x297e0d381990f91)) (q (w 0x2a162aa83cb1459 0x17e0bb805f025d 0xaa2578c48f0551 0x3f42b942018402) (w 0x80617782008ae7 0x2bce0b2804301d5 0x89629a82250a61 0x170257ac1b504d5))) (q (q (w 0x23a257bc4af034a 0xdd41db4af98092 0x211e267884695f7 0xaa257ec2ef0559) (w 0x2c43344aff85e6 0x2c0e1fc89869603 0x5e43eb888304ad 0x2c1616f82729107)) (q (w 0x149a478c04711e1 0x150c583c52506fe 0x2c2e25e83649613 0xe9a168c1b105a1) (w 0x18404c821706ee 0xafc1898b0d90a2 0x1402781fb000e 0xafc43d4b0f89fe)))) (q (q (q (w 0x2c3c1888b0c90f7 0x13c0fd8007057e 0x1245464b0d800a 0x1c0308850961f) (w 0x2c4e1a4847c9623 0x8dc5894b15891a 0x262182c305046f 0xc141bb806f0702)) (q (w 0x6342408b1506ca 0x13c10b821308b2 0x1c00282bf161a 0x2382002cb1103f6) (w 0x12d4585404f847e 0x2c2e2828872860b 0x250e4b1839d1285 0x7ec00382390009))) (q (q (w 0x6cc25e861a800b 0xafc00289368c37 0x3ec13e868e800b 0x8a403e808f01e6) (w 0x140a13ec14d109e 0xf3c11b8481053a 0x84c182818d05e6 0xabc588827d042e)) (q (w 0x1405b83cf0552 0x160fd8007057e 0x8da13ec48114a1 0x7ec10b8213031a) (w 0x10cc04b807c846f 0x106c11b884f0452 0xaa4157814d000e 0xc1410c423783f6))))))))) (q (q (q (q (q (q (q (q (w 0x8dc13e42198366 0x2c4410c83f305e6 0x7ec00283cb0552 0x128c3d34005857e) (w 0x7ec11c42378f36 0x1d2436d427d800e 0x294639e884f8f12 0x2c3615f8b11126d)) (q (w 0x4ba588c2bf126d 0x212c28b80a307ba 0xea2589c1790fae 0x2dc1f286db01a2) (w 0xf741ea812f0c0e 0xea60a087770ec2 0x229400c809b0f95 0x19cc2e7863b1096))) (q (q (w 0x187c1d485170cf2 0x50426685810ad2 0x195c33085350a66 0x256c58985d30cfe) (w 0x1fc0bb8505047e 0xbb442887a90e7a 0x1ddc35b872715fe 0x125416c879b0ec2)) (q (w 0x9f40028b11042e 0x7ec586821905a2 0x21ec3d382bf000e 0x211c4a34005800a) (w 0x9f61498ac68433 0x19cc278863b08a1 0xea62e380e685a3 0x228a2b4c67f0a65)))) (q (q (q (w 0x172c3db87c50ce6 0x1e640d487248b8f 0x195e25188a08c3f 0x1c1a423c847112d) (w 0xf3c07d487b907a 0x6a44448946912f 0x1f1e3e387c29143 0x11d24c0c9810f01)) (q (w 0x99257fc3950722 0x22242284b0d8532 0x2c4e2e787c29623 0x14fa58ac09b04ed) (w 0x6a40f3453f85f2 0x1444120865c962f 0xf3c3a486d09633 0x2c760bf89209637))) (q (q (w 0xe4e1c983950a7d 0x17aa29fc1c508f9 0x26ea58fc1b1036e 0xae42924b218186) (w 0x2c9652f8a989647 0x99a582c2471609 0xa341334b27857a 0x2cae0d0825c9653)) (q (w 0x2c72596ca850e65 0x11fc57f4b1d87a2 0x14c41ea851a965f 0x193c328867b0fae) (w 0x8fc5964b318a0a 0x5641e58920965b 0x1b441e3804901d6 0x3442ec8597163a))))) (q (q (q (q (w 0x2cb4542873311c2 0x24863b48b1d0da2 0x25fc3be8ac50ab9 0x23e24bfc7691616) (w 0x25fc3438b1d8b72 0x1dc402480e10526 0x1db441e8775165e 0x25fe4c087691242)) (q (w 0x180c57980af0f95 0x165c4258747162e 0x175c2ec81790ade 0x8fc47080d10ba6) (w 0x2cbc3b8897f0e66 0xf1441e80490eea 0x1da44c08757070a 0x1b422ebc9210eda))) (q (q (w 0x175e2eb892191ae 0x15844bfc19103b9 0x1da43a4877508fa 0x28b439982df0aba) (w 0xe4403d8079072a 0x2cb62eb82d91302 0x209e13b882703cd 0x1e4599c0db0505)) (q (w 0xa4c2eb82d901c2 0x6a429f88268baf 0x2c6c3ba8b2f0ee2 0xe441ca876901a2) (w 0x175c0248733047e 0x26222ebc921165a 0x2fc2f58b1b831a 0xa6416389bb12f2)))) (q (q (q (w 0x299c4c6862e817f 0xa6402487690812 0x1e04542876d0782 0x175c38e8a2d0726) (w 0x1db405f86ed02c2 0xd8c1af80e1150a 0x2fe49085d70e3a 0x2c7c0c1823d0651)) (q (w 0x1574159858b11a2 0x1db44c0876913e2 0xa6403d807900e2 0x2fc39985d70e3a) (w 0xa6452388d70da2 0x2c32038c5d70e3a 0xa6c2804079963e 0x133c2558a1080f7))) (q (q (w 0x1c141628078817f 0x15543b6839d13f6 0x1e042a8877d0a0a 0x202203cc0710a96) (w 0x1c21c9c0bd0536 0xb4412a458b8aa2 0x6a425185c70486 0x1df43ab86a1070a)) (q (w 0xd7c1b186ed0b16 0x1da2121c0790e3a 0x1dd426782d1940a 0x14141218771165e) (w 0xfa448e866d0cf6 0xd8c37685550eda 0x1c42a5878106be 0xeea121c58b0efa)))))) (q (q (q (q (q (w 0x224c336860b0786 0x1dd21afc4090946 0x1dc21b1cb2f107a 0x2a94063836306be) (w 0x90c03885550eda 0x15443be435f852a 0xd7e038835f06c7 0xd7c1c2c54b0f01)) (q (w 0x1c21afc3cf00e2 0x15543b6458b8aaa 0x196c27545d780e2 0x6a425185eb9496) (w 0x2cbc2a887710efa 0x1c41ce883d0eea 0xd7c36880790e3a 0x1c41c287690bae))) (q (q (w 0x1db433d82d086bf 0x1e0426785050b16 0x1db2168c0710a96 0x1e04267858b0f7e) (w 0xb4432780710a96 0xe1651e891685a3 0x1da40688aa50da1 0xe5429f458b818e)) (q (w 0xe4616887750722 0x5d407d80a31095 0x1242e986d102f2 0xe444138277007a) (w 0x1ccc11f82430b16 0x6a403884f509ee 0x2cbc3b880790e3a 0xb443ba835f15fe)))) (q (q (q (w 0x752038c07106c6 0x2c0412e40798b5a 0xb4608781088487 0xd7e1488175063d) (w 0xf621b1c0510111 0xa5c46a43918b9e 0x81610282aa872b 0x9da29fc4ab0a31)) (q (w 0xfac28f458b8f96 0x142c29f45ad8952 0x1c603887788baf 0x1eca350c18704ed) (w 0xaa2368c0a7015e 0xe8c4df47058572 0x1cce1a28ad88e3b 0xb0429547578662))) (q (q (w 0x1db62048a1e8ed3 0x1bb23b8c81b0ded 0x272a3bac3fd07f2 0x1de63ba86f907f6) (w 0x1df637b83fd0f4d 0x3a23c0c03908f1 0x172412a48098b2e 0x209e1fc8aec8b93)) (q (w 0xeda490c0210681 0x1c41b249798662 0x6ec19e846486cb 0x9c097433d897a) (w 0x11960328213126a 0x2b5249ac10d0249 0x26065838525096e 0x1f20b6c07102d9))))) (q (q (q (q (w 0x1c4428407d80e2 0x2096038882490a3 0x19c217ac07105e9 0x1c4333467180e2) (w 0x8e603882388ccf 0x227246fc07111bd 0x1c44cd489d80e2 0xe060388380931b)) (q (w 0x27aa4b0c07112c1 0x1c4002499b80e2 0xc160388304800b 0xd92038c07110f1) (w 0xc1422f48798676 0x206e16a881a9377 0x148c4dfc3f906c9 0x16162c281e89397))) (q (q (w 0x1cda4f5c3c70f0d 0x26a42bb4a1f8526 0x7760c681dc8aef 0x150e2a185490f29) (w 0x150e2a188c70f55 0x1e5a2a4c33106b5 0x2a8a463c5550a96 0x266c4c649a98146)) (q (w 0x28c651881de9337 0x1c3c25f84b715d9 0x12f425a8aec947b 0x26260ec89889497) (w 0x95256cc3c70f11 0x2c1c57645c78b8e 0x2c062a3842895ff 0x2c7e1fc84b90a45)))) (q (q (q (w 0xd92592ca871649 0x12cc1b24b2d897e 0x1eee58f87bb165f 0x4bc09382b70219) (w 0x2bee57d8438966b 0x1f0a59bc3f915a9 0x1c42954b39832a 0xd561b683549677)) (q (w 0x146259ec4d708f9 0x12c07d48139026 0x2d061e58830967f 0x18325a1c1d908f1) (w 0x11fc23c460d873a 0x5f40b7807c968b 0xcfc0dd8462968f 0x210c0ec82809693))) (q (q (w 0x23ae47585189697 0x1662568059041d 0x299203cc03100f1 0xb2c37c4a6587fa) (w 0x13245014b4d8e22 0x2d461fd8990969f 0x255204fc139013d 0x19cc53941398a0a)) (q (w 0x1324aac2550f6e 0x210a5a9c01f00da 0x210a5aac1b5037a 0x7c0264b578172) (w 0x1b40a380f116b3 0x297c121825481e3 0x58e0b1839e828f 0xa24154822d03bd))))))) (q (q (q (q (q (q (w 0xa240c882a88487 0x8b457441918486 0x1bda121c2a90502 0x15ac2b44289879e) (w 0x9a21cfc44109aa 0xaf413244d58172 0x141420488148ad3 0x10ec4c7456b87d2)) (q (w 0x263e255851e902b 0x1872574c3e91105 0x19320a3c147048a 0x20f437a461d837a) (w 0x2d7640185ae96b7 0x299a4d5c9ab1349 0x13b45884b5f822a 0x2ec4214b1189de))) (q (q (w 0x200e401862296c3 0x19ec23584ed1349 0x1164292446b8f9e 0x11d40c6810488b3) (w 0x941a0410588f2 0x6d40de8620804b 0x2d965aa826a96c7 0x2c12512ca2504e5)) (q (w 0xa6c1334b67839e 0x175429a4b69816a 0x4225b5c511160a 0x298c2994b6d829a) (w 0x1db43304a6392d6 0x11ae267846a96df 0x2ca038c07114c9 0x2db415740118022)))) (q (q (q (w 0x2cb42954a658552 0x129c4854b6d937e 0x1d125b9c5f916e3 0x18ac5bac4090786) (w 0x2de63ed87c096ef 0x676334819d04a9 0x14de1c6838b0a6d 0x1cd25bdc3dd16e9)) (q (w 0x2d6c3774b7d907a 0x2dfe02387ca96b7 0xdb61b6837108a9 0x2dba5c0c4bf0a55) (w 0x12e42954b6f81a2 0x3600685749707 0x2e0a5c2c24913a9 0x7b410543ff87fe))) (q (q (w 0x1fe63fc888a9707 0x19ec58284770a65 0x129c42344778f9a 0x20145934847834a) (w 0x6c442148058ad2 0xe644964b87836e 0x26d440789b89713 0x2e2e02481e8901f)) (q (w 0x113e195832f089d 0x37a4e7c9d1139d 0x1ebc2364b8d80da 0x2e3e0db88fa8f5f) (w 0x1c7a5c8c92d0775 0xa542804b938e92 0x2e5e2fd8356972b 0x2bba4c3c4bf130d))))) (q (q (q (q (w 0x12dc4c34aef8972 0x2e6605c8646930f 0x25fa122c24504ad 0xdf4012422d845a) (w 0xdf616388d0804b 0x2baa4bfc3ef15f5 0x5440784aeb800a 0x546197870081e3)) (q (w 0x2daa006c0810019 0xb944ad408185be 0x10161ef84048e03 0x3229bc53714c5) (w 0x14341cf400d805a 0x134c0e58a24873f 0x9d2286c67b0f9a 0x4ce099813709de))) (q (q (w 0x4de3a185111379 0x1d0e05c81bd04d1 0x10ec229863d0a35 0x18f641e86d288a7) (w 0x22a24adc5df0549 0x36a279c43b09e6 0xcfc0df48a9828a 0x30431941bf88ba)) (q (w 0x28965548892937b 0x196c32885cf1271 0x267c1ff83649273 0x2aa605d8b3e94c7) (w 0x49a4bcc0a312f1 0x1045bf4afb804a 0x12a41d0892c96d7 0x138c27489a50932)))) (q (q (q (w 0x1f3c322864f0d02 0xeda322c4cf0a0a 0x210c5bfc33f0176 0x2e761ea83b89737) (w 0x2e7e1e483c70f05 0xeda5d0c0c50c41 0x2e960978ba3804a 0x1e2a5d3c0c1025d)) (q (w 0x29c49f4ba981a2 0x1104234493f94be 0x11fc082881c8883 0x1cdc3a4879088d3) (w 0x3143264bab8f06 0x2ebe41e878a975b 0x210a5d8c8e10f11 0x153c3dd4bb3818a))) (q (q (w 0x29743078a668f77 0x2b446c460f8812 0x1b943a486f491b3 0x6a43e14bb58dde) (w 0x267e4cf8364976f 0x2972157c48f055d 0x1fe63b688e10ff2 0xa9252eca8104d5)) (q (w 0x144407f840d1116 0x23f40568932881b 0x24ce00286209117 0x18541dc4a818e1a) (w 0x1fe620487f89773 0x1fe25ddc9bf0a4d 0xa8a3fcc0d1078a 0x3443c445e38bc6)))))) (q (q (q (q (q (w 0x149c56e8826977b 0x1ffe1e287fe977f 0x22ba5d8c7cd1761 0x9cc13a81d303a2) (w 0x74e001863283a3 0x1bfa0cec19d0f91 0x14143bd4273800a 0x124451749b5936a)) (q (w 0x1d643538820945f 0x292e525870e9783 0x20540d28ae30c7d 0x2f0e06883a895c7) (w 0x9325e0c7671781 0x78a0cbc1970392 0x194c272424d834a 0x124411884dc978b))) (q (q (w 0x137624683648463 0x2f1e11f82410e59 0x27440f481cd019d 0x2f2e18284629793) (w 0x6725e1cbc30f81 0x6763348257014e 0x142630085091531 0x19a60ca8b130cf1)) (q (w 0x1f1e0d787c71581 0x1f623f4c0ab0fd1 0x2c4e43087db8fb6 0x1f025e6c4a3156d) (w 0xea43e04bcf815a 0x2f461e280e68753 0x10d25e9c4b508bd 0xec25eac127119e)))) (q (q (q (w 0x6b454943b1860a 0xe8429b419d833a 0xa2c14041ad8732 0x5060a086608a6f) (w 0xa02330c8191461 0x2b8407b4a31831a 0x2a4e25788a281ef 0x2a62570c5510e1d)) (q (w 0x73c3f3447b88f6 0x1f9e3e787cd099e 0x82a5ebc5510a49 0x170c029811b03de) (w 0x142c28e86790b46 0x46e0b083e9095e 0x15f415080551709 0x22444e68053041e))) (q (q (w 0x16bc2d887cd0b7a 0x2e162858a008543 0x25061e284091281 0xb8415182210a65) (w 0xe040fc8afc8443 0x8e410b42e1857e 0x21445784afd83fe 0x1f8612087e095e3)) (q (w 0xb0a220c4cb0881 0x4f429a42c387fa 0x2209ec2e3054a 0x2d025ecc00500c6) (w 0x6844664b418aaa 0x2f6e20483be919b 0x14ea5eec0050d89 0x1ffa5efc2a90462))))) (q (q (q (q (w 0x58409c4be19006 0x91c4e6858a8273 0x2f8e1d688308b17 0x2f96060833f076d) (w 0x11ba5f3c1a103c5 0x23aa5f4c4d1039a 0x171e2e38b1109e2 0x10a2475c0171521)) (q (w 0xdbc22a4beb8aa2 0x9521b7c4b1041e 0x221c2e344b1978e 0x1e9c11b879b0e4e) (w 0x128c0d485c697db 0x122a5f8c73f17df 0x2234299809b030e 0x5c16f8445160a))) (q (q (w 0x218c585409b8442 0xf6e2c383da830f 0x2182239c47312c9 0x4044a6448b9136) (w 0x1444152888d01fe 0x218e1f4898e8b0f 0x22c2122c0a70489 0x236244dc6390fae)) (q (w 0x38c35048b182c2 0x1a8611f87c111d6 0x1f5c31c81a51525 0x25965e98878929b) (w 0xd6a4bac0b712e9 0xb840954a93807a 0x152c29e4bf3857e 0x2e9e0318ba697eb)))) (q (q (q (w 0x14625fbc0050c42 0x18823f6c2a50fda 0x2ada5fcc1b70362 0xe4c2404bfb8956) (w 0x1c345fd86d9102e 0x1ad416382c50dea 0x2ff616487a3051e 0x1e42206c2e30819)) (q (w 0x18825fecbfd150a 0x99c01380bd1636 0x1e841478bfd04ca 0x2cbe597852297fb) (w 0x20e208dc1a50235 0x1e825ffc55307e2 0x15443d04c018aaa 0x46c60087909807))) (q (q (w 0x300660187a30237 0x2d8e3cc8b6304c9 0x301631080c504cd 0x1b641548c010e9d) (w 0x28c05e818f0dea 0x99446887990e1a 0x6143a8895704ce 0x1d7c3598323180a)) (q (w 0x1acc08d4c018ee6 0x46e0c287730ebe 0x46e08d8c030f45 0x2ffc0c180770479) (w 0xa844b141838126 0xc840c187a3095e 0x63c154874f0236 0x9943cc870d032a)))))))) (q (q (q (q (q (q (q (w 0x1bd436c875112ae 0x31406180bd0c42 0x1dcc3af86b30146 0x46e6008bfd0e76) (w 0x10fc0e381f10315 0x46e08d82668307 0x1e920c5c48109fd 0x142c282874f05e6)) (q (w 0x255c5d0826284cb 0xabc10242a197f2 0x2c9c2b482f10246 0x8161fe86f48247) (w 0x1e9416c81870f0d 0x1e8c2aa87910a96 0xa8438687a10aa2 0x111c0c5411b8236))) (q (q (w 0x46e5b1811b0f42 0x12ac1638ab70de9 0xb1438682c90f46 0x153452341878236) (w 0x61e3d081870f22 0x109a150c9930f41 0x1e441f4840902c2 0x142c16386f50542)) (q (w 0xacc3a782df0f0e 0x61c3d28bfd0e76 0x46c16487a30db2 0xf144c98790830f) (w 0x1e1c36c87a1030e 0x224c3d8866c830f 0x2f41e680f5018e 0x1e8c255824702fe)))) (q (q (q (w 0x61c162870d0592 0x46c159874f05be 0x2c2a150cbfd0e76 0xa843c8886310da) (w 0x1d3c5fe873b05be 0x1e8c16386f50566 0x46c162870d0592 0x29b43d0411b8f0e)) (q (w 0x46e08d87a5030e 0x46e08d82990f41 0x14320c3c5111045 0x12ac27542a185ca) (w 0x25342d88af8855f 0xf2402488d885e3 0x6760ce847a884f 0x1f2a23dc241054d))) (q (q (w 0x3a413b80af014e 0x1206301823f15e6 0xb840fc811f042d 0x18c310450d8702) (w 0xadc176835e8ad3 0x23b42b687e28f63 0x21b646b86d89047 0x2bf246cc0d10901)) (q (w 0xfec310836500c6 0x23b600282cb0d6a 0x2722499c0c11265 0x1cec07382ed0526) (w 0x1c944418bc30b22 0x1e1c1e289938236 0x27260b083e90f42 0x1e8c3b488571659))))) (q (q (q (q (w 0x9c01186d91392 0x24cc37a80a30176 0x2ee1608ade8047 0x19e42e7861f04b9) (w 0x1c9422384a30a3e 0x6cc1d842c18236 0x188405182c10f32 0x8c05d87a307d2)) (q (w 0x8e3d089330dea 0x1f5205dc2ed0551 0x218c3d187a10aa2 0x68412e87b70ce6) (w 0x1bd4051811b0e4a 0x2de443142c1816e 0x24ce15c8ade90af 0x1cec3d088570f46))) (q (q (w 0x1c9405b86f50582 0x8c38680a30236 0x272649987a08583 0x1e94132854b17bd) (w 0x19cc15b88930a32 0x215c3d087b70dea 0x1e8c25580a30f82 0x1c94011870d1392)) (q (w 0x2b3c43540238236 0x1e1a132c7a10526 0xfa4441859117a2 0x99415b86f502c2) (w 0x28c149886b018e 0x27243d182c10db2 0x8c39d811b0e4a 0x19bc3a240238f42)))) (q (q (q (w 0x1e8a132c3e911fe 0x1e9420482651102 0x1d3c05b86f514da 0x286a132c7a10046) (w 0x148c5fa85390966 0x154420184090f4a 0x299c520862e8583 0xb0636c81610582)) (q (w 0xfa447f866f1189 0x1e840b082c10f46 0x1242a442c18db2 0x1c340d984630a93) (w 0x19cc28c853f092a 0x95c2e687b70bf6 0x46c39282410a16 0x19be1678ade8a7f))) (q (q (w 0x304310853f0f46 0x99436c82c10dea 0x1e84011874f0146 0x19bc3d04265873a) (w 0x10243f787a48583 0x17343158a670806 0x5845e182570e76 0x1544436811b0e4a)) (q (w 0x90405182c10dea 0x46c39280230e9e 0x1f6c46d42c18f42 0x1e6416087a30a16) (w 0x28c08d872504ca 0x8e3c380230e9e 0x1e1a132c3c50f0d 0x8e01182c18786)))))) (q (q (q (q (q (w 0x266a29fc4ab11c5 0x474170466f8526 0x12ee16684ba8e8b 0xafc5fb47db8e1a) (w 0x6400d825a8fdf 0x7e42b040198672 0x56c4b584e88037 0x10241f3842b02c6)) (q (w 0x58e1ce869d16ea 0x46c392861f0b8d 0x1f8c3924339888e 0x160c54c43e78236) (w 0x19743eb8a8714ee 0x6141ad85f30bea 0xf40108621073a 0x1d7c39d80f7047e))) (q (q (w 0xedc19882c10ee6 0x1e8c53687a50a0a 0x1c941e788d70aa2 0x8c3d0829d0236) (w 0x31c16c891481ef 0x182c33d83bb1616 0x17c402645618812 0x1c345f2845b01f6)) (q (w 0x1254255879902ea 0x23f44498a770dea 0x1e8c07b85610cda 0x29b440b85510f4a) (w 0x1e1c160829d11ae 0x1e8401183cf076e 0x187c0d087da8047 0x1c9421486f51162)))) (q (q (q (w 0x1b6402482c10236 0x3de3d085510046 0x1fbc18e83050a19 0x1ad41ce89fb0e1a) (w 0x4e437a82b70a0a 0x152c3d287870812 0x8c36c82c10f42 0xce209cc0f70f46)) (q (w 0x141447243398946 0x16d43e1445b873a 0x18043de8a5f13a2 0xf7c53d891c8a1b) (w 0x116c25484990a1a 0x4e43a7839d0092 0x1d7c35983390f32 0x1e1c20482c10ee6))) (q (q (w 0x3dc3d1854b0f4a 0x1c9405380af0f42 0x116e01186d90236 0x14360b2815d12d5) (w 0x2dd453383e507be 0x281433b862b0812 0x1586282866d0cf6 0x57433d896b1409)) (q (w 0xf941ef85c502ca 0x90458987d911ea 0x1e6409c874f0092 0x1acc3c3833908b6) (w 0x8c36c82c10ebe 0x1e94282811b0e4a 0x3dc3d187a10a96 0x57600285688273))))) (q (q (q (q (w 0x84c0dd83390f31 0xe0431088df03f2 0x140ae87ef02d6 0x224a0aec2b70d6a) (w 0x1acc5ef87a50ac2 0x1e1c09c82c10ebe 0x8c36c80f70f46 0x1cec5b787a48673)) (q (w 0xb0416c82ed05e6 0x1b6408d87250f0e 0x12ac19c445b8046 0x1e8c15b815d0e1a) (w 0x264a0aec45b01ee 0x1bd41f480ad02c2 0x1c943c382c102ba 0x1b6407b87a30236))) (q (q (w 0x1f0a0aec7a10046 0x5e43eb8245164a 0x236439d43398a16 0x28d437a82cb0cde) (w 0x1c3419c85d30b22 0x1acc1ce804913f6 0xb043b9875f0d6a 0x8c36c87870272)) (q (w 0x142c08d87250f42 0x3dc3d1815d0e9e 0x1d3c24a88ec8047 0x3de1ee88610a3e) (w 0x10940a182230d41 0x9dc12a8af3118a 0x173c2b8862b009e 0x19b433c86770f9a)))) (q (q (q (w 0x1cec11f80d101ee 0x1ad435982cb0cde 0x8c1ee87730ebe 0xe743d0811b0e4a) (w 0x207c2778b4e809f 0x15842e787a507ce 0x1c34255851f0cf2 0xf743af86b3009e)) (q (w 0x10745cf87870046 0x1894462404f873a 0x1bd405681611106 0xb3456e404f809e) (w 0x23145068a3481ef 0x46c392813982c2 0x8c102802307ba 0x1c94056820482bb))) (q (q (w 0x13c3d142058236 0xf7408d872502ba 0x2ec14f404f8046 0x1bd415b824282bb) (w 0x21ac06380e702c2 0x1f0439d829305da 0x16443a786790b9e 0x1e944418b13123a)) (q (w 0x1e842a8854b0f46 0x8c1ee811b0e4a 0x2dd43c340e7809e 0x19dc315802307ba) (w 0x152c160c7a5123a 0x39c10287a30f42 0x994027802307ba 0x39e2a887d2809f))))))) (q (q (q (q (q (q (w 0xb3433882ff168d 0x9965bb8684840b 0x8c1ee8a6d0581 0x1e8c3d0804f0db2) (w 0x13c36c829d01ce 0x293c12e40238f42 0x95452983ba809f 0x100c11f80d113d6)) (q (w 0x5ec54284350e76 0x1bd41f983cb0f0e 0x1c940118791015a 0xe3a160c6d90236) (w 0x5b421c8bd500c2 0x7f42cd8493046a 0x2f9443c86211502 0x187c38684570676))) (q (q (w 0x13f416081950342 0xfcc1e583b70d6a 0x8c3c880ad0dea 0x1b6408d87250146) (w 0x8c2aa879082db 0x1e1c4f589048583 0x165c36c80490db2 0x2a1439d87c10b9a)) (q (w 0xb040b680230f22 0x8e3d0811b0e4a 0xd6a08dc1470c01 0x12bc2e3416d92f2) (w 0x46a1f3c1af0673 0x1f5c24e8a870b5a 0x12bc411411b82f2 0x116e06c891488af)))) (q (q (q (w 0x8c3d082c111ad 0xb0614e85008047 0xa12277c47d0d69 0xa1601c80370526) (w 0x1a622b0c3f90c11 0x1202142c6b9050a 0xa1434f86a30092 0x15a6024889e8903)) (q (w 0xe3a2c1c3fb0c11 0x454075437986f2 0x171e1d084e88b6b 0x1aa230fc29f0645) (w 0x20f435446218e92 0xc01b84150c9a 0x1b0435c8035000e 0x1a8631082848d33))) (q (q (w 0x13bc35086990d15 0x1d401d803909be 0x5ec30c44ef86c2 0x1fc405180ad12fe) (w 0x34435a88310d62 0xc3548749078e 0x1242a58285000e 0x1a6635c88c10d2a)) (q (w 0xc2408688b500cd 0x2fd4179830f0622 0x1fc405180ad0c32 0x1404354841901a2) (w 0x1cc03586b10386 0x1a54024854b050a 0x19341e486b91182 0x1c00184ef0d32))))) (q (q (q (q (w 0x20c4310802280cf 0x13bc2a5828500ce 0xcec22e40678d72 0x1aa43a486b508fe) (w 0x1e020e1c6b9050a 0xa143a486b50076 0x16bc4928326861f 0x69451d81eb02b2)) (q (w 0x1d40358691047a 0xc4614280d10092 0x18642c182cb116d 0x3a40ac81610146) (w 0xd84003800301d6 0x9d416c8bf48b07 0xc442c1858f0f9a 0x34402486b90a96))) (q (q (w 0xbcc5fa4621850a 0x13ec3108247111e 0xf2c3268419061e 0x1cc03580070006) (w 0x13bc35c828500ea 0x70c35880670782 0x29b435c40678d52 0x19e27780670d16)) (q (w 0x1b040ac856b0d79 0xa7453680f910b2 0xc3268035006e 0x186435c83cf000e) (w 0xedc35480b70786 0xdec1bf86b9079e 0x1c001864d00ce 0xe45a2406b8d16)))) (q (q (q (w 0x8a03ac6b90076 0x3e614280750e92 0x16520e1c7490509 0x1ad402485831252) (w 0xe407c84c10386 0x3441e484950076 0x1ac14280670d52 0x1c001864d073a)) (q (w 0x1f342cb84808387 0xa642d785b70d2a 0x1ae4024831111d2 0x1ac414280d10792) (w 0x20ec123869101f2 0x70c25f85511266 0xdfc35c82850d52 0x1c001864d00ce))) (q (q (w 0x1a6420d406b80d6 0xd420a81d30862 0x1ae42aa8007006e 0x1ac033837706fe) (w 0x1ac35c83cb00e6 0x1ae40c802280cf 0x8a07cc4670905 0x11e401141c388ea)) (q (w 0xc3e23e802283a7 0x8a0efc46703bd 0x135c011431188fe 0x11d626d802286ff) (w 0x8a238c4710045 0x76c01141d983b2 0x11e6418802283b7 0x8a23ec97d0045)))))) (q (q (q (q (q (w 0x1224011447f913a 0x120e4ca80228903 0x8a244ca9b0045 0x25dc01144d794d6) (w 0x13be4ac802289b7 0x8a27dc69b0045 0x2cf4011456b9686 0x18865a580228b07)) (q (w 0x8a345c9270045 0x41401146919312 0x6462338190820b 0x2d6a121c4670485) (w 0x11dc011469588ce 0x11a6234802288ef 0x2eaa34cc4671769 0x119c4c5469b88ce))) (q (q (w 0x1aa62338bde8d43 0x8a359cbe30045 0x119c11846b59682 0x62e233818a8463) (w 0x8e35880750045 0x186203ac5830c11 0x28c05683b707e6 0x18b406883c70fe2)) (q (w 0x185c1a08a2b1082 0x1242aa828500ce 0xdc01a84150c66 0xd0600380030d72) (w 0xd0435a87490c59 0xd420a8633050a 0x1c00186b9006e 0x18b201ac6b90796)))) (q (q (q (w 0xc01a864d0786 0x13241874037800e 0x8c2518a150683 0x184c282883d0812) (w 0xec01c839d0a96 0x18b435c80350c9a 0x191a20ac003000e 0xc35c84150aa2)) (q (w 0x1d2403a4415800e 0x1d63098a6d0c66 0x19c142803b0072 0x1c001862d0d72) (w 0x42424782ac88cf 0xae449988710ac2 0x27c416c855d1646 0x119c46b86330ff2))) (q (q (w 0x1ae401a864d00e6 0xa1400380030c5a 0xb9c4104073882a 0xf9426684d3098e) (w 0x285406887f907be 0x235c251863314fa 0x141441e84090046 0x1ae434f86a30056)) (q (w 0x105401b82850c5a 0x19340398647073a 0x1d40038003006a 0x19c142803b0072) (w 0xc003862d0d72 0x1e41e862c8007 0x22011c5050339 0xaf429340098006))))) (q (q (q (q (w 0xd60568a3e8057 0x1b9201bc4f509b5 0x3d201cc72d04e6 0x118201dc0d9079e) (w 0xc03e40678622 0x1d6001885080e7 0xbd203ec0031049 0xc33841098006)) (q (w 0x9ce0018666833b 0x237a11cc0030471 0xc23f42858006 0xbd60018a36857b) (w 0xe0220ac0031319 0xc4b043818006 0xe4e001839288cf 0x2d1a23fc0031571))) (q (q (w 0xc415448f8006 0x160e00188048ac3 0x2f62304c0031131 0xc17046678006) (w 0x19c600187f285c3 0x2bf234fc00315e1 0xc5f946a38006 0x19be001866e8d63)) (q (w 0x81235ac0030e89 0x17c34f40038006 0x81614b880c80bf 0x2992260c2090981) (w 0x1ca34fc1fb000a 0xc8c11381450126 0x51606580e88127 0x2caa35cca6d0f2d)))) (q (q (q (w 0x2b435ec1a1149e 0x1bc446b86d50d83 0x3dc36cc7090852 0x1c3606884448deb) (w 0x1f842e5856f11d1 0x26fc43486d88e4b 0x1b663ca8a330dea 0x1e4a37ac0750555)) (q (w 0xa343a146d98db2 0x1cb607b8bba851b 0x9c14c8b1b0381 0x1cee1648b0d0d5a) (w 0x1c843c989450f29 0xecc35647438db2 0x1b6439087930f2a 0x1e542a885010e86))) (q (q (w 0x1b6439087930532 0x1c243cb80bf0d5b 0x230414c84890372 0x1ab453787968db3) (w 0x36c49583268e87 0x14dc33081d71152 0x1d0c17c854b11ee 0x1ab40dc87090956)) (q (w 0x1a6a330c0e10d36 0x2072147c661051e 0xa3c18886618ce2 0x25342d8428f8db2) (w 0x6dc38489630db3 0x1d0e13481950d5a 0x99c3a182c50381 0xa3c3c78bad04d2)))))))))) (q (q (q (q (q (w 0x1ab436c88e88e87 0xa3e147878f0092 0x1c243a182c512ad 0x25a2147c299051e) (w 0x1e3a36cc5050956 0x195e0ca86ad0cae 0xa6c1a688c70315 0x1ab40ca828f0daa)) (q (w 0x1b523a1c61d0f1e 0x225a3a2c28f0d72 0x193400f82bd02fa 0x1b543a182610536) (w 0xb7c2c34261851e 0xe842ee82870de2 0xacc16384f1087e 0x224c50388e50cda))) (q (q (w 0x1aac3ad876b0a0a 0x1d1439b86ad0946 0x193400581b70e12 0x986130861d0f1e) (w 0xa6c13084d50c99 0x1f52130c28f0daa 0x1e3c39b834d118e 0x9a40ca81b50cae)) (q (w 0x1b5414d86ad017a 0x25c226ac261051e 0xd244a6830f0ca2 0x6c40c684a30e12) (w 0x2f41c982690f1e 0xa6c356826109aa 0x2352130c28f0daa 0x1b5413084d58536)))) (q (q (q (w 0x3642394261851e 0x84408386b0851f 0x1b52239c239050a 0x228c3c7461d92c6) (w 0x1ab438484ab0342 0xa74466806a8caf 0x19cc4498657118e 0x24342e587b70f8a)) (q (w 0x1e4c35687090956 0x68452782548caf 0x195c36a86b1847e 0x7140e946578e12) (w 0x6bc19c86ac8e87 0x1f5c55687e28673 0x6844b185b102f2 0x1c2435684ab0daa))) (q (q (w 0xce619c87088e8b 0x122235cc6b90e89 0xf3c35684ab14de 0x1c2419c878f0d72) (w 0x1d1432b8737052a 0x42414143398f26 0x1ae60be82bc8caf 0x1e4a113c22703b9)) (q (w 0xce4130c72104c2 0x1c2614582688673 0xf7407e893b10c1 0x904285812f024a) (w 0x177433d809a8e43 0x2c4c2e4866d0f9a 0x26e120850b10c2 0x8bc3db8b390429))))) (q (q (w 0xa9403984950bc2 0x4a407e814d0fda 0x1e5c39b809b07ba 0x1c84030807d0212) (w 0xb2c104875b0d56 0x1ab428582d90672 0xd0c5cb414d8482 0xa7403e83228e43)) (w 0x8240ba88c713f2 0x1f6378852d0672 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2150098839976533167854894152990724),(1,1139513522344272025),(2,102815948365981),(3,729655715925123169),(4,1327236),(6,23576857594766550171230217),(8,163418362088262686699541340166),(12,97934355033536117044846642),(13,855786745283059870),(17,517280375573839717718348803775105830428678),(18,15302434957),(21,1153060607593242805),(25,21104029986856292911396500305197867014),(26,84628386437720248095547414),(27,77682855977754333567041638),(28,6715348961458999623708),(29,75262421497076494651039892),(31,10330573015638689914885),(38,9664798852),(39,29139474259988),(41,11068532857726914764817),(44,1351122222429011997),(47,586854611130586781743221735557),(51,1121522214451314790),(52,14942214005766452543494),(53,1153058409173942374),(56,16979959965),(57,11678236816),(58,12819325072),(60,252563344060155608334577418256),(61,1153058408301502617),(62,77078208487871756079202332),(64,572008833682432038),(67,1657385143259897873),(68,1932097568133750796),(73,77378263064862173705855127),(77,2576175532481312576006844515188742),(79,3501383072076922303766703468608220092350824471),(80,15237235799160585879571),(89,163418362088262686699541282820),(93,103366643867818),(95,69827377815597),(103,1764762774112797123438590556241924),(107,421964425521693604898524719820097372340228),(109,10604445847),(110,12215058583),(111,12215107735),(115,139104932528281),(120,7047484989208865742996),(123,140754468823213),(124,16644907111),(130,1044943977416269926),(132,12819292304),(141,126035128732160577226645510),(145,5132036480102692924232922343841964),(153,115463853326514027334213663),(155,1860088912900251715),(156,436899744946823193),(158,115464000900499602628034591),(160,11437409201753074081823),(162,84628054391807927929430024),(163,14648101939498054819846),(165,104466155389079),(166,4543732697511620918522978297667637),(168,250093812170447533423001124868),(174,74960337634153570848030872),(175,10330573013989153996817),(177,7464798282318445461205493800476678),(180,237708063293524588113074192390),(182,99140034748617927921147912),(185,66497856833785376866992273),(188,3416373),(193,1022569000003632902621381296163),(195,1720444882952609847),(197,1153058409106833511),(200,7010609527556194615399),(203,1860043274912636963),(206,842273747243368601),(209,162730741014533),(214,7748194932568736199678435101229062),(220,125906430894253),(223,71335183677936604798034082),(225,130857454583910),(232,51509674117993261889263145027350167556),(233,127556637737062),(234,10847144912193109418018),(236,100616522457190),(237,100617059360870),(238,100067236438181),(239,95668720124007),(256,129205234262191),(258,16980025497),(268,572016533216993333),(272,115464000900499602628034607),(274,1720444884831944751),(275,100067437764773),(278,12215214247),(280,16040419431),(283,138555109965933),(284,842270448708567197),(289,7010609527556261994599),(290,169328347652115),(292,14499438109751106387972),(294,162734499274790),(297,250090486480632846443308285960),(304,15033172020),(306,1724948482781577303),(313,842268799239692432),(317,255045269358192318780159606806),(318,136901748514982),(322,11879686302),(323,16711630906),(324,119307481849884),(326,1031424932129742981),(327,65288783485255803959713936),(336,227057674412079),(343,202318528774189),(350,100615582777446),(352,140754200232089),(353,139104060137629),(360,10604470301),(368,842268248879898778),(376,68726255099929),(378,15369347237),(383,846779546565206189),(386,15906676909),(389,140754199969881),(391,130855172620390),(392,136904835899494),(412,15033794656),(414,1044961021390069893),(416,108862792130662),(419,10367534088570737917960),(420,199),(421,15637995687),(422,572025879065829412),(426,12101482995502692278342),(430,14942340130748496445506),(431,7010609525356701655193),(433,1932121762221465617),(434,1917132),(438,1603336998922854436),(439,13135432915899916853284),(441,130567973429475023482552332),(444,14026932365),(446,12349513885),(447,140203773485158),(448,11678261405),(450,4686022490505775341621),(455,14027423888),(456,238051045859381),(457,136904567070873),(458,12617949337),(463,572015983460859954),(467,15034097868),(468,26598397412078324008796180),(472,125905692557461),(491,12986944727088527310875),(492,169331569123381),(493,36875853483473585515675674),(499,68726255165485),(502,262472305979671133941301526556),(511,1139536613564973213),(514,4612122917624928198726),(518,115464000900485858732531741),(521,14905446649199623692322),(522,9445854465412881031328),(524,15034212510),(525,17047478430),(529,202317522313261),(531,3578907060873260671001),(532,17181941917),(544,196819762864198),(546,1396185707433091094),(549,15237560099568596959269),(550,147018765980901357476314480788664387575814),(551,195720318328899),(553,37783433332437439971098660),(555,4612140932570844340260),(556,9445872504553489268901),(557,104465886863513),(562,507612242114560930430376452229),(563,1148554806459474077),(564,9187509992332325208166),(565,1860056472005361702),(568,131407277252710),(569,990894734238392477),(570,140203772993638),(571,1022608594833284245514829127735),(572,1153058409174204518),(573,11585104749883287748634),(574,1121526064956604518),(575,12148031637),(576,1044943977416245350),(577,1022608594833284245516976848983),(580,1121522215793655910),(581,170982447480891),(583,11678261401),(587,195720251220004),(590,208915598630941),(592,1540287703718494295),(600,1387210952025743396),(605,139103590645933),(608,138554371768365),(611,3984933617465307611153),(618,136901815607449),(619,855784545454309478),(621,1144042963783434342),(622,16040960204),(623,139654017663150),(627,16643792985),(631,574464024742509861653361123381),(633,4501469480276248158258),(637,140754602549350),(644,980563363679048020811141709890),(646,2576140871672255380160211503489030),(647,572013783632511063),(667,104465887043750),(671,68725651406893),(673,1157562001888608352),(676,1477288985579094041),(684,311984466277949301900057903110),(685,14499438098204019703812),(686,1523770),(687,1825580282690812405835944039596036),(688,125906699329684),(689,14794766178158820032578),(690,14610172612439680614406),(691,2150187987981889525463080228667396),(692,1333122118241779737),(693,1044943977483362406),(694,11400650846886330859556),(695,3481897),(696,3547417),(697,15237708729900702588978),(698,1582216129874555527191914881269764),(699,9924807708507631837218),(700,3350797),(701,162731278049288),(702,14462598659850004201478),(703,15237560095721850101786),(704,14794640053176776130566),(705,1139513522411446434),(706,24763482120),(707,28683385836118142332270315980964047803659843584004),(708,3481929),(709,51509167028040493776079553733045911556),(710,1603350193733673013),(713,1265564827779334169),(715,3514649),(716,3449113),(717,1058441031329284259),(718,101167217746068),(721,3547421),(722,1720444880603570199),(724,3800425643783823343638),(726,208915598516253),(729,3449129),(730,693274532771876569179268227080),(732,3547433),(734,3416365),(736,4612235516958575198220),(737,3547437),(739,24696963089),(740,4686035995256739479588),(743,3547445),(744,2547993),(746,3137847),(747,208915598368813),(749,3547447),(750,3383611),(751,3416379),(753,15975429841075831193642),(755,103366643867802),(757,59378996903961),(758,14499618272979467206722),(760,1062944630822379665),(763,3449161),(764,3481969),(765,3514697),(767,13355991172),(768,14610298737421724516418),(769,84628386437721347741392904),(770,3514711),(771,15053020595190753755202),(772,13221798050),(773,3383639),(774,32644723813303972748902468),(775,38386973837479375605596185),(777,139648849444990),(779,125355198283876),(780,89070911914012),(781,125907840114851),(782,1333188645205311524),(783,633900260525540332564397686936),(784,9150440845656489754726),(789,3514721),(790,10872717398),(792,100066430844982),(793,89070643478552),(794,127250806195233414371901460),(796,3416421),(797,3449189),(798,684616969261686808),(800,4058770141607283523654),(802,888879336213825738876060549126),(803,138549337817212),(806,123156175028320),(810,4612172439626294001684),(811,101167351906448),(814,227057339220018),(815,7969822189595405746312),(816,127558718529717),(817,1026906480504512540),(818,55617303037778584380014728),(819,102815948316813),(820,209468038537269),(821,279253417023684628),(823,9445854465412881031325),(824,15369412773),(829,3383679),(830,554626153516774707917492453380),(837,1153061708111528038),(839,12215083159),(840,828762947690102886),(842,702631367771168796),(844,819740901000839193),(845,1008906379002118169),(846,106390158035981287140491293),(847,103366643785891),(848,131407545745511),(849,71335294173757310690893964),(850,136901815607444),(852,9445881488110492541031),(854,15033401440),(856,30240126902297),(857,1153058409174048870),(858,842268248879898773),(860,100616119722086),(862,29140078239764),(864,29140078272537),(872,123615100264523036400721926),(876,572025879065509933),(883,1612358492500017190),(886,128656551936028),(890,103366643630224),(896,572024226576744495),(898,139100973129898),(900,100617461989524),(902,11437553330685313736729),(910,12986944727638819971089),(912,1932153647455043592),(914,454896001514577928),(918,140754468438189),(921,12101528036447305261124),(925,76473745596095335159398552),(929,127556637212711),(931,1387164214124290067),(932,56630687752217),(936,1031427681110368419),(937,1261061224125374484),(939,12101951378111416959063),(948,1139540462862295213),(950,11474446824332237398038),(952,1153060609472299036),(954,139103926198300),(956,128657692524572),(958,136354273919004),(982,12986944725439058542621),(983,108210298300744259745538086),(984,842273747444670617),(985,15089733908562725355524),(986,208915598770235),(987,3449141),(988,140754468831413),(989,139104932896993),(990,2150158270771006118228631549427716),(991,24696963169),(992,169328482099220),(993,169328750534692),(994,3481957),(995,463926290916220973),(996,14647012050793696116740),(997,193138595433860469253046665220),(998,3383607),(999,3383655),(1000,29319919527920164951162950),(1001,140754199969945),(1002,140754199961753),(1003,3416445),(1004,169328750534676),(1006,169331569106994),(1007,140754199945369),(1008,1387164214527172653),(1009,169328347856941),(1010,106390084249006641569308697),(1011,1860056472005042198),(1012,119988322720108007177494534),(1013,101167217803417),(1014,37783433354933995416469530),(1016,250090486333058890005139849224),(1018,139104865853669),(1019,3449175),(1020,4685909891718998056985),(1021,139104060145821),(1022,1139536612423999645),(1023,106390158035981836828803097),(1024,202318663221351),(1025,1589822351414583318),(1027,4686022490506312269862),(1028,15827702745755375796232),(1029,139100570427540),(1031,8523825231),(1032,572024230133948510),(1033,68727664918636),(1034,1603350193733673005),(1035,136904768422041),(1037,140754468315293),(1038,127558718529700),(1040,2150158270771006118235229424582662),(1043,139104865829085),(1044,1337599329254555670),(1046,3137817),(1047,314473646274705433077383626832),(1049,1153058408301519029),(1050,141299324780596),(1051,990910678432129177),(1052,140754468700341),(1054,69825901371479),(1055,125906229436460),(1056,98966919217204),(1057,16644325508),(1058,1544783056068984840),(1059,69825901404205),(1060,486432743241318412),(1061,1387164214258737172),(1062,1544803399852982364),(1063,136349643235383),(1065,140754603065527),(1066,140204713033911),(1068,139104932790456),(1069,1387138925356941332),(1070,106389051208817216625811481),(1071,140200082071702),(1072,208915598639163),(1073,1711436584387452957),(1074,846776247359135892),(1075,1139510223138218132),(1076,140754468700333),(1077,102816686727318),(1079,4686036004055584038967),(1080,140754468429981),(1081,14093884496543493054526),(1082,810717758425391156),(1083,1148557009912299708),(1084,15705350341),(1085,774688961809096748),(1086,139102986403949),(1087,1657394489109307472),(1088,16980582553),(1090,255045572327589054522597621764),(1091,136354744139813),(1092,196266382737444),(1093,38388006895661207014055961),(1094,11585127269531094761514),(1096,170428262178863),(1097,208915733127276),(1098,202317388062737),(1101,15385147566807594008612),(1104,486445391383273522),(1106,1603340847750348853),(1107,1143983578275848215),(1108,10805772439),(1109,1477234009997623304),(1110,169328750534701),(1111,1582191373794443236556237485244420),(1113,12483518615),(1116,1139547610761887917),(1117,1153058408905498777),(1118,13135468948546837192740),(1119,2924841),(1121,30528623810934733656981512),(1122,1585320401322639385),(1123,141303955308640),(1124,20736950297),(1125,139104932921528),(1126,56628540252205),(1127,14966800539),(1128,103366442524829),(1129,3800484171886946000916),(1131,17181909145),(1133,208915598884965),(1134,1603350193599430724),(1136,11437373172956055093273),(1138,68727664902224),(1139,106398090135934631783620677),(1140,162734499274760),(1141,3434420939639401343433318109454383192194809862),(1143,129757943210201),(1144,1477234009997623313),(1145,1396146124611698710),(1146,26598323611591230288461832),(1148,162734499340296),(1149,842272647731773588),(1150,1711437685778554909),(1151,1711436584387567645),(1152,1481735960357691462),(1153,3468384250458729398340),(1154,84628054391824420939399176),(1155,1720444885033271358),(1156,1387141124380196884),(1157,24696946785),(1158,169328482099245),(1159,4612172462718655569956),(1160,238718270591762452),(1161,9445881486460419678368),(1163,1396172513494884405),(1164,125355868725285),(1165,7969714099905477402633),(1166,208915733127260),(1167,1612358492499787831),(1168,125358017388681),(1169,24698019920),(1173,97318457409695),(1174,2576128491667288936085706539925510),(1175,1026904281481256984),(1176,1058450378654703789),(1177,139104932823227),(1178,56826376431345803499569292),(1179,855787295844180131),(1180,1661887642906042404),(1182,15385147566806989709348),(1183,119997251088368065621204998),(1184,12618144956902162227225),(1185,59380137754649),(1187,1603340847884836917),(1188,314463368523481624088825462792),(1189,169881459154969),(1190,229256563826733),(1191,140754602672223),(1192,14757827656764711682078),(1193,180326417088537),(1194,4686035973816061370404),(1197,15385134030717125541914),(1198,2695465),(1199,1333086382838718469),(1201,19864518681),(1202,1044961020853199012),(1203,2576128492272046993798200480104454),(1205,314470320990737138909272211462),(1206,486437143636901896),(1207,1720444884832018494),(1209,10403119255),(1210,9335043381186522194060),(1213,1720444883556614203),(1216,9445877019145481330814),(1217,7969822190145161560073),(1218,1265563178243907606),(1219,1139541010067857462),(1223,208915598639149),(1224,128656552132660),(1227,162731278049305),(1228,140754200363191),(1230,94905178111042243969392659),(1231,1139536614571737276),(1232,572024230268207166),(1233,945870819507272897992268652564),(1234,1720444884832018526),(1235,1720497661725851751),(1236,118753497489429),(1237,4686022490508191580210),(1238,65139919988403118505392991128179048454),(1239,210015244214319),(1240,1720444883153936415),(1241,227057338966066),(1242,210023633379407),(1243,1585320401054588960),(1244,3014735),(1245,127558718169252),(1246,729669461498568728),(1247,16980459741),(1248,12101528031499435769864),(1249,103366375415972),(1250,195720318328867),(1251,118479416146543790589607942),(1253,140754468831466),(1254,1396148323769114649),(1255,10921796606005218754568),(1257,162734499110917),(1258,6287740115727710018378522503020548),(1259,162731412267043),(1260,1860043276859138070),(1261,1711436586065559629),(1262,103915995889692),(1263,554629177676250378731163729936),(1264,973113960601628158516812464134),(1265,1603350193733672996),(1266,195720251220013),(1267,119686534117683002794442758),(1268,69825901060151),(1270,9445579743635916980369),(1271,28522152033),(1272,4685909891718796730393),(1273,5906227208),(1274,1121496924677243028),(1275,103907338846236),(1276,1008910226822627356),(1277,68727664672813),(1278,169882935853115),(1279,4612235516959112183844),(1280,563017030409035826),(1281,563017031013466192),(1282,14093884496544365551703),(1283,563017030409404461),(1284,463901001746063368),(1285,28522152016),(1286,2892057),(1287,3468384250458729398280),(1288,69827377873004),(1289,100617462063268),(1290,4686022494357153366096),(1291,851282596301586460),(1292,233654610337889),(1294,1932095923094741014),(1295,1121519464933490742),(1296,486445391383289901),(1297,56631627276333),(1298,163286000574572),(1299,262473817026211139639362863110),(1300,4058747605464788688946),(1301,140754200232117),(1302,140754200232119),(1303,131403183644839),(1304,855785096552423587),(1306,1261061225534693401),(1308,1148557009912266936),(1309,396336560565592086),(1310,139104865853484),(1313,26599578012708440167882760),(1314,973114565064546966433114931204),(1315,140754200305848),(1316,17047478433),(1317,136355348521004),(1318,1391668915545235481),(1320,136351656902759),(1322,15638233191),(1323,217894071489092187435565219848),(1324,1720444883556589623),(1325,69827377872997),(1326,1333168855942594585),(1327,14647012061240331747334),(1328,1720444884026638427),(1329,1139536614571606173),(1330,103366643761308),(1331,1585320401457315872),(1332,68727664812077),(1334,17114800281),(1335,69827377856615),(1336,14093884482798926389303),(1337,208915733127213),(1338,196271215050844),(1339,208915733127269),(1340,1603350193599184932),(1342,309521886043776935682948923472),(1343,495452589765877777),(1345,1657394489109307489),(1346,16711950519),(1347,25502392427),(1348,202317052379183),(1349,69827377766445),(1350,68726255165448),(1351,563017030543646765),(1352,419240837358325359305714266051415610802180),(1353,1477256000230260804),(1354,19864535057),(1355,68726725287965),(1356,980563363679120083354257047618),(1358,208915598680141),(1359,855785096552341656),(1360,208915598680155),(1361,118757188673605),(1362,972878685119127702),(1363,1711436585126076507),(1364,7969822190145161535621),(1365,486445391383289909),(1367,279253416017051656),(1368,463918594066268185),(1369,37782916796574630708224025),(1370,13023797650400015990792),(1371,563009333559009305),(1373,83569796505624),(1374,103909620547612),(1375,13023824702788266934294),(1376,1603338098971156525),(1377,810717758828060724),(1378,1139513522411462808),(1379,102816686727334),(1380,1416267478073626111996204767846474518857121798),(1381,1153060608600219836),(1382,12618144956902229598230),(1384,136347965513825),(1385,14027366544),(1386,139653681873022),(1387,1333122118241779717),(1388,16643727385),(1389,84628386433217747979804692),(1391,139104932823228),(1392,141304224120876),(1393,563006585048506406),(1394,31133086842360130917662728),(1395,36875853451931893033746457),(1396,15385147560757058314260),(1397,628940037776913478527738871934),(1398,16644915404),(1399,9335119983066949713964),(1401,10330613578821393367057),(1402,1031427680908894356),(1403,563017030408970252),(1405,68916889172723393220526228),(1407,1153060609472676028),(1408,17114833053),(1409,1139539363417735222),(1410,1396185707433091110),(1411,140754468577468),(1412,1148557009912176828),(1414,136901815607460),(1415,68726255165465),(1416,554002134572900388),(1417,563000534916046868),(1418,11437229051169768382483),(1419,1333121018595950600),(1420,1860056471669530677),(1422,238051045842952),(1423,140754468774093),(1424,12282405021),(1425,140754468831419),(1428,846777347407552660),(1429,169328347815956),(1431,1153060608197492940),(1432,1661898089877586011),(1433,855785096552366232),(1434,8117288055244537888908),(1435,1144053409278304382),(1437,139102986404013),(1439,65288783381669163501232261),(1444,129757741424773),(1446,1135011018268049436),(1448,1053963820920447028),(1449,11074265225),(1450,136354811256997),(1451,1116992224263086229),(1452,11074142345),(1454,1337620772281835542),(1455,106389051217827165196492821),(1456,136350314733717),(1458,1117018614287212692),(1459,1396185710385913911),(1460,1121499673456255129),(1461,23576488700422420563116041),(1462,139103925928109),(1464,202316918300717),(1465,233652999692333),(1466,1585336894333091927),(1467,1932114065640620119),(1469,1585388573392904279),(1470,819724958082801718),(1471,1031445275443667077),(1472,1139531665762648237),(1473,1351173903703449636),(1474,563005482718371890),(1475,136351589965989),(1476,2576128491667288958603704676777990),(1477,19864535065),(1478,12215050385),(1479,842272647731642501),(1480,465527381592430225288310881750785798045702),(1481,810704561466933273),(1482,1153058408301519001),(1484,9297974253752878801020),(1485,9150616505835381342361),(1486,12617991831216364118086),(1487,15033114649),(1489,1026941675816255629),(1490,68916889258307179504705684),(1491,8117414164280642871429),(1492,1134975279509479447),(1495,1134976933408071777),(1496,15238127531680229376025),(1497,136351589875861),(1499,169331569156149),(1500,1945606721976852550),(1501,140754468815036),(1502,136343133036567),(1503,1153060609472299181),(1504,32039855021072293331976208),(1506,230904824692816),(1507,102266795630643),(1508,49183525147656206743716001264412196868),(1509,125907236135076),(1510,563005485268312089),(1511,1387138925356883993),(1513,1058473471150235812),(1515,139104932954300),(1517,103367843486943064869093398),(1518,6899816456628497383448),(1520,2576106208444534865832577618616342),(1523,162731278049318),(1524,196819494158383),(1525,16980582557),(1526,138555109966004),(1527,8389435445),(1528,1135007168433930293),(1530,140204444467390),(1533,563003282755395609)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2446505,get4 s2446505 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2446505 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f44fc829d13d9 0xce41048175118e 0x84a03ec6f10a5a 0x287a3a2c2b50472) (w 0xc9418f88c713d2 0x8244fc86f1029a 0x9b434d414d8672 0x42f186868e9f)) (q (w 0x133c171839f0a66 0x1d3c39b84670f2e 0x5340ba86d5048a 0x1d6c3558131050a) (w 0x66400b83390412 0x142c12087c30de2 0xe7e35687d90146 0x12a424c8b310f79))) (q (q (w 0x23ac1d08a6f09d2 0x133c0cc8017048a 0xec142814c8a67 0x1e5c29986d502ea) (w 0x1dac3ad86ab08ce 0x28c3e186f10672 0x1b5201dc6ad0fb2 0x27a43a7879700fa)) (q (w 0x1b5201dc03b0e6e 0xec14e82930d36 0x119c3cb403b873e 0x19ec44882210e6e) (w 0x142c19c87cd0bba 0xa7432f407d8d5a 0x7a436a803d079e 0xa1403e85af1716)))) (q (q (q (w 0x8740e68381029a 0x28c12083390076 0xee3c986f10fb2 0x25ec17185c70cf9) (w 0x29b43cb84cf135e 0x194433f86d50f26 0xec08d80ad0152 0x5c3b5875b0d56)) (q (w 0x1ab43e181990fb2 0x1f614e88168077 0xce4188896500cd 0x904500878f0076) (w 0x1ab43e181950a16 0x1f430e403b8f26 0x125423e8311032a 0x5361e389c08237))) (q (q (w 0x5341de83a11791 0x69c3c183c7068a 0x1dac3ad804912c6 0x171c4ef421d8236) (w 0x26bc4d2813d07aa 0x1b545368797099e 0x12a43c9811b043a 0x19cc543851b0a32)) (q (w 0x19ec2fd856f0bf2 0x172c3db85dd0c16 0x1e3c01d85c50b9a 0x1ab428582411402) (w 0x2dfc34f864c8077 0x1cda08dc3cf0672 0xb8e0e281cf04fa 0x11bc1cfc3450f05))))) (q (q (q (q (w 0xf7448e866d0f9e 0xb8c19c82b50236 0x133c356803b0e96 0xd3208dca6d0f2e) (w 0x46c3c783bd8352 0x46e3568a6d0f2e 0x17ec302821d0a31 0x190c32485b90fae)) (q (w 0x1e3c1cf846f0c96 0x1ab428284cf077a 0x1b5401d874b05c6 0xbcc354411b8236) (w 0xad408d8797118e 0x1e4c19c803b0e96 0x46e17a8bd28077 0xc4408d834909b5))) (q (q (w 0x14b401d83390f26 0x26641a484688237 0x1e4c18888c708f2 0xec5f7878f0236) (w 0x6c1c0403b8d5a 0x98200dcba702d6 0x3145c7403b8076 0xc444cc8104818b)) (q (w 0x87635980668237 0x1eaa130c2df08ed 0x123422e42e397de 0xb8a19cc1c309b6) (w 0xc44171c79f0a2a 0xef61dc8766873f 0x154440d87e30e05 0x95e08a825688cf)))) (q (q (q (w 0x1ddc12b84670dd5 0xe2c1c38425136e 0xe2c1c483bc84af 0x173c5dc8766877b) (w 0x1572233c38b0712 0x119c12b82411266 0xe2c1c3842507ba 0xef212bc7770ef6)) (q (w 0x95e12b86230c16 0x1eec3b7843b0c81 0x153c1f88523092a 0xe241c382570076) (w 0x95e3bb877b071a 0xe241c38049141d 0xf0c3b343bd8716 0x1dba212c2570076))) (q (q (w 0x192c2e783d90f76 0x22ec39881cf08de 0xe241c687770a9e 0x1d9a212c4250ef6) (w 0x10943678467878e 0x2fbc3b7425784ae 0x1d9c1e383bc884b 0x15543bb43bd8d9e)) (q (w 0x1ddc53683bc88ef 0x95c282880e8a33 0xea12bc5190efe 0x152c3bf4519950a) (w 0x14ce3fb8681136a 0x10922e3c8710ab9 0xa7412b83cf0912 0x95c073877a84af)))))) (q (q (q (q (q (w 0x24044a940e7853a 0x291c01d8767173e 0x39c367838b0712 0x2e7c29983b884af) (w 0x15441c583890ece 0x39c367825708ee 0x34442283be84af 0xe2c1c48387078e)) (q (w 0x39c36780490e62 0x39e12b82930ece 0xe241c3846706b1 0xd66073877684af) (w 0xea1dcc5530075 0x5ec01d43bf8a9e 0xf2e1e5803a82f7 0xea212c54d0075))) (q (q (w 0x151401d44678aaa 0xf461e8803a88ef 0xea1f8c3f10075 0xfdc01d43cd879a) (w 0xfce1f9803a87ef 0xea1fac3f50075 0x105c01d43ef87de 0x10be217803a882f)) (q (w 0xea1d2c3a50075 0x5c401d417f82fe 0x6060c0803a82e3 0xea21cc4390075) (w 0x10d401d44318862 0x10ce219803a886b 0x106201dc4370075 0x10741d34419883a)))) (q (q (q (w 0xf4e20e83d2874f 0x155a200c41d0801 0xf24579441d883a 0x14ce0ba8974886f) (w 0x46a0c1c19f0305 0x4d4099411b8a96 0x4f6288813c8267 0xda0cfc5110441)) (q (w 0x142c3f640378a96 0x115e0d084568443 0x149a2a2c29b0315 0x1544035454d87e2) (w 0x1b3c02489f28a9f 0xa6428083c10fa6 0xd6438d87770aa2 0x155632787be8aa7))) (q (q (w 0x155e3e7864f1371 0x25621a80950861 0x1cc40e7855708dd 0xe241e5883308f2) (w 0x1ddc1ac871b071a 0x1b3c024825686b3 0x138432985f700f6 0x39c1e5871b0946)) (q (w 0xe1c1ac876f0eee 0x95e2a9877b071a 0x95e12b84670eed 0x2f44818aa30fa1) (w 0xe2c1c48387079e 0xf0c3bb80e70e36 0x39e1de82570ece 0xc8c19482f70509))))) (q (q (q (q (w 0x1de03b892a84af 0x10e217bc2c91385 0x6340ef4315862a 0x77e07388ae831b) (w 0x15921acc0e71109 0x39c300438781ce 0x1a607380688713 0x16021c5c0e70af9)) (q (w 0x39c303438d81ce 0x154e07385ec877b 0xd722abc0e70ac5 0x39c1f6435d81ce) (w 0x158e073882087db 0x27522b2c0e7138d 0x39c0b4457d81ce 0x160607389e682d3))) (q (q (w 0x1562067c0e7019d 0x39c04f455981ce 0x15d60738574813f 0x1f2a2f1c0e71521) (w 0x39c54c45ed81ce 0x1136073844c8c03 0x2b22302c0e71359 0x39c019460781ce)) (q (w 0x18760738a268067 0x320a8c0e702a1 0x39c5b5400d81ce 0x74607381d08c83) (w 0x161a324c0e70f79 0x39c2c5458781ce 0x1e607380788b17 0x1422011c0e70045)))) (q (q (q (w 0x13240e140e781ce 0x192e1e584fc8a13 0x193658f83f1165d 0x254a03dc3d100f5) (w 0x197e0d0896312ba 0x19f605e829701e9 0x9a2147c06d051d 0x182234dc0bd0ce2)) (q (w 0x104c32e418f831e 0xfa42e4441386ba 0x19be165866e8cbb 0x1aa611f8829162d) (w 0x5c60b8818100e5 0x19220c0c3490385 0x1062355c1010206 0x14bc2bf46ad829e))) (q (q (w 0x15d42c386ab07c6 0x26bc00a813d12d6 0x115450884f1010a 0x2bdc4f289c506de) (w 0x129c0d289fb140e 0x21633d85dd0a0a 0x10c22bac0750551 0x148a2c3c403072e)) (q (w 0x10c0f446b387e2 0x1b560d5895e8d9f 0x2b52375c5511301 0x6c30946f187f6) (w 0xad4575838105de 0x1ca00dc6f1000a 0x86c0fc83770132 0x184c0138465003a))))))) (q (q (q (q (q (q (w 0x14032812b020e 0x11cc00d86b515aa 0x17a00dc2b50de2 0x1d1415a86a3004e) (w 0x6c30981ff00c6 0x484170401d800a 0x9cc1d38098804f 0x7c11c83f30402)) (q (w 0x7fc0318745056a 0x1400d83610c26 0xf6200dc01d004e 0x180c2f6401d8ada) (w 0x69c057885a803f 0x205445f8568804f 0x2924218405f834a 0x2661e583f10872))) (q (q (w 0xe3c036841b0129 0xfc404c852306ee 0x2563d585430796 0x26627a84f91195) (w 0x1eaa10dca0d14cd 0xdf437242398aa2 0x155c4a842738e2a 0xbbe1598a1685c3)) (q (w 0x1b2c3618bdd1379 0xdf606983ba86c3 0x149a1c7ca5f070d 0xeea1d3c3f10772) (w 0xa4406f4431929e 0x1b404880fb01e6 0x1bea048c3b715a6 0xd343c540f38d2a)))) (q (q (q (w 0xf3407d4465907a 0x106c21944f982fe 0x155e12088d28a87 0x180e27884ed0549) (w 0x184e08180ff0ac5 0x1a8e0db81b10011 0x158a35ac349061d 0x22a4141449b8936)) (q (w 0x54e0a9885e8de3 0x19cc2e1863b0109 0x21653b866d0cf2 0x1c4a381c83d0d21) (w 0x235a38dc54b10f6 0x2b84388473188ce 0x1d165f7870a8e6f 0x1d2e14e83cf0912))) (q (q (w 0x1d2c3a7c71b08cd 0x18ac5ba87068e97 0xe4c38588db0cee 0x1bf426a89dd07d2) (w 0x1c3c28284670e96 0x29b4389474b8e6e 0x1d2e38786c50e96 0x11bc40382e50c89)) (q (w 0x11be2678505068a 0x1b143a588d70e1d 0x1b1617c8bf48c8b 0x141e28384cb1025) (w 0x11e23a5c3cb1459 0x1d7e3a4875b8796 0x2b4c046806d1669 0x5ec1f98439076e))))) (q (q (q (q (w 0x1fc405180ad0dc2 0x1c2c38380d1078e 0x1c1a3b3c0490dfa 0x119c32287670ebe) (w 0x1c3c14986ff0532 0x1c3a3b3c70f0796 0x119c280476b8796 0x1dac3b3870f0edf)) (q (w 0x1dae2598aee8ecf 0x1dce164845905ed 0xb3c3b5c76b0a49 0x1dee4e087068eef) (w 0x1bf451a85950b12 0xf041ce80490ee6 0xa4c4cc8a2d00d6 0x1ddc37087670c8a))) (q (q (w 0x1dfe38785150e6e 0x28d42ca856f1715 0x1d9c3878311039e 0x73c5c547818c8a) (w 0xcc408284608f07 0xe74455835b0686 0x16542b785890f06 0x1d9c02483c9146a)) (q (w 0x1b8437f87810c8a 0x1dfc28a87370eee 0x1bf4164876a8b13 0x162628a87370b12) (w 0x1dae28a87370851 0x5842c48919084d 0x1dac37086450ece 0x149c1d982668b13)))) (q (q (q (w 0xa6428a87371456 0x162437e82c90e1e 0xcc43bd80668b13 0x258c1ad870b032a) (w 0x194c2dc85f711f2 0xe741e4870f0cb6 0x1cde32280490ece 0xd143b5c31108b9)) (q (w 0x22ac1ad83310e0e 0x1243b3839d0792 0x1c4a3bbc70f0c8a 0x73c26786ff10a6) (w 0x258c0f4819508fa 0x1c2c3bb85fd0b72 0x13a424a84a30992 0x1c4438787371216))) (q (q (w 0x1243b3839d0b12 0x73c47941e98c8a 0x125c553861c8e6f 0x1f5c3a389c5114a) (w 0x1dde25181790c72 0x1bf42c487450e21 0x7a60f486fc8ef7 0x1dfe37089f711a1)) (q (w 0x1d9c32288c502c2 0x1c3c0f4829904a2 0x1e041f4877e8f03 0x9442c487110ece) (w 0x1dfe38781e90532 0x1c2c3c0c4a31215 0x17dc2fc89c100d6 0x1dfc31386290e0e)))))) (q (q (q (q (q (w 0xe741e485890e22 0xa6432280490ece 0x1c3a0f4c70f03d2 0x11723a7c1e90e9e) (w 0x17dc3a783110a92 0x2adc3858627092a 0xf241ce8bcd118a 0x191437083e902c2)) (q (w 0x1c3c2c487110ece 0x12340df847c8a93 0xd2401b81c30ad6 0x1c6c14983110912) (w 0x2c8438781e90ece 0x152459086fd0e8a 0x12220dfc5890e22 0x1c3c43d834908d2))) (q (q (w 0x1dec38981bf0ece 0x11a60f4870f0a96 0x1d9a284c5091429 0x123423e454990f6) (w 0x136e0e184db020a 0x152c0df877b0692 0x1c4c2a481e90e1e 0x11a40f484f70a96)) (q (w 0x10245f044698e1e 0x58438383c501a2 0x1d9c388864507d2 0x6fc37f87130b12) (w 0x277446886e0837f 0x11a43878299037e 0x6fe38781e90a96 0x63e1db818f0551)))) (q (q (q (w 0x12740a38a870711 0x12140c041e98b5a 0x13de49f87c288d3 0x2c52049c0930641) (w 0x5c0f345498496 0x24421c400f801e 0x1246248830e8ad7 0x10622c4c3e910b9)) (q (w 0x191629c853b05fa 0x982370c3a109d5 0x194c27546fd8a22 0x6bc22a46ff8c76) (w 0x13c437f84508e0f 0x172a37fc1af04b2 0x12541ce86ff1416 0x172a161c0a30586))) (q (q (w 0xb0c2ae87e116e6 0xff4531879a8587 0x2fac1d381bf0586 0xe04100810c8587) (w 0x94097812d02d6 0xe74424412d87fa 0x14424a8919037e 0x4b41db83d30a66)) (q (w 0x10a42a883fd0986 0xedc29983d280a3 0x4b61fe837b0706 0x144100c3fd133d) (w 0x1fec2148551025a 0x17aa028c3a70586 0x1e6c0d2812d894e 0x1b6a161c39d0db6))))) (q (q (q (q (w 0xffc10043838792 0x8061d381bf0586 0x2fac10082050e4d 0x714479405180a2) (w 0xb0e1a2865e8403 0xd02028c2cf00a1 0x12440c943418692 0x241a480f903b2)) (q (w 0x117c2318879067e 0xf5421543d38ce2 0xffe2038a6087ab 0xe1a1eac3d50859) (w 0x1dd2203c7c901aa 0x12460df852701ee 0x6fa299c3cb0a01 0x129c29285eb859a))) (q (q (w 0x119c299465f892a 0x5fc1dc83228dff 0x2642385c2c9052e 0xeda387c43907de) (w 0x2a9405b868f15f6 0xf741f486e302ea 0x1c7c1e1840914fa 0x128c3958505053a)) (q (w 0x1c8c1608835073a 0xb0423382c10a96 0x6fc33786e28e23 0x12c0ec88408e27) (w 0x2dc07d830f057a 0xfa426486e302ea 0xf0c2048a7d142a 0x1414561871f0692)))) (q (q (q (w 0xe7425182950e56 0x152c5ca883508ce 0x1c463918711172a 0x15c42fb816d0ea5) (w 0xe74533862f0c4e 0xa020b6c0490792 0x143450a462783b2 0x1c64349887502da)) (q (w 0xf941ef83dd073a 0x1cac2828ac30066 0x1b1c38c86930a96 0x1c8c41a84a30e22) (w 0xf742c3416d88ce 0x1a0428b84e10a62 0x143628286730ca6 0x161e0b487e9070d))) (q (q (w 0x9bc4b1844b0c9d 0xe84367808706b6 0x12417282e70b0e 0x3a407589a1078e) (w 0x271402483c701a2 0x1b3c36a81de810f 0xad40df426f84e2 0x18ec043871e856b)) (q (w 0x14342cc85b30bee 0x1c5436387190d26 0x21e39184a30a0a 0x924088843f07b5) (w 0x158c0b4858707ba 0xe841cc84390aca 0x3a40ac896d072e 0x1c7c1e380d101d6)))))))) (q (q (q (q (q (q (q (w 0x1b1c02487190d26 0x134c39184a30a0a 0x14bc38a82e7099a 0xf7442683ba82d3) (w 0x34407480a3076e 0xcc438f8249878e 0x1b1c024871502d2 0x14bc39184a30a0a)) (q (w 0x18fc2dc89d282d3 0xb960d5833514f2 0x14bc38f83c70775 0x15bc4e2826f0d8e) (w 0x16442ca860b0c72 0x1c6417281690b1e 0x1c8c25187150d8e 0x9220b4c08709a6))) (q (q (w 0x9262828907105a 0x71c470824b0c39 0x13ac557865b0bb6 0x924207892d0742) (w 0xcc4251804901a2 0x1c64349871f0666 0x15f2124c7230d8e 0x115427881ab0dc2)) (q (w 0x176c31c85f911ba 0x128c343867f0d06 0x103c0d6896c8357 0x241c38f83c70822) (w 0x13340b482490356 0x1a4c251808709a6 0x28b439187150e32 0x1c44363804902da)))) (q (q (q (w 0x162c05180a0810f 0xcc435581df076e 0x83c22a81f3002a 0x22441b780530416) (w 0x1f340c185bd0c72 0x1b8c47485af0b62 0x6fc02884a7034a 0x91c1f887190d26)) (q (w 0xb341d340158092 0xfc44998717002a 0x1c4451686c70e2a 0xf2c41a84470e52) (w 0x5a61a2871e802b 0x19120c1c5850f7d 0xc440e141ab8992 0x132442987150e92))) (q (q (w 0x152c38f83490f7e 0x17dc0b48952835b 0x19a0b4c1ad0ca6 0xd0c19881690236) (w 0x194c2fb895306b6 0x1241ce83c1035a 0x157423989128237 0x253428583dd037e)) (q (w 0x1b8c1c088db0a3e 0x196431584a30b12 0x1f5c1ce872309f6 0x152c1e0811b0ca2) (w 0xb3447481be82d3 0x26420d6c04910ee 0x6b41fc864506fe 0x196c2dc81690e52))))) (q (q (q (q (w 0x5a608d87230a96 0x152c32f81ab09c9 0x1c8c1ce87810e52 0x270438f411b8236) (w 0x46c32981690bee 0x46e1ce83c10092 0x1c5a0b4cabf14cd 0xb641798275048e)) (q (w 0x1b140a984188357 0x46c1e541538526 0xc2430584308237 0x26440758b090b1e) (w 0x1914371837f02c2 0xf1c39480151602 0x11e4391804901a2 0x28b438a85010e92))) (q (q (w 0x19420d6c11b0a96 0x2adc4fb82af129a 0x2e92124c39d0946 0x3a407580a302b2) (w 0x13240d5853a8497 0x16543e685f909c2 0x191213ac39d0b1e 0x9d41258b5106fe)) (q (w 0x162213ac7230946 0x9d43718161156a 0x1c8c024839d0492 0x13ec0b8870e84eb) (w 0x6ac21842af8d16 0xf1c2c787cd0c16 0xe944c842e581a2 0x14f4157841700e6)))) (q (q (q (w 0x256a157c4fb0d16 0x1c5c2e982470a16 0xabc16c82f30356 0xb9407480eb0222) (w 0x12406883c70dc6 0x174412540e98e92 0xfcc15783090356 0x11e40d6827501d2)) (q (w 0x1c5406880490e92 0x152c1e38a2d0a02 0x1b1a074c71f0236 0x2912074c0e914da) (w 0x46e17385650bda 0x181a0d5c31109b5 0x1c8c2518033098e 0x1fe420481ab05ce))) (q (q (w 0x1c64349871f1586 0x1cac1ce83c904da 0x128c28441ad81d2 0x3a43958505073a) (w 0xeb407483390e46 0x6b61a181ac8497 0x28141f283df12d5 0x594311868116ea)) (q (w 0xb9c0b4860b0fee 0x1c7c3fc840917b6 0xf2438c8693035a 0x20d4074872b0a0a) (w 0x1ca4303803282d3 0x3ac0b086e310e2 0xf2438c8693086e 0x3a43958049073a)))))) (q (q (q (q (q (w 0xb9c0d58723130a 0xd2456187f90812 0x1cac1e4826d0e3e 0x5b20b4c16901d2) (w 0x13d4125416d8912 0x2b0c1a4829302da 0x1cac41a871f0812 0x5a42ae41ad81d2)) (q (w 0x3a439580d113e2 0x92439441698e3e 0x21ac5638ac50126 0x1ac39180e105da) (w 0x5a438a81ad0526 0x926074872b1586 0xcc04283e90e25 0x1ac39187190d26))) (q (q (w 0x5a438a81ad0526 0x1c5c074872b1586 0x19bc028424b8492 0x79c0cd80ce84eb) (w 0x31c13f81c50d9e 0x14d4075803f05b2 0x19ec2b885b9044a 0x58421586230c5e)) (q (w 0x92c39482750dc6 0x12412487170a22 0xa4c0d6806b0e46 0x2b0c20481690e2a) (w 0xf241ce87190e3e 0x1b1a01fc0e90e56 0x5b2067c03f11ae 0x1b1c14e80cf079e)))) (q (q (q (w 0x3a43958ac3007e 0x11bc4408728807f 0x28b438f8715039e 0x119c38c869307a2) (w 0x33e074872b007e 0xf2c5168b930e29 0x33c363803f08ce 0x541e58086819f)) (q (w 0x3a4395803f0e46 0xfc23380cf0eb6 0x110c0e486e6802b 0x21e00a8726807f) (w 0x33e12382df1119 0x10aa074c3e513b5 0x1ca0b4c40b026a 0xa6c3f5416d83b6))) (q (q (w 0x72621d89aa835b 0x4b200fcaf3003d 0x78a096c1a5073a 0x1b3c36a81df0336) (w 0x1efa0cdc0d10eb2 0x27f43e141df8bf2 0x2d5c5aa826283c7 0x89614b82c90ea2)) (q (w 0x27fa0d9c1b3037d 0xf9404f42498956 0xb7c43087b5088a 0x17743e6823f0a0a) (w 0x27e3db86730b8a 0x2bb2125c23f0cb9 0x1414130427f87ea 0x27a130c7b50cda))))) (q (q (q (q (w 0xa6e3e1809b07be 0xabe0028ba71085 0x7d2172c4670c95 0x1edc23d825d0312) (w 0x45c2cf85a10bba 0x16ec1f081030a26 0x26fa0c4c0690ac6 0x118a199c5271596)) (q (w 0xe0624a84ab107e 0x7141a8834109c9 0x17e45f388f90e0e 0x1f842e5856f0f8a) (w 0x233423c86d7094e 0x28b415c86cb0d92 0x6fc16486c7077e 0xf2c1df854d059a))) (q (q (w 0x6fc1f888688683 0xd061a086da877f 0xc821edc3a50871 0x106429e440b8212) (w 0x1c603881be881f 0x59a208c93116d9 0x158c2d38a670d3a 0x59e1ce838d12ce)) (q (w 0x6fa1c6c9730321 0x129c27544318976 0x104620881be8877 0x65449782f70d8d) (w 0xb4e16981be887f 0x1b4c41e81530dbd 0xa02225c6db0682 0x11be17c885508e2)))) (q (q (q (w 0x59a166c2cd0e59 0x18ac206805306de 0x177433d85c30c72 0x193c32d86510cb2) (w 0x134c16681bf0876 0x1b2c2888a15099a 0x1b0c3698ac50812 0x1a24366865f04ea)) (q (w 0x153c21f86d70782 0x266423786df073a 0x1544225829310b2 0x2dea0b3c3410db6) (w 0x154436d440d8c56 0x89c1198320887f 0x98c1a4830f03ba 0x216427f83b314aa))) (q (q (w 0xd9424686db0532 0xb2421f8b070a4a 0x10fc41c41dd82ce 0xd9421f8aca844f) (w 0xfe411381dd0592 0x152406b41dd844e 0x3c2a480b281af 0x7a63eb81e88167)) (q (w 0x1a6a113c9bb037d 0x2f2c0df4233852e 0x112e5a4804c887f 0x9543e081a701ad) (w 0x66412a40d7847e 0x1b7206bc23f01ae 0x1b437a41dd83ba 0x6fa237c68f01be))))))) (q (q (q (q (q (q (w 0x50c0a042138426 0x7e60fc81be8283 0x9e2213c161084d 0x9e657985ed0236) (w 0x7aa239c2ed0485 0xacc04944bb8086 0x131e1768ac710d6 0x6fa162c2c5037d)) (q (w 0xb2c0df42bf857e 0x8ee11d81be8597 0x6fa0ddc1bb037d 0x6c40df41b7836e) (w 0xaee15d81be8363 0x6fa16bc20905ad 0x12fc0df4215842a 0x12f625e81be897f))) (q (q (w 0x6fa032c065037d 0x8241034217842e 0x80e1048202840f 0x70211ec2090479) (w 0xb540df41c18412 0x7ee0fd81be85ab 0x130a031c063037d 0x12d40df44c38412)) (q (w 0x12de25b81be896b 0x6fa262c2090989 0x7fc0df41fd83fa 0x84610881be83ff) (w 0x6fa0fbc1f7037d 0x219c0df406180c2 0xbfe17f81be89a7 0x6fa26dc8b9037d)))) (q (q (q (w 0x5cc0df44f591f6 0x6760ce81be82e7 0x6fa142c285037d 0x6e40df44fb8be2) (w 0xbd617a81be8373 0x6fa20ac415037d 0x186c0df45099426 0x144e49b81be8a1b)) (q (w 0x6fa182c305037d 0x140df433d867a 0x14be3b481be800b 0x28ba29acb87037d) (w 0x2f4c0df45498412 0x16165df81be8a9f 0x6fa2c3c865037d 0x2cec0df45998b36))) (q (q (w 0x167e33381be8b37 0x6fa001c003037d 0x3dc0df45a18ffa 0x48e104812281ef) (w 0x6fa1d8c3b1037d 0x82439d425784ae 0x174634f81be8b4f 0x1da062c0c5037d)) (q (w 0x26040df40778412 0x17c65a481be8bdb 0x6fa303cb81037d 0x1bac0df461b930e) (w 0x6e00d81be8c8b 0x6fa028c20900a1 0xabc0df42098d46 0xb3616681be855f))))) (q (q (q (q (w 0x220dfc44b037d 0x1e32062c0c50ba2 0xa64299444b8e92 0x197606889488c97) (w 0x161c13581b70011 0x82423f84f4836f 0x13d63a4878a88ff 0x1b0a062c2bb0189)) (q (w 0x13d436e42bb8d32 0x12dc1b244f58e7e 0x199e06181b68cbf 0x22aa337c2c51619) (w 0x2b6a1a1c3430be6 0x1a060b087ff141a 0x1d4a337c2090cdd 0x124a345c8c5141a))) (q (q (w 0x3bc21c41fd83fa 0x1a3e0568ae881df 0x13ca349c1670d91 0x52279c2df0a22) (w 0x684213469b8cde 0x1a7e3a487408d3b 0x2b406880490fe1 0x1b1607b8b028d47)) (q (w 0x51221fc1b3087d 0x12bc44d4145814a 0x6a43bb46c7834a 0x28c459f81c08d97) (w 0x27d415e830d0632 0xb0414e866f1652 0x2418686268383 0x12c04587b1126a)))) (q (q (q (w 0x189e0ba82bd011e 0x12c31388630c31 0x3640be80fb033a 0x9f443582bd03b2) (w 0x119c14e87b50aba 0x1ae40ce417d8582 0xf242c980ec84fb 0xb061a481aa81db)) (q (w 0xe743bb865109d5 0x26a428b45938946 0x18e43eb8259114a 0x16c44b1425982f2) (w 0x128c2c983cb04b2 0x96611f868d0a0a 0x136c25b84bf0dd9 0xfc449982870e4a))) (q (q (w 0x17ac24844b78de6 0x154425b8491825a 0x1bcc33182590df2 0x5436180490582) (w 0x1bec14986e50532 0x152c12cc2930576 0xd24082821c896f 0x87615d84b70622)) (q (w 0xf642e5856f11f1 0x1b9400a80490de6 0xeda15dc6c3043a 0x97e2a683f104be) (w 0xf2c12f894d0df1 0x194c22a8b710662 0x258c2d885b30c72 0xaec33784a7034a)))))) (q (q (q (q (q (w 0x152c10e86f30d86 0x2fbc37c421d84b2 0xa74149821c84b3 0x97e1a48104843b) (w 0xaee1a483ad0671 0x874244806b0a96 0x1bfc07983398622 0x87429943ad843a)) (q (w 0x1a622c9c54b096f 0x164c0a9c6c302a6 0x14021d6c339075a 0x8741d685938512) (w 0xf443b746198a96 0x1bec1d6821d0d2a 0x155219cc3390c32 0x1bca1d6c4cf0fce))) (q (q (w 0x96628a833904b2 0x14ca19cc21d0b25 0x8742d986530f02 0xce4361804911d2) (w 0xce612c80150cde 0x96400a82f10cdd 0x21417784d485e3 0x1ba4346854b0df6)) (q (w 0xbc436183390cde 0x1bba042c259002a 0x12ac28288110812 0xbbe12c80150cde) (w 0x119c177854b0df5 0x1bba178c4b705df 0x17dc1ce8049029a 0x12ac178890b0ca6)))) (q (q (q (w 0xbc612c80150cde 0x140417882890d85 0xaea177c21d05de 0x122215dc4890622) (w 0x1bcc17783110cc2 0x87412c8015010a 0x2142a886f8810b 0x1f4c24886c284b3)) (q (w 0x1bcc04286f90a66 0x1ae10e825900d6 0x28e4035828902a5 0x14cc04286f9043a) (w 0x12da042c259043a 0x3cc035415384b2 0xbda035c08502a6 0x17c400440858ce2))) (q (q (w 0xfb41b4835481e7 0x20fc1d84153973a 0x9663388708843b 0x100421f84bd01e5) (w 0x15d411d821481e7 0x1aca10ac2b503f6 0x17ac1d342898772 0xbc6142832485df)) (q (w 0x1572035c06b0ded 0x27bc33a42f7976e 0xd5625588630673 0xb2426a43698cde) (w 0x1ea200c3690f56 0xb1c5b4407b88ce 0x100603d840100d6 0x1ea403582990b39))))) (q (q (q (q (w 0x1eaa21fc06b0186 0x2b7a248c551179a 0xa6428082c90766 0x15565fd87aa896f) (w 0x155225bc66f096e 0x1ea433784b70aa2 0x2fec33744b7887e 0x232c22c82628aab)) (q (w 0x15543d582c90aa2 0x229c51d44598532 0xf043d585a70e82 0x6942488501179a) (w 0x58425b84590f3e 0x1ea43378299087e 0x231c325443f81c2 0xd2434f81aa88b3))) (q (q (w 0x10fc22c41ab8f1a 0x100436f443f8f52 0x1aa200c7a9087e 0x199c035417b82f6) (w 0x12465658b36887f 0x162061c0c300d5 0x8e43ea40598342 0x191459580ad0dbe)) (q (w 0x8e6200872b0a2a 0x1c1c21d835111f1 0x1004395879f094e 0x15bc3e285f90c8a) (w 0x8e63d482390b96 0x8e42a884910a4d 0x5e40f442398f52 0xf0c3ab83b683d3)))) (q (q (q (w 0x2b436f878d079e 0x19cc2fb8b130146 0xfa4200872b10c2 0xa4c15d8473050e) (w 0x1cca1a8c7ab118e 0x1e34248c3310786 0x173c08788ad01e6 0x218433985f70cf2)) (q (w 0xf743d584010e56 0xa4c15d8473050e 0x1ea411c8351118e 0xd461e786de81e7) (w 0x1f542998a350dbd 0x1afc14981e90b22 0x3cc200872b0eca 0xb8c11c87ab0f52))) (q (q (w 0x100439582390f56 0x10045f7872a81e7 0xf0c4c188aa8473 0x1e341a288c70632) (w 0x1f541e782950912 0x1cac05180ad0dbe 0x3cc11c879f0802 0x19cc2fb87a90e82)) (q (w 0x2cac15a8286852b 0x19e42e782951626 0x3cc200872b0a3e 0x17a2171c7a90e82) (w 0x4d404182eb00d2 0xa9408b8119043e 0x69c0cc86ab08f6 0x17742e785a31212))))))))) (q (q (q (q (q (q (q (q (w 0x21843368679052a 0xad414382410a16 0x1d0407987650d7e 0x12a425584010e56) (w 0x1a617187a90932 0x20e1e588c71459 0x1d043d4806907d2 0x1004360872a80d3)) (q (w 0xa4c42c8351022f 0x3cc03487ab0bd6 0x9d2034c7410f52 0xe7429f40f38aa2) (w 0x4d6255890a8233 0x9d633a81a78bf2 0x11cc05b83cf02f9 0x9d43da8287056e))) (q (q (w 0x12ac14987d5118e 0x4220bec0f30f56 0xa1449a835f00c2 0x2dc1e780f501b2) (w 0x6c16581750526 0xd6a0bec06b02fa 0xf241ce80490032 0x1f0c0cc87b30bde)) (q (w 0x2bc05385cf0bee 0x218458986790ce6 0x9045f787650d7e 0x1e3200cc4010e56) (w 0x13dc2e685fb1382 0xe241e4839d0092 0x6c143801907be 0x1afc25584a90932)))) (q (q (q (w 0x66200872b0eca 0xaec00c83390f69 0x2fbc3cf87410526 0x1a403584010e56) (w 0xa1c15b84728033 0x1a403582bb0032 0x2fbc3cf87410526 0x20c200872b0dbe)) (q (w 0x1d0407987ab02fa 0x663d4806900d6 0x1a60eb81f70325 0x2162041c2d50b41) (w 0x17ac2f640f387a2 0x75e1f9806a82fb 0xa562c4868f0c49 0x35a002c00500d5))) (q (q (w 0x19b433c87cd0b9e 0xaee165806a81af 0x197a04ac0950f51 0x2c3c3cf42d5897e) (w 0x1cac3d483cb08f2 0x112c00c42e38802 0x1b7c17182eb8dbe 0x173c0a34095812a)) (q (w 0x235c04a42e38cf2 0x2563d488c70f52 0x1eac19cc8810f51 0x23fa1a8c79f0472) (w 0x4fc2ac838705c6 0x245c39b8a89152a 0xe7403e839f039e 0x7a42e985b10ca2))))) (q (q (q (q (w 0x1d9435f83390f56 0x1ea400c84010e56 0x13ec0df42e3812a 0x9543da8195092a) (w 0x6c0bc87d70eaa 0xf439b8a090ba6 0x2a941cf80fb018e 0x8fc03e829d02ea)) (q (w 0x1cac05b87a90032 0xb8c03587ab0802 0x2334160401b86a2 0xb8c035801b0106) (w 0x6413684010e56 0x5f200dc7a906a2 0x1f6214806b022e 0x1eac11c81ab0f3d))) (q (q (w 0x1ea400c826d00fa 0x9b40d5407d8dbe 0x8e43cf86df0032 0x6c03e85510f56) (w 0xf3c175401b8f52 0x39a03ec01b0f52 0x2a1c54e808394be 0x1d0c47985d30fae)) (q (w 0x8fc3b286bf04aa 0x1004395839f0032 0x5a42b140e78f52 0x2a1c5508a9d0446) (w 0x19cc47988e1086e 0x1edc3e685970c56 0xe7411f85c50b9a 0x914073411781a2)))) (q (q (q (w 0x1cac3b286bf022e 0x39e00c80d10802 0x1ac0b080ad0751 0x344200872b0852) (w 0x39c3d580990032 0x1b7c3c6834900fa 0x25400d83c1079e 0x2dc03540198f52)) (q (w 0xf741f483b70037 0x133c0ef867480fb 0x4bc2cf88b2812b 0x24741ee80998252) (w 0x2dc5528abd02ea 0x12ac04a88fd00d6 0x17dc5494095853a 0x2dc0ba865301f6))) (q (q (w 0x107c035833110fe 0x39e1f4807d0842 0x17e408bc39d09c1 0x25407385170cea) (w 0xa7424484cf0a0a 0x2dfc0b9804c812b 0x5d407d891d07ba 0x23f40358abd016e)) (q (w 0x1f5c2fc8a830956 0x2544d2867f0d06 0xa7428287850912 0x2a941658098812b) (w 0xfa403580b702ea 0x2ddc33b409987ba 0x26428d80e78032 0xa7400c85050956)))))) (q (q (q (q (q (w 0x141407385168133 0x1ec445940e78032 0x23c04580df024e 0x3ec010804d00da) (w 0xa7405b8175154a 0x841f4806a8043 0xeda026c3dd00fa 0x39a010c0b70042)) (q (w 0x6404a804d0132 0x37c5a981ac80fb 0xc6407d80f50382 0x22e14e84d5017a) (w 0x128c28b8a190ce9 0x1f400c8505009a 0x119c3ef8014809b 0xf3c026873080fb))) (q (q (w 0x1e745d78488809b 0x134398829d0032 0xf3c14e8859079e 0x13c408a825a812b) (w 0x18ac2288b750856 0x194432c85cf0c72 0xf0c204839d0cb6 0xe740d484a70876)) (q (w 0x18ac2fc81628133 0xf0c05bc5cd0b96 0x7e424780f481bf 0x212c0518a6508de) (w 0x1cfa073c2b504da 0x26406f80e704fa 0x1aec04a878b107a 0x2204398829d0ec6)))) (q (q (q (w 0x1ac1e78019009a 0x17e431181628133 0xeec073c6110c16 0x28c35c80f5018e) (w 0x37c1ec89090e7e 0x1e2c23284090786 0x1d8c35d81a9079e 0x1ac04c855d053a)) (q (w 0x220400c8731012a 0x200c5ba4095809a 0x31c3c584090786 0xf3c0108aa507ba) (w 0x22043988095053a 0x22a010c04d0032 0xb241e78a2b08ca 0x19bc0d2844709aa))) (q (q (w 0x22c1c9879c8117 0x5426a807d0592 0x8600c804d0042 0x299a026c4bf06c9) (w 0x16ea03ec1410266 0x15ec394408b86ba 0x2662e7890c812b 0xa8c15281ef0c25)) (q (w 0x10f424f845081bf 0x1e14386873881eb 0xf9c3d341278e9a 0x7d4081808a8267) (w 0xaf2045c2a3054a 0x1ae4081c2911552 0x5a6116849282c7 0xa6c16582af0ab9))))) (q (q (q (q (w 0x92c03586b70ec2 0x5f60d0824882e7 0x5f20d5c4b50be1 0x15c413c41ad8a0a) (w 0xb9c311862f0f9a 0x1fe43f280ab014a 0x10241e280d10d02 0xad415440a587d2)) (q (w 0x4be097806a8157 0x1faa0e0cb5704d1 0xa5c29a81c10362 0x7cc127899c8363) (w 0x7061c385630f92 0x2caa0efc4770a85 0x14403541f5815a 0xb241314051815a))) (q (q (w 0x1c6038806a8447 0x1e6c010ca6d0041 0x1ed41b883ec845b 0xb401881e68473) (w 0xd9c1b584548493 0x93e0ff84928497 0x1a5a13cc2bf00d5 0xa6e017803111e6)) (q (w 0xa2c29b80930505 0x2c405486488127 0xafe23b8018855f 0x2182160c3f90c0d) (w 0x1d243c442398472 0xb8e20780188597 0x1aa175c1ff0559 0x142c0be43198b8e)))) (q (q (q (w 0xd462ae83398482 0xc521aec3cd106d 0x3ca18ac5330796 0x2341bc40f3853a) (w 0x6c633781b0811b 0x2c321afc5eb1699 0xa2c26343678566 0x1a60d9806886d7)) (q (w 0x852113c1b3044d 0x9045c242158366 0xde61e386a286e3 0x141a1c4c32f0acd) (w 0x91c27943938932 0x77e0ef8438873f 0x62091c2b90245 0x151c00c43cf8a96))) (q (q (w 0xc06180801887a3 0x6217cc2f90031 0x11d400c42f385e6 0xbee17d801887db) (w 0x6217ec2fd0031 0x136400c43038606 0xdfe1bf801887e7 0x62200c4250031)) (q (w 0x14ec00c440f882e 0x107e29e8018882f 0x62210c5390031 0x14b420d40198a82) (w 0x109629684de8837 0x1072183c52d060d 0x47c035441d8a5a 0x41e083806a823f))))))) (q (q (q (q (q (q (w 0x1aa090c12100d5 0x19403543fb87f6 0x2d605a806a80cb 0x1aa163c2c700d5) (w 0xadc03542cf859e 0xff61fe806a856f 0x1aa0bac17500d5 0x474035417782ee)) (q (w 0x306060806a823b 0x1aa031c06300d5 0x5ac035406180c2 0xfde1fb806a82d7) (w 0x1aa094c12900d5 0x494035412b8256 0x42e087810a80d7 0x104a087c10f05ad))) (q (q (w 0xdfc35a41259366 0x7341d0856285af 0x7365c5839309d2 0x230a1c9c3fd0a4d) (w 0xf2402480ad02c2 0x104e30589408743 0x17ca00cc3010031 0xf74363442993b2)) (q (w 0x10de1e389048857 0xeda21ec1070559 0x105a225c01b03ae 0x50c0e644658602) (w 0x141426789a512de 0xd141e383568287 0x760d4801c839b 0x6021abc0050011)))) (q (q (q (w 0x22244524181891a 0x11c42cc446f8352 0x84415641fd83fa 0x18409542118256) (w 0x1ae086806a88eb 0x80a23bc2cf0725 0xbe420b420383b6 0x11ee17c841e88f3)) (q (w 0xbee17e82fb00e5 0x12260bd82c70651 0x123e2e986430f5d 0x173c24fc63b1179) (w 0x127a25ac6790ce6 0x94097449f8f6e 0x30c4ee81b6804b 0x131e2898646896f))) (q (q (w 0x112a133c0c304cd 0x2e8c0974025804a 0x67c09e85e289ab 0x18c03a84c689b3) (w 0xaa21afc35f00c2 0x100419344c783f2 0xfb411e44df85f2 0x1e9a11ec417064e)) (q (w 0x5142c544e18042 0xc3a0a2c5710bb6 0x185a0b4c37f02d2 0x131a274c12f00c6) (w 0x152414043038606 0x105c17e8418898f 0x233c09544218842 0xa641d9885889e7))))) (q (q (q (q (w 0x154414c88391016 0xecc1b4879c8767 0xda4163826686d3 0x99e14c86ff0532) (w 0x5ac0bb82850815 0xbe4049425784ae 0xfec032812e8127 0xda61f6841680cb)) (q (w 0x32457943b380e6 0x1e6a205c5630c92 0x23c5ac426784ce 0xac0918b22811f) (w 0x1c8c36080f68057 0x27c43c2412384ce 0x149409182ce89ef 0x1e6c01086d71396))) (q (q (w 0x48c07b804c8247 0x13ee179841e8247 0x7aa280c2fb0649 0x132423c45078c82) (w 0x1b0416744e589ca 0x1b5c13387230a9a 0x1c8a28dc123045a 0xe4c28fc2670d3a)) (q (w 0x147c167452d8dae 0x48c11686d70a5a 0xbcc20b41238a36 0x147e1f681708a37) (w 0x48e09185510f35 0xdec1bb80ef076d 0xc94207828481df 0xdee1798377883e)))) (q (q (q (w 0x4bc06085d10c2d 0x75c1e58439011a 0x22296c27902f6 0x4bc2e8853580c6) (w 0x14b6296879a8a73 0x4360eb810d08e9 0x8bc24a808d042d 0x43417d807310de)) (q (w 0x48c3ce8155050a 0x10e415d84150e72 0x5ec0eb84350806 0x49a0aac74d0796) (w 0xa1420781870baa 0x10d42018155064a 0x841e581d70dae 0xaec0bd84150e72))) (q (q (w 0x119c3cd852d0e9a 0x6c01241278f36 0x13a2012c1d7079a 0x41c108415584f2) (w 0x8be06086168423 0xbf4142415582aa 0xa74194832304f3 0x13a61e782bb02ea)) (q (w 0xa141b2810705d5 0xaec192815507f6 0x5ac1818072820f 0xbcc289810702ee) (w 0xaec03542eb8576 0x17142b9847480d7 0x28c58987d907ba 0xbf417d806100d6)))))) (q (q (q (q (q (w 0x1d34285824105b2 0x1e74133872305d6 0x1cda035c2bb0246 0xdfc06883dd0916) (w 0x53c1b287850252 0x1c8c0328417083e 0x1d34091879d04ce 0xaec192828505d6)) (q (w 0x7ac009805c829f 0xef402180890af2 0x19cc4488a870ac6 0x172c3db87cd0ade) (w 0xf941ef85c50b9a 0x53c0518b130fb2 0x1ac19282850262 0x1d7435784150e72))) (q (q (w 0xbac3a682bb024e 0x48c3ce82670e46 0x4e3cd822d0dae 0xbec0b582e3024d) (w 0x1e6a009c01302ee 0x1e12009c013079e 0x4c09382d90ff2 0xa140fd843c80bb)) (q (w 0x1ae15d8325020e 0xaec20a805d0e71 0x1e6c035822d0dae 0x22627b873880d7) (w 0x4c15d8127082a 0x1ac3a6822d0dae 0x104c311406b8f36 0x1ce43078784820f)))) (q (q (q (w 0x63c0ae83c10526 0x48408f811d0426 0x1d40fc8321055a 0x4c15d812704ce) (w 0xa140ba86d702b2 0x1ac0bb816b00e6 0xaec14982568263 0x4c0938089029f)) (q (w 0x1d3403581750dae 0x2a1c324406b8262 0x1ac3cd40898332 0x8402e86d680d7) (w 0x1941b281ff0156 0x2ec39c822f0576 0x5541fd836503fe 0x48c20e82bb000a))) (q (q (w 0x1760358013024e 0x21ac53381070e71 0xf043c280db0812 0x47c08e8213031e) (w 0x1cc0fc82ad0242 0xc740bb816b0dae 0x5640ba831b0626 0x4c15d812700ba)) (q (w 0xf5c2af405d80d6 0x41d18165054e 0x4f44d7819909b2 0x177433d85cf0c56) (w 0x19dc05380af090e 0x78c1b2866d0cf2 0x1abc1ee88611626 0x4c28281270eba))))) (q (q (q (q (w 0x1c8c02e874d0482 0x1b5c091879d04ce 0xa4c32b40bb8042 0x1e144b989f10e72) (w 0x2ec097812900c2 0x4c15d812700ca 0x8436b805d0e9a 0x2a7c1b1812a8177)) (q (w 0x158c149807f0212 0x4f44d78a870e72 0x177433d8673013e 0x1edc1ee83e507be) (w 0x1f6458985c50b9a 0x8436b80bb0146 0xaec093875d0d5e 0x1743a682410026))) (q (q (w 0x48c3ce82670e46 0x27c20e806a813f 0x27e09181270026 0x1e144f886f10e71) (w 0x5d4189831b0dae 0x1ac02e874d013e 0xaa2009c013024e 0xc8a02ec2f3056e)) (q (w 0x5ec20082f3056e 0x99c358872280d7 0x1ce411686d70026 0x48c539879c813f) (w 0x10043a5879a8177 0x250c36b4107813e 0x48c3ce80210956 0x99c39181a1020e)))) (q (q (q (w 0x27a083c79b0026 0x2ea04fc79b0a32 0x48c3ce810704ea 0xdea009c09f0026) (w 0x100415a851b0a3e 0x12421b8784813f 0x2f3c2e68597015a 0x99c39187390026)) (q (w 0x2ee3cd80210dae 0xa02083c40308f5 0x103c23d411d8602 0x1e6c28c80ba8243) (w 0x8409c86d68177 0x2ec1f482670e46 0x1e6c091879d0026 0x2ee051812e8027))) (q (q (w 0x2ca2091c3410db9 0x131c1584127816a 0x4c616884650602 0x21a09cc0a90141) (w 0x6c436d415597de 0xa4412b415d8cde 0x7ae200837a831f 0x84e3d3814f0e7d)) (q (w 0x103c142810d0a01 0x10041e581eb086a 0x4360bd82bb03ae 0xca2012c17b0049) (w 0x9414f861f04f2 0xaec25b8401021a 0x484142402582f6 0x9417c832503d7)))))))) (q (q (q (q (q (q (q (w 0x960bd84010576 0xc8c078808f0cc9 0x2d414b82630912 0x157205ac2c702f6) (w 0xa6439e40f180ba 0x3d40a9422d84e6 0xd3c30585fb0f8a 0x17142e685cb06a6)) (q (w 0x243422b8a8d08de 0x1b7436686d3094e 0xeca07ac23f035e 0x5a41b283a505f6) (w 0x1d2c25788a10692 0xf2c21a840f0872 0x8be200817b03ae 0x3444b183c716b9))) (q (q (w 0x100c0d7822f0f16 0x5ec0eb83cb086a 0x4c07a823f0802 0x3d601284c10042) (w 0x2f1c2df8b8300b9 0x1cfc257822f093e 0x10043a584c101ea 0x1760098025035e)) (q (w 0xf3422583311149 0x1ed42ae40f58db6 0x3d4070829f00d6 0x172c3db87c50ce6) (w 0x12bc043826d121a 0xdd4490406b8026 0xa44225843909f2 0x75c0bd83cd0036)))) (q (q (q (w 0x8be58786da81eb 0x1e9c035873d01ea 0x1004009808700ba 0x414135405d804a) (w 0x1b6c02f84850692 0x2d422c87a70e7a 0x17416380c30126 0x962008013004a)) (q (w 0x27341c580431519 0xf8c2ae85531122 0x113c24b836d013e 0x6a425189e3121e) (w 0x1f3414d85cb0f8a 0x17613683d90b8a 0xbcc181817106ed 0x1ae162805f8802))) (q (q (w 0x40409d81cb05d1 0x2842f2866b11e6 0x1b4c051855301a6 0xedc24b833502a2) (w 0xcc43e687c508a2 0x172c1ee83e307d6 0x128c487846f0b8a 0x1a24497823f07b2)) (q (w 0x1d2c01086c90d9a 0x21c00984010796 0x17400940b588b2 0x17622c8087016a) (w 0x1cd406581010141 0x27c1f1855d0c3a 0x16342b689c509e2 0x128c53c8451092e))))) (q (q (q (q (w 0xa6c2e587c500ba 0x6a412e85c50f9a 0x21c05a80ad0026 0xf9c200874b08b2) (w 0x9422c80870026 0x27e1bc878a80bb 0x4c01280210246 0x17439f8459010e)) (q (w 0x80202ec4010e96 0xd2430e81d301a6 0x1e2435b8013090a 0x125c00e89c507c6) (w 0x17143e6801d94f2 0xf642e587c5128e 0x21c44380a18026 0x1e9c00984a302ba))) (q (q (w 0x137a05ac02500ba 0x2d439e829103d6 0x17420086db02fe 0x1f340d4801c816b) (w 0x2f3c2e587c50b8a 0x128c009823f1142 0x2d400987a7004a 0xf1c2da401d80ba)) (q (w 0x1e24065c0d1086e 0x406207815681eb 0x5c407e8325050a 0x64c0f681f7054e) (w 0x8241358bb301ba 0xb14035855d0a16 0x9dc16c81c50802 0x19b43e685dd11c2)))) (q (q (q (w 0x344035855d048e 0x1ed4070826d0f12 0x21c251806b0aba 0x1743d38013003a) (w 0x2b4027401d816a 0x24a027c087110e 0x100439e804f058a 0x17401280b5003a)) (q (w 0x12bc0d280a0803b 0xcc41ae406b8026 0x69431c842b08aa 0xbec11e40a1895e) (w 0xf345c6867c816b 0x73c05a40dd82fe 0x2842d881e501ba 0xa5c05e80fb007a))) (q (q (w 0x1004136806b010e 0xf340bf8013034a 0x1dc098403d8db6 0xbe41938323021e) (w 0x1ae200817f0522 0x2f4384808f01f5 0xbe4148832700d6 0x5fc1e6803d0e7a)) (q (w 0x1e9c01284010db6 0x32a01ec01d00ba 0x16c42db86c70b2e 0x4c02488e90092) (w 0xacc154408f8f12 0xaac20782d08143 0x32e20082b3083e 0x174012804f0079)))))) (q (q (q (q (q (w 0xc9c03b80da809f 0x14dc20081db02e2 0x2a3c17c828b0506 0x13c1b5855d0a16) (w 0xf4070808f0e7a 0x9402e87a7003a 0x105a00ec4010026 0x7cc06f402586fe)) (q (w 0x17842df82a300b2 0x129c0d2849f1622 0x5ec15d8324807b 0x17622d8284809f) (w 0x7420083090a99 0x10042f58376811f 0xf340ef40dd803a 0xfb45768073074a))) (q (q (w 0x107c20b827f081e 0x21c2538aab004a 0x37420080130e7a 0x37e0bf801d01e6) (w 0x3bc079c48d0985 0x105c1e6828907e2 0x740bf80dd0802 0x10bc17840ef811e)) (q (w 0xefa07dc401081e 0x2f5a07ec01d0802 0x1ee2087c29f09ba 0x149c1fa810f01e6) (w 0x4c60568556821f 0x1cc1fa83a50629 0x4c401283ed06ca 0x15742008417081e)))) (q (q (q (w 0x5415c8013059e 0xb2414f801d0592 0x3bc1a08417021e 0x3f400e8401011e) (w 0x3ce58380f281df 0x100404780ef083d 0x14a41f9804c811f 0x17ac06e80fb02e2)) (q (w 0x7417c847908f6 0x3cc292404d8802 0x74200854c81bb 0x3ce360808681df) (w 0xd0402680ef059e 0x7404782910516 0x21c5e3803c809b 0x4c2ae87610d6e))) (q (q (w 0x1342008532811f 0xb3c2f582c9011e 0xb6400e80ef0572 0x23e17d807f05f2) (w 0x7407782c901be 0x37c079834081bf 0x3bc16482cf0bd6 0xfc421c40df803a)) (q (w 0x8ac0398097079a 0x103c23c817f09be 0x244204bc40108f6 0xd040568281038a) (w 0x21c0d78241012e 0xb3c2ae85eb009a 0x4c07782b90592 0x7600e80df011e))))) (q (q (q (q (w 0x4a026c06515d9 0xf4423b406582aa 0x25e1638394811f 0x12bc1f48a751029) (w 0x295414e88ca81bf 0x3ee3c087a681df 0x18ec39e865309c9 0x129c5608a23073a)) (q (w 0x21c00e83d101de 0x8407d40ef8026 0x3bc560863b0ca6 0x3be00e8013010e) (w 0xf3c2a240fb840a 0x18ec329813481fb 0x3ec07e87a7102a 0x3be009801d01de))) (q (q (w 0x21c1e887c70631 0xadc12140fb8026 0x7d434940fd85e6 0x2b04511863f0b9e) (w 0x21c077801301f6 0x146c264842281f7 0x18ec32987c70aba 0x3ec09983cf1582)) (q (w 0x8b207dc013010e 0xa640c5410f84a2 0x1cf2099c3d10263 0x125400981331442) (w 0xf4416480930f72 0x5dc17d413381f6 0x74209ac3210652 0xc8a09dc2470b02)))) (q (q (q (w 0x1e9a0a8c2fb02d6 0x73c57181318262 0x4cc1638093021e 0x4c20abc01301f6) (w 0x3ec099815701be 0x16a098c013003a 0x7b42bc820d0346 0xe6c17980a1077a)) (q (w 0x2254275855d0996 0x194c2eb8aa70846 0x18ec2e185b90ce6 0x8dc40a80df0c7e) (w 0xf3c3b086db0f4e 0x7400981a50262 0x28609980fb01de 0x6620c85490031))) (q (q (w 0x37e010808f17d9 0x15da077c22f0f4d 0x7bc006805b139a 0x25412681a30976) (w 0x2714107820b06de 0x16fc3e6856f0f8a 0x1f8424f85c50b96 0x3625381af0dba)) (q (w 0x21c04780df06e2 0x2f1202dc0130142 0x1b744b1839d0b66 0x146c26484a717de) (w 0x3bc1e7805b0aba 0x6bc00e808f01be 0x15fa02dc013010e 0x107c0e0840307c2))))))) (q (q (q (w 0xf435582d905ba 0x16402985e11622 0x127c2df820f00aa 0x27944eb85c5047e) (w 0x1f142b7824d0396 0x129c0d7890d0b96 0x37e1798704812b 0xb6420b84c9022d)) (q (w 0x37c2ae8241007a 0x16fc029820b03da 0x6bc00e849f0ca6 0x1adc3b0808700b6) (w 0x3be00984a707a2 0x741f484570025 0x16c04380ef0f4e 0x16ac09c855a81df))) (q (q (w 0x1aac03c81d5027e 0x9340188095007a 0x17142e589b30ade 0x9040f881f303de) (w 0x7b406f855d05ee 0x14c107820b00aa 0x127c58885bf00b2 0x6bc050801d094e)) (w 0xf3c043805b0026 0x3d81de 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2150098839976533167854894152990724),(1,1139513522344108076),(2,102815276302364),(3,729655715925123169),(4,1327236),(6,41874333077324759703900577016075100188),(7,162730271219717),(8,163418362088262686699541340166),(9,1867876),(10,16711581748),(12,463044889358518253313327898669),(13,10268876828),(14,15301853280),(15,381132369625915441014640164828818111004676),(16,2039961),(17,63144577096415981166736575117937287174),(18,1153050709974827110),(19,1387138925356851205),(21,77380587368127909728788525),(25,2576175535504918568285704798019590),(26,84628386437720248095547414),(27,9482747978851349479526),(28,6715348961458999623708),(29,9445732883617782431840),(30,1139536062130929709),(31,196821105041443),(38,74962034739098205710286876),(39,9445588746431956877340),(40,1139439845802975253),(45,1026919679543058460),(46,855784546393858092),(47,846779542739353644),(48,79724055724060),(49,77524495597596),(50,15302295677),(51,1121522214451314790),(52,1031424931727171628),(53,623977094797596014388003053597),(56,16978903068),(57,11678236816),(58,12819325072),(59,11879571501),(61,136901345615968),(62,7748752072079031939687408298532895),(64,572008833682432038),(65,63140865363456568005562467724627689478),(66,139103590342837),(67,1474612),(68,63140865323836139518883885057973469188),(69,3501383071578177821898116451357112008846884893),(70,1712269),(71,16979574812),(72,8117540284861418512532),(73,1153024870982262910),(75,12147957788),(76,238047958835245),(77,2576175532481312576006844515188742),(79,76166901883145720466481177),(80,125352782127149),(82,2576175533993244645301422565564422),(85,104466155388972),(89,51513588593332880287263596794110713862),(90,77378041577810505969221677),(91,765085331252202489264002539526),(93,8117414157132474056725),(95,69827377815597),(96,10000310300),(97,12147925020),(98,12550840364),(101,7010605020654206713885),(103,1414200105942573098),(107,943336304275799428849163501574),(109,10604445847),(110,9445872507851957043245),(115,849265253923608347957142986758),(116,1711436586065600589),(118,3579082699059235029000),(119,1117018063994077229),(120,93466944552988),(121,98959066636313),(122,84633957376949606028615688),(123,140754468823084),(124,16644907111),(126,6899911046512578977820),(128,57429880105955486069669984),(129,7969817686545534066790),(130,1044943977416269926),(131,140749770309727),(132,12819292304),(133,12483518493),(134,1121465582890614812),(135,100067705274396),(140,68725987049517),(141,51510160866112281633736428779493965828),(142,842274297670320254),(143,88521089064988),(144,1153022120592130144),(145,83571205996568),(146,8376937255718023323865445906661410),(147,846777347407552540),(148,8117414157133414563868),(149,8117414157133414498332),(150,55531847131161),(151,8117414157133011845148),(154,9445579743636118028316),(155,1860088912900251715),(157,65803073593366065272345363564579569668),(158,14094726672420039966751),(160,1396168114978594847),(161,520012607146907795535795204960823692959750),(162,4828231129331729319769971677685400498377654276),(163,14648101939498054819846),(165,104466155389079),(166,12101528030949209743368),(167,1153058406085787676),(168,77378189259857734247890972),(169,56831149712627457294198938214853001244),(170,12080619621),(174,12147064856),(175,10330573013989153996817),(177,972878135094714470),(179,139100503080984),(180,8707921657567206424678),(181,10805829660),(182,824250551634100326),(184,11678261344),(185,41210530395624396005728637539360014372),(186,10805780508),(187,10805714972),(188,3416373),(189,10805313564),(190,563017027187785773),(191,10805780576),(192,130307900375142),(193,60479649398792),(195,1720444882952609847),(196,79327478062417243668854350739719159961110295118741510),(198,95668720148583),(199,9445579743084818038812),(200,7010609527556194615399),(203,1860043274912636963),(205,89464237141508719080841239),(206,842273746370895916),(207,14094726672420039966767),(211,233654610305069),(213,129207985283116),(214,572025875709968429),(216,12147957804),(217,125905155678252),(219,103366240927788),(220,125906430894124),(221,125905155432492),(223,1062975415805616172),(225,130857454583910),(228,4686022490508392906802),(230,12101528030948404437000),(235,14831845404),(236,100616522457190),(238,99516003876888),(241,563000534916046884),(244,15385147543714628083718),(245,9445557221786334789676),(252,102816082649132),(253,102815814148140),(254,71335294376406648867307564),(255,129205167022124),(257,56221802890618590693474349),(258,16980025497),(259,1053944579064422445),(260,12148056108),(264,4462600586844709339169101179093020),(265,9445867941018732953628),(266,1062975418691510316),(267,8707709976289286914092),(268,572016533216993333),(269,1265564827914010656),(270,125906229305388),(272,4612172441275964211226),(273,1139511872942538900),(274,1139547060535992473),(275,127558718087212),(280,16040419431),(281,15369412761),(284,940872212699894104758149406748),(285,11879456812),(289,7010609527556261994599),(290,169328347652115),(292,19864518663),(293,1603336998117548068),(295,1071986469458370604),(297,250090486480632846443308285960),(300,125906363785364),(303,127555563987046),(304,70122383573652548253868087),(306,1724948482781577303),(311,6003843326518430653421855344631831),(317,255045269358192318780159606806),(318,842273745900716076),(322,11879563308),(323,16711630906),(324,16980476000),(326,1031424932129742981),(327,7969822202790015131801),(330,37782510927668212593303577),(333,170436516552711),(336,227057674412079),(343,2150158270166174214993048353546246),(346,12685107244),(347,12685107228),(349,12683935772),(350,100615582777446),(351,141304223744096),(352,139101979770924),(353,3800466176180335517721),(354,12685058092),(355,12685058076),(357,136346354507801),(358,17181941804),(359,16980090908),(361,139100905971756),(362,16980484140),(363,129203757367398),(368,262472306053458114634186244126),(370,16712007776),(375,16979329068),(377,12819325054),(378,15369281580),(379,169337273753653),(380,12819292286),(383,846779546565206060),(386,15906676780),(387,7047494005754975993983),(389,140754199969881),(391,130855172620390),(392,136904835899494),(409,140754468774076),(412,68723436593197),(414,1044961021389742124),(417,1855592454393888776),(419,10367534088570737917960),(420,199),(421,15637995687),(422,572025879065829412),(424,102262970425389),(426,68725986664477),(427,102813195927580),(428,31133492715769044853112836),(431,9298001263803823915036),(432,5608481266640972120088),(434,1917132),(435,136901748498596),(436,1153025969956569190),(438,1603336998922854436),(440,68726255214645),(441,130567973429475023482552332),(443,77378263064848976143188012),(446,12617996333166656675859),(448,1031432078955094125),(449,136349643186265),(450,4686022490505775341621),(451,1783450743219552262),(452,262474119626695481120495026180),(453,1765436344710070278),(454,57430913249740346625294439),(455,163424105150047194584623218694),(456,238051045859381),(457,140754468438044),(458,12617949337),(463,572013784303362103),(464,454916892235374617),(466,114912723607648),(467,16980082784),(468,26598397412078324008796180),(470,572013784034893846),(472,125905088454700),(476,17249050720),(478,1837526928123854914),(485,16711884896),(486,14563876960),(487,17249017982),(488,17249050750),(489,1117022465329389749),(490,12986944727089064575008),(492,169331569123381),(493,77379369995618929576386656),(502,131403384602726),(503,14832738400),(504,16980353120),(507,139103052759068),(510,16980353052),(511,1720444884026663003),(512,17248010336),(514,4612122917624928198726),(515,14456693229382109350876470473903882244),(517,209530558257814217989389697430213971992589434489978884),(518,1932165744700432471),(519,122606217838688),(520,1139515171947372588),(521,15237582615368918556697),(523,140753461821566),(524,14966571105),(525,14966571135),(526,1157563659343356001),(527,140752388079742),(528,140753461297249),(530,131407344418943),(531,436878303329230873),(532,1481740908160016406),(536,139103590645804),(537,8191345279406278180960),(538,9445732885817342558304),(539,10330568524683177787400),(540,9445723876418527690848),(541,202316918161453),(543,103366240075804),(544,196819762864198),(546,1396185707433091094),(549,972885281919991836),(550,17946626706652997000924643520896245766),(553,37783433332437439971098660),(556,136901345394784),(563,17249017952),(564,136355415621734),(565,1860056472005361702),(568,131407277252710),(569,846779546632380519),(571,17181941788),(573,140752388022398),(574,1121526064956604518),(575,102816485228588),(576,1044943977416245350),(577,1022608594833284245516976848983),(583,15348154978575034277926),(584,1477288986585866327),(587,195720251220004),(589,2211005498977129194745740096831494),(590,208915598630941),(592,1540287703718494295),(600,1387210952025743396),(602,1715930838434488356),(603,12147064860),(606,130307497500716),(607,139104127393836),(610,1135037413930401837),(617,1139510222467006508),(618,68916889258307179504631836),(619,855784545454309478),(621,1139547610761887788),(623,6789226074624685490272),(624,16912687228),(627,16643792985),(628,1121480428310855708),(631,574464024742509861653361123381),(633,67405731857687003958181916),(634,1135007171857055847),(636,828746454008922208),(637,140752388055166),(643,89462945869419710987354130),(644,100617461989420),(646,125907840032812),(647,572013783632511063),(652,16711606368),(653,140753461796990),(663,1139540462862295084),(666,89069904560156),(667,104465887043750),(668,66497856896837420581224476),(671,68725651406893),(678,140754468438112),(679,1058473471150161964),(681,1769972933713297474),(684,38083487868848175575072774),(686,1523770),(688,125906699329684),(689,262470491963644309505084358662),(690,14462819345579271913478),(692,1333122118241779737),(693,77379369995594190095024224),(695,3481897),(696,3547417),(698,103366643761296),(702,767542773920603402427797995524),(704,14610105065593773359110),(705,1139513522411446434),(706,1153060609472299052),(707,846776246687924268),(710,1603350193733673013),(715,3514649),(716,1058437182904361004),(717,139102986403884),(722,1720444880603570199),(724,3800425643783823343638),(726,208915598516253),(732,3547433),(734,3416365),(736,4612235516958575198220),(740,4686035995256739479588),(743,3547445),(744,103366643703852),(750,3383611),(751,3416379),(755,103366643867802),(757,16980090924),(760,129757741097004),(763,3449161),(764,3481969),(765,3514697),(767,13355991172),(768,119697676230361338300080194),(769,1414184712981143578),(770,7951650389209365051915210374381574),(772,13221798050),(773,3383639),(774,32644723813303972748902468),(781,1139541010066882604),(784,9150440845656489754726),(789,3514721),(790,10872717398),(792,100066430844982),(793,89070643478552),(794,127250806195233414371901460),(796,3416421),(797,3449189),(798,684616969261686808),(803,138549337817212),(804,262470491963644302907209203716),(805,140754199945312),(806,140754468773984),(810,4612172439626294001684),(814,314463369556517323107945578504),(815,139104127385644),(820,209468038537269),(823,16711589932),(829,3383679),(837,436899743537504276),(839,15385147560757058314265),(840,828762947690102886),(845,16710533164),(846,436878303933210649),(848,131407545745511),(850,136901815607444),(852,3726490030008443256840),(854,14966546529),(856,30240126902297),(858,15973269606),(862,29140078239764),(864,29140078272537),(866,9445872497953264287788),(869,126035128835760411086364678),(871,162730271252497),(872,123615100264523036400721926),(876,572025879065509933),(880,24696946705),(894,15238055509823473541175),(896,572024226576744495),(897,55617339944774230401097815),(900,100617461989524),(901,1139515171477332064),(910,12986944727638819971089),(912,1932153647455043592),(920,16711360608),(923,1396172513025105942),(931,1387164214124290067),(932,56630687752217),(936,1031427681110368419),(943,77380439965262071602798617),(949,1121526064956866662),(950,11474446824332237398038),(952,1153060609472299036),(953,9445872504553489227957),(956,128657692524572),(958,136354273919004),(982,12986944725439058542621),(986,208915598770235),(987,3449141),(991,24696963169),(992,169328482099220),(993,169328750534692),(994,3481957),(996,14647012050793696116740),(998,3383607),(999,3383655),(1000,29319919527920164951162950),(1003,3416445),(1004,169328750534676),(1006,169331569106994),(1010,106390084249006641569308697),(1016,250090486333058890005139849224),(1018,139104865853669),(1020,4685909891718998056985),(1024,202318663221351),(1028,15827702745755375796232),(1038,127558718529700),(1043,139104865829085),(1047,314473646274705433077383626832),(1052,140754468700341),(1054,69825901371479),(1057,16644325508),(1059,69825901404205),(1061,1387164214258737172),(1063,136349643235383),(1072,208915598639163),(1073,1711436584387452957),(1077,102816686727318),(1081,14093884496543493054526),(1084,15705350341),(1086,139102986403949),(1087,1657394489109307472),(1093,38388006895661207014055961),(1096,170428262178863),(1097,208915733127276),(1098,202317388062737),(1101,15385147566807594008612),(1110,169328750534701),(1124,20736950297),(1126,56628540252205),(1127,14966800539),(1136,11437373172956055093273),(1138,68727664902224),(1139,106398090135934631783620677),(1143,129757943210201),(1144,1477234009997623313),(1146,26598323611591230288461832),(1150,1711437685778554909),(1151,1711436584387567645),(1155,1720444885033271358),(1158,169328482099245),(1163,1396172513494884405),(1165,7969714099905477402633),(1166,208915733127260),(1167,1612358492499787831),(1169,24698019920),(1180,1661887642906042404),(1182,15385147566806989709348),(1185,59380137754649),(1189,169881459154969),(1194,4686035973816061370404),(1201,19864518681),(1203,2576128492272046993798200480104454),(1209,10403119255),(1223,208915598639149),(1227,162731278049305),(1228,140754200363191),(1233,945870819507272897992268652564),(1234,1720444884832018526),(1235,1720497661725851751),(1239,210015244214319),(1240,1720444883153936415),(1241,227057338966066),(1248,12101528031499435769864),(1249,103366375415972),(1250,195720318328867),(1255,10921796606005218754568),(1260,1860043276859138070),(1264,973113960601628158516812464134),(1272,4685909891718796730393),(1281,563017031013466192),(1282,14093884496544365551703),(1288,69827377873004),(1290,4686022494357153366096),(1294,1932095923094741014),(1297,56631627276333),(1298,163286000574572),(1300,4058747605464788688946),(1302,140754200232119),(1304,855785096552423587),(1306,1261061225534693401),(1310,139104865853484),(1313,26599578012708440167882760),(1317,136355348521004),(1318,1391668915545235481),(1320,136351656902759),(1323,217894071489092187435565219848),(1324,1720444883556589623),(1325,69827377872997),(1326,1333168855942594585),(1327,14647012061240331747334),(1332,68727664812077),(1336,14093884482798926389303),(1342,309521886043776935682948923472),(1343,495452589765877777),(1345,1657394489109307489),(1347,25502392427),(1348,202317052379183),(1349,69827377766445),(1354,19864535057),(1355,68726725287965),(1358,208915598680141),(1360,208915598680155),(1368,463918594066268185),(1369,37782916796574630708224025),(1373,83569796505624),(1381,1153060608600219836),(1382,12618144956902229598230),(1384,136347965513825),(1387,1333122118241779717),(1388,16643727385),(1391,139104932823228),(1394,31133086842360130917662728),(1395,36875853451931893033746457),(1398,16644915404),(1402,1031427680908894356),(1407,1153060609472676028),(1409,1139539363417735222),(1410,1396185707433091110),(1417,563000534916046868),(1420,1860056471669530677),(1422,238051045842952),(1425,140754468831419),(1429,169328347815956),(1433,855785096552366232),(1450,136354811256997),(1455,106389051217827165196492821),(1456,136350314733717),(1458,1117018614287212692),(1459,1396185710385913911),(1466,1585336894333091927),(1470,819724958082801718),(1476,2576128491667288958603704676777990),(1477,19864535065),(1480,465527381592430225288310881750785798045702),(1484,9297974253752878801020),(1485,9150616505835381342361),(1492,1134975279509479447),(1495,1134976933408071777),(1496,15238127531680229376025),(1497,136351589875861),(1501,140754468815036),(1502,136343133036567),(1504,32039855021072293331976208),(1507,102266795630643),(1511,1387138925356883993),(1523,162731278049318),(1524,196819494158383),(1527,8389435445),(1528,1135007168433930293),(1533,563003282755395609)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2446505 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12d4431869d0db9 0xf401084a7035e 0x4c043805b01de 0x374210403d803a) (w 0x81427040538592 0xf443d34055807a 0x1a943d34059879e 0xf416380c30726)) (q (w 0x14c00e405b80b2 0x11c420b4053807a 0x290c39f82f90a6e 0xc2c02481610f16) (w 0x1e9c36e829909fe 0x15402c805b00a6 0x69401e80a1003a 0x250c36d40538026))) (q (q (w 0x30c04b86a500ab 0x129c0d2803d058e 0x14c54b801d0026 0xf600984a7003a) (w 0xb32029c2bb031d 0x1e601e805b87a2 0xf240098ba90fe1 0x1f7204ac6dd0092)) (q (w 0x1aa400f859102f2 0x29c057878b01a2 0x8fc1e48049012a 0xf402c87630426) (w 0x8436e8013003a 0x109c03c87290f4e 0x1e9c01086dd0352 0x4c03c8729003a)))) (q (q (q (w 0x3dc1628bba803f 0x19bc3d3803d07a2 0x2fbc00fc03d003e 0xc7a03cc0870026) (w 0xa6c365405d80ba 0x25632786510f9a 0x4d411d81510509 0x30442140978576)) (q (w 0x37608f82ac8143 0x37e01e84b700f1 0x3be01e815d00f1 0x5841f480a30d15) (w 0xf403c82c5036e 0x7407780df003e 0x7e1048508803b 0xf61e08acd0f11))) (q (q (w 0x239a03cc2cf074d 0xc1a06fc7890812 0x1c2c19480770452 0xee4164817f052e) (w 0x3bc015870a81df 0x241a015c3b9052e 0x99443940ef8aca 0x45e167877081f7)) (q (w 0x19ec0c3411f8772 0xf0c24141318b8a 0x114427687890812 0x193c24281a50432) (w 0x7427586510c72 0x4ce00984a7073a 0x694253839500a9 0x4cc04382c90026))))) (q (q (q (q (w 0x4c41ec41338f4e 0x106a098c013003a 0x4c439e8291051e 0x10d415c84030aba) (w 0x48c0bf83cd0a9a 0xfc41dc808701e6 0x743d38133023e 0x4cc1dc83f11072)) (q (w 0x1324234411f8f4e 0x4c4238a5b0263 0x149a08fc11f003a 0x47c23383f7059e) (w 0xe7449c843a8267 0x4d600981a5094e 0x840ee812d0025 0x4b608f8135010e))) (q (q (w 0x4cc36087310245 0x212a099c12d023e 0x5e404682b70176 0x342d884390aba) (w 0x1b044b1817b03ae 0x841e581230266 0x4c0d280871446 0x192c08f812d08ce)) (q (w 0x3608f812d08ce 0xf2c51681330e7d 0x3408f812d08ce 0x2ee3258086801b) (w 0x47c0968467001a 0x4b600e8a8b001b 0x2ec0098bef0019 0x3608f812d08ce)))) (q (q (q (w 0x15d205dc077064d 0x304318411f83f2 0x4ce29a812e825b 0x4ba09ac0c10c8d) (w 0xbbc3d3413986be 0x55e069840682a3 0xad41d3809f0e7d 0x27e0918013001a)) (q (w 0x1cfc0c3c61b09b5 0x15c1b9418b8e7a 0x129419b836d0496 0x3240e380010116) (w 0x111458280cf1122 0x74288800d05be 0x600981a9092e 0x15e39f83f10315))) (q (q (w 0x27c2ae81370001 0x1f342ee87c50536 0x8fc2e285cb0b9e 0x3400e80571096) (w 0x609180ad0026 0x24046800509e5 0x135421c84350182 0x40eb82bb02f6)) (q (w 0x54428c83cb08ce 0x340a8869b001a 0x160098bef0003 0xb7c3da8bb10cd9) (w 0x21a02bc55d048e 0x22e0068005018a 0x165c152811101d5 0x23842e985d90bbe)))))) (q (q (q (q (q (w 0x1241e380d10cba 0x27e3c482df048e 0x15a062c5d11085 0x19bc0ae873d0116) (w 0x742518005010e 0x60098001001a 0x400f8005010d 0x6c40324001801a)) (q (w 0x840068151001a 0x268c2b140018002 0x18c062400582be 0x8441424057825e) (w 0x173c31a40658576 0x128c28b86790ce6 0x22e00e85050026 0x16ac1c58043139d))) (q (q (w 0x33e27086dc818b 0x22540238b1d0cb5 0x287209bc0130002 0x3bc2b1868501aa) (w 0xf942668553026e 0xe7453e8a1507be 0x102428284a30e02 0x5740438013047e)) (q (w 0x33c0068001003a 0x1cf401086c881ab 0x3bc1e180d481df 0x843c440d58002) (w 0x1a2206ac0d50da6 0x35606a86b70042 0xff400682bb0b35 0x107206ac0d5026f)))) (q (q (q (w 0x400e80530042 0xf74099415f801a 0x102438183c314fa 0x128c00e8505001a) (w 0x4ce000839d0026 0x5dc189816d0501 0xaec369813302d6 0x1b6c149800d029e)) (q (w 0x28c32a83608267 0x57404381a90266 0x1b7400984a3001a 0x4ce09b80d502be) (w 0x3520b6c4090391 0x281436940d582be 0x4c2c686370cf6 0x57404380010a0a))) (q (q (w 0x1b7400e84cf001a 0x35609b813301aa 0x15f408d89c504dd 0x19cc2e985b10c76) (w 0x145c44d80a7015e 0x4c0d484a30116 0x74282823f0e02 0x181424b85528117)) (q (w 0x17142e5867b0f8a 0x29e000801d0026 0x22c44d85b10491 0x22e00984a30352) (w 0xa6a099c00d0a71 0x14142e280a70f9a 0x9c40cd40a7803a 0x174c2d8857d0236))))) (q (q (q (q (w 0x141411f87010d96 0x1d1c0138001003a 0xc4354411b8026 0x29c08d802f005a) (w 0x1c0404583df07ca 0x22540d48505047e 0x7400984a3012a 0xcc00e402d8002)) (q (w 0x1ca017c0130002 0x4cc0b58177023e 0xe4096802f07ba 0xdc42ae802d0d2e) (w 0x35400682bb0026 0x7e406e8216805b 0x5dc142807500e6 0x11fa017c2bb02d6))) (q (q (w 0xc606182bb0b0e 0xaec016843f010d 0x254400402d801a 0x7400080d50946) (w 0xe7c2ae40338026 0xcc043810f0062 0x3400e8013005a 0xb643fc878a805b)) (q (w 0x4e43bc81ff0156 0x3415d8001003a 0x342e881348063 0x1254226878a8067) (w 0xcc0188159005e 0x1aec15d80130aba 0x19bc00a823f0002 0xc639f800d0f4e)))) (q (q (q (w 0x1cfc01889f10f15 0x354016801d0002 0x4d40fd8216805b 0xd7c017812f00ca) (w 0x7c0aa402f8576 0xc60168013001a 0xd6a017c2ed005d 0x16dc58c85fb0892)) (q (w 0x258c009801d0b5e 0x41e48049073a 0xbc14380130352 0x1e9c00a80d5092a) (w 0x340168031003e 0x250c000402f87ba 0x5401781a901aa 0xb4018801f0f4e))) (q (q (w 0x18ba017c013001a 0x740098b75163a 0xbc024878b0002 0x1e9c006801f002a) (w 0x4dc01880d5005a 0xbe51e852e805b 0x1bf41e480490685 0x61c39e403189de)) (q (w 0xe61fe8ade8067 0xf2430640658576 0xcbc195832d0002 0x128c00980210d9a) (w 0xb43b080650ec6 0x1b3a016c00d0026 0x1962b1840b038e 0xb435b80a50f11))))))) (q (q (q (q (q (q (w 0x340ae866f0002 0x7fc5764075803a 0x157416c82a90582 0x1e9c3c489f10ff2) (w 0x74162800100ea 0x34337873d02ba 0x22e5ba86d280eb 0x447e83910cf1)) (q (w 0x256009801d005a 0xb041ee865f0a5d 0xba052c00d0bd6 0x248c127402f801a) (w 0xbc2fc88270a42 0x16140528b750c52 0x2543d385eb073a 0x1e24000800d003a))) (q (q (w 0x1e22017c075010e 0x144416f867b10e6 0xbc17b855d0b8a 0x21c00e80010026) (w 0x104c3c5402f80ea 0x1b74056884b0b8a 0x8401680010026 0x154416640a5803a)) (q (w 0x292055c00d014f 0x3404a802f014e 0x136a017c075010e 0xd9400684bf07f2) (w 0xca04ac55101ee 0x1cf400685510d8a 0x1d4043802f17e2 0xbb4208402f8026)))) (q (q (q (w 0x622019c00d0bd6 0x67c4d887ad092e 0x19ec31587c50086 0x172c12082530bba) (w 0xbdc2ae85c50b9a 0xb405681610352 0x4006801f010e 0xcc0178013003a)) (q (w 0x222c3d38789078a 0x21c0d4802d0002 0x4c006801d003e 0x72019c6b7005e) (w 0x41e1802d016e 0x40988a048087 0x1d63c4801d0a22 0x1a143158b5f16e9))) (q (q (w 0xf0c021825b00ea 0x157412087890812 0x1adc01986db04fa 0x21c0d4802d0002) (w 0x3400e802f003e 0xe8400040438026 0xbc00f8087005a 0x22a03ac013001a)) (q (w 0x128c1f4889b0c4a 0xb40008075019e 0x3400f80870352 0xbc02180210026) (w 0x340218095003a 0x4445801c8087 0x22e00981a9005a 0x19dc305862b01bd))))) (q (q (q (q (w 0xfa447e84530cda 0x6a401680010a0a 0x74017801f010e 0xb60218013001a) (w 0x1444120816d0f11 0x7c04380030aba 0x7400680010026 0x401986da8003)) (q (w 0x10c017802d0f4e 0x4c1a680ce8003 0x21c0d48075003a 0x4c006802f003e) (w 0x600080ab0086 0x19bc00a808b0ec5 0x1d8401086cd001a 0x43b080950002))) (q (q (w 0xe2238001801a 0x32a006c1b90001 0x1584000401385e6 0x2200ec0c3058e) (w 0x200fc5f1042a 0x2016c1b7043a 0xe04559402f96ca 0x2bd4421839d067e)) (q (w 0xce00080e10706 0x1f5c2cb80f5131d 0x6dc52e85b10b6e 0xec2021c0490e7a) (w 0x1d60008bb3036a 0x1b8427184cd1721 0xa843eb85f90b5a 0x163c2c885950c16)))) (q (q (q (w 0x1241e380d1086e 0x28c03a87890956 0x1cf400e86b70086 0xacc04f855c8087) (w 0x7439e85050086 0x1a2c05180328087 0x81a019c3e902c2 0xb5c35a819307da)) (q (w 0x2ecc52b81b5038a 0xb401780758146 0x1243c48247078e 0xcc5de80130aba) (w 0x512009c0010e7a 0xeec039861500fe 0xda40058403081e 0x9a41848009083e))) (q (q (w 0x10045de82b30aba 0x64a005c3c70092 0x21e4103846108e2 0xc24012841706d2) (w 0xacc16282690016 0x1cf45aa80010802 0xf1c03a80010f12 0x2fec5de80490f12)) (q (w 0xb14159855d048e 0x1cf400e80430026 0x2e3d38001010e 0x14e446780910865) (w 0x6c15d81d70252 0x2009c17f079a 0xbd4000401f803e 0x5a41a582d6805b)))))) (q (q (q (q (q (w 0x4231845f10f2 0xce1198000805f 0x2e043800b0db6 0x18408484d70011) (w 0x4a4097897300c6 0x3aa021c2bb02f6 0x154c08a80c50b4a 0x12741f58499000a)) (q (w 0x164d788610f6a 0x1664030c425061d 0x1d6147828480c7 0x203fc4630001) (w 0x1174000408b88be 0x25619f80008123 0x204fc33b0001 0x12f400040a58972))) (q (q (w 0x2de0da80008157 0x2062c1bd0001 0x12cc00040cb88c2 0x3463fa8000819f) (w 0x206ac7510001 0xcf400040dd8a1a 0x3ae43c800081bf 0x207ac81d0001)) (q (w 0x2e6c00040f796aa 0x4562a780008213 0x208dc8ef0001 0xc44000406780ce) (w 0x4a623e8000823f 0x492096c28d0001 0xf4c00041258006 0x4ce56580008263)))) (q (q (q (w 0x209ac75f0001 0xccc00041378ee6 0x51621880008273 0x20aac76b0001) (w 0x89c000415f8366 0x5b6182800082d7 0x20bbc5f10001 0x292c0004187844a)) (q (w 0x62e0dd80008313 0x20c7c1bf0001 0x964000406980d2 0xe00183888327) (w 0x2042c0850001 0x6ac000419b842a 0x632680008347 0x1a445d980f70e11))) (q (q (w 0x2dc00441a58516 0x2f40968709016f 0x2c04381a5025b 0x25406280ca8017) (w 0x6a62cc8364834b 0x4a404f81810989 0x2dc08f866f00ce 0x5405bc11f034a)) (q (w 0x3ac065400b8016 0x5dc42140cb822a 0xb7c5d841a58312 0xc57387888357) (w 0x19b40138245150e 0x157416f81ab0b8a 0x1b6c35b85050336 0x6240c2800b047e))))) (q (q (q (q (w 0x210a001c73d034a 0x1e9a0cdc1770336 0x8fc0d640038006 0x1e9c00580030e7a) (w 0x6960af80088007 0x1574069876d0889 0x5cc02b878914be 0x141448e860107ba)) (q (w 0xaec0ba801b0d6e 0x6640f080b282e7 0x17dc12a87c106b6 0x19cc3e685cf0b72) (w 0x3840b9866d0cf2 0xcc4273823f0d6e 0xe7424a849900fe 0x2ce1ce850511ca))) (q (q (w 0x19dc3158b750f11 0x6b405988fd07d2 0x210a059c00b047e 0x6544aa815f0316) (w 0xc005823f0166 0x7f408440b38e7a 0x26c00f855c82e7 0x1fc075817307ba)) (q (w 0xf3435b81890196 0x17241ee81088137 0x8fc04d819502be 0x2c11f81ad079a) (w 0x1e9c001873d0166 0x26e0c4802e8007 0x2ce48681a70b95 0x26e00580030136)))) (q (q (q (w 0x2c04d80b30059 0xa7c04b409b8e7a 0x12440440978802 0x25c5e780ad0b9a) (w 0x1e241e38bbd04a2 0xc36d86b10db6 0x145439e809b0016 0xed426940978ec2)) (q (w 0xb54169852b0012 0x58405680ec8137 0x51402483dd07fa 0x21c36d80cb82a2) (w 0x25c03f809b01db 0x3b204dc2d502ee 0x26e04b809b0412 0x152076c0cf06c9))) (q (q (w 0x6843be82cf10fa 0x25c04386db01e6 0x86a04dc0030136 0x28c061843702c2) (w 0xb243c4840904d6 0x1e22061c0490792 0x258c43e85b7081a 0xb24061819500aa)) (q (w 0xc36d873d0136 0x154068828880ab 0xb2409c40558006 0x29605280ec8137) (w 0x2bfa061c2bf0001 0x164076c2c90266 0x25c02a80870f4e 0x45e07981168213)))))))) (q (q (q (q (q (q (q (w 0x4241288059059a 0x25c02a87a70db6 0x76403140558ec2 0x6a2031c00900d2) (w 0x1a606e81d902be 0x2a1c55081990249 0x7c2ae82410f86 0x17d42e787d701d2)) (q (w 0xcc41ad85f30bfa 0x1240d2839d00fe 0x25e28281770792 0x4261228895071d) (w 0x173204bc189012d 0x28c3ec80630e42 0xcc40bb81d70086 0x19cc002404380fe))) (q (q (w 0x16442d8867f0f6e 0x10c05681e90fb2 0x25c35b801f0aba 0x9b402487a70016) (w 0x5dc0d286db00aa 0x160c486db15b2 0x142558a25132d 0x1600587a70db6)) (q (w 0x7e1fe82cf0a55 0x1af2021c5150195 0x214043804300a2 0x1602a800502ce) (w 0x12021c0a50261 0x1a400440058ec2 0x1a60b6806382ee 0x18a042c0ab06c9)))) (q (q (q (w 0x3c2031c0550312 0x5e410588ad03da 0x25e25585b10b7a 0x68412880f3132e) (w 0x2c3d386db00c6 0x21a031c761000a 0x10e02a80630086 0x9441e8811700b5)) (q (w 0x1403181670086 0x57c304400580aa 0x982021c12902aa 0x62c0334055823e) (w 0x17fc2404063812a 0x18c08f82b50ba2 0x4f408484b080c7 0x19ec2e785f9033e))) (q (q (w 0x19d434b872f0bba 0x1ed402a866d0cf2 0x157424a811f05ca 0xc202ac015178e) (w 0xb9402a873f05be 0x2dc00a8043023e 0x14031855d0a22 0x47c12f81288063)) (q (w 0x97c0334043800a 0x60408f84c5013e 0x1408f80310086 0xd2408280f48063) (w 0x1561e7804389fa 0xc6002811f0062 0x70c01b848d0235 0xa4c4cc83490a06))))) (q (q (q (q (w 0x57c3194037823e 0x4a401480370062 0x6544aa800502aa 0x54364823f0252) (w 0x2dc01b80310dba 0x5f40b64029800a 0x8fc36e85050052 0x5401b80310d92)) (q (w 0xdc02a8005016e 0x10a014c005023e 0x1408f80370aa2 0x1d8400140058052) (w 0x107447e80528007 0x18ac1f48b748053 0xa420e867700a6 0x1e9c00180050f12))) (q (q (w 0x16641a480608053 0x210c03781d902be 0xf340bf8103057a 0xa600280030052) (w 0x170404e81130021 0x90425582210caa 0xb6417681850aba 0x5fc08186211086)) (q (w 0xa40d08a8b079a 0x1d843d3800b0a0a 0x1407082910d6e 0xad41bb40038006) (w 0xba008c40105e6 0xc0c48177034a 0x2c059873c8053 0xbe01487a70ec2)))) (q (q (q (w 0xf6a005c7610015 0x103c1b2807307de 0xbcc012841f06d2 0x141e6840102fe) (w 0x1ad2018c02f0006 0x103c1d2807307da 0xb5c21a843915da 0x2f9c28e81c507ba)) (q (w 0x172c3db856f0ce6 0x1574255890d0a16 0x10040bf87a70e7a 0x2c00283cd0052) (w 0x2e001802f0062 0xa9c152821f070d 0x10b43e4811102b6 0x66405485dd0e3a))) (q (q (w 0x2c4c3368625002e 0xfa447f81e903c6 0x188200bc50b0482 0x6240bb40298522) (w 0xc17c80050052 0x640a5402f8016 0xa4408e886b01b2 0x29a200cc2f9000a)) (q (w 0xbc00c855d0a16 0x663d380030016 0xbe002829100e9 0x112c017812d00d5) (w 0x5fc012832701d6 0xbe400c83cd0802 0x2c00180050522 0x68c04281768007)))))) (q (q (q (q (q (w 0xc16a819a8017 0xb7c07d87888033 0x1cf400c855d0a22 0x16c0a2828907ba) (w 0x66034800305aa 0x5a2012c3b90001 0x1b405a402f819e 0xf4423d84190292)) (q (w 0xc00c80050522 0x124c101830e8063 0x1f42838be6806f 0x19ec2dc862b06fa) (w 0x196c32c87cd0c16 0x6841e184090c9e 0x173c1578b2a8087 0x3ec34381c707c2))) (q (q (w 0x144416f8a710102 0x26431740538812 0xae429583dd16ea 0x133425680530aba) (w 0x1e2402187bf09d6 0x1d8435b80d1003e 0x21c1ce80190e7a 0xf4429140438006)) (q (w 0x3441a4802f104e 0x12017c0030086 0x92021c003030e 0xbe0018043005e) (w 0xa429583ab02c5 0x34400282ed0572 0x39a021c003005e 0x31c01e40538786)))) (q (q (q (w 0xc3401481630506 0x1414885230a56 0x1e24068801f00a6 0x1adc3b08003005e) (w 0xb645188036803f 0x20bc07d807f0992 0x7c1ee83af104e 0xa44021855d0a22)) (q (w 0x1e241e180050812 0x641a480d1073a 0xbc0188003005e 0x8400180d10512) (w 0x2e41114003800a 0x191a002c297018a 0x4200cc263018a 0x2e6400c401182e2))) (q (q (w 0x3b200cc29701aa 0x364080401f8772 0x270a014c2850216 0xab2017c2c701ee) (w 0x22018c6ad0462 0xe342f3400b8016 0x13a01bc003056e 0xf620082f903d6)) (q (w 0x13fa021ca590005 0xc5c23d404f879e 0x31c201886b0322 0x18942ae80350fca) (w 0xfa43478b130b22 0xd600182f9015a 0xc17c82b50485 0x4415a82fe80a7))))) (q (q (q (q (w 0x137c0ce80288023 0x5fc14882f900d6 0x10640b780ba8053 0x12ac501405588f6) (w 0x18e568800280c3 0x1eb443f8a890935 0x19ec31585f907fe 0x17342e580cd008a)) (q (w 0x1f041d488f50b8a 0x8fc0b080ad0792 0x116001839d099e 0x1efa033c15f0115) (w 0x1a63288003099e 0x17201bc2f9006d 0x1760ba82910576 0xa035c0fd0005))) (q (q (w 0x27043c4406d94a2 0xe741c180490bf6 0x952037c0030db6 0x2a7454382450106) (w 0x1bc33b85cd00e7 0x1adc01b855d0482 0x1b6c1c182950ec2 0x18c3d3806d073a)) (q (w 0x3445914037810e 0x1b04047406f87a2 0x18c36d803700b6 0xb408a4037810e) (w 0xaec0ba801b009a 0x2e0c2800a805b 0xc16d84d11451 0x1040058156809b)))) (q (q (q (w 0x1341ce89c111e2 0x73c11f85a9068a 0x2a741ac400b8006 0x1f5c23687c1001e) (w 0x17d43e785cf0b72 0x34c00585f30bfa 0xd140e785a9080a 0xb2005c3c30006)) (q (w 0x1cf4466800301f2 0x1ac1a8400f8006 0x3c17c829100ba 0x139c00b400f8f4e) (w 0x2a54544813f0ab2 0x16c43288737122e 0x1adc0e781e90ba6 0xc3d3839d0ec2))) (q (q (w 0x14c2ae402d801e 0x139c1488119002e 0x3c1f4802d0e7a 0x1e9c1ce87610d6e) (w 0x3e01b808700c6 0x11c2d7819702ad 0x1345f385a90082 0x68412081cf15ca)) (q (w 0x152016c003068a 0xb439e82f90522 0x1bc2ae87890786 0xdc00783d100b6) (w 0x1adc3b08087073a 0x19ec4d3400f80c6 0x224c1cb866d0866 0x133c28284ab00c2))))))) (q (q (q (q (q (q (w 0x16b417040378006 0x22020c49d150e 0x2e22004c0df01ba 0x11e53f844117d2) (w 0x15aa029c3310121 0x6e1e6801b03ae 0x19cc4d281410081 0x17143db87cd0cf6)) (q (w 0x29340018505179e 0x8e202ac003179e 0x2bb424381150cd2 0x75c3b080570aba) (w 0x5ac05040098012 0x1e241e3850f0012 0x5ec07c86db0576 0x2fc00140098006))) (q (q (w 0xf1c023814c80af 0x19fc2988789068a 0x240f486430bea 0x1b6c02487610d6e) (w 0x15c00184cf0a0a 0x1e2004c087001e 0x243d382ef0d82 0x26043800f0db6)) (q (w 0xf340eb80370025 0x4e03c87a702fe 0x14c41a280d70081 0x190c33f82e7123e) (w 0x14140e781e9070a 0x1d8435b82ef0f4e 0x133c009873d01c2 0x21c39e88cd0006)))) (q (q (q (w 0x4e001800f0012 0x63c02580671085 0x284201bc4f90312 0xdc5b08067092a) (w 0x133c14882ef0f4e 0x1e9a01bc00301f2 0x4c01b802500ae 0x25a004c00f0012)) (q (w 0xf43d389970342 0x14c0e6401380f2 0x17ec00180490f12 0x442ae87d90b9a) (w 0x4c05686c10312 0x21c36d806d01f2 0x46001800f0012 0xa009c17f0035))) (q (q (w 0x246c0f3401b919a 0x172c3e6856f0e6e 0x4540ca82550b8a 0x19c5b0809101d6) (w 0xf340c481cf01f2 0xc39e823f02fe 0x9400d873c804b 0x960088087001e)) (q (w 0x9406180290025 0x3c00484010022 0xfc1ff86488013 0xc26787cf0cf6) (w 0x188c1ea8064801f 0x38c007858f0b5e 0x11aa007c0c9015e 0x23d42e2816512ce))))) (q (q (q (q (w 0xeb4173800f0f82 0x1240e783850e02 0x8fc50184990952 0x5428284cf16fa) (w 0x1a9c3ac839d0012 0x3e00183c9107a 0x12a433a85f91505 0x46001850501d2)) (q (w 0x2ebc41e800f0da5 0x2eba007c00300e2 0x1b4c1e48295014e 0x54007883d073a) (w 0xe2007c0030012 0x1f5c0118baf059e 0x1d64353806902f2 0x2400a883d0da6))) (q (q (w 0x112009c003001e 0x20f436987590d4e 0x545be800f0026 0xef2007c0030012) (w 0x1f645508a870da2 0x9623980028027 0xef40b286d111e9 0xffc4d789b11782)) (q (w 0x133c3e7867b007e 0xc12086a70eb2 0x1f0c0cc80128053 0x126401485c50cda) (w 0x12401282871406 0x1a9c1e482950576 0xe7400886d30eb2 0x133c5d78505107a)))) (q (q (q (w 0x3c1498015014e 0x2caa007c0030012 0x1f5c0118baf00a2 0x1d64353806902f2) (w 0x54007883d0da6 0x233a007c0030012 0x4bc09580c106ae 0x75c21a8439011a)) (q (w 0x152008c17b0576 0x50a009c1350eb2 0x19fc28789c10732 0xf1c2d885f50ca2) (w 0x1a5c397873503d2 0x13d400180490026 0x4428c82ef002a 0x2400784670796))) (q (q (w 0x2aec48f40138006 0x1a2407781e90c86 0x4400981230d9a 0x119c00a85190796) (w 0x15c0018009001e 0x4e27a80028023 0x2011c0090a32 0x3c008802308ce)) (q (w 0x2ebc00140018012 0x240108000801f 0x2a8454e80888003 0x13ea008c255048a) (w 0x8e179851b0062 0x1f342dc86cf0275 0x4452f866d0cf2 0x8fc0138255048a)))))) (q (q (q (q (q (w 0x73c4648003039e 0xf3c01140118006 0x8e00180090002 0x1d243ac86a70021) (w 0x1f5c03940118006 0x27042fe85f50b9e 0x4434b872f0e6a 0xc1ce83c90092)) (q (w 0x1a24366800a8023 0x2f1c00886c90da6 0x13a400a8023050e 0x241e782bb029e) (w 0x13a402d84f50002 0x400483cf029e 0x4086400b8006 0x1b22005c00b0012))) (q (q (w 0x12ac0d0801b1286 0x5400580210023 0xce414340258012 0x4012829300d6) (w 0x9600480150016 0x2400083cf08ed 0x1b74161878a804f 0x2c0048015004e)) (q (w 0x240108003004a 0x17ec2208152804b 0x16dc30587cf127a 0xf1c4cb85af0b62) (w 0x1cbc39a86c9068a 0x5425581a10036 0x1dc59940278006 0x414982f909be)))) (q (q (q (w 0x94398817b0016 0x9c27a40298012 0x9403c87310052 0x2e00180090016) (w 0x5a012c2b50045 0x28d434486d30786 0x19e44d98571073a 0x2f1c47f850b0cda)) (q (w 0x2c0088025050e 0x240108009002a 0x2c01a80148023 0xf3c0088a2d0782) (w 0x1f4200bc0090002 0x1b4c1ce8345020e 0xf0400583e9002e 0x41e78011145a))) (q (q (w 0x2401080030012 0xa1c15c80228023 0x1b241ce83c3005a 0x1b0436686890da6) (w 0x400a84f500b6 0xc008800b0012 0x28d200bc0090042 0x1e2c1ce8049068e)) (q (w 0x59a011c0030dba 0x54011805b0d3a 0x28b41e080110016 0x2400083cf002e) (w 0x2f3a008c0090042 0xc36987351296 0xec1cb814c802f 0x23d42e681590bf6))))) (q (q (q (q (w 0x13ec1438bc70fb2 0x5c1e38049015a 0x2c0088731079e 0xc00480150002) (w 0x415a805e8047 0x100c01140258022 0x171430584a10796 0xf1c01282870fb2)) (q (w 0x1cc400b80ad0d82 0x2400a800b0022 0x177c30140238006 0x55c07f848f04f6) (w 0x9e001838b0b02 0x9c54a81e90b61 0x2c4054819913c2 0x73c3e087c3028e))) (q (q (w 0xc1a2823f009a 0x1f2452f8ad6804f 0x2a5406984430b02 0x15bc247873708da) (w 0x172c0bc87cd0f9e 0x9414380270b8a 0x1a24364801b039e 0x5c1a280230d9a)) (q (w 0x44398800b002a 0x16a00bc0030012 0x5c09184f50d82 0x1cc40058001002a) (w 0x146400180090022 0x1e22000c0090022 0x7400040099562 0xd9c5c586da8017)))) (q (q (q (w 0xb7c32d855d0b72 0x425586d909c6 0x4600181cf099e 0x44337800902b9) (w 0x2600181cf0002 0x16e448f85691575 0x138c327865b0f9e 0x240ca82090956)) (q (w 0x2600184cf0002 0x2439e80bf0cdd 0x32004c0030002 0x2414b8011817e) (w 0x10a004c0030002 0x7c3d340158cf6 0x6e0248182802f 0x7600181cf0dba))) (q (q (w 0x73c267801b0db5 0x160c2ae401b8006 0x1efc327867b0086 0xb2400d829901aa) (w 0xc2678001003a 0xacc1d380128037 0x16bc3e68b670aba 0x73c00d81231716)) (q (w 0x6e00180090002 0xb2441c81331605 0x1cf439f8551003b 0x6e00480010036) (w 0x193a00fc551001d 0xacc3df855d002a 0x133c3d3801900f6 0x1a00ac0030002))))))))) (q (q (q (q (w 0xb24002802b01aa 0x6c00081b1052e 0x5439f40078006 0x1e004801b000e) (w 0xa004c0330001 0x4337815d0596 0x2c1f4839d0a7e 0x16404d8012802b)) (q (w 0x4e0038001002a 0x422c884f0005 0x2009c0070026 0x1c39e83cf003a) (w 0x1cfc5fd8458802b 0x43c364866f002a 0x1c00080130e7a 0x2f407b8268800f))) (q (q (w 0x840038001052e 0x3543164007800e 0xa5c3c582c9000a 0x2fec00640058002) (w 0x2c00080070516 0x18a005c0030c7a 0x3a009c00b003e 0x2c0098999026e)) (q (w 0x2e000800700c6 0x1c00082c7024d 0x4019800a801f 0x39405181928017) (w 0x1243c489d90b1e 0xbc36d83c902c2 0xa2c17c8283018e 0xc003800b0002)))) (q (q (q (w 0xa2c1aa800c8027 0x4c1e78093058e 0x5600080070016 0x1243c584290299) (w 0xf0400a86dd073a 0xf3c0278a2d026e 0xbe414180c70026 0x1c00580010516)) (q (w 0xd5400740138006 0x1c145800d0026 0x2c02c800d8002 0x1a84248807e801f) (w 0x3c20b8235031a 0x141e189d90be6 0xa0c0638013001a 0xa2c00582f90a6e))) (q (q (w 0x160018001000e 0x1c000828b0021 0x48406d40038006 0xa2c17c82830802) (w 0xc00280070002 0x146400b40038012 0xc0028001000e 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h24 h28 h30 h36 h52 h56 h58 h59 h60 h64 h73 h96 h100 h105 h107 h109
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u84 := (R u20 Z970 20)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2446505 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1064,(R Z2379 u109 109),Z3665⟩,⟨(R u7 Z335 7),(R (R Z1389 u89 89) u123 123),(R (R (R Z2696 u84 84) u100 100) u120 120),Z3883⟩,⟨Z605,Z1592,(R (R Z3101 u122 122) u123 123),Z4001⟩,⟨(R u96 Z804 96),(R u101 Z1940 101),Z3386,Z4131⟩⟩,⟨⟨(R u65 Z65 65),(R u7 Z1145 7),Z2437,Z3756⟩,⟨(R Z410 u41 41),Z1461,Z2762,Z3918⟩,⟨Z682,(R u96 Z1654 96),Z3198,Z4027⟩,⟨(R u20 Z875 20),(R u56 (R u36 Z2030 36) 56),Z3454,(R Z4159 u60 60)⟩⟩,⟨⟨(R u36 (R u20 Z157 20) 36),(R u57 Z1242 57),(R u57 Z2499 57),Z3784⟩,⟨(R u106 Z484 106),Z1535,(R Z2801 u120 120),Z3938⟩,⟨(R u7 Z723 7),(R (R Z1761 u97 97) u100 100),(R (R Z3263 u123 123) u125 125),Z4049⟩,⟨(R Z913 u84 84),Z2223,Z3531,(R Z913 u84 84)⟩⟩,⟨⟨Z287,Z1331,(R (R Z2591 u113 113) u122 122),Z3837⟩,⟨Z546,Z1568,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3961⟩,⟨Z771,(R u101 Z1892 101),Z3323,(R Z4097 u60 60)⟩,⟨(R u20 Z973 20),Z2333,Z3593,(R u20 Z973 20)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z1076,Z2388,Z3679⟩,⟨(R Z360 u24 24),(R (R Z1393 u89 89) u123 123),(R u37 Z2710 37),Z3895⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R u96 Z1633 96),(R u57 Z3111 57),Z4010⟩,⟨(R u1 Z817 1),(R u37 (R u7 Z1971 7) 37),Z3401,(R (R Z4144 u60 60) u107 107)⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1163 71),(R Z2459 u64 64),Z3761⟩,⟨Z446,(R (R Z1495 u89 89) u125 125),(R u56 Z2767 56),(R Z3924 u107 107)⟩,⟨Z701,(R u96 Z1658 96),(R Z3208 u125 125),Z4032⟩,⟨(R u20 Z879 20),(R (R Z2060 u100 100) u120 120),Z3477,(R Z4166 u60 60)⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),(R u57 Z1250 57),Z2547,Z3791⟩,⟨Z496,(R u96 Z1539 96),Z2806,Z3943⟩,⟨(R u71 Z740 71),(R (R (R Z1813 u97 97) u100 100) u107 107),Z3296,(R Z4057 u107 107)⟩,⟨(R u20 Z921 20),(R u36 Z2241 36),Z3566,(R u20 Z921 20)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1338 u89 89) u122 122),(R (R Z2615 u52 52) u59 59),Z3866⟩,⟨(R Z570 u28 28),(R Z1577 u32 32),(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),Z3966⟩,⟨(R Z782 u32 32),(R u37 Z1907 37),Z3328,(R Z4117 u107 107)⟩,⟨(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),Z2345,Z3611,(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1105,Z2401,Z3721⟩,⟨(R u71 Z367 71),(R u96 Z1426 96),(R u101 Z2742 101),Z3902⟩,⟨Z653,(R u96 Z1638 96),(R u57 Z3118 57),Z4015⟩,⟨(R u65 Z849 65),(R u101 (R u71 Z1997 71) 101),Z3433,Z4148⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1171 71),Z2482,Z3769⟩,⟨Z457,(R (R Z1499 u89 89) u125 125),Z2772,Z3928⟩,⟨Z705,Z1712,(R (R Z3232 u59 59) u64 64),Z4039⟩,⟨Z895,(R u106 (R u105 Z2152 105) 106),Z3509,Z895⟩⟩,⟨⟨Z247,Z1288,(R (R Z2563 u52 52) u58 58),Z3827⟩,⟨Z503,Z1543,(R u56 Z2813 56),Z3950⟩,⟨(R u71 Z748 71),(R u36 Z1831 36),(R u96 Z3303 96),(R Z4062 u60 60)⟩,⟨Z932,Z2268,Z3572,Z932⟩⟩,⟨⟨(R u71 Z322 71),Z1358,Z2627,Z3875⟩,⟨Z593,(R u96 Z1582 96),(R u57 Z2927 57),Z3973⟩,⟨(R u96 Z794 96),(R u37 Z1913 37),Z3339,Z4121⟩,⟨Z1028,(R u106 Z2367 106),Z3651,Z1028⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1127,(R (R Z2430 u107 107) u109 109),Z3737⟩,⟨Z386,(R u96 Z1433 96),(R u56 Z2755 56),Z3906⟩,⟨(R Z677 u30 30),(R u96 Z1648 96),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4020⟩,⟨(R u20 Z866 20),(R u56 (R u36 Z2023 36) 56),Z3439,Z4153⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u96 Z1210 96),Z2487,Z3776⟩,⟨Z480,(R u96 Z1530 96),Z2796,(R Z3934 u60 60)⟩,⟨(R u7 Z716 7),(R Z1737 u42 42),(R (R Z3258 u123 123) u125 125),Z4044⟩,⟨Z908,(R (R Z2191 u41 41) u59 59),Z3515,Z908⟩⟩,⟨⟨Z267,(R (R Z1312 u28 28) u58 58),Z2580,Z3831⟩,⟨Z525,Z1553,Z2847,Z3955⟩,⟨Z758,(R (R u36 Z1843 36) u52 52),Z3317,(R Z4087 u107 107)⟩,⟨Z958,(R u37 Z2291 37),Z3578,Z958⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1366 u28 28) u59 59),(R (R Z2644 u113 113) u123 123),Z3879⟩,⟨Z597,(R u96 Z1586 96),Z3097,Z3978⟩,⟨Z799,(R u101 Z1935 101),Z3380,(R Z4127 u60 60)⟩,⟨Z1051,(R u106 Z2372 106),Z3656,Z1051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1070 u69 69),Z2382,Z3666⟩,⟨(R u7 Z336 7),(R (R Z1390 u89 89) u123 123),(R (R (R Z2698 u84 84) u100 100) u120 120),Z3884⟩,⟨Z609,Z1594,(R (R Z3102 u122 122) u123 123),Z4006⟩,⟨Z806,(R u101 Z1941 101),Z3388,(R Z4140 u107 107)⟩⟩,⟨⟨(R u65 Z66 65),(R u7 Z1146 7),Z2444,Z3758⟩,⟨Z440,(R Z1469 u30 30),(R u56 Z2764 56),Z3919⟩,⟨Z685,(R u96 Z1655 96),(R (R Z3205 u122 122) u125 125),Z4028⟩,⟨(R u20 Z876 20),(R u56 Z2031 56),Z3458,Z4160⟩⟩,⟨⟨(R u20 Z158 20),(R u57 Z1244 57),(R u57 Z2503 57),Z3786⟩,⟨(R u106 Z485 106),Z1536,(R Z2802 u120 120),Z3939⟩,⟨(R u7 Z725 7),Z1765,Z3291,Z4051⟩,⟨(R Z914 u84 84),(R u36 Z2228 36),Z3534,(R Z914 u84 84)⟩⟩,⟨⟨Z290,(R Z1335 u89 89),(R (R Z2592 u113 113) u122 122),Z3841⟩,⟨Z547,Z1569,(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64),Z3962⟩,⟨Z773,(R u101 Z1896 101),Z3324,Z4099⟩,⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),Z2339,Z3596,(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1098 u24 24) u30 30),Z2389,Z3716⟩,⟨(R u71 Z361 71),(R u96 Z1421 96),(R u37 Z2716 37),Z3896⟩,⟨(R (R (R Z650 u69 69) u73 73) u109 109),(R u96 Z1635 96),(R u57 Z3112 57),Z4011⟩,⟨Z833,(R u37 (R u7 Z1973 7) 37),Z3412,(R Z4145 u107 107)⟩⟩,⟨⟨Z88,(R u71 Z1165 71),(R Z2460 u64 64),Z3762⟩,⟨Z451,(R (R Z1496 u89 89) u125 125),(R u56 Z2768 56),Z3925⟩,⟨Z702,(R u37 (R u1 Z1666 1) 37),(R (R Z3209 u122 122) u125 125),Z4033⟩,⟨(R u20 Z880 20),(R u106 (R u105 Z2144 105) 106),Z3500,Z4167⟩⟩,⟨⟨Z178,(R u57 Z1251 57),Z2551,Z3792⟩,⟨Z497,(R u96 Z1540 96),(R u56 Z2807 56),Z3944⟩,⟨(R u71 Z742 71),(R (R Z1814 u97 97) u100 100),(R u96 Z3297 96),Z4058⟩,⟨(R u20 Z922 20),(R u106 Z2261 106),Z3568,(R u20 Z922 20)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1339 u89 89) u122 122),(R (R Z2616 u52 52) u59 59),Z3868⟩,⟨(R Z571 u28 28),(R Z1578 u32 32),(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64),Z3969⟩,⟨(R u96 Z787 96),(R u37 Z1908 37),Z3331,Z4118⟩,⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),Z2349,Z3613,(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1123,Z2404,Z3722⟩,⟨(R u71 Z368 71),(R u96 Z1427 96),(R (R Z2748 u113 113) u125 125),Z3903⟩,⟨Z657,(R u96 Z1642 96),(R u57 Z3124 57),Z4016⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 (R u71 Z1999 71) 101),Z3434,(R Z4150 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1172 71),Z2483,Z3773⟩,⟨(R Z462 u42 42),(R u96 Z1527 96),Z2784,Z3929⟩,⟨(R u7 Z710 7),(R u36 Z1724 36),(R (R Z3233 u59 59) u64 64),Z4040⟩,⟨Z897,(R u106 Z2156 106),Z3510,Z897⟩⟩,⟨⟨Z261,(R (R Z1309 u28 28) u30 30),(R (R Z2565 u52 52) u58 58),Z3828⟩,⟨Z509,Z1544,(R u56 Z2815 56),(R Z3952 u107 107)⟩,⟨(R u71 Z749 71),(R u36 Z1833 36),(R u96 Z3306 96),Z4063⟩,⟨Z935,(R (R Z2274 u100 100) u107 107),Z3574,Z935⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1363 u28 28) u59 59),Z2630,Z3876⟩,⟨Z594,(R u96 Z1583 96),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3974⟩,⟨Z795,Z1931,Z3341,Z4122⟩,⟨Z1032,(R u106 Z2368 106),Z3652,Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1128,(R (R Z2434 u107 107) u109 109),Z3746⟩,⟨(R u1 Z389 1),Z1436,(R u56 Z2757 56),Z3907⟩,⟨(R Z678 u30 30),(R u96 Z1651 96),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4023⟩,⟨(R u20 Z868 20),(R u56 Z2025 56),Z3445,(R Z4155 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u96 Z1222 96),(R u57 Z2490 57),Z3778⟩,⟨(R u106 Z481 106),Z1531,Z2797,Z3935⟩,⟨(R u7 Z719 7),(R u106 Z1755 106),(R (R Z3259 u123 123) u125 125),Z4045⟩,⟨Z909,(R (R Z2193 u41 41) u59 59),Z3524,Z909⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1313 u30 30) u58 58),Z2583,Z3832⟩,⟨(R (R Z541 u73 73) u107 107),Z1564,Z2850,(R Z3957 u60 60)⟩,⟨Z762,(R (R u36 Z1844 36) u52 52),Z3319,Z4089⟩,⟨Z961,(R Z2299 u41 41),Z3579,Z961⟩⟩,⟨⟨(R u71 Z332 71),(R Z1367 u59 59),(R Z2645 u123 123),Z3880⟩,⟨Z598,(R u96 Z1588 96),Z3098,Z3979⟩,⟨(R u96 Z800 96),(R u101 Z1937 101),Z3382,Z4128⟩,⟨Z1054,(R u106 Z2373 106),Z3658,Z1054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1072 u69 69),Z2383,Z3668⟩,⟨(R u7 Z338 7),(R (R Z1391 u89 89) u123 123),(R (R (R Z2699 u84 84) u100 100) u120 120),Z3885⟩,⟨(R Z621 u5 5),Z1595,(R u57 Z3106 57),Z4007⟩,⟨Z811,Z1958,Z3390,(R Z4141 u107 107)⟩⟩,⟨⟨(R u65 Z68 65),(R u7 Z1149 7),(R Z2456 u64 64),Z3759⟩,⟨Z441,(R Z1470 u30 30),(R u56 Z2765 56),Z3920⟩,⟨Z699,(R u96 Z1656 96),(R (R Z3206 u122 122) u125 125),Z4029⟩,⟨(R u20 Z877 20),Z2052,Z3469,Z4161⟩⟩,⟨⟨(R u36 Z159 36),(R u57 Z1245 57),Z2511,Z3787⟩,⟨(R u106 Z486 106),(R u96 Z1537 96),(R Z2803 u120 120),Z3941⟩,⟨(R u71 Z736 71),(R u36 Z1773 36),Z3293,Z4054⟩,⟨Z917,Z2230,Z3563,Z917⟩⟩,⟨⟨Z293,(R (R Z1336 u89 89) u122 122),(R Z2593 u122 122),Z3854⟩,⟨Z568,Z1571,(R u56 (R (R Z2882 u24 24) u52 52) 56),Z3963⟩,⟨Z776,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z3325,Z4101⟩,⟨(R (R (R u20 Z993 20) u24 24) u52 52),Z2343,Z3608,(R (R (R u20 Z993 20) u24 24) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1099 u24 24),Z2392,Z3718⟩,⟨(R u71 Z364 71),Z1423,(R u101 Z2729 101),Z3897⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),(R u96 Z1636 96),(R u57 Z3116 57),Z4012⟩,⟨(R u65 Z840 65),(R u37 (R u7 Z1974 7) 37),Z3427,(R Z4146 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1167 71),(R Z2461 u64 64),Z3763⟩,⟨Z452,(R Z1497 u125 125),(R u56 Z2769 56),Z3926⟩,⟨Z703,(R u37 (R u1 Z1672 1) 37),Z3211,Z4034⟩,⟨Z881,(R u106 (R u105 Z2145 105) 106),Z3501,Z881⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R u57 Z1253 57),Z2560,Z3823⟩,⟨Z499,(R u96 Z1541 96),(R u56 Z2808 56),Z3946⟩,⟨(R u71 Z745 71),(R u36 Z1819 36),(R u96 Z3300 96),Z4059⟩,⟨(R u20 Z924 20),(R u106 Z2262 106),Z3569,(R u20 Z924 20)⟩⟩,⟨⟨(R u71 Z320 71),Z1341,(R (R Z2618 u52 52) u59 59),Z3873⟩,⟨(R Z572 u28 28),(R u96 Z1580 96),(R u57 Z2923 57),Z3970⟩,⟨Z788,(R u37 Z1910 37),Z3333,Z4119⟩,⟨Z1023,(R Z2351 u42 42),Z3620,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1124,Z2406,Z3724⟩,⟨(R u71 Z369 71),Z1430,Z2753,Z3904⟩,⟨Z665,(R u96 Z1644 96),Z3158,Z4017⟩,⟨Z864,(R u101 (R u71 Z2000 71) 101),Z3436,Z4151⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1174 71),Z2484,Z3774⟩,⟨Z478,(R u96 Z1528 96),Z2786,Z3930⟩,⟨(R u7 Z713 7),(R u36 Z1728 36),(R (R Z3234 u59 59) u64 64),(R Z4042 u107 107)⟩,⟨Z899,(R u106 Z2161 106),Z3512,Z899⟩⟩,⟨⟨Z264,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2567 u52 52) u58 58),Z3829⟩,⟨Z512,Z1546,Z2817,Z3953⟩,⟨(R u71 Z751 71),(R (R u36 Z1839 36) u52 52),(R u96 Z3309 96),Z4064⟩,⟨Z943,(R u37 Z2278 37),Z3575,Z943⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1364 u28 28) u59 59),(R (R Z2641 u113 113) u123 123),Z3877⟩,⟨Z595,(R u96 Z1584 96),Z3095,Z3975⟩,⟨(R u96 Z796 96),(R u101 Z1932 101),Z3372,Z4123⟩,⟨(R Z1046 u5 5),Z2369,Z3653,(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1129,Z2435,Z3752⟩,⟨(R u1 Z392 1),(R u96 Z1439 96),Z2758,Z3908⟩,⟨Z679,(R u96 Z1652 96),(R (R Z3183 u30 30) u58 58),Z4024⟩,⟨Z869,(R u56 (R u36 Z2028 36) 56),Z3449,Z4156⟩⟩,⟨⟨Z141,(R (R Z1231 u84 84) u120 120),(R u57 Z2493 57),Z3780⟩,⟨(R u106 Z482 106),Z1533,Z2798,Z3936⟩,⟨(R u7 Z720 7),Z1757,(R (R Z3260 u123 123) u125 125),(R Z4047 u60 60)⟩,⟨Z910,(R (R Z2194 u41 41) u59 59),Z3528,Z910⟩⟩,⟨⟨(R Z272 u5 5),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2588 u113 113) u122 122),Z3833⟩,⟨(R (R Z543 u73 73) u107 107),Z1565,(R Z2855 u120 120),Z3958⟩,⟨Z765,(R u37 (R Z1888 u5 5) 37),Z3321,Z4091⟩,⟨(R Z964 u84 84),Z2329,Z3589,(R Z964 u84 84)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1373,(R (R Z2646 u113 113) u123 123),Z3881⟩,⟨Z599,(R u96 Z1589 96),(R (R Z3099 u122 122) u123 123),Z3999⟩,⟨(R u96 Z801 96),(R u101 Z1938 101),Z3384,Z4129⟩,⟨Z1056,(R u106 Z2374 106),Z3660,Z1056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1073 u69 69),Z2385,Z3670⟩,⟨(R u7 Z343 7),(R Z1392 u123 123),Z2700,Z3886⟩,⟨Z628,Z1605,(R u57 Z3110 57),(R Z4009 u107 107)⟩,⟨(R u1 Z814 1),(R u37 (R u7 Z1962 7) 37),Z3397,(R Z4142 u107 107)⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1161 71),(R Z2458 u64 64),Z3760⟩,⟨Z443,(R Z1472 u30 30),(R u56 Z2766 56),(R Z3923 u107 107)⟩,⟨Z700,(R u96 Z1657 96),(R (R Z3207 u122 122) u125 125),(R Z4031 u60 60)⟩,⟨(R u20 Z878 20),(R (R Z2058 u100 100) u120 120),Z3472,(R Z4165 u60 60)⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),(R u57 Z1248 57),Z2541,Z3789⟩,⟨Z493,(R u96 Z1538 96),(R Z2805 u120 120),Z3942⟩,⟨(R u71 Z739 71),Z1791,(R u96 Z3294 96),Z4055⟩,⟨(R u20 Z919 20),(R u36 Z2232 36),Z3564,(R u20 Z919 20)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1337 u89 89) u122 122),Z2594,Z3861⟩,⟨(R Z569 u28 28),Z1572,(R (R u56 (R Z2883 u24 24) 56) u64 64),Z3964⟩,⟨(R Z779 u32 32),(R u37 Z1906 37),Z3327,(R Z4116 u107 107)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z2344,Z3610,(R (R (R u20 Z994 20) u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1102 u24 24) u30 30),Z2394,Z3719⟩,⟨(R u71 Z366 71),Z1424,(R u101 Z2736 101),Z3898⟩,⟨Z652,(R u96 Z1637 96),(R u57 Z3117 57),(R Z4014 u60 60)⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z1988 71) 101),Z3432,Z4147⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1169 71),Z2465,Z3764⟩,⟨Z454,(R (R Z1498 u89 89) u125 125),Z2771,Z3927⟩,⟨Z704,(R u37 (R u1 Z1678 1) 37),Z3231,Z4036⟩,⟨Z882,(R u106 (R u105 Z2148 105) 106),Z3508,Z882⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R u57 Z1254 57),(R (R Z2562 u52 52) u58 58),Z3826⟩,⟨Z500,(R u96 Z1542 96),(R u56 Z2811 56),Z3949⟩,⟨(R u71 Z746 71),(R u36 Z1822 36),Z3302,Z4060⟩,⟨(R u20 Z926 20),(R u106 Z2265 106),Z3570,(R u20 Z926 20)⟩⟩,⟨⟨(R u71 Z321 71),Z1352,(R (R Z2619 u52 52) u59 59),Z3874⟩,⟨Z584,(R u96 Z1581 96),(R u57 Z2925 57),(R Z3972 u107 107)⟩,⟨(R u96 Z790 96),(R u37 Z1912 37),Z3335,Z4120⟩,⟨Z1025,(R u106 Z2366 106),Z3641,Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1126,Z2418,Z3733⟩,⟨(R u71 Z370 71),(R u96 Z1432 96),(R u56 Z2754 56),Z3905⟩,⟨(R Z675 u30 30),(R u96 Z1645 96),(R (R Z3179 u58 58) u64 64),Z4018⟩,⟨(R u20 Z865 20),Z2011,Z3437,Z4152⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1175 71),Z2486,Z3775⟩,⟨(R u106 Z479 106),(R u96 Z1529 96),Z2788,(R Z3933 u60 60)⟩,⟨(R u7 Z714 7),Z1731,(R (R Z3236 u59 59) u64 64),Z4043⟩,⟨Z907,(R (R u106 Z2169 106) u122 122),Z3514,Z907⟩⟩,⟨⟨Z265,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2579,Z3830⟩,⟨Z515,Z1551,Z2843,Z3954⟩,⟨Z754,(R (R u36 Z1842 36) u52 52),(R Z3311 u120 120),Z4082⟩,⟨Z954,(R u37 Z2285 37),Z3577,Z954⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1365 u28 28) u59 59),(R (R Z2642 u113 113) u123 123),Z3878⟩,⟨Z596,(R u96 Z1585 96),Z3096,(R Z3977 u60 60)⟩,⟨(R u96 Z798 96),(R u101 Z1934 101),Z3375,(R Z4126 u60 60)⟩,⟨Z1050,Z2371,Z3654,Z1050⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u7 Z1143 7),Z2436,Z3754⟩,⟨(R u1 Z398 1),(R Z1444 u84 84),Z2760,Z3913⟩,⟨Z680,(R u96 Z1653 96),(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4026 u107 107)⟩,⟨Z871,(R u36 Z2029 36),Z3451,Z4157⟩⟩,⟨⟨(R u20 Z155 20),(R u57 Z1239 57),(R u57 Z2497 57),Z3783⟩,⟨Z483,Z1534,Z2799,Z3937⟩,⟨(R u7 Z722 7),(R u106 Z1758 106),(R Z3262 u123 123),Z4048⟩,⟨(R Z911 u84 84),(R Z2195 u59 59),Z3530,(R Z911 u84 84)⟩⟩,⟨⟨Z284,Z1326,(R (R Z2589 u113 113) u122 122),Z3835⟩,⟨(R (R Z545 u73 73) u107 107),Z1566,(R Z2856 u120 120),Z3959⟩,⟨Z769,(R u101 Z1889 101),Z3322,Z4093⟩,⟨(R Z966 u84 84),Z2332,Z3591,(R Z966 u84 84)⟩⟩,⟨⟨Z334,(R Z1388 u89 89),Z2675,Z3882⟩,⟨Z602,Z1590,(R (R Z3100 u122 122) u123 123),Z4000⟩,⟨(R u96 Z803 96),(R u101 Z1939 101),Z3385,Z4130⟩,⟨Z1058,Z2375,Z3663,Z1058⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
