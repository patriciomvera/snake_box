import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1482805) (lf 1657385143260282928) (lf 123158187999296)) (node (lf 46732801122323) (lf 1614019) (lf 3473717) (lf 46732801122323)) (node (lf 14966841503) (lf 1531274456545656852) (lf 3416479) (lf 14966841503)) (node (lf 56628540153895) (lf 15772475619) (lf 16912711708) (lf 56628540153895))) (node (node (lf 13221601413) (lf 104465887019174) (lf 909407) (lf 15301640271)) (node (lf 99516071190661) (lf 12027736546106338197510) (lf 3547567) (lf 99516071190661)) (node (lf 123705863954585) (lf 5973385241) (lf 12214919222) (lf 123705863954585)) (node (lf 10920940892388331929636) (lf 1062977070777794724) (lf 12483657772) (lf 10920940892388331929636))) (node (node (lf 2751668233) (lf 16980074653) (lf 3416479) (lf 16644866148)) (node (lf 12282175639) (lf 1794243) (lf 3473749) (lf 12282175639)) (node (lf 1351717) (lf 1810525) (lf 85772107743256) (lf 1351717)) (node (lf 4228259887) (lf 7047274597) (lf 125356405981236) (lf 4228259887))) (node (node (lf 927837191354318982) (lf 4228309039) (lf 3408153) (lf 927837191354318982)) (node (lf 972861642219094152) (lf 6510223437) (lf 3408231) (lf 972861642219094152)) (node (lf 125906229436579) (lf 1008928926708908190) (lf 16912678936) (lf 125906229436579)) (node (lf 3288702993) (lf 16040943843) (lf 12886425664) (lf 3288702993)))) (node (node (node (lf 1597573) (lf 169328347742228) (lf 1859763) (lf 16913006656)) (node (lf 46732801155093) (lf 1613893) (lf 3408183) (lf 46732801155093)) (node (lf 53330676293663) (lf 972894631594852500) (lf 3441023) (lf 53330676293663)) (node (lf 96218610196643) (lf 59930162274341) (lf 12483625000) (lf 96218610196643))) (node (node (lf 1105927) (lf 855784546461073558) (lf 141304224751841) (lf 2031823)) (node (lf 117110136283269) (lf 5436399625) (lf 3375433) (lf 117110136283269)) (node (lf 123705863905425) (lf 14564368537) (lf 12886007872) (lf 123705863905425)) (node (lf 128104447402149) (lf 1612349146718330918) (lf 116559775957036) (lf 128104447402149))) (node (node (lf 92919001391241) (lf 12953428125) (lf 3514795) (lf 2064632)) (node (lf 1253401) (lf 13758931085) (lf 3408225) (lf 1253401)) (node (lf 55528894275619) (lf 51132995575837) (lf 100065759117336) (lf 55528894275619)) (node (lf 12819226791) (lf 7047274537) (lf 12483739702) (lf 12819226791))) (node (node (lf 5436219409) (lf 864796144299262110) (lf 3522841) (lf 5436219409)) (node (lf 10478164982626875768844) (lf 6510223377) (lf 3285391) (lf 10478164982626875768844)) (node (lf 125906229469349) (lf 12986944728738600517712) (lf 100066027552796) (lf 125906229469349)) (node (lf 4362477585) (lf 139104127639781) (lf 1695930) (lf 4362477585)))) (node (node (node (lf 1597587) (lf 12148056213) (lf 140754200363224) (lf 15302418532)) (node (lf 86321931657363) (lf 5704818693) (lf 3522871) (lf 86321931657363)) (node (lf 35736342732817) (lf 122060287918278) (lf 10200743943) (lf 35736342732817)) (node (lf 127005875314855) (lf 13134568226422339960868) (lf 13892911144) (lf 127005875314855))) (node (node (lf 1122439) (lf 12953542829) (lf 141304157438144) (lf 125358553464916)) (node (lf 30238247673875) (lf 12101532535098593296392) (lf 3490121) (lf 30238247673875)) (node (lf 8265006124671490523280) (lf 136904298930389) (lf 14227767303) (lf 8265006124671490523280)) (node (lf 1044928033423917192) (lf 128108608413863) (lf 100067638165556) (lf 1044928033423917192))) (node (node (lf 9961593105864873607174) (lf 16980025501) (lf 3211535) (lf 9961593105864873607174)) (node (lf 10330573015638421454856) (lf 778319) (lf 3514795) (lf 10330573015638421454856)) (node (lf 55528894308389) (lf 123709890928845) (lf 13087473688) (lf 55528894308389)) (node (lf 35737416622125) (lf 7047258153) (lf 12214460470) (lf 35737416622125))) (node (node (lf 10134659219) (lf 175926223028256) (lf 3408169) (lf 10134659219)) (node (lf 6375596055) (lf 1794259) (lf 3457393) (lf 6375596055)) (node (lf 125905692565637) (lf 12986944727638820388896) (lf 13087506460) (lf 125905692565637)) (node (lf 12550840499) (lf 1957999) (lf 15436562534) (lf 12550840499)))) (node (node (node (lf 78582687194285503361908741) (lf 170428463505446) (lf 141304224653533) (lf 2064579)) (node (lf 117110136283283) (lf 125908377182341) (lf 3440961) (lf 117110136283283)) (node (lf 53330676293649) (lf 122059885166742) (lf 11275395112) (lf 53330676293649)) (node (lf 8486285992611741450374) (lf 128108474179749) (lf 16644374568) (lf 8486285992611741450374))) (node (node (lf 1122313) (lf 12550840477) (lf 3252619) (lf 125359358771296)) (node (lf 100615582834835) (lf 1794253) (lf 3342667) (lf 100615582834835)) (node (lf 12013838499) (lf 14967087323) (lf 2031623) (lf 12013838499)) (node (lf 129205167022243) (lf 1044962122311188646) (lf 12080242740) (lf 129205167022243))) (node (node (lf 1302663) (lf 35738356211743) (lf 3211543) (lf 1302663)) (node (lf 119307817394327) (lf 1958095) (lf 3457381) (lf 119307817394327)) (node (lf 99517145063587) (lf 139103053717661) (lf 123155503644696) (lf 99517145063587)) (node (lf 35737416605737) (lf 136904835915945) (lf 125356540198966) (lf 35737416605737))) (node (node (lf 7748434236364146507923) (lf 17248559295) (lf 3522857) (lf 7748434236364146507923)) (node (lf 14966595743) (lf 51132995510293) (lf 3252619) (lf 14966595743)) (node (lf 8412526040113757855876) (lf 9445746397716005191840) (lf 123155772080156) (lf 8412526040113757855876)) (node (lf 12282388643) (lf 131407344681134) (lf 13087801408) (lf 12282388643))))) (node (node (node (node (lf 1106053) (lf 169328347742228) (lf 1657385142991847472) (lf 125357211287616)) (node (lf 29139004497941) (lf 1630403) (lf 3506485) (lf 29139004497941)) (node (lf 1318945) (lf 12544200349672429617172) (lf 3359103) (lf 1318945)) (node (lf 30239724199971) (lf 15504007331) (lf 94569274638376) (lf 30239724199971))) (node (node (lf 11074183301) (lf 104465887019158) (lf 778303) (lf 15302516836)) (node (lf 117108257235077) (lf 1035941177349128326) (lf 3211591) (lf 117108257235077)) (node (lf 88521223381137) (lf 6510288921) (lf 1523719) (lf 88521223381137)) (node (lf 10920940888539839889416) (lf 1892455) (lf 105564659515436) (lf 10920940888539839889416))) (node (node (lf 84122371432581) (lf 12953493677) (lf 3449251) (lf 16913301604)) (node (lf 12282159251) (lf 1053962173398220994) (lf 3490133) (lf 12282159251)) (node (lf 29139809902627) (lf 53332555767885) (lf 92369177608216) (lf 29139809902627)) (node (lf 12819243183) (lf 7047274597) (lf 126455917625396) (lf 12819243183))) (node (node (lf 1187857) (lf 4228309023) (lf 3424537) (lf 1187857)) (node (lf 972865490711134344) (lf 794705) (lf 3424615) (lf 972865490711134344)) (node (lf 95119098552453) (lf 1843297) (lf 92369446043676) (lf 95119098552453)) (node (lf 35737416572945) (lf 1941613) (lf 1523779) (lf 35737416572945)))) (node (node (node (lf 1204359) (lf 169328347742228) (lf 1728691) (lf 1695811)) (node (lf 29139004465157) (lf 5704884293) (lf 3424567) (lf 29139004465157)) (node (lf 18143888220177) (lf 990910679573102740) (lf 3473791) (lf 18143888220177)) (node (lf 100616656707747) (lf 1603340847951945796) (lf 105564391079976) (lf 100616656707747))) (node (node (lf 188423) (lf 12819325099) (lf 141304224751809) (lf 2064463)) (node (lf 6641530511650192507012) (lf 5436383241) (lf 3408201) (lf 6641530511650192507012)) (node (lf 123708011454617) (lf 16711950553) (lf 1597575) (lf 123708011454617)) (node (lf 128104447402121) (lf 1612345848116068390) (lf 123156845821996) (lf 128104447402121))) (node (node (lf 756683911430455428) (lf 16980123821) (lf 3547567) (lf 756683911430455428)) (node (lf 10330320810210796666888) (lf 1695823) (lf 3440993) (lf 10330320810210796666888)) (node (lf 29140078370853) (lf 123709890978005) (lf 12483493912) (lf 29140078370853)) (node (lf 16040452263) (lf 7047274537) (lf 105565330604086) (lf 16040452263))) (node (node (lf 10805715081) (lf 1581121) (lf 3391773) (lf 10805715081)) (node (lf 1302559) (lf 1745107) (lf 3375473) (lf 1302559)) (node (lf 125905424130181) (lf 12986944728738600517664) (lf 12483526684) (lf 125905424130181)) (node (lf 106114751766697) (lf 139104127590605) (lf 14228602964) (lf 106114751766697)))) (node (node (node (lf 1597603) (lf 99517749035156) (lf 17181909224) (lf 2031683)) (node (lf 99516071190675) (lf 6778560517) (lf 3350935) (lf 99516071190675)) (node (lf 53330676293661) (lf 122060287918230) (lf 10201653272) (lf 53330676293661)) (node (lf 127005875298467) (lf 130307766132963) (lf 116559507521576) (lf 127005875298467))) (node (node (lf 1237127) (lf 12953542813) (lf 141303889002688) (lf 126458065109076)) (node (lf 30238650343447) (lf 12101532535098593280008) (lf 3539273) (lf 30238650343447)) (node (lf 1335331) (lf 123709622493337) (lf 14228185172) (lf 1335331)) (node (lf 1044931881915957384) (lf 127008828350631) (lf 12483723316) (lf 1044931881915957384))) (node (node (lf 1187975) (lf 16979959965) (lf 3244303) (lf 1187975)) (node (lf 10330573015638421438472) (lf 909391) (lf 3539297) (lf 10330573015638421438472)) (node (lf 55528894341157) (lf 139103322218709) (lf 10201194520) (lf 55528894341157)) (node (lf 35737416622121) (lf 860201) (lf 13893025846) (lf 35737416622121))) (node (node (lf 12013707411) (lf 1441187619047604256) (lf 3424553) (lf 12013707411)) (node (lf 6375858207) (lf 1728659) (lf 3482023) (lf 6375858207)) (node (lf 125906229436549) (lf 141302345490653) (lf 10469629980) (lf 125906229436549)) (node (lf 12148170915) (lf 909415) (lf 2031802) (lf 12148170915)))) (node (node (node (lf 10000343173) (lf 170428463505430) (lf 17249050845) (lf 14227767375)) (node (lf 86321931657349) (lf 954875284410613892) (lf 3473729) (lf 86321931657349)) (node (lf 87046200935750735069642768) (lf 1777753) (lf 11543830572) (lf 87046200935750735069642768)) (node (lf 1384489) (lf 1062977070778040516) (lf 16912810024) (lf 1384489))) (node (node (lf 22541666230281) (lf 16980074677) (lf 3260675) (lf 126458870415456)) (node (lf 10268893331) (lf 1925325) (lf 3375445) (lf 10268893331)) (node (lf 11476983971) (lf 14832853203) (lf 2031751) (lf 11476983971)) (node (lf 1417261) (lf 1071984270166769830) (lf 13893009460) (lf 1417261))) (node (node (lf 1433735) (lf 4362592311) (lf 3227927) (lf 1433735)) (node (lf 720660063086346376) (lf 1712209) (lf 3506533) (lf 720660063086346376)) (node (lf 125905424130211) (lf 1826911) (lf 125354526933016) (lf 125905424130211)) (node (lf 3288703017) (lf 136904835899561) (lf 126456051843126) (lf 3288703017))) (node (node (lf 1220629) (lf 141300197744817) (lf 3375413) (lf 1220629)) (node (lf 14966579355) (lf 1531274456747122756) (lf 3449251) (lf 14966579355)) (node (lf 1368103) (lf 15504023779) (lf 125354795368476) (lf 1368103)) (node (lf 12282388627) (lf 7449944113) (lf 12885549120) (lf 12282388627))))) (node (node (node (node (lf 1204357) (lf 20669964324) (lf 1657384043480219696) (lf 126456722931776)) (node (lf 46731190542357) (lf 1728707) (lf 3522869) (lf 46731190542357)) (node (lf 35736342749213) (lf 990910679573217476) (lf 3383707) (lf 35736342749213)) (node (lf 56628540203047) (lf 15772442787) (lf 98967321215016) (lf 56628540203047))) (node (node (lf 13221666949) (lf 100617260679318) (lf 7449862207) (lf 15436734566)) (node (lf 117110136316053) (lf 4765294601) (lf 3227975) (lf 117110136316053)) (node (lf 123705863938201) (lf 15101272277) (lf 1523847) (lf 123705863938201)) (node (lf 10920940892388331929608) (lf 61029808136231) (lf 13087637548) (lf 10920940892388331929608))) (node (node (lf 92918464454789) (lf 12953493661) (lf 3457285) (lf 16644882534)) (node (lf 12282224791) (lf 14832738501) (lf 3539285) (lf 12282224791)) (node (lf 55528088969251) (lf 53332555767837) (lf 94568200896536) (lf 55528088969251)) (node (lf 16040468655) (lf 57731273498665) (lf 16644472884) (lf 16040468655))) (node (node (lf 2214731785) (lf 106115691405495) (lf 3473689) (lf 2214731785)) (node (lf 972865490711117960) (lf 6510223377) (lf 3457383) (lf 972865490711117960)) (node (lf 125905692598437) (lf 53332690051153) (lf 94568469331996) (lf 125905692598437)) (node (lf 4362477609) (lf 7315693645) (lf 1597626) (lf 4362477609)))) (node (node (node (lf 1335431) (lf 169328347742228) (lf 15168323762) (lf 14227767363)) (node (lf 46732801187861) (lf 6778626117) (lf 3473719) (lf 46732801187861)) (node (lf 35736342732825) (lf 14564352199) (lf 3506559) (lf 35736342732825)) (node (lf 127004935774371) (lf 1603340847951945764) (lf 13087604776) (lf 127004935774371))) (node (node (lf 319495) (lf 855786745484361882) (lf 141304224555201) (lf 2064591)) (node (lf 7822230220957683957892) (lf 12101532535098593296452) (lf 3424585) (lf 7822230220957683957892)) (node (lf 8265006124671624773784) (lf 15101272217) (lf 1695751) (lf 8265006124671624773784)) (node (lf 792726454291169416) (lf 1612349146650951718) (lf 16644407340) (lf 792726454291169416))) (node (node (lf 1155085) (lf 16980123805) (lf 3383707) (lf 1155085)) (node (lf 10330573015638421454868) (lf 663631) (lf 3473761) (lf 10330573015638421454868)) (node (lf 55528357437477) (lf 139103322218715) (lf 105563317338136) (lf 55528357437477)) (node (lf 16040583343) (lf 860261) (lf 12214362166) (lf 16040583343))) (node (node (lf 11879587985) (lf 1441187619047604256) (lf 3178785) (lf 11879587985)) (node (lf 2214846487) (lf 14698586323) (lf 3408241) (lf 2214846487)) (node (lf 99517413499013) (lf 12986944728738600452128) (lf 105563585773596) (lf 99517413499013)) (node (lf 864788446912544912) (lf 139104127590573) (lf 15033909344) (lf 864788446912544912)))) (node (node (node (lf 873787397950718084) (lf 1499191) (lf 17181909208) (lf 2031811)) (node (lf 117108257235091) (lf 55531042086981) (lf 3375425) (lf 117108257235091)) (node (lf 53328528744465) (lf 118761350283414) (lf 10469212167) (lf 53328528744465)) (node (lf 127005875364007) (lf 128108474425541) (lf 123156577386536) (lf 127005875364007))) (node (node (lf 1368199) (lf 16980123835) (lf 3195139) (lf 16644735060)) (node (lf 10256524826167014998022) (lf 181424653697090) (lf 3195211) (lf 10256524826167014998022)) (node (lf 2617548835) (lf 136903762026649) (lf 15033491552) (lf 2617548835)) (node (lf 1044931881915941000) (lf 1071984270166999238) (lf 105565196386356) (lf 1044931881915941000))) (node (node (lf 1302673) (lf 1135012671697289372) (lf 3260687) (lf 1302673)) (node (lf 119307280507029) (lf 1695943) (lf 3391845) (lf 119307280507029)) (node (lf 55528894275589) (lf 123709890928797) (lf 13892780056) (lf 55528894275589)) (node (lf 3288719401) (lf 136904835916005) (lf 116560447045686) (lf 3288719401))) (node (node (lf 10403111059) (lf 1441187619047604256) (lf 3457321) (lf 10403111059)) (node (lf 10805829783) (lf 14698569875) (lf 3506545) (lf 10805829783)) (node (lf 8412526040113757855906) (lf 141302345490593) (lf 13892812828) (lf 8412526040113757855906)) (node (lf 12148170899) (lf 7449927727) (lf 2064570) (lf 12148170899)))) (node (node (node (lf 11074084997) (lf 170427993604118) (lf 16980484317) (lf 14228774996)) (node (lf 99516339658901) (lf 1026932878448541828) (lf 3506497) (lf 99516339658901)) (node (lf 88521357631641) (lf 6510288981) (lf 12080701492) (lf 88521357631641)) (node (lf 26940786663433) (lf 1062977070778040484) (lf 98967589650476) (lf 26940786663433))) (node (node (lf 1677860873) (lf 12550774941) (lf 3326211) (lf 16644833376)) (node (lf 100615985504407) (lf 1794255) (lf 3391829) (lf 100615985504407)) (node (lf 15235113123) (lf 14967070875) (lf 2064391) (lf 15235113123)) (node (lf 26941055082509) (lf 1071983720075411622) (lf 116560312827956) (lf 26941055082509))) (node (node (lf 1695903) (lf 4362592303) (lf 3277079) (lf 1695903)) (node (lf 7969714099905612644488) (lf 6510223437) (lf 3539301) (lf 7969714099905612644488)) (node (lf 99517413499043) (lf 6510338079) (lf 126454038577176) (lf 99517413499043)) (node (lf 35737416605713) (lf 128108541542568) (lf 16644489270) (lf 35737416605713))) (node (node (lf 29138736029715) (lf 17248559265) (lf 3391797) (lf 29138736029715)) (node (lf 12819095703) (lf 1531274456747122708) (lf 3187075) (lf 12819095703)) (node (lf 30239321546787) (lf 15772459235) (lf 126454307012636) (lf 30239321546787)) (node (lf 12550824099) (lf 1657385143260479568) (lf 13893107776) (lf 12550824099))))) (node (node (node (node (lf 1335429) (lf 20669964308) (lf 1859795) (lf 16644571200)) (node (lf 29138736029701) (lf 1859779) (lf 3359031) (lf 29138736029701)) (node (lf 53328528793625) (lf 990910679573217428) (lf 3408255) (lf 53328528793625)) (node (lf 88859811120685952352403462) (lf 1876069) (lf 100066832859176) (lf 88859811120685952352403462))) (node (node (lf 13221798021) (lf 104465886920854) (lf 210014103650366) (lf 2031695)) (node (lf 117110136348821) (lf 7047094343) (lf 3342663) (lf 117110136348821)) (node (lf 106113677861009) (lf 16711885013) (lf 12885426183) (lf 106113677861009)) (node (lf 10920940892388331913224) (lf 1612349146718330950) (lf 13892943916) (lf 10920940892388331913224))) (node (node (lf 92919001325701) (lf 16980123829) (lf 3482023) (lf 16913317990)) (node (lf 6715326495144419672198) (lf 15906480325) (lf 3375457) (lf 6715326495144419672198)) (node (lf 29140078338083) (lf 53332555702301) (lf 98966247473176) (lf 29140078338083)) (node (lf 12819226795) (lf 860263) (lf 16912908340) (lf 12819226795))) (node (node (lf 3288473609) (lf 105015911309487) (lf 3490073) (lf 3288473609)) (node (lf 981871590655615122) (lf 663569) (lf 3539303) (lf 981871590655615122)) (node (lf 99517145063557) (lf 53332690051105) (lf 98966515908636) (lf 99517145063557)) (node (lf 3288670225) (lf 7315693613) (lf 1523791) (lf 3288670225)))) (node (node (node (lf 1335443) (lf 12148170917) (lf 141303956185305) (lf 15033983072)) (node (lf 46732801122309) (lf 6778691653) (lf 3506487) (lf 46732801122309)) (node (lf 53328528777241) (lf 14564253847) (lf 3539327) (lf 53328528777241)) (node (lf 100617059377319) (lf 1603338648727093284) (lf 11274936360) (lf 100617059377319))) (node (node (lf 581639) (lf 12953542837) (lf 141303956119745) (lf 123159530176596)) (node (lf 1237015) (lf 12101460473105837752328) (lf 3457353) (lf 1237015)) (node (lf 8265006124671624773776) (lf 16711884953) (lf 1695879) (lf 8265006124671624773776)) (node (lf 1044931881915957412) (lf 128108608643271) (lf 16912842796) (lf 1044931881915957412))) (node (node (lf 24740957888517) (lf 16980025517) (lf 3162383) (lf 24740957888517)) (node (lf 10330573011789929414664) (lf 647239) (lf 3490145) (lf 10330573011789929414664)) (node (lf 29139809902597) (lf 139103053766869) (lf 10201096216) (lf 29139809902597)) (node (lf 1450033) (lf 7047258153) (lf 13087719478) (lf 1450033))) (node (node (lf 7674638256168252833928) (lf 175926223028272) (lf 3227943) (lf 7674638256168252833928)) (node (lf 4228128799) (lf 14295916691) (lf 3441009) (lf 4228128799)) (node (lf 125906229502117) (lf 12986944728738332016672) (lf 10469531676) (lf 125906229502117)) (node (lf 12282405043) (lf 1135037413930401964) (lf 15302344804) (lf 12282405043)))) (node (node (node (lf 2483101701) (lf 34638307581975) (lf 16712007896) (lf 2064451)) (node (lf 117108525670547) (lf 125908377247941) (lf 3408193) (lf 117108525670547)) (node (lf 53330676293657) (lf 122060287819926) (lf 10470088732) (lf 53330676293657)) (node (lf 6715398561535624495238) (lf 130307766132933) (lf 125355600674856) (lf 6715398561535624495238))) (node (node (lf 1630343) (lf 12550840493) (lf 3227907) (lf 16913170516)) (node (lf 10256632915856606773254) (lf 1695949) (lf 3244363) (lf 10256632915856606773254)) (node (lf 11208532131) (lf 136904298930329) (lf 15301927012) (lf 11208532131)) (node (lf 102816082649251) (lf 1071984270166999206) (lf 13087703092) (lf 102816082649251))) (node (node (lf 1433745) (lf 1564735) (lf 3326223) (lf 1433745)) (node (lf 88520954929289) (lf 1827023) (lf 3424613) (lf 88520954929289)) (node (lf 95119098552483) (lf 139103053717709) (lf 116558433779736) (lf 95119098552483)) (node (lf 4362477615) (lf 128108608659625) (lf 123157516910646) (lf 4362477615))) (node (node (lf 12013756563) (lf 175926222913568) (lf 3506473) (lf 12013756563)) (node (lf 12819112095) (lf 1744981) (lf 3539313) (lf 12819112095)) (node (lf 8412526037914533249156) (lf 141302345474209) (lf 116558702215196) (lf 8412526037914533249156)) (node (lf 12550856883) (lf 909359) (lf 12885450816) (lf 12550856883)))) (node (node (node (lf 13221568645) (lf 1396149973036613654) (lf 140754468831452) (lf 15034081376)) (node (lf 117108525703317) (lf 1630279) (lf 3522881) (lf 117108525703317)) (node (lf 106113677910169) (lf 53332287332377) (lf 12214255623) (lf 106113677910169)) (node (lf 10920688686960707141640) (lf 1044961022799544484) (lf 100067101294636) (lf 10920688686960707141640))) (node (node (lf 2751602697) (lf 16980074669) (lf 3350935) (lf 16913268832)) (node (lf 10671562903) (lf 1925327) (lf 3424597) (lf 10671562903)) (node (lf 8338730055520019054755) (lf 999920078253867162) (lf 2064519) (lf 8338730055520019054755)) (node (lf 8707655931444491223180) (lf 1908841) (lf 123157382692916) (lf 8707655931444491223180))) (node (node (lf 1695919) (lf 4362592287) (lf 3375385) (lf 1695919)) (node (lf 972865490711134356) (lf 663629) (lf 3359079) (lf 972865490711134356)) (node (lf 125905692565667) (lf 15101321435) (lf 16644243480) (lf 125905692565667)) (node (lf 4362477613) (lf 16040960235) (lf 16912924726) (lf 4362477613))) (node (node (lf 29139004465171) (lf 581699) (lf 3424565) (lf 29139004465171)) (node (lf 14966579351) (lf 1531272257522401300) (lf 3219847) (lf 14966579351)) (node (lf 30239724216359) (lf 15369789603) (lf 16644276252) (lf 30239724216359)) (node (lf 12550824083) (lf 1657385143260479536) (lf 116561118134336) (lf 12550824083))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4c00885e48c1f004c00884b48bf3126423486cc8a5f010419186bc8a571624297854b0bd614ac2d2c5e10bea163612385b28ae30cac31f452b863614ac2b5452f8bd614bc2c685a5064215c22e7c013002213c22dbc42b085218022d2c58b0b36146c2cc458d8ac2153428d855e8ae315c43038649048e17122b8c5710ada146c2c04571810a16343048415085e15c431f458d882a021421584290c0215c61a2810f0d9602ce1718469016515460ed84048a6f101423984ee88af0b3c22b827e8a5f17ac29783210a9514be297856a8a6b0f541bd839f073a0b1c14d452f8b12152c295c085021a16840ec804104ee147636080d28a3710ac20a45198436081c32784888a2f0df4206451383fe07f4160406f808a01ba27fc56302a215ea27dc3230dc5005629a801489f314fc27d44f38a2613e2278c53b09e513a629084f089cb14a427444d18a3a139225ac51709a112c629b84b48927146425842c38a36124a151c52f05850a0e01b828285430b54151427f859e09fc15042c38a560b0a009c0130585002600482c28023004416140158c1e005227dc619002913e62a8801489e7185400a44f18b9e0052274c5f9002913962db801489a315c400a44b58c220052258c58d0029124e2d2801485830b0400a428385060052142c28500290a061408014850f0a1c00a443d892610f2000c4e9000111be27c846e88b713e422d44a589f21292250c4ff096910d627f843488f3128423c44ad89f612b2257c4d109610066279801888a713cc278444589e6139221dc4f3095d014622980508033111400c40018876000221ec43d00011b8e1e986e2816300ac0584129801204a2378c31d0de1061e0168186854300bc15040b7805602da05ac02b01690a6e140829a809700c402540c78066031a0ccc0350331065e01a819686c30b5c1b0429d85020a721fcc2d907f10a8e14182a281f70b5c07d471187e60ea2387c45d08ab11540284435886a00020e1c06d03851c3606282228dff001c05644fd81820c5a236c5e90dfd113e028844f09fa11b2385c165074114161f985f088ab13a422a44df8a0a137a384c0bb06251c1e16c82d507750cee19d833906211c160a9814b0b2d1c0e1bd83b48e0302bc18946ff8a4a018225cc315062e0bc41b04449840e112417e42b589720ad223ec31f011211f237ec151079e069a23ec0d308fa081a34dc2250446072434d46fb8426102c18440b389960dc2058c0b3016210e2105c15104151a66147838a88eb1a6423a46f9885e1bde195841488c7118c27d84cb0deb0c8c37446cb86461b2a234c4fb08c5112e225846888a3114402846f38932122c12a4447888e11d232cc659034d11ce27d84728de3021436546ef834e09d432cc65908e51bb61718117056609d4375c65909591ba617183708dcf030c11244b7896e0ad2372c10d04e119f633e86d28dc7045c0f28041034e034c370c47509e6119236fc0c106291b7614783cd07211b6e0bd81a08db30c7c08b80cc8daf0cbc20b46d5811a0d14369c31d051e0c0a368c32f08291b2e08786ca8d9f0a2418146cd86421b2e02080d28d930cdc20a46c78182088a362c3d707391b0e0c5822088cf134423346c18cb2118a094c6b902d604a235fc1ef044904a60d8839d073e0b1c00f829a8243048409446bd87a60b8c15842798182089212ac181043108ae13c822b04a91aee0c083cb034505e6044820c82eb05d400381788d7305ac14c839e8d6f0d7c17883108d6b096c13746b385da0c1219ec0a306110ba60f4813185d21012096c12d00aa04c2032c06700ca09d207dc0fb067a0d82358c089040d195e32b82048d5f17140a88640838b072c0e281b2897f13ec25f415783d6055a356c3f307f912d625a82b482af055c0d646ab813e1aa61ac82eb060d1a9e21584128d4b1a4c13b46a386f60e6a280c3ed073911ae280846a8d43080c13b469f858e0b1420f426d84b609b234ec18b03f2089226cc4d909e613020e1c1c30d3703dc0304699888e120234bc40507221a5627684d58a02135233ec371097b19f425e46638cc61352136c26d0407080c349c64f092d110626a844109da1012299c5330c3a018226bc4fb09ad17962f2852500291a462da85c708561712347c3d508211a361938414890f121c282845e8d17014415a845109fe12d2226c487089a1254138468986aa0c1a343c3310d0b0d4c183468387aa104a32ec25b0cba09ba340c49d099f13442674399881e0e64184467f866a105a33ec501099119ee17583148cf3096c13846698cee13aa281c6690a05138e27d84e28923112c24846778a0a140a33ac1ef0445137e26f83a88ce70fcc1ff4671821a09da245c4fb091519be19384168cdb0bb4206466b822e09d2334c5050929121622584848ccf0bac188447d88fa140423044498892120a253c09505de0c1a094c12900c1115e253843f80a210fc22b466582960812261c1510409112622484c28cc7140424b4661866a105217ac2f50819197e28284de8cbb086424a865b8a0a121a32cc4fb093110e60008051086a13fc2284437800210e421b46578902195627984d8893f112c24f46538a0212f2328c001056a10dc27c84b688ff0d4c20f4443888611fa327c50108f919362f785eb051e0bea1fac18507ea0ea21a3c2e1068e0dc2325c1df04dd) (q (ReplayFast.packedGroup 6 0x1c9426143ff87ce0ffa3d1c31d06e10e961d283bf08250e961d2879c8f43194c17e43a58b1a17840f287970bda045c3c4858d0bc21e5c2f681170f42079413b84970932193c23984ad0f4617bc20983d50be20b8c1918041080606941d286bc8f470f9c2d0824f04a616cc2b58151010608323d0c79d0b1a17843cb85ed022e0794171878908091e7e24f82768b1b10ac2c6879d8da2152a2c6c42b0f3a1624346858d0bd50e2e1c5873b89ae13bc356467d810a19f22c6c6a707b617bc14783bf0f2e17b42c682470b660934125856b0b420d140a9873b0da519f608783450cf91e762158415064e1e742f5458d811216323cec79d049a15aa3cec797016617b23cdc21d090e033a3ccc1db05211b6e22386da8e9b02243a6479788521bda379c1e504b61bcc35a47958646045c0f2804105c60f4c069846508d2114c24c84cb080609d4212836e8eff0f240c083f3043a1dfc1d4472788521c9a3c0c3c903ca0fcc3c046cf8792079408b86ce8f270f6c20947918836105238dc3230e351e3e21d84cc8f13147413b410b8bd20fa41f5810a83eb084c37d81f503e61e223c6c37b0771196632c82768f17102c183478985320a0212cc2590f0f0424138475984e6101428ec4530935021e1938666802f021c3508277002e147228cc08d0a311b3636687590ded146612d85188f0b096c10d47598eb2166c1ec86470d9a0efc217860907e6043419080850f0a077c2d785f5046e171c3c1849709c2118413883a9019a095c12d817b015e089c2ef478587e60434190808504ee0aa624a84990936197c2348453074e034c15484028f07193c35847598d9a1d6421787350c111e060c0825b04ea0ea4222849a8e6b1cd423484990ce11d6637b86cc8e9b05443a646cd8c7e0d14087831f010a1d642cd86cd0dd11d6618f83db0eb11b36269844b0d991d663ac86428eff1114246477d860a0c1c3bdc02505391de6060867a837306e409f477783f207ec14041cb87720ed40e581968eeb19a4201477383de084a3b8c43b098119c60f286708edf03b4078836a83a7074c12e826e8ebb1d741f284a08edb18b40098009002213e23b5c11704e11da60ed81e50b4505160a2838c8ecf044c1384765859a0b4c2014763849e09442b24287850a0a1c2064761859a0b441b7475f85c20d0c1b4475d87220a542504019803216223adc3e3083d006600c85f48347043c1a282e303451c6638c84028eb30b8c33e47578dee18fa3aac2490b01006600c85f28ea7114c2404735821a1cd23a8c49908e60a4200cc0190bd50e860f2829080330e8400c474d871e137424282088743152c1d0874d0ea2076c2d047518ea2052c2d0475182f21d3e2408447052119e62fe86788e9b092c2f0474386561802307c0090c1d0e860f2808907421d0c08685ef0ad6054412985a102f20f9c24086550db91d0e2f781510d410e860f283a101121d0c086856b00820f4c12985a1029605e423a81a68e93052c14847438e920fb420f43a188560e842f0472d8e5a0c521d0c429074217b227dc4950cee109a1d0c11703ca02241d0874309f617ba3a5c44509011d0e1df83d50be21b3e1f98714874302240f281170e920c7c3a185ef07da094c35082770ad6050424b83450742194c36747498b421d1e0a586a08e8b097412f80508e87022427dc15109f51c5e04283450e2e1bc23a0c4d509551cee2608655071d1c5e23086530da5006638b80190b661cec39fc2470bc11cde23c844b0e6d1cee2a581e50b9216cc20a841306360efc39d81e504a209dc086856a8e7b045c13b47298b761ca239dc49908d211cc02087368e7305341c6473783de069c0d2814102f6084c112807b015e033a39ac0850d991cce08b810d0af11cc62e980130012004427447178a9610ac21487168e2b0b8c20184f709de13d422587148e2f17842f6811703ca1c5c13b472f8d2a0ffa396c0c506c20c420d1c1a308051c6626784f48d7707240cc469786f60f541ce45038a0609ba308c24f0b5516961da83b903960fe2295c1db07ce0b8c34b42b586860ad2280c37b07aa140210bc4d509da19ca0d1c4f5099e0dc20bec37b0876114c202840307c60fc41cd83b505120a7c1564019803217d2083c0890412120422380410d76022410484830902119c2578447063e00ec02083d30d9a068c35e810702fe115a027c0850b01006629585e10bd6152c12585a50b4202240a582090906120423384470032092c02785a082170024308404f83b6042c190804e8217085c38c404f8082033a00cc24b0b42052c04482090902120c233847b0cb6092c2d085e70bc6086c10c817f02fa0104366824d0ad6042c058804f0031173e00485ce8e570d74345403b80760454069429180820f4c0d3401985220062394c0130022002426846798026004400484e48a5714ac33c85f48e4f0cac20846798bd6152c33c85a10d620764392c64f092e1ad233cc2530d6215ac327810d092e19e2391c6e30e43125c32786648e3f0794137452b8a5617d238ec3e70db91c6e02081e507a61bb238cc041033d186608b81e50e3114ae30c852b04a216ca38bc499093a045c38b471984ea126424e871788d21c5625684cf063e01041e982e30d9a1c4e15982f985f20dc2371c1d904dd02ce0878345063e02cc37846198bea185612785b28c23) (ReplayFast.packedGroup 6 0x17b40328077022e1852152c25d07ee075c3ba8426827312f417d407785c60dbc26384d30996196c24f84ad00ee0fc41f985f10272042c2c481e504ed04e61db83bb06f60a7c2f782ad064e0a3c2f5410b82f606442e480c584b6086203bc36f099a114c26584ad098e19dc32f84270806096c0e781e50b9216240628039056601dc3d840c5836605ec0c883a90be101de20181e50b120a24147850d0bdd01961d28063081e09b43cb858d0bc217b429185e30bce0d6c19783270a9617ac08b82e3018a0e2c2118289051e17bc15285f106f60e6c1cf83e3021610641fe82f1067e0194206804100ee04e42c4816b0bc90a9614785ef0512179c2f185230f2e17b42c685e1022e03141c582e30d9e162428684eb00ca197c15283a68a1b100c1fe81df07c61c2c2d044238bce178c29187970bda0e941368063064e17ac2c685e1065e152c08b840f018a0e2c171835d08461b3c2c4850d0876195422982b3080600e40e781df03ae06d42d08451028205943ae85ee8a1b0b8c08b85230bc6179c24d84cd09220dc42288343094113d615683a70cbe12a2211c5e70bc6148c1c582e306ba108c24d84cd06e20d0c248872a89c7059434b449184ba075c13a44238876114c156840303ae115a1c5c2e306ba0fcc1fb84570e560d0c14583710f1e0ab2062c2e3022e07a401e806508060fcc21285f104ea1bb424d828f02fa17ba032c4f709de13d422584ad099e1c4c069406389221e5c2c685e1082e0efc13685ed05c6018c2f883d507b217bc2c481e50846019408c803f06de134c26584cd08f212b422981a705660e2420240658b1a178424887970bda09b420b83bf00c617c41ea85ef07b2162421181e505c6019420283e70b4203141b7879f09a503163cb858d0bc217b4089878880cb16342f085230922179c3a284a50f2e17b41368417077e018c2f883d50bde108c17184ef09ea12b4267836f0206045c089854b0f7615aa031c58d0bc2124412e825700ca17243cb8417077e09b42f685e90a4a148c2f185e707460a84271835b010e0c5c18885eb01820314205854b04421b3c2c483db031e17bc030838b00c61caa271c52507460a841f982e304ba097c1df85230bc6179c271868b071617bc1ed858903ca1eb427a84cf06de1d7c08b877889c704640f4871906dd12463cb858d0bc2105c1df826d0bda149429185e30bce12442c483d907b617c415085ef07e60b8c27181e903ae0e2c326850d0a16133c22283a902f61e743958289051e0da42f583410f670bac182464d87e61cac213438b85c60f94146838a89c70b8c1f9840309d613dc2768677093e194c213827506b60d9c043864c892301942e487970b1a178420b85ed0a4a079424885ef07aa17c415083f30f5a13ac27b8677093e109c335835b09fa152a248c58d0bc2079403285c90f2e105c1df826d0bda148c2f185e70922138c1f983f705c61ef413a8499093612742568453099e10141b783e506ba1ee43d947bd8f2e17b42c685e1082e09b403285c90922138c1f982e307ee07941df85230bce040c0848117022604642a5856b00a212941378499095a1eee13f82ad05620a3c01c85eb013e03923d9c72b08ae0a3415644e383ca0efc2f6842706b60b8c3d684f709de127c256866b04ea152c08180c1062e038c14f8039056112460f2850280cb1e5c2c685e1082e0efc136806507aa0f642c481e509221eec287449183ca17b417185ef04b6148c2f185e709220fdc271848d0cb6114c24a84050f6609d2271c2e309c51eee24f86b48f7312dc01f84a504fe1af2271c3f703ca096c29185e30bce108410d80af09c6134c27b836f080a1ece084811907ca1a2a271c49f090a19ac13a854b0206044c06f856b00f6027410585b2892317b4171825b0806109c27584f709da0d6c32d849f0ca6086c13a80af06ce0c4c175864c80cb17c41f9858d0bc2096c3cb841704da17b429282a109221eec032449187e6139c27184910a12109c1ad821b015e0c5a032c5eb05c60fcc12d83bf0a46178c2f383f5075205ec0c0858907b617bc147879d084e0d6c18b80af04361224246865b0ca610ec24a864d05660d0c032872a8f3b141c286850b09aa12bc229838f0566100c0a08039039e06b2136c7970b1a17842f6831b082e1ee43ce85c904da17c41f987b3063a17ac3ddc67b010e02bc1ad84270a1e124410d426d8b920e943cb858d0636105c2f085ed07aa0f642f7858906460c740f2854b0bd60bac136841b060d1ede1c0840c84db01ec052809f0b6615ac0a8811304d91ed60518309003e03823cec7970636105c2f687b70f3a0c8c18e87b50a9617ac1d880c105d6089418981fb03f20404141836101460d3c18347b98bda095c12d85c90f3a1ede29282a10f6b0c6c191831d0ef3152c3bc85ea8f671494150479d86360c8c18e854b0bd603043bc83b1044d0a6e013829a874b10541d28615865e152a1d2c58d0bc20e940ef85a10c2a10543ce87b1864e17aa3cec58d0bc21e5c2f68117082a0c6c17183a503be16843c184c906e20d143c4c2530ad50e961d2879c8a0b0f6420943a58f2e17b417183a50b1216342f081170f12104c1df83d90a0a100a3c4c58d0f1217823d7c68104e91eb617183d308051eae089808d04ee1ea634982068f4f127426787a385c61e8a3d2c1e50e4b))) (q (ReplayFast.packedGroup 6 0x5ec37081db0492169a02fc1f70bd1006620a82d505ae021c30e805d0bfa1b442aa808903360c6c195861f008207b431181990c4a017c06982fb0a0e194c17e862d0682006217dc3f305c60f4c305852d084e0d9c17e82fb09820a2c22987090f59017e1f982e307a6182c296845f08ca19dc21d8453084e0acc3d6828b0e11017602e81e500be169c390c62d027708fc2f5405f8e4209ba02ec7790746065c2e9819b00be095c2f581f70c5a017409d82208a3b147420147798c4a0664311815103ca0af415f82b70c5a17ac120860f0e96195a397c4970ce7193c102419987aa19ca0cbc1e50336085412d86f30c4a065c1ea86930c45039e0a5820c80eb13541b7405d83ee0af402f805d045a09040738075001e0664114419785aa017c16c83b50e0e0e0c0cb4703810e1872339c2d505b21c0a32bc6d10aa90636120818c888305ec13c43ef879a0b8c220439d8e9a054c32b418d84720634323823d0b8e08cc30485af03be0fcc339864306fe056c1ed839d073e0b1c1f781b902f6062c32e85de8ce70f9c3a683c10e5d0e363a684d709de0f041f381df0ce50c3636e83cd09ae13bc3bc418d870606341ec83b903fa105c186840c842f085c1c646e180820c840d286e1019d1e260c982208ef30b8c1fe477587ba105a3b8c1e50b29165e1e983cd0b2d1d2e041810d0d411a4e137869309851cc61a783570e611cae1b0805501f2012c06e470983ce075434d4487851e14aa22ac1ff09d1113e1798708886f115422e80b6845710c420a409d866e1b2410880a1013a024c0f781b3045608dc14381930706071e07e8221027e071c134422b836608ac14282830dbd08ae0c98383044208ac09f43c5829e050c21b411b889e046a068c25b0bbd031e0688487043d0016175866705c203fc1628005018d0eae1e2818104161d2c1d5410182020d82295c14d0a551b4e18e86d28d0b0bac34241b9870a06e2154c3c705511c561e9871480d31d8403441a38642068a295c3d30a551b4e1e686d2894b0b4c252469b85a21caa33ec3210cf9115e0d9869a837307f40dc402f805e115a2e7c6290b9d0c3e01a830e854300dc150413b827606620cfc0d10dc2067a226c0a102ce084a149c44d043105561498155071d1cee06f80e100d6012a2d2c2eb0c69131e0fd84f087bf0f5c3c643a5810e0e9419c872c874b19bc19382eb0e5a0c141ca82990eee19b200cc23500310aee26f84c684cf0f9c39d874c80cb0dec1da85a505760f7c032418f83ee063c133822085f70e9417d475d88160c423a6c15307ce0e323a0c0870e5a0ae419c85e50ef60c1238cc383031a0eda389c2f301860c62172c2e502320dc207ec22501fa0882388c10106311b4e14782e3074a1b4a385c2ef0dda102c10946ed82b2059c14242c586120c1c162829c836700cc01a8224835f06bc00e81b28d8707e4361438b82260d141c546e78bfe077c2d446d78bfe10ac31b46cf860e0c1404c82808b6f16dc31f438d87820e321c5c38b06d51ab61e083a88be708ec2f94655822e1952342c3250d09138e0fc8423832608921fdc04b01c5006e06f801b01c50c3e1d882a084f707e414141ed87a2138a0bbc005001e05da0e2c08d0106155a022c191008a06c60fd86e6808b0f6420b86ad0a0a064402281b1036607140c8842307720c3c112822703f207dc13d828307f6058c02a81ec8d5b06441ec83bb076e0c3c2048224808b0f6420b8191008a0c3c34cc22503ee018a022c03103220f6438383bb077210241c1822504420a1c07e81cd008a0182307c5750c1d1a061ec84168cd318a41f483eb0b9d1956020832301a508260088009015501f60a8807d04110da617183688c9b0304194867a83830c14144838e81eb039407a80e080d307041b8836b00d203cc02841498292055421a861580fe081a2f5c5f300c7018c2fa45e585d60c9c18345e385d60c9c043867b05c203fc18385a186720d822c6c0a70d1116261ec86d68a4b1d04156452387b6105a286c3d5082d140e1a0830689d7114421a807d040d138e147874c896f0f3c0a881a0894b0fdc345442387020fe2207c01b004606c2200c2e3078e1ab21ddc3d907750fee0e68268874b1dc4159438b8f4213221b7c3c10d310d0e1958416867f0f041f983a685f30f0438842e1862a0c4407f8071018d0a6e3d4876a84db109c33487ac82171a041b74077862e0c5425c840b02021c32032c69705360e6a031c58d0bc21e5c2f6826d00ca018c03b825f06ba042408582af85c60dba085c4c709a619dc24f842707f609d2031c065074a018c207826d0f2e16342f085ed05c20cbc193854b0bd6045c1e683c707a60d0c2f785f10b120dc41bd82af09a6042c2d0849f03be09d203bc065074a018c207826d0f2e16342f083cd078e0f4c03b8588855f0fb4271417984ea147420040778be217bc1bd85ed05c6148c2f185e7096e12842528077065e0c9c13f854b0bd6045c08582af0e560fdc0eb8491092e126c327845308020f8c34b814102d205e42d942af822e0b8c0f4803d04ea126424e8469095a133c06982f9055d042e12b825b0b920644113830f077101de2f7837b0a46179c03b8451023207a41b784c709a6196c24f810b04ea0ee412b825b0b920c3c113407784ba0fdc0eb8503084d01961d28063081e09b43cb858d0bc2) (q (ReplayFast.packedGroup 6 0x19ec20683b30201024632485990b8a07ec322838b0afe048c03d809b0122131c278878904ae0eb433f85ac875b052c10186e2871718d42e28113011a1a6c15fc13b0b59048e09185ea854f02bc2714225846e16ba07bc2f70f6e03dc183411180a218541e2405183a60144138811104ed07ee1d181c98092169a091c04903ee01ae06080e101be01ac22b411d8d5615fa07bc2bf0aed0126197804881b30d1406ac6e90846132203cc0f70c1e09a2024c63d009207bc32b80d50092195c08e82a103de1a740e18079081101263038049024501e60fd80788093036408e86570092030418d822502f61714322857f02260d14046838b05fa12ec25f865f09960dc421080db054e0eb206dc4210751012606080490122026c2638225031613c2024c2a1009203660fb85ea809303040d98223044a036403c818b0392036c0238049050a1c440304657865e1924351861f847617aa292c1f703321aec11144238c9e081a088c1e30e890146082811100a10f161e28204871f097c3c341cd851e13540a8838e823b04740f781cd03220cbc35f80d581720354204c6570425073608e832f03de030435f8223032a064c0e18213039a09a41dec23b0c91073602a80f701b6007402541c38126028427841af8c7a0d14303811303ca04a63d786e882470ca431a411d8d460cbc3038329065e171408e857f065e18f431a83450226064418d80c1044a04a432086d5097e132c374411d865e18d431e853b03220c6c0608227044a108c20484c703f204a40d780470c3e19041df80db051e04740e182e300c206b40e6814102c60ef42d6829f0a4a1c7206cc0d902451a8e19783290b8a18f430385990d2a18d2211c0910136131c21146958d2a15fc089808d0bd6192411f869f8b5a1a6e0ec87468d2b0b54324467f847a17aa211c42309e1048e091845680f30bcc061807901f61c4a32bc15902ce13c21efc21302ce0b12053c0a70d5104a6204819102520f7a1c5c08d071518b63aa85ae8c4b0024009862487c70f8c1f687690809089e0c88226867b0a6419e4629805e0ac2093c127023e01820b5c01f0589056e0b5815b09e1189600884f28c47037c07280bf00920182207c453081d0fc61f8840e8c3f048c06d809b012213c230ec53b044a089c0d584c68b9f0d442e7460f80ae04ba207c1e50f590dd6129859e835f011c0c88227044a06bc20781c301b504a61eb81288357011c00d80e10386008c0d640e3866e1a040608417082a0a8436f831708160dd413c81ab01c5182e20b85fd87b20a82033c0670d3517a6129857e8ba709e41d886de8b77030433782eb0c9a1ed41d8827b04f1169e06082a100ed06be2048191077206bc13d459187ae0dec35c840d07bf06441ef827b83f609ea14bc325052e1eca2bac2890d450a5e14c82970546004400982808ae30dfc20644c783f2131a2aac033006e0c52296c033006a089a28ec1df0e79141e1ab8678876b0d4c1da410b822e042c138400585d6001418a44b9861608261cb841e803300641044077803201da004c0190011004600c80108027006400941c38032070a22bc01908ad124600c84b882430064090406180320182247c1d5005d117e04486d8884b0dec2064407860a0094183410183ee10341bd838107060ff41828307004a13c414e80c305720c4c080822887fb0d3c1ab85ce876b0c14183869f0ef50e660ef86a50d610c6603981fd09d10bee215868c85b307b4321406587aa019216bc57f05ab09042f542cb8ae2192215fc359069e0d5c307421f8bca18da0ccc1f70449006600c8628818f0f6433f40198c5a006416a82d7010e1874063832f082a148c20b84290c460efc1ec861f0c4a0b8c1f985e9032e0f9c11f85a6832f0dbc34a83fc818f18b416584290c3e065c2fe80c707e60f1c31684290c3e155416a82d7010e1874390862d0b4e077c0d182be822b147413a40c785c6155416a82d7010e187418f81970bfa045c00c82d90c4a066408a83bb07b2188c2e9817b076a0a3c1e6825b080e0c64057821f018e1234247865b007a10ec2678495055a0abc248835d005d0b2e2aa86f70c3e0b8c16a82d7010e187431680190f26188c33e82bf8aea09042f441978c5a006421585050c4a1be43c986a70c3e188c1df82e30496169c0cb82670b750af62148414856f07dc3634261823207a413b4197848e18b20c3c32f0a45006600c8590829f127c1384115803216440c883d90e0d006600c862880bb060417c4019803204542dd805d0ba618b421581970bf9017600c805d0c3e10a4316405d8032053c02e85fc829f053c2aa82d505ae021c30e81150b7602243ca4145896e05140c3414f85aa0b5c19784fc822b18b411d85e88163029419a867f03ea0e640b0817300bf0bbc142405d885618b200cc6f70c3e017c2fe81e5003216ec16a82d7010e187420a831b065e15541e980410c32045c38a825b084a174c02e82ae80bf195c15b82bd057e00642dd82450c1e1bdc30f82d505ae02cc381405d8e6e134a00cc6570032105402e805f0656187a02fc5d304c201042e9831b0c1614b416a82cb05ae021c30e8089020e07b40a781430c46066431283f303021e6c05881e7022a1c5202ec01904ae01742fe82d5057a0afc16b82b7010e1be430e84130c3e02241df80b30c1e017c1118221015e) (ReplayFast.packedGroup 6 0x25405184e503fa04740d5837f027a1814301822d075603ec14f808683330bac2c585e506120d3c1ab867903f606643018289047e14ac2d1419985d60cf410e84e481bb012c2c580490cae001c0e581b10b6a172c06e807b012a028c27285e105d604740d5837f0c0a180c0cc820a81bb012c2c58657000e072c06e85e0843b02ec395844e81bb17941a781b10b6a037423d8665047e168a0fdc3850239037617583090092172c32d81990436181405781fb03560c4c0ff836109ca03e400f80dc8397012c303410986c20c4a025c6570212012c115416d87460a82025c04902da161c00381090cae1aac0d88563009616120b6c109000e195c0b681b1814a105420d85e4835f07cc140416d800e195c355810905d601240b685b10ace096c08981af092a127432d8199099e170c17181b10bca101c04a84d10356018a0d8c2eb06820d3c1ab836d0e520d6c1b387b6835f1d9c2b3416d8092195c003810902da096c391804b035e018a025c25b05d6044c1388495092e196c3278785040e02bc03d83130bca0c2419c836100aa03e406e801f009506be355823f0ac906ae1c1811c82db1aac2b48113035605b40d785d902a207943978276835f0bac19e81af0e62179404a83190ae213a20d7c37d0a2e047422a41ab8d5615a408981ab0bb61c8c1d9859f0282054428085d883570e8c134835b0542021a08ec1fd081904263248599000e195c08480490d560bac2e280a5060e0ff408e8645070206c42f5411d8afe044c3c085dc821319242cc81090092177412d8201023a044c13884970c9e1abc102411d800e195c08e41098cae001c175833d00921aac2ee825b0afe044c1388495092e196c3278785040e02bc03d873a800f072c08481ab0092178411d85b50cae0aec1ad85ff0bc2162c2e5831d05c6087430282550c060f54003829f06d613040d7421d863a17841d1818105420c5c057821d0912194c0d7c1af07e10aee08485ff035601242e585e1047616d42c582bb0c0a103c2ff858b063a0f4c1718369099213340e683b70c050aee0c082ba88770fcc26f42bb87920aec207c34507e309042b642bb87e60aec1b443e38b6a08ec2f04369863a0da2105c47b04150ede1ea8007053e0dae1e9843b08a60ab41f18574854b09042f0425585c60f4c18e835d039a0a3c20784ab055a079c24741098356195c02481090b0e164c12d82550226115c2c28409045509560d58657045604241528562830b1294213414f829e134a0bfc65b018a061434541098356195c084817f0456096c1b5848b0ece126c22982550b7a105c21f83bf03ca18cc286863105c610141f3824f0b51095612d87670936114c24b864f092a196c12a80c5098618cc0bd863107aa0dec1f883b68917044c12d834503ca1e9c13a443f84b6036a1b5c25b02260dac3b38495092e0664327863300c6079421f823b0b7910fe12d86650d260ecc2d48631028214021b5c34504b6044c0f28275093a133c18e836a82ff04240d5865700921754115817f06eb10242d842d1847605b2134c1e507e613ec13a417f83ca1eaa084c1ab0cae0dd41688577021208ac12d817f0ace036c2be850d0af6121c3b140db81b609520bfc35b089e15bc28a825b0e461594134857d087e05fc2bd443f87da1a5c0b8815f09690426168857706ea15bc2b9851502110b4615281cb85ea06aa0bfc35d05a2096c18e828f07a2073424b8489095613243c2821902fe072a17ac6570455078e0ff82f481b7123422281810792036a0e5c1e30395103e18e840e854b06ac145c24100c509b6129859c8213079418e81088233096c245410984b60f4c22682e304da042408c82a507e600bc21f82e3056a0da426584ad055a0a2c345448b84aa0fcc2458509084d0dd602483750ad1103e1e781cd051e0b8c25584ed0566100c156803f07ee0fcc0174145879e0f9c3a6814486eb01241ba85df048205b21bac5df04a216c43918374835706ac30341af868a103a0d5c5990c6a0c740d582dd0c6a096c0d744c78c6a171422bc08d03931ea413841ab8afe06ac0e4436788161c0410d41e386ce0d9413a81e3033a18a20e4c1c90b3111360f287af055d10860a6871d0cc61b8a207c08d05f9102611d806285bb01242ee402180420a72003c3d5000d09a612d825507e6103c2464227890a08120e4c1c90c69072e172876f005e0ab416e868a83931a542e241b183e21032003c37b03960ee400381370a6906ae11c85ea8333196c12a416d84b617220aec17302c213c2013c2c5004e0c22070c3f305c60f9c0cb407783de017c03b809080bf011c01880a5042605640b4805f0589024605280e10426113401981590dda0a041844077812602e40704049809202440e480fd0322030403b81b1044e1a740d5828281fb00cc01a805900b614b40cc826880f305b40ae82c505de0a1a02bc25103de06cc05287910476084c1858307004e0bbc142813701fa0884134807900ae012c07243c5847e16721d9c72f04e10e2e21886d0801f003c37f40918092024420b8049018201dc187869880ef030403b40918c7a024430341fb8f6e0c1c1a78506838707bc060806b00ee138c04980a1050502460fd80490c8a0244080c1ef018201ac27181c2812307ec32280490122192408085ea8247127c2428110820307dc17b85a50182)))) (q (q (ReplayFast.packedGroup 6 0xc613582f7002e00c42e2826b00020bdc00b80310a8e171c05a854704ae096c2d980b70b6100c6026806f0076192412880310afd00ee01d806f80c6013413580010476158411c80310b0101361358001009a01bc048c3bd0bd501be12d825700c607c40a0821300f608ec11b82390ac2177c2d787330b0219d41a280af0db21184234846b093203a40de8276807709ac01d404d84d60bdc04880cd002e171c02681f100c5013613582f7019a018c13582f70122000400b85c70ac208e42c08031068a09ac17b809101aa166c00b85c70002158418f81170a7e095c12d85df031e088c36180af047204b42c080850db21184234846b0932132c074827706e21c34061804d039e0b6c030806f09f1035613582f7012200042b080170b8e18642fa81f104ae096c2ef822102f6088c057831f022e01040cf81d9044900ae0158436819b024432440c5846e17aa04ac10d010a17e2048c0910476018c2f9809080630d140428767092e194c01840918122005c2df8095016a095c12d85b100c602de0fb8241047e088c2b3859d015e02140ef86d90d821cf205ac1170516159c0a78345022e0c7c3744095802e1712048c001002e151c204803a81031bcc2ae403b8002157a00bc01700761822034c10f01b100ee00080170c0215342ff85e1081e022401884c5090a1ac2018c31f05f9005e00b80310c6d005e0348063006218fc03480310102095c12d825f04ba02440448431063e185c29e862b0bbe07dc00b859b0f2614143218223044202543234017822e079439e86a1002e125c24c81430c9e11a401d84ea812b02bc0bd83f308be1ab42228464812300042b04081806200042b080910c7d00c6018862f0002155c0348063022e08fc12080810b521b9c2bb825704b614743a580830baa12640a9814b03ee11a431885930446148c057831b019902062bb805f8ece125c3278083040d00c603480010062156402f823f0bd9017e2d5806304821ccc1cc403180d200040408063012a08fc120825f04b6045c18f80890f06125c23084c904c2147401886d90ec21d142b2845b068a017a04ac0810123022414d408f894a1a2c0c281d706ca05e2040c0690002018c1208541038a044c1a2831d01a901a6324863d0c6a023c034407f848215fa034c0010abe18f431a831f0112045c29c8423092e1184264838f0ed609dc36c825b00d2116c02fc081016d00c6015853108be1442000c00100620e2c31e403180be001c05a803080db0414036405f8002037400080490bae18043178201000e017c018825b00fe15e428c8457015e040c06f801b012a02b203fc6810c76094c2d5839d0a4618e202fc32f006318f4000c0010062017c033860680bf000400383290116181c018c00100be00c4218866080cf10c4346405f8c9200c60008007016a000400380c500fe029417586ab06120c1c1a7803101d6113c02f81f30eba0c4c2aa828101ae059c03381ad05420ec40da405f80be0242075c0f906c10386109816907bd00c605280e501be00c4023805f017606ba03fc5c50002001c03f80b5866a022e30582eb010e19ec29180ff06c20ae41a7877c80ff031416e825b0002032435586130a7215fc08987670526125424b865b0c9e1e1405782eb040a081c09a807b00fe022c1838435069e116405a80eb02110316194800080db11440a48204800300041c580010c91019e07280f500da04ba000c0fb00ce001c000832f0d0218cc30583f30bfe096c14585770ece125432d86770f0a109c057835b062d019e06280e107c6031400380010d0218141f985270bee03ec20b8523077e180c171819704ce0f942d182530ada0d1404686d50da612ec26084bf0cbe114c26583f50806019c1b440e1865e0002062c31d01f6001c00080c5065e096c0898457068a102408c40c5800e00041978681082e148c1df8139018a159c2be857b01c21d8a062c251018a170a09cc52300c6090411f857d0af60e742b241198a461704374828f027103161f984170a460efc2e082e3032e0f9c13640018c6a181c30f85c501f6032418e825b028e0004047c34505ad00062d685390c26189c12d80810002125412c81188003020429c862704b6196c3c280c50306125c24e8423099e023c000418384de09640ee81d10e1e02d2000c5390c26189c3b782e50001020604084488003000405a81830e1d04a60ef812882e3020417f4001887a000422e80b5056a1dba0a3c5e90226131a08cc47b092a081c102826f011e051c0ee81d1087103ee02482dd06ea0b7400380490b96175407d859f065e148c2ec815307ce077c1f7871c81f70b7400380490baa172c19785230bb2094c2b48113068a1b5425e87a2812b0bcc05d84170bfa0c52003c657000e0254115863c812b001c04a80dd8b7e036e11d85ec812b001c31f809501b6001c30085950092175c379863b0bae1654300877101ba16ac12d80fb0d2618e207dc3ed06f61a5c0af8171002a0bac2f681ff0819037612d872281b7195c04a822b000e18bc30085950092175c12d80db0c7203742df84210c2103762ca85d704b61dc434940db812a001c30085950092175c12d86570a1a18ec06d8118812b18f4003c00705ea072a025c5e50542021c18a80ff0b41001e00381cb0096162c02485cb0cae0bac0d885b501ba095c2f0819900f6) (q (ReplayFast.packedGroup 6 0x74016c0310c69007600e832f005a148c0168049003a015c1358001016a09ac00080cd0c8d015e00e804904d6000402b806f8852198202bc01d0092166c02b806e80db0c141ca840c80af0e8c150864c805b09ac00e832f000200b415e8642805b001c00e804900ae09ac000832f005a031c15e864701a2177c135800100da0bdc04f8355043d01b61f9825b0a7a185c315858100da139c287833f084e01fe14f835b010d00b6003801d0092015c1358001012201fc01680c30b3500b62f581e50e4a0f3c0f285d10b9a147c2ef82410ad208fc091859f09ba13dc06b802c80ff09ac0008661085201fa048c0910039034613580e300010246197807787461dd202bc5c704d602d40004049803a003c03b401f806216f200ec0070ac2012400e8543001e155c15e808a803b151c0248561003e015c286801c80af156c00f87a50a91007e02b801f0ab20244286855c812307941f9854b0f5a13dc24f82770226024202bc55b003e152c02b80918482150203cc22709ed015e2ac83cf03ca044c13b80d7047e151200fc00f0aae10a41a98411077e007c2a581f7083e0e4c1f583e90cda189200fc3630aa6153c288855b0086137427b854b048208fc2a08545003e00b601684750221012600783270aad007e1e781e501ad001e018826b0092015c00386350a7617740528001066619241a984a7060e102c3858213049e16640ae85ad0c8207641e780d70d69001e02b826b0122001c0008335014a030c29f859b0e16148c183801f01ca0ddc364401f808e0b12003c05701220124135819b000e034419a80a5018614fc2ef86f30c8e0334330864307a603642d7801f00f103660f286e301af0f9c0a684970932126c26a847308a60e440d382ab0809034616880d0803f102c1838309058a0ddc00f407980f2084a00fc01f01c90246018861f0c6d01de1358001018618da02bc0490062155c2af80d90a92096c2b080570aba0794193850d082e0af42ad83bf0ab20b8c12885410226035a02bc3a300390126018809101b6012431a8599065201da024c0db012200c41358049066a01dc2cd80b500ad012631b80c30091036e04880310aae157c06cc5430ac202f605a808a8123024405e819b006209ac06c80db0186037419a805681bb18cc19781c281b700c405e80d90c6e01fe03f864681b307bc0d9819b04d60e8c00086c9066e030c31b80b10ee902f605e856081af093c2a283e70eb102f611d854a816b0cc415e406b85d6009a028c0c10ac100c62f5806b0062021405a80bd0f52014205ec00f0b890146018810d04ee003c02881df017308fc2d640b78b8a1a7c2cc40b58c3e014204ec0ed043500c601885ea80f305bc03c403b83b600ea03cc20f00f1026e1e881cc812b07e40e34093878e065a045c327011502061e0826680ff0cbc2dd402185920082018c03100d70144007807e80630144018800f00d501d611d83c480d708ec11f85c50b5a02343d4864a8063003c018855e80c3096c15b85dc80a3003c32440318bd6003c12d80b50bb9003e007805107b60d0c018405180a21e5c018405180c60144321800f006201ac2e3806100620e342d783630596105c366823d0b0101ae00780310a7a185c31585610b8e0cdc3408647071a16bc035823d0b02023403684c5040e110c24c826f04e207a40eb81050d160a541a4830080db127c242826f04e207a40eb806c80d7003c018825b01c6177a028c00f0062018c028806186c6191c165868080a308dc32183f30b5e0f1c03a404f87e60aa2016c1d90296068401686b50eca074c028846f0289010e0f2849f08f2048c05b803f0df900760408548801f00c43cb8031001e166c00e804301ae0b62021c59b003a171c02181e504de018c04a806a8087171c0f2825704b6018c2ef81f10cea0884057817b04720f4c02786e0803b166c0078561003a00c40218061019a190a030c71f093211cc24b864f066e07940a886fd041a00e403d808d01ca04942c04043866e079429f862b0c2e14f412b825b00c6177c0fb8221019a088c0bd81950326190c05e80b9096e048427c806108e211cc021864f09320394088809b0b010076018859b001e171c0668643003a018c210804c803b171c135825704b6177c00e809c801f003c2cd864700df1bcc2ef400f8b36191c00780310792018c0fb806f0b8e022404987350b0101be1b182cb082e1b34035c2390b0100ee1e4806e801f166c01d80310ac2191c19b83c900c607dc007806a816f07940e9871f04ee097c08d400f83ee171c03d800f012708f404985ae801f0bdc060800f0a49024e0ec83ad0296095c10682210db6120201dc1ef0076024c13c8542812707bc11082570542158404983cb07e602da01dc59b0062158419b8417077e05ec32381e50076095c137843b0929035e195850c80eb03541f3807509d903560ef83fe819b0cdc28640c388521b22050c50d0c8d024e01880a103de09ac19b841701fa0af40498646814319141968100812709e403585d30326024a04ec09d0ee5024e0508093050902de05b84270a16111422083a8816f00c419b835b09f902d612b82b6803b14b40f78675066e088415e80b9082e04dc0d484f9014205cc00e80e5024206541ee406f829a0f9c10b404d8476089201dc0c10ce900c6018826b05ee005c2df80db0c7d) (ReplayFast.packedGroup 6 0xbbc025406185d61a1c304405783ce0754345404f8162198201ec5a30ed21d22018c429002d008e04480830bfe0d642b640198c0e182402b8603009e162c10885b5004601ec0a080310a9a0834241848108ce111c01e856d01561b2c03980190c01015e027821100460e1c0ba817700ae017e018860880af02ac1298608809f182405e8606807b008c0a0809f012e1534272829102be1da201dc429000100c60618000805b00142d6842b0b4500ae078821a804305440d3401f864e18ba00ec76f0055001e0a986dc800b17ac00f8007000a09042bf810d00621714041801d0c7a0c8c016876b093211a4069803d093a133c24a8677047e16b431385390c2609ac0108129068e10cc1ae83410eb6023a016c01f003a18f401d8057006217140038005048215fc041810d047e16b401682eb04b617742c88645064614740ef804e803b00ec003801f000a090401682eb006203241a983250d0a101c05581ff003900ee00f80310b8a001c00282410afe08fc2d6803b0c81015e00f80310b8a001c00282410afe020c086823f016d00b600f802c804318f4171810a803f001401080bd003d010e0d58098803f001400f80318c3e0012010c005000e032402b80210062010c2c9402180ae001400380c90042010e02f8061008617aa030c32700e9017e19384290e4e0d4c10487b28043001c00280570f2e0084018862f03ca0f4c17180a3022e045414f83f300ca18ca02bc007000a008402b879700c216142ca805f05aa158a030c057000e001401087970062164c19380a70ac6165419181170b2e0b8c372810b093212741ad84ad099e199c374829f068201841564057800e008400280570bd608ec05082410e66079413a849d099e019c19180a300fe0aba033c0670b7d02861e980410062079431885310c1a18bc335811706460b8c38d849b0dde113408a828d0712114c1ae82e90949015e3cb80048043001400380c90bd6008402b83db0812007c39382eb0086178c150837b03561ae404cc40d03fe0a0a02bc007000a17ac01080c90812015c19380430f2e01d628680718542178a021c2eb064e07dc206837b054201c41a98042803310a4198835308fe10441f583e9072612e4336801880af003c2c985bd048208fc2bb85a9021a020c34d40218042102400f832705d601d4045403b83be054c3a5401f84d6007c3cb80168043102412d80210482015c01d832705d601d4033823f0b05019e2cb81e500cd01d621483b480cf010439982770cb212640a884ff08d218e404186548077090417583270e0a077c3a585630af615a401d83a103ee15f423880f70c9e01ec103405780ae01d2010c01f001e090431885930aee054401040578b0a17041e8804100ce09040868566800b0014324401d85d6015c28b801c80af0c9417580570085019e0a680b8800b0014135800f00ce18da002c005006218dc04c83db0cdd02660188637066200142cd80990bbe1bcc0504099806218dc19880050bd607dc04c82a106f6011204cc2eb0d6e010c1a885170ed902461758555074901c6175855503ee0a84025867b010e1cb403883390f66101c206837f05010116175840c80870bac35b8517052d00860f287510ce10016021800504d6019a002c5eb000a190c02180990b3600840a985af000e011411e8581021a020c0e440458042054c2d7800704ae096c33f85df0b0201140fb80830c8e08840bd82f909ce12141034021800e17ac198853f018a177c010858105d60634048402184b60082062c33103ee1a04323838d0b5e08f42c080830042083412b847b0442197c0bd82f88133001432180070086010404c863f022e190c1e8815103ca196204cc3d102a2001c19882eb03ca0e843a584710b0213541aa81c080c30a243d94021821a020c1018270800b010c00380c90b8e0c9c010800505420184340859a80c3001c02185c70042177c13583270c8608ac1e8800704b60c9c175858d0b020794086827501ae03142d74021864e0bac321826b03de019c20b868d0b1a0efc2c0810d018e166c07086810bfa02a404c8647010e13e41f9835b06e60564361818b0f66095c010829d084e0b1c287850b093e114c13980d5039e16bc0268061037d031e20b83bf033601043ba81e5021a07bc29f86590ce2050424c877308d201ec054809901960a9c14340b983b21962051c1e50a5e1bac335409186aa1a241828407012e0a02030c13d01290016193800480930c9c17587408087003c31b401d8696173a003c5eb003a001c2cc80910abe012413580010666031c1a980a306fe010c0a086270a72184c11f81fd0b5a077c03080cd0bba19740bd81b9027e06dc1fc80b90c8a0f5c38c40b98d6a125432d87850936114c33b83f3078e109c20180f105be0b9c0bf4007803a001c2e280c70086052c15f40a38146129c27840918086007400385c50c82054c2d6813b018d010e2f580c7000e00742e280430bba096c10284430932192c05c40438086007406840438bd600742af80490122010a051c2990145010e00e8641003a16641e880070b8a0124135855f0002031c1a9833305ee0d8c31385390c26010c2d284dd038103462af826b00020124066c3330c9a030415081910c39028e051830a80c3007412b85eb00c2157a063c01d0c9102460fb82eb0c9a015e21282a08093))) (q (q (ReplayFast.packedGroup 6 0x2540b682eb00260cf427c80b90bd503de00286090032039205fc7530cc9015600280548037001400d80558dae1b4200dc005066a0154304858b0c1602fc01b801b010d02fe020866080ab015419a851a80ab166c368833500c2061c01b8087017e0152070c0610cc1009e175827d004d021e070808681eb037c0794011862a0c5c1788011014503ce079856b046a1602079c0050ad9034e191846301a503c63a18414809b01342f5403d837600f2077c1bb0ed100b60ab802c81db094c01640eb83d600b2037c1630059007e037801e805703cc01540e781ce08d42a540e987ce1542073c0050a9903960028602818705341e881db05c6030a071c165005903862fe866e81b7017c2a640b58b8a00ee01d8005016a151c34886d0816b00142da80b501b6159a06fc2490059036e12685c6816b036c2de82e3000a02cc33e8585016a170206dc0db0d1900ee002803a81bb08c4016405581460ae419c80a88023015408f80ff0021036e002869081b308fc01640d780c2013a053c061014d035602c851a81a3092c01640cf8c92027c2cd40cd83c204c2065c24d0549031e193801881870f9c29b829081730dfc08e40ab81fe028a016c5af015600b4123859c805b16b401680b9049a030c2b240b9805a02e42d6402d805a16ba062c0610da1030e20a80590d1a01a42d440bd80ae01260248648804b018420a4023804a008a052c23b0e7d006e00d80a48177019420f40b1800a17fa052c0bf0145009e052802701ca05ac37d4083810602c205cc6d10a89023e02c808e80af0014303400f801e015a05bc00f0ca1023600784a0806310ac01840698642023403440b58d221e4c2e240b183b6052c3a780e6815700142d1400f801e18aa054c2eb0ef9013e0278414814f016420a400f801e16e400282470bf501c62158070813b03bc04e400787ce001a051c36306c1007e1bc801e81330d7c00f408b869a007a03ac12b003d01be196801e80cf0ccc00f406586a6007a031c337003d0186217801e80b30cac00f404f8662007a020c429003d005e216801e801f189c0078017009e18aa007c0610b1e003c03886210082154c0f68058808318ac061804080c3003c03d862b00031a9c20984290001014e03d866e802f189c2178052801f189c3158017001e154c1918797003d003e03086270c56018c30d86f9001d018e037862680c3005c313862b003e013c18e80598d1a186a029c0050bf5005e31580530c36005c2c7862700b2188400285fb00b710ac3c9405985a60b3c16683c3051e13d2020c04f0da2189a00bc627059e0b341e5800f08561b442a98041056212a432f8016801f189c00785fa80a718ac029801f016a189a029c62b06c6000411a85e6809f10ac0004017859e0b4c1d34001800a00040308606800317ac00b8607047e168c193801f0c0e005c00c86030002022c2c5404b865e025200fc63d003e18bc007863f0c0208d40314049846a17aa00fc0050b6e0bdc00f8414807716d437c85be806f0c9c33785fd0cf5000e001804e806b000c09340338006188a011c0030eed00560018512801b000c160400b80e601fc1cf4003804614ec006800b000600cc00284e500ce005401d82e307b612c401a8049042a016c02c8053006e0fcc2f1853301260f9c27c824b058500ce29d832f00ce016401b8033092100ee006800b0006019429d86a709f100d6011853b00b600dc01a807b013201d41f083f88047012c001800d0016008c01d800d0006002c29d842b09f1008e00680030016008c279853b065e105429d4029845e17aa011c05300b601642998003001a002c2498067002a0124014800509ca010401184d1020e052c161824908fa043c25a40238006003400584930a76008c0208071079601240c0806700a6016c02c8533000a139400a82430586076c0d2847708ce1bc412284b480470034005800300a6016c02c85330962000c005800d00ce005438b84b5000a13940f6824509a1007600e80228087010c01140a18b12008a04fc681004502661dd8022812f141401140958a1a008a048c17d0045023e347802280ff0f54011407d87ae008a03dc3d9004501d61dc802280e70dec01140718d06008a035c3f30125019e29d80050df214a2032c00d0016000c01d404b806e00cc33d83270a750126290805b00b2014c01a800d000600cc005846d03ee08a4132803b800a1392011c5f10c8e08d40028604804310ac01d400186c600041f383cf0e72137423c814b0f32153200ec37b0d89006e35b800080270bcc05d83148023006c1fd40098546004c004801105020a141824019882e00641a98429083e0fac1f48397083a1acc33c4019882e0f541ed801d004200642c54021800201c200ec2a10121006630080010a9a0c8c19382eb0082006410a85e30bc20a7c35e84b3095a112c265801d0ada0904115401d8d96043c03d85030de9006619382eb0b960064301868f06f60f540488431081a09ec203829908320e6a00cc5cb00021534020860106460c9c1758529070e012414f86bd096612ac2568485089611e426a84cb003a16d420a804b0456105c00c80a90476106c1d7830f012a1b3a00ec54d00820f4c19185fb02a201f401081c103aa079c1a0801d019e008c304406188621a3400b404b8ee601ac030852903ea14340b0817309ca) (ReplayFast.packedGroup 5 0x2f417d80068027166c171808100a5001e003802f000a009c06a80bc800f02d400f80b5017a001401380190856004c1718081012e164c00384d90da900be0028027017a01843ab401f80320b8c040801f02a60f9c30b8637051e001c186831d005d004e0028012805f136c26b83f7095e133c27782ad019a09fc01784a306ba1d7c0464033800602f2018c599010602d2016c005004f0004303401f879a0066321801901c9004604580750021006611a85ee8003182401380b1064e000401380b1003200b401380310161000601985b5000200cc2da807b0b16000c2a6801f01b21782019c0270162031c01380b10066010401a8327005b00b403b403581b600cc0208603009a009c0588327013e030c2c54033804e1a3405840318082013a016c0270162021c01b80ff01460ae41a780a8805702ac18a4027805a16d417b86090062009c078401f829600cc00f4027805a00ac2c585b5004e03bc0a580350522036a01ac02b0b1600b42da8027029600ce3398470804f0bdc01685b50c1200c420a802b0b16009c059832f0a9900ae06d802d0b6a00cc30182f70c1200c404b841500560164171867d004d00ce30483db005a00042da402d814a1822015c3e706de135c27784010e85009e07680f2804b08cc0794021849a03ca00fc0050079006e1e780e88027032c079400981760fac1f480088023026400f400980ca019c004400f801e091c2cd400f800a162a001c003001e001406480110076091c06d401185ee00c4368400f804a000c00d8021000a182430b853d004a000c00d80270076003c05083c107e60cbc20b85fd063a0b8c147809300260f940088039008e0acc27c84ab0266194c26a817102aa02da008c0eb05ee004403781ad02f61ab4270862d0ca61b52008c4f9005a062401a803301be02b2007c59b0c2e14f401280030036009c01d809b09c200442ef805d001d004601280030036009c01d859b013612ac1e7828f063a0b8c156829f000a182419780c10021003e04d84ab079e0c7414782e3056600fc15684c90912003c1fb802f00560274157400f813612ac1e7831d051e0b8c15984ed0912054418687ad07ca06740078263043100960028063004a1822013c0050192036c062804d00430f9c19782e3090e01ac067401b865e006c28d800500bd006e00286090c8603140028609009605b406481870022166c05780510efe177a001c0050192015400d803b01b6091c01080030c8500861c380c9000a036c19a80270829006e2f5802100aa006c002860901c20b8c04a83d1017e0372010c0550042198205fc0bf01d1025602a833501ee146c02a83350c86)) (q (ReplayFast.packedGroup 4 0x6c00f8036800b0004024816d05d60c9c00d82e1060d000605e8001017a011c05e8001017a00f420b832f017a00f4003841706360164002804d001218dc1a28561010a043c17186f50992133432983030512002c012800f03b60f4c0154007817a003405e803b0066001c00480690ac100360308052801302f40098000800f18dc002c00500060014324800900ae005c0088006801317ac002803f06520bac0048035000a00fc19480430031002617681e3009e00d40064005801219242f9864900ae008c01f8015000a014402281ff0bd500562af80310041001601f8041003a009c017803f008a00542f54001800a0002004c03d0cdd001e004800680ab038c0034053811e001a028c15b000d013e05c80068097016c003404780e2001a020c07d000d007600e8006807f01cc003403d80fe001a005c00b000d00de0368006806b0cf4003402f8cd2001a015c091000d009e35c8006804b05a4003402380461922003c005004e001c06e85ea804700140688026803f1e2c01187b280370cec00cc02b0621001e05e8005004e001c0534013804a17aa003c007017a00140138013016a000c00c82470ac10066061801880270064003814d05c601e400d4007800a009c01480070026001401380d70179004e05e8007016a00640098005004e) (ReplayFast.packedGroup 2 0x2d00520004001804880030124053800101ce1582000c001000a012401d801300d2020c31b804b0b2500060688561000a0004024803b01a20f1c1f98637011203d408783450166068c36680d30b36073c01c805503690016000804902da001417583270cde)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 5 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h36 h43 h56 h58 h60 h61 h63 h64 h92 h94 h100 h107 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u63 (R u61 (R u57 Z3106 57) 61) 63)
  have u53 := (R u63 (R u61 (R u57 Z3116 57) 61) 63)
  have u45 := (R u63 (R u61 (R u57 Z3117 57) 61) 63)
  have u29 := (R u63 (R u61 (R u57 Z3118 57) 61) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1288,(R (R u56 Z2883 56) u64 64),Z4072⟩,⟨Z450,(R u101 (R u65 Z1692 65) 101),Z3568,Z450⟩,⟨(R u71 Z751 71),(R (R Z2142 u41 41) u58 58),Z3875,(R u71 Z751 71)⟩,⟨Z926,(R u121 Z2525 121),(R Z3978 u62 62),Z926⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1389 u92 92) u123 123),(R u63 (R u61 Z3225 61) 63),Z4120⟩,⟨Z480,(R Z1791 u43 43),Z3620,Z480⟩,⟨Z791,(R u36 Z2238 36),Z3906,Z791⟩,⟨(R Z992 u28 28),(R Z2593 u122 122),(R Z4001 u29 29),(R Z992 u28 28)⟩⟩,⟨⟨(R u36 Z161 36),(R u94 Z1536 94),Z3331,(R Z4155 u60 60)⟩,⟨(R u107 Z529 107),(R u101 Z1898 101),Z3712,(R u107 Z529 107)⟩,⟨Z864,Z2329,Z3939,Z864⟩,⟨(R u7 Z1137 7),(R u56 Z2648 56),Z4028,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u63 Z1571 63),Z3433,(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z596 u92 92),(R u56 Z2025 56),Z3786,(R Z596 u92 92)⟩,⟨Z899,(R Z2432 u127 127),(R Z3958 u62 62),Z899⟩,⟨(R u56 Z1198 56),(R u101 Z2738 101),(R Z4050 u29 29),(R u56 Z1198 56)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1312 u25 25) u28 28) u58 58),(R u121 Z2943 121),(R Z4077 u62 62)⟩,⟨Z456,Z1712,Z3574,Z456⟩,⟨Z768,(R Z2167 u122 122),Z3883,Z768⟩,⟨Z944,Z2560,(R Z3983 u29 29),Z944⟩⟩,⟨⟨Z88,(R Z1393 u123 123),Z3302,(R Z4127 u60 60)⟩,⟨Z486,(R u36 Z1825 36),Z3652,Z486⟩,⟨Z802,(R u107 Z2253 107),Z3910,Z802⟩,⟨Z1000,(R (R Z2616 u49 49) u59 59),Z4008,Z1000⟩⟩,⟨⟨Z184,(R u94 Z1540 94),Z3337,(R (R Z4165 u60 60) u62 62)⟩,⟨Z546,(R u101 Z1938 101),Z3759,Z546⟩,⟨Z873,Z2347,Z3943,Z873⟩,⟨(R u71 Z1172 71),(R u56 Z2654 56),(R Z4034 u29 29),(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z344 7),(R Z1603 u127 127),Z3439,(R u7 Z344 7)⟩,⟨(R Z678 u30 30),(R u56 Z2031 56),Z3823,(R Z678 u30 30)⟩,⟨Z905,(R Z2456 u64 64),Z3963,Z905⟩,⟨(R u56 Z1202 56),Z2784,(R Z4055 u29 29),(R u56 Z1202 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u94 Z1331 94),(R (R Z3099 u122 122) u123 123),Z4092⟩,⟨Z467,(R u36 Z1727 36),Z3579,Z467⟩,⟨Z772,(R (R u107 Z2217 107) u123 123),Z3895,Z772⟩,⟨Z952,(R Z2567 u58 58),Z3989,Z952⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u94 Z1528 94),(R (R Z3314 u120 120) u127 127),Z4134⟩,⟨Z496,(R u36 Z1843 36),Z3658,Z496⟩,⟨Z810,Z2261,Z3921,Z810⟩,⟨(R Z1020 u92 92),Z2630,Z4017,(R Z1020 u92 92)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u94 Z1545 94),Z3384,(R u7 (R Z317 u5 5) 7)⟩,⟨(R Z571 u28 28),(R u37 (R u7 Z1973 7) 37),Z3763,(R Z571 u28 28)⟩,⟨Z879,Z2366,Z3947,Z879⟩,⟨Z1184,(R u36 Z2663 36),Z4039,Z1184⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z1629 u28 28) u30 30) u64 64),Z3509,(R u65 Z415 65)⟩,⟨(R u7 Z723 7),(R u121 (R u107 Z2102 107) 121),Z3829,(R u7 Z723 7)⟩,⟨Z909,(R Z2461 u64 64),Z3967,Z909⟩,⟨(R u121 Z1268 121),Z2806,(R Z4060 u29 29),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨Z61,(R (R (R Z1363 u25 25) u28 28) u59 59),Z3198,(R Z4100 u62 62)⟩,⟨Z476,Z1758,Z3616,Z476⟩,⟨Z778,(R (R u107 Z2222 107) u123 123),Z3900,Z778⟩,⟨Z966,Z2583,(R Z3996 u60 60),Z966⟩⟩,⟨⟨Z141,(R u94 Z1532 94),Z3322,Z4147⟩,⟨Z522,(R u101 Z1891 101),Z3670,Z522⟩,⟨(R u65 Z845 65),(R u101 Z2304 101),(R Z3933 u60 60),(R u65 Z845 65)⟩,⟨Z1067,(R Z2644 u123 123),Z4023,Z1067⟩⟩,⟨⟨(R u71 Z327 71),Z1559,Z3424,(R u71 Z327 71)⟩,⟨Z579,(R u101 (R u71 Z2000 71) 101),Z3780,Z579⟩,⟨Z892,Z2374,Z3953,Z892⟩,⟨Z1193,Z2682,Z4044,Z1193⟩⟩,⟨⟨Z436,(R u94 Z1636 94),Z3515,Z436⟩,⟨(R u71 Z740 71),Z2135,Z3854,(R u71 Z740 71)⟩,⟨Z916,Z2484,Z3973,Z916⟩,⟨(R u121 Z1276 121),(R (R Z2856 u120 120) u127 127),Z4066,(R u121 Z1276 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1309 u25 25) u28 28) u30 30),(R (R u56 Z2884 56) u64 64),Z4073⟩,⟨Z452,(R u101 (R u65 Z1698 65) 101),Z3569,Z452⟩,⟨Z758,(R Z2143 u58 58),Z3880,Z758⟩,⟨Z928,(R u121 Z2529 121),Z3980,Z928⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1390 u92 92) u123 123),(R u63 (R u61 Z3227 61) 63),Z4121⟩,⟨Z481,(R Z1814 u100 100),Z3644,Z481⟩,⟨Z795,(R u36 Z2241 36),(R Z3907 u29 29),Z795⟩,⟨(R Z994 u28 28),Z2594,Z4002,(R Z994 u28 28)⟩⟩,⟨⟨Z178,(R u94 Z1537 94),Z3333,(R Z4156 u62 62)⟩,⟨(R u107 Z535 107),(R u101 (R Z1904 u69 69) 101),Z3713,(R u107 Z535 107)⟩,⟨Z866,Z2340,Z3940,Z866⟩,⟨(R u71 Z1163 71),(R u36 Z2650 36),Z4029,(R u71 Z1163 71)⟩⟩,⟨⟨Z334,(R u63 Z1572 63),Z3434,Z334⟩,⟨(R Z597 u92 92),(R u56 (R u36 Z2028 36) 56),Z3787,(R Z597 u92 92)⟩,⟨Z902,Z2435,Z3960,Z902⟩,⟨Z1199,Z2753,(R Z4051 u29 29),Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1313 u25 25) u30 30) u58 58),(R u121 Z2944 121),Z4082⟩,⟨Z457,(R u36 Z1723 36),Z3575,Z457⟩,⟨Z769,(R Z2169 u122 122),Z3884,Z769⟩,⟨Z945,(R (R Z2562 u49 49) u58 58),Z3984,Z945⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u94 Z1475 94),Z3303,(R Z4128 u62 62)⟩,⟨Z487,(R u36 Z1831 36),Z3653,Z487⟩,⟨Z803,(R u107 Z2255 107),Z3914,Z803⟩,⟨Z1006,(R (R Z2618 u49 49) u59 59),Z4010,Z1006⟩⟩,⟨⟨(R Z190 u100 100),(R u94 Z1541 94),Z3339,(R Z190 u100 100)⟩,⟨(R Z567 u28 28),Z1958,Z3760,(R Z567 u28 28)⟩,⟨Z875,Z2356,(R Z3944 u29 29),Z875⟩,⟨(R u71 Z1174 71),(R u36 Z2657 36),Z4035,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z365 71),Z1606,Z3452,(R u71 Z365 71)⟩,⟨Z705,(R u121 (R u107 Z2093 107) 121),Z3826,Z705⟩,⟨Z906,(R Z2458 u64 64),(R Z3964 u29 29),Z906⟩,⟨Z1219,Z2796,(R Z4056 u29 29),Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1338 u92 92) u122 122),(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z4097 u60 60)⟩,⟨Z469,(R u36 Z1728 36),Z3613,Z469⟩,⟨Z774,(R (R u107 Z2219 107) u123 123),Z3896,Z774⟩,⟨Z958,Z2568,Z3990,Z958⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u94 Z1529 94),(R (R Z3315 u120 120) u127 127),Z4135⟩,⟨Z499,(R u36 Z1844 36),Z3660,Z499⟩,⟨Z811,Z2262,Z3922,Z811⟩,⟨(R Z1021 u92 92),Z2636,(R Z4018 u29 29),(R Z1021 u92 92)⟩⟩,⟨⟨(R u71 Z319 71),(R u94 Z1546 94),Z3385,(R u71 Z319 71)⟩,⟨(R Z572 u28 28),(R u37 (R u7 Z1974 7) 37),Z3764,(R Z572 u28 28)⟩,⟨Z882,Z2367,Z3949,Z882⟩,⟨Z1187,(R u56 (R u36 Z2666 36) 56),Z4040,Z1187⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z1630 u30 30) u64 64),Z3510,(R u65 Z421 65)⟩,⟨(R u7 Z725 7),(R u121 (R u107 Z2106 107) 121),Z3830,(R u7 Z725 7)⟩,⟨Z910,Z2464,Z3969,Z910⟩,⟨(R u121 Z1270 121),(R u63 (R u56 Z2811 56) 63),(R (R Z4062 u29 29) u60 60),(R u121 Z1270 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z1364 u25 25) u28 28) u59 59),(R u94 Z3200 94),Z4114⟩,⟨Z477,(R Z1760 u100 100),Z3617,Z477⟩,⟨Z780,Z2223,Z3902,Z780⟩,⟨Z970,(R Z2588 u122 122),(R Z3997 u62 62),Z970⟩⟩,⟨⟨Z158,(R u94 Z1533 94),Z3323,Z4148⟩,⟨(R u107 Z523 107),(R u101 Z1892 101),Z3707,(R u107 Z523 107)⟩,⟨(R u65 Z849 65),(R u101 Z2307 101),(R Z3934 u60 60),(R u65 Z849 65)⟩,⟨Z1076,(R Z2645 u123 123),Z4024,Z1076⟩⟩,⟨⟨(R u71 Z328 71),(R u63 Z1560 63),Z3425,(R u71 Z328 71)⟩,⟨(R Z593 u92 92),Z2011,Z3782,(R Z593 u92 92)⟩,⟨Z894,Z2382,Z3954,Z894⟩,⟨(R u56 Z1195 56),Z2688,Z4045,(R u56 Z1195 56)⟩⟩,⟨⟨Z440,Z1641,Z3563,Z440⟩,⟨(R u71 Z746 71),(R (R Z2138 u41 41) u58 58),Z3861,(R u71 Z746 71)⟩,⟨Z917,(R u121 Z2516 121),Z3974,Z917⟩,⟨(R u121 Z1277 121),(R u56 Z2866 56),Z4068,(R u121 Z1277 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R u56 Z2885 56) u64 64),Z4074⟩,⟨Z453,(R u101 (R u65 Z1703 65) 101),Z3570,Z453⟩,⟨Z761,(R Z2164 u122 122),Z3881,Z761⟩,⟨Z935,(R u121 Z2532 121),Z3981,Z935⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1391 u92 92) u123 123),(R u63 Z3231 63),Z4123⟩,⟨Z482,(R u36 Z1822 36),Z3645,Z482⟩,⟨Z797,(R u107 Z2250 107),(R Z3908 u29 29),Z797⟩,⟨(R Z995 u28 28),Z2613,Z4004,(R Z995 u28 28)⟩⟩,⟨⟨Z179,(R u94 Z1538 94),Z3334,(R Z4159 u60 60)⟩,⟨(R u107 Z538 107),(R u101 Z1936 101),Z3715,(R u107 Z538 107)⟩,⟨Z868,Z2342,Z3941,Z868⟩,⟨(R u71 Z1165 71),Z2651,(R Z4031 u60 60),(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z339 7),Z1580,Z3436,(R u7 Z339 7)⟩,⟨(R Z598 u92 92),(R u36 Z2029 36),Z3789,(R Z598 u92 92)⟩,⟨Z903,Z2437,Z3961,Z903⟩,⟨(R u56 Z1200 56),(R u56 Z2765 56),(R Z4052 u29 29),(R u56 Z1200 56)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4085⟩,⟨Z459,(R u36 Z1724 36),Z3577,Z459⟩,⟨Z770,(R u107 Z2198 107),Z3885,Z770⟩,⟨Z947,(R (R Z2563 u49 49) u58 58),Z3986,Z947⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1499 u125 125),Z3306,(R Z4129 u62 62)⟩,⟨Z491,(R u36 Z1839 36),Z3654,Z491⟩,⟨Z807,(R u107 Z2256 107),Z3918,Z807⟩,⟨(R Z1017 u92 92),(R (R Z2620 u49 49) u59 59),(R Z4014 u60 60),(R Z1017 u92 92)⟩⟩,⟨⟨Z247,(R u94 Z1542 94),Z3341,Z247⟩,⟨(R Z569 u28 28),(R u37 (R u7 Z1962 7) 37),Z3761,(R Z569 u28 28)⟩,⟨Z877,Z2358,Z3945,Z877⟩,⟨(R u71 Z1175 71),(R u56 (R u36 Z2659 36) 56),Z4036,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1627 u28 28) u30 30),Z3469,(R u71 Z368 71)⟩,⟨(R u7 Z710 7),(R u121 Z2096 121),Z3827,(R u7 Z710 7)⟩,⟨Z907,(R Z2459 u64 64),Z3965,Z907⟩,⟨(R Z1232 u120 120),Z2797,(R Z4058 u29 29),(R Z1232 u120 120)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1341,(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z4098 u60 60)⟩,⟨Z470,Z1729,Z3614,Z470⟩,⟨Z776,(R (R u107 Z2220 107) u123 123),Z3897,Z776⟩,⟨Z961,Z2570,Z3992,Z961⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u94 Z1530 94),Z3319,(R Z4137 u60 60)⟩,⟨(R Z515 u43 43),(R (R (R u37 (R Z1888 u5 5) 37) u45 45) u53 53),Z3663,(R Z515 u43 43)⟩,⟨(R u1 Z814 1),Z2265,Z3926,(R u1 Z814 1)⟩,⟨(R Z1022 u92 92),(R Z2641 u123 123),Z4019,(R Z1022 u92 92)⟩⟩,⟨⟨(R u71 Z320 71),(R u94 Z1550 94),Z3386,(R u71 Z320 71)⟩,⟨Z576,(R u101 (R u71 Z1997 71) 101),Z3776,Z576⟩,⟨Z884,Z2368,Z3950,Z884⟩,⟨(R u56 Z1189 56),Z2675,Z4041,(R u56 Z1189 56)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z1631 u28 28) u64 64),Z3512,(R u65 Z424 65)⟩,⟨(R u71 Z736 71),(R u121 Z2109 121),Z3831,(R u71 Z736 71)⟩,⟨Z912,Z2471,Z3970,Z912⟩,⟨(R u121 Z1271 121),(R u56 Z2813 56),(R (R Z4063 u29 29) u62 62),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z1365 u25 25) u28 28) u59 59),(R u94 Z3204 94),Z4115⟩,⟨Z478,(R Z1761 u100 100),Z3618,Z478⟩,⟨Z785,(R u36 Z2234 36),Z3904,Z785⟩,⟨Z976,(R Z2589 u122 122),Z3999,Z976⟩⟩,⟨⟨(R u36 Z159 36),(R u94 Z1534 94),Z3327,(R Z4150 u60 60)⟩,⟨Z525,(R u101 Z1895 101),Z3708,Z525⟩,⟨(R u65 Z856 65),(R u101 Z2317 101),(R Z3935 u62 62),(R u65 Z856 65)⟩,⟨Z1088,(R Z2646 u123 123),Z4025,Z1088⟩⟩,⟨⟨(R u71 Z331 71),(R u63 Z1562 63),Z3427,(R u71 Z331 71)⟩,⟨Z594,(R u36 Z2022 36),Z3783,Z594⟩,⟨Z895,(R u63 Z2392 63),Z3955,Z895⟩,⟨Z1196,(R (R Z2696 u100 100) u120 120),(R Z4047 u60 60),Z1196⟩⟩,⟨⟨Z443,(R u94 Z1648 94),Z3564,Z443⟩,⟨(R u71 Z748 71),(R (R Z2140 u41 41) u58 58),Z3866,(R u71 Z748 71)⟩,⟨Z919,(R u121 Z2519 121),Z3975,Z919⟩,⟨(R u121 Z1279 121),(R (R u56 Z2880 56) u64 64),Z4069,(R u121 Z1279 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R u121 Z2942 121),(R Z4076 u60 60)⟩,⟨Z454,(R u101 (R u65 Z1704 65) 101),Z3572,Z454⟩,⟨Z765,(R Z2166 u122 122),Z3882,Z765⟩,⟨Z943,Z2541,Z3982,Z943⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1392 u92 92) u123 123),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z4126 u60 60)⟩,⟨Z485,(R u36 Z1824 36),Z3651,Z485⟩,⟨Z801,(R u107 Z2252 107),Z3909,Z801⟩,⟨(R Z996 u28 28),(R (R Z2615 u49 49) u59 59),Z4007,(R Z996 u28 28)⟩⟩,⟨⟨Z181,(R u94 Z1539 94),Z3335,(R Z4160 u62 62)⟩,⟨Z540,(R u101 Z1937 101),Z3758,Z540⟩,⟨Z869,Z2344,Z3942,Z869⟩,⟨(R u71 Z1169 71),(R u56 (R u36 Z2653 36) 56),(R Z4032 u62 62),(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z340 7),Z1590,Z3437,(R u7 Z340 7)⟩,⟨(R Z647 u69 69),(R u56 (R u36 Z2030 36) 56),Z3792,(R Z647 u69 69)⟩,⟨Z904,Z2439,Z3962,Z904⟩,⟨(R u56 Z1201 56),(R u56 Z2766 56),(R Z4054 u29 29),(R u56 Z1201 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u94 Z1319 94),Z3095,Z4090⟩,⟨Z460,(R u36 Z1726 36),Z3578,Z460⟩,⟨Z771,(R u107 Z2205 107),Z3886,Z771⟩,⟨Z948,(R (R Z2565 u49 49) u58 58),Z3988,Z948⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u94 Z1527 94),Z3309,Z4133⟩,⟨Z493,(R u36 Z1840 36),Z3656,Z493⟩,⟨Z808,(R u107 Z2259 107),Z3920,Z808⟩,⟨(R Z1018 u92 92),Z2623,(R Z4015 u62 62),(R Z1018 u92 92)⟩⟩,⟨⟨Z264,(R u94 Z1544 94),Z3382,Z264⟩,⟨(R Z570 u28 28),(R u37 (R u7 Z1971 7) 37),Z3762,(R Z570 u28 28)⟩,⟨Z878,Z2361,Z3946,Z878⟩,⟨Z1182,(R u56 Z2660 56),Z4037,Z1182⟩⟩,⟨⟨Z386,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3501,Z386⟩,⟨(R u7 Z713 7),(R u121 Z2100 121),Z3828,(R u7 Z713 7)⟩,⟨Z908,(R Z2460 u64 64),Z3966,Z908⟩,⟨(R u121 Z1265 121),(R Z2803 u120 120),(R Z4059 u29 29),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1358,(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z4099 u62 62)⟩,⟨Z473,Z1755,Z3615,Z473⟩,⟨Z777,(R (R u107 Z2221 107) u123 123),Z3898,Z777⟩,⟨Z964,Z2579,Z3993,Z964⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u94 Z1531 94),Z3321,(R Z4138 u62 62)⟩,⟨(R Z519 u43 43),(R u101 Z1889 101),Z3665,(R Z519 u43 43)⟩,⟨(R u65 Z840 65),Z2268,Z3928,(R u65 Z840 65)⟩,⟨Z1060,(R Z2642 u123 123),Z4021,Z1060⟩⟩,⟨⟨(R u71 Z321 71),Z1553,Z3390,(R u71 Z321 71)⟩,⟨Z577,(R u101 (R u71 Z1999 71) 101),Z3778,Z577⟩,⟨Z891,Z2372,Z3951,Z891⟩,⟨(R u56 Z1191 56),Z2677,Z4043,(R u56 Z1191 56)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3514,(R u65 Z430 65)⟩,⟨(R u71 Z739 71),Z2117,Z3832,(R u71 Z739 71)⟩,⟨Z914,Z2477,Z3971,Z914⟩,⟨(R u121 Z1274 121),(R u63 (R u56 Z2815 56) 63),Z4065,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1366 u28 28) u59 59),(R (R Z3205 u122 122) u125 125),Z4119⟩,⟨Z479,Z1765,Z3619,Z479⟩,⟨Z790,Z2236,Z3905,Z790⟩,⟨(R Z991 u28 28),(R Z2591 u122 122),Z4000,(R Z991 u28 28)⟩⟩,⟨⟨(R u36 Z160 36),(R u94 Z1535 94),Z3328,(R Z4151 u62 62)⟩,⟨(R u107 Z526 107),(R u101 Z1896 101),Z3710,(R u107 Z526 107)⟩,⟨Z859,(R Z2325 u125 125),(R Z3936 u62 62),Z859⟩,⟨Z1125,Z2647,Z4027,Z1125⟩⟩,⟨⟨(R u71 Z332 71),(R u63 Z1563 63),Z3432,(R u71 Z332 71)⟩,⟨(R Z595 u92 92),(R u56 (R u36 Z2023 36) 56),Z3784,(R Z595 u92 92)⟩,⟨Z897,(R u107 Z2409 107),(R Z3957 u60 60),Z897⟩,⟨(R u56 Z1197 56),(R u101 Z2729 101),(R Z4048 u62 62),(R u56 Z1197 56)⟩⟩,⟨⟨Z446,(R u37 (R u1 Z1672 1) 37),Z3566,Z446⟩,⟨(R u71 Z749 71),(R (R Z2141 u41 41) u58 58),Z3868,(R u71 Z749 71)⟩,⟨Z922,(R u121 Z2523 121),(R Z3977 u60 60),Z922⟩,⟨(R u121 Z1280 121),(R (R u56 Z2881 56) u64 64),Z4070,(R u121 Z1280 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2478513 ok2478513)
