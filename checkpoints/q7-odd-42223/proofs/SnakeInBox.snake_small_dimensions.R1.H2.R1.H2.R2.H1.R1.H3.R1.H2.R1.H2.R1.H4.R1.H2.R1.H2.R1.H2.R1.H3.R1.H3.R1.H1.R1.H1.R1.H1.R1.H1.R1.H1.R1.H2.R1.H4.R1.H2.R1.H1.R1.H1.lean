import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2471089 : Store4 := (node (node (node (node (node (lf 286725) (lf 1384489) (lf 1712209) (lf 3244315)) (node (lf 385055) (lf 12953460905) (lf 123160269275294) (lf 1105999)) (node (lf 13745439023113) (lf 16980074653) (lf 15638257833) (lf 16912842876)) (node (lf 123708011454617) (lf 1459208065542299652) (lf 8389615723) (lf 15033172054))) (node (node (lf 13221568645) (lf 8560118009301034123428) (lf 1613973) (lf 3211583)) (node (lf 5436088337) (lf 29140413874196) (lf 6913040483) (lf 10201194520)) (node (lf 7969822190145161576596) (lf 35738356244511) (lf 68726792478821) (lf 109963377180726)) (node (lf 55528894275619) (lf 126457663250566) (lf 2089087) (lf 55528894275619))) (node (node (lf 40134926016521) (lf 1433647) (lf 6510288921) (lf 3178833)) (node (lf 225194276496244755) (lf 104465954168982) (lf 129757741613220) (lf 1695900)) (node (lf 6375596055) (lf 106115691405495) (lf 139104127590573) (lf 126456320278586)) (node (lf 99517145063557) (lf 8560262142083443753096) (lf 17249050849) (lf 99517145063557))) (node (node (lf 7379382255801213173892) (lf 16040583343) (lf 15101304989) (lf 3244399)) (node (lf 1237015) (lf 1531963) (lf 130857387475110) (lf 123156577386536)) (node (lf 53330676293657) (lf 1581121) (lf 16040960233) (lf 125357748158536)) (node (lf 56628540153895) (lf 7315628109) (lf 3162383) (lf 56628540153895)))) (node (node (node (lf 1335429) (lf 216195324652584968) (lf 12396576851988690042896) (lf 3178789)) (node (lf 1187975) (lf 3959857203) (lf 53332690051105) (lf 15301927012)) (node (lf 396334361072549908) (lf 12953428125) (lf 128108474212521) (lf 105565196386356)) (node (lf 2617548835) (lf 13490495621) (lf 8523833435) (lf 17046683734))) (node (node (lf 13221798021) (lf 8560118009301034107016) (lf 51682952798278) (lf 3350935)) (node (lf 10805715081) (lf 1499191) (lf 6913024035) (lf 125354526933016)) (node (lf 1270064574955216914) (lf 69823350956087) (lf 16980484331) (lf 123157516910646)) (node (lf 55528894275589) (lf 3837319128084159971396) (lf 69827176546366) (lf 55528894275589))) (node (node (lf 9740205152083120300036) (lf 7449485359) (lf 14564270233) (lf 3244381)) (node (lf 1243006692703223812) (lf 101717107974313) (lf 61029808365639) (lf 15436316774)) (node (lf 14966595743) (lf 140200686117047) (lf 1957999) (lf 12885549120)) (node (lf 125906229502117) (lf 876623) (lf 3162371) (lf 125906229502117))) (node (node (lf 95117487743109) (lf 1369121227842846736) (lf 1826911) (lf 3252619)) (node (lf 47830836387863) (lf 549473243359428634) (lf 57731273498665) (lf 139649252048936)) (node (lf 88521357631641) (lf 35738289045536) (lf 17248886993) (lf 704591)) (node (lf 10847144907794660253730) (lf 15906611405) (lf 3293455) (lf 10847144907794660253730)))) (node (node (node (lf 1409359877) (lf 468400752277356552) (lf 14027432081) (lf 3309863)) (node (lf 1302663) (lf 3691405347) (lf 436900846807679008) (lf 10470227992)) (node (lf 119307280507029) (lf 16980025517) (lf 7449976939) (lf 12080300084)) (node (lf 3615787041520735256611) (lf 15369543813) (lf 2072701) (lf 139653010145376))) (node (node (lf 1368199) (lf 102815948431523) (lf 1777753) (lf 3227975)) (node (lf 14027071633) (lf 34088551858214) (lf 59930162274341) (lf 11275567144)) (node (lf 8117288054694580748428) (lf 69823216705591) (lf 139104127639725) (lf 139650191573046)) (node (lf 99517145063587) (lf 3837319128084159954952) (lf 140754603065534) (lf 99517145063587))) (node (node (lf 92919001325701) (lf 7449600047) (lf 6241869851) (lf 3244383)) (node (lf 10537345173) (lf 101717107875993) (lf 495453140528414758) (lf 98967321215016)) (node (lf 14966579351) (lf 105015911309471) (lf 13503584176538449985582) (lf 125357211287616)) (node (lf 8412490009117514285188) (lf 1925327) (lf 3252619) (lf 8412490009117514285188))) (node (node (lf 112711552835717) (lf 106114751783081) (lf 53332690001951) (lf 1278087)) (node (lf 10256632915856673923090) (lf 12953542829) (lf 7047258185) (lf 12886310976)) (node (lf 123708011454623) (lf 17248559295) (lf 1153052362329948336) (lf 15301640271)) (node (lf 127005338443943) (lf 663631) (lf 3227925) (lf 127005338443943)))) (node (node (node (lf 4630683653) (lf 97318121824393) (lf 15101206673) (lf 3178801)) (node (lf 2214731785) (lf 29140480991253) (lf 9445746397716005191840) (lf 100065759117336)) (node (lf 119309428007063) (lf 1135012671697289372) (lf 16040960235) (lf 138550545711156)) (node (lf 93469629776035) (lf 1468220762757857351) (lf 8389607516) (lf 138553901154406))) (node (node (lf 40133852209157) (lf 1053944579064430763) (lf 5973401673) (lf 3244363)) (node (lf 1812111379) (lf 105015777091751) (lf 130307766132933) (lf 12483526714)) (node (lf 6375612447) (lf 69823216672799) (lf 16980484301) (lf 13893058618)) (node (lf 125906229436579) (lf 7969930299079227113608) (lf 17249067261) (lf 125906229436579))) (node (node (lf 110511187435657) (lf 12819226795) (lf 1567305453124927564) (lf 3178861)) (node (lf 10537312389) (lf 106115288604825) (lf 130857454854342) (lf 109962437656616)) (node (lf 53328528793625) (lf 140200551833775) (lf 16040911023) (lf 13422420040)) (node (lf 30239321546787) (lf 6241787981) (lf 3326211) (lf 30239321546787))) (node (node (lf 918828892453732493) (lf 11879686313) (lf 105784551419033653416149022) (lf 12214919222)) (node (lf 86871620378758) (lf 12550840477) (lf 15638257893) (lf 1409110)) (node (lf 123705863938193) (lf 9445602264933327044768) (lf 1007667) (lf 16912449615)) (node (lf 6715398561535624495238) (lf 1712335) (lf 3227927) (lf 6715398561535624495238))))) (node (node (node (node (lf 286739) (lf 26940786663461) (lf 53331750395977) (lf 3326235)) (node (lf 647199) (lf 11879653521) (lf 139652943691934) (lf 1695879)) (node (lf 48930482233367) (lf 12953493677) (lf 128108608430249) (lf 17047060606)) (node (lf 123708011454609) (lf 13758963909) (lf 8389615707) (lf 15301640278))) (node (node (lf 11074117765) (lf 8560081976655523119240) (lf 120960776175764) (lf 3244351)) (node (lf 5436219409) (lf 3557064724) (lf 7181475939) (lf 13892780056)) (node (lf 7969822186296669536392) (lf 69823350956091) (lf 68726792429645) (lf 12214460470)) (node (lf 29139809902597) (lf 1646665) (lf 69827243663423) (lf 29139809902597))) (node (node (lf 40134926082057) (lf 3288719403) (lf 5973286937) (lf 3244369)) (node (lf 1220629) (lf 101167352037526) (lf 1062977070777794724) (lf 1278038)) (node (lf 6375858207) (lf 140200686117051) (lf 130307497500845) (lf 138550948364346)) (node (lf 125906229469349) (lf 647245) (lf 17249050817) (lf 125906229469349))) (node (node (lf 7379454313395251101828) (lf 1450033) (lf 16980353229) (lf 3285391)) (node (lf 30238247673875) (lf 279255615845777434) (lf 1908841) (lf 125355600674856)) (node (lf 53330676293649) (lf 35738356162593) (lf 17248936169) (lf 126457259802696)) (node (lf 56628540137507) (lf 14027432133) (lf 3211535) (lf 56628540137507)))) (node (node (node (lf 1335431) (lf 468400752277372964) (lf 12396644407632502292496) (lf 3227941)) (node (lf 1302673) (lf 3557187619) (lf 53332689952801) (lf 15436144742)) (node (lf 396334361072549896) (lf 16980123821) (lf 15638012073) (lf 109963242962996)) (node (lf 2885984291) (lf 125907571875973) (lf 8523833403) (lf 125359358771296))) (node (node (lf 7231862348606289805445) (lf 1400875) (lf 51682952798230) (lf 3178821)) (node (lf 11879456905) (lf 34638307680295) (lf 1876069) (lf 126454038577176)) (node (lf 1270064576834289691) (lf 69823350956079) (lf 15906726061) (lf 125356540198966)) (node (lf 10773348921001831055364) (lf 3246987285079943315464) (lf 69827176415294) (lf 10773348921001831055364))) (node (node (lf 84122371432581) (lf 7449468971) (lf 123709622395033) (lf 3277149)) (node (lf 1243022085866012676) (lf 101717107974297) (lf 61029808365607) (lf 16912711804)) (node (lf 10671579287) (lf 140200686117039) (lf 69826438324327) (lf 13893107776)) (node (lf 125905692565637) (lf 876635) (lf 3187075) (lf 125905692565637))) (node (node (lf 95118293082253) (lf 1369129474381430800) (lf 53332690034775) (lf 3187075)) (node (lf 47832447000599) (lf 549471593488007194) (lf 7047274569) (lf 12081004596)) (node (lf 123705863954589) (lf 4362469408) (lf 1153052362330144976) (lf 1695830)) (node (lf 100616656707747) (lf 15906480269) (lf 3326223) (lf 100616656707747)))) (node (node (node (lf 2483101701) (lf 97318121824421) (lf 15101206729) (lf 3326247)) (node (lf 1433735) (lf 3691405331) (lf 436899747296051232) (lf 92369177608216)) (node (lf 88520954929289) (lf 16980025501) (lf 7315742819) (lf 123157382692916)) (node (lf 11208532131) (lf 1026932878649892996) (lf 68727732019293) (lf 126459138850916))) (node (node (lf 1630343) (lf 129204227498147) (lf 53332287348809) (lf 3342663)) (node (lf 14027202705) (lf 34088551858198) (lf 486445941139456068) (lf 1409180)) (node (lf 2214846491) (lf 69823216705583) (lf 16980484325) (lf 105565599039546)) (node (lf 125905424130211) (lf 114912455598217) (lf 140754602934462) (lf 125905424130211))) (node (node (lf 110511187370117) (lf 11879702695) (lf 1810525) (lf 3277151)) (node (lf 99516071190661) (lf 106115288703145) (lf 468430992672604198) (lf 100066832859176)) (node (lf 14966841503) (lf 140200551866551) (lf 16040943847) (lf 126456722931776)) (node (lf 8412526040113556504708) (lf 15705161932) (lf 3260675) (lf 8412526040113556504708))) (node (node (lf 112711552966797) (lf 11879702697) (lf 69825498701855) (lf 11275395112)) (node (lf 10256777031044749778962) (lf 12953542813) (lf 7047258153) (lf 13423181896)) (node (lf 88521223381137) (lf 141300197744817) (lf 1153052362061512880) (lf 15302516836)) (node (lf 127005875314855) (lf 647239) (lf 3277077) (lf 127005875314855)))) (node (node (node (lf 4630814725) (lf 101716705222821) (lf 8265082710607389065360) (lf 3244337)) (node (lf 3288473609) (lf 3557179428) (lf 9445746397716005126304) (lf 102264782405656)) (node (lf 119309428072601) (lf 1564735) (lf 15906726059) (lf 139650057355316)) (node (lf 1351717) (lf 1468229558850879559) (lf 68727664902236) (lf 139653412798566))) (node (node (lf 40134925950981) (lf 1053944579064422562) (lf 48934106505241) (lf 3260747)) (node (lf 3422724115) (lf 105015642742935) (lf 129757943210180) (lf 12886179904)) (node (lf 2080595991) (lf 96111964126363120197550110) (lf 16980484269) (lf 12482953274)) (node (lf 99517413531813) (lf 8560226109437932765320) (lf 17249067233) (lf 99517413531813))) (node (node (lf 110512261177481) (lf 16040452267) (lf 1567320846287716428) (lf 3244397)) (node (lf 12147990677) (lf 864792845495992488) (lf 130857454854310) (lf 11274936360)) (node (lf 53330676293663) (lf 140200551833759) (lf 17114718383) (lf 13893173320)) (node (lf 56627600613411) (lf 7315529805) (lf 3350935) (lf 56627600613411))) (node (node (lf 253969) (lf 12953460909) (lf 105785658228184424664121374) (lf 12483354682)) (node (lf 100066162565254) (lf 16980074677) (lf 128108608659657) (lf 15033794656)) (node (lf 123708011454621) (lf 1613893) (lf 811059) (lf 16913129596)) (node (lf 8486285992611741450374) (lf 1695943) (lf 3277079) (lf 8486285992611741450374))))) (node (node (node (node (lf 141839281831940) (lf 26940786663433) (lf 53331750395921) (lf 3178785)) (node (lf 647215) (lf 12953460881) (lf 1843297) (lf 1106006)) (node (lf 18143619751945) (lf 12953493661) (lf 15638241481) (lf 100067638165556)) (node (lf 8265006124671624773776) (lf 125907840344261) (lf 8389615675) (lf 15435874390))) (node (node (lf 13221601413) (lf 8560118005452542083208) (lf 52232775720983) (lf 3277119)) (node (lf 9731940489) (lf 12416622757) (lf 6778806307) (lf 10201251864)) (node (lf 7969822190145161576584) (lf 35738356211759) (lf 1639370194860933196) (lf 13893025846)) (node (lf 55528894308389) (lf 40136939708425) (lf 69826438225983) (lf 55528894308389))) (node (node (lf 9740061028098951421956) (lf 3288719399) (lf 15101272265) (lf 3178845)) (node (lf 29138736029715) (lf 855785096552431766) (lf 1892455) (lf 15033663584)) (node (lf 10805829783) (lf 106115691372719) (lf 139104127393965) (lf 139650460008506)) (node (lf 125905424130181) (lf 745549) (lf 17248821441) (lf 125905424130181))) (node (node (lf 7379454317793767399558) (lf 35737416622121) (lf 14832738461) (lf 3309935)) (node (lf 47830433718291) (lf 549473243359494186) (lf 7047274597) (lf 126455112319016)) (node (lf 10625612834976808763408) (lf 4362584112) (lf 16040927441) (lf 138551887888456)) (node (lf 56628540203047) (lf 15906513101) (lf 3244303) (lf 56628540203047)))) (node (node (node (lf 10872733828) (lf 468396903785332744) (lf 14027432137) (lf 3211559)) (node (lf 1433745) (lf 3557187603) (lf 436900847076180048) (lf 16912539772)) (node (lf 396334361072533512) (lf 16980123805) (lf 1049465172316979368) (lf 12080242740)) (node (lf 3422855203) (lf 15369609413) (lf 8255266875) (lf 126458870415456))) (node (node (lf 1122439) (lf 1342130966160039970) (lf 48384350666774) (lf 3227973)) (node (lf 14026940553) (lf 34638307680279) (lf 59930162520101) (lf 138548666662936)) (node (lf 12483543195) (lf 69823350956063) (lf 139104127639781) (lf 126456051843126)) (node (lf 10773348927598900822020) (lf 3837319124235667931144) (lf 69826371108926) (lf 10773348927598900822020))) (node (node (lf 92918464454789) (lf 4228243495) (lf 123159866572952) (lf 3342685)) (node (lf 86321931657349) (lf 106115288719529) (lf 61029808136231) (lf 17046929534)) (node (lf 14966579355) (lf 140200686117023) (lf 69826438291503) (lf 12885606464)) (node (lf 125906229436549) (lf 1486246157188972620) (lf 3195139) (lf 125906229436549))) (node (node (lf 112710479126669) (lf 97318524526761) (lf 69825498701915) (lf 3219847)) (node (lf 47832446984211) (lf 104466155389082) (lf 7047274537) (lf 12215222326)) (node (lf 106113677910169) (lf 12953575609) (lf 1153052362330144944) (lf 15033172047)) (node (lf 127004935774371) (lf 8707854109071898083468) (lf 3178773) (lf 127004935774371)))) (node (node (node (lf 4630585349) (lf 92919941079177) (lf 123709085524113) (lf 3195179)) (node (lf 927837191354318982) (lf 3959840803) (lf 9445746397716005191888) (lf 11543969816)) (node (lf 119307817394327) (lf 16979959965) (lf 7315742763) (lf 125356405981236)) (node (lf 11476967587) (lf 1630279) (lf 68727664902236) (lf 138553766936676))) (node (node (lf 1122313) (lf 129205167038635) (lf 6510288983) (lf 3162443)) (node (lf 7674638256168252833928) (lf 30239925518358) (lf 486445941139456036) (lf 12080873524)) (node (lf 2214846487) (lf 69823216705567) (lf 15906676941) (lf 109963645616186)) (node (lf 99517413499043) (lf 128107668906121) (lf 1153061708313116862) (lf 99517413499043))) (node (node (lf 110512261111941) (lf 12819243183) (lf 68725987057755) (lf 3318163)) (node (lf 10268876933) (lf 106115288703129) (lf 495453140528185382) (lf 102265856147496)) (node (lf 1318945) (lf 140200551866543) (lf 17114718443) (lf 138551351017536)) (node (lf 8412526040113757855876) (lf 1679437) (lf 3285391) (lf 8412526040113757855876))) (node (node (lf 918820095555379332) (lf 12953460911) (lf 69825364451415) (lf 1409159)) (node (lf 10256777044239291965458) (lf 16980123835) (lf 57731139051561) (lf 1409103)) (node (lf 106113677893785) (lf 12953526433) (lf 1153051262549885104) (lf 15435874383)) (node (lf 100617059360931) (lf 778319) (lf 3326229) (lf 100617059360931)))) (node (node (node (lf 10000343173) (lf 128104984289445) (lf 1777861) (lf 3309873)) (node (lf 5435957257) (lf 3557179412) (lf 9445746397715736690848) (lf 105563317338136)) (node (lf 6789122479188201341064) (lf 35738356244535) (lf 130857723322538) (lf 102266795671606)) (node (lf 29139809902627) (lf 1468229559387799623) (lf 8389492828) (lf 139654889193596))) (node (node (lf 22541666230281) (lf 11879686309) (lf 5973401625) (lf 3293515)) (node (lf 1812127763) (lf 855785096552431766) (lf 129757943210148) (lf 13423050824)) (node (lf 4228112411) (lf 96114251527134608856825886) (lf 15906480301) (lf 123157785346106)) (node (lf 95119098552453) (lf 8560262138234951729288) (lf 17249067201) (lf 95119098552453))) (node (node (lf 110512261243017) (lf 12819226791) (lf 15101305037) (lf 3309933)) (node (lf 12147925125) (lf 864792845495992472) (lf 1071984270166769830) (lf 13892911144)) (node (lf 35736342700049) (lf 7084410014100092207262) (lf 140203773485287) (lf 13422477384)) (node (lf 30239724216359) (lf 6241755205) (lf 3178761) (lf 30239724216359))) (node (node (lf 385041) (lf 11879686289) (lf 105785658223678075989245982) (lf 12886007872)) (node (lf 1253401) (lf 12550774941) (lf 128108608659625) (lf 15302230116)) (node (lf 106113677861009) (lf 55530505183301) (lf 8188084274) (lf 17046683727)) (node (lf 8486322024707362447494) (lf 1827023) (lf 3326231) (lf 8486322024707362447494))))) (node (node (node (node (lf 1106053) (lf 26940786647049) (lf 53331750363153) (lf 3244321)) (node (lf 1216014783430770704) (lf 3691421747) (lf 53332690051153) (lf 15033491552)) (node (lf 48930482233365) (lf 16980123829) (lf 15638241449) (lf 102266661453876)) (node (lf 1335331) (lf 15369576645) (lf 8523833451) (lf 16912449622))) (node (node (lf 11074183301) (lf 8560118009301034123400) (lf 52232641372183) (lf 3326271)) (node (lf 14026940557) (lf 101167217803412) (lf 7181492323) (lf 123155503644696)) (node (lf 7969822190145161560200) (lf 35738356211743) (lf 15906726117) (lf 12214517814)) (node (lf 55528088969221) (lf 44535120453641) (lf 69827176546398) (lf 55528088969221))) (node (node (lf 9740205143287027277828) (lf 4228259887) (lf 15101272217) (lf 3195229)) (node (lf 29138736029701) (lf 104465886920854) (lf 57731273252903) (lf 15302099044)) (node (lf 12819112095) (lf 106115691372703) (lf 9298226494919463764140) (lf 109964048269376)) (node (lf 99517413499013) (lf 745551) (lf 1157564759124213952) (lf 99517413499013))) (node (node (lf 86321394720901) (lf 35737416572945) (lf 16980353181) (lf 3342703)) (node (lf 30238650343447) (lf 549473243359494170) (lf 57731273498697) (lf 138549740404776)) (node (lf 10625756950164884619280) (lf 4362584096) (lf 17248936145) (lf 139651399532616)) (node (lf 10846928735012546469922) (lf 13758931085) (lf 3260687) (lf 10846928735012546469922)))) (node (node (node (lf 1089541) (lf 468400752277372936) (lf 15101206733) (lf 3227943)) (node (lf 1695889) (lf 3959873587) (lf 436900847076180000) (lf 17046757502)) (node (lf 84122774184073) (lf 12148121757) (lf 1925227) (lf 13893009460)) (node (lf 6644080675) (lf 13758931077) (lf 8255135803) (lf 138553498501216))) (node (node (lf 1237127) (lf 96218878664867) (lf 423386749323493398) (lf 3211591)) (node (lf 11879587985) (lf 34638307581975) (lf 59930430971941) (lf 139648178307096)) (node (lf 10537361549) (lf 34638576148527) (lf 130307900350637) (lf 138550679928886)) (node (lf 95119098552483) (lf 3837319128084159971336) (lf 140754603065566) (lf 95119098552483))) (node (node (lf 110510650499205) (lf 7449468967) (lf 6376104027) (lf 3211615)) (node (lf 99516339658901) (lf 106115288719513) (lf 495453140528414790) (lf 11544100904)) (node (lf 12819095703) (lf 105015911309487) (lf 13503516619794991923246) (lf 123158187999296)) (node (lf 8412526040113757855906) (lf 1695949) (lf 3227907) (lf 8412526040113757855906))) (node (node (lf 95118293049477) (lf 11879702701) (lf 69825498701911) (lf 10201653272)) (node (lf 47832447049751) (lf 12953542837) (lf 57731273269289) (lf 12483657786)) (node (lf 123705863954585) (lf 12953575601) (lf 1071986469257216176) (lf 15034081376)) (node (lf 100617059377319) (lf 1695823) (lf 3195157) (lf 100617059377319)))) (node (node (node (lf 2483200005) (lf 128104447402149) (lf 14027399313) (lf 3309867)) (node (lf 1187857) (lf 1482805) (lf 8302034753247350751392) (lf 98966247473176)) (node (lf 119307280507017) (lf 864793395117523100) (lf 7449960491) (lf 126455917625396)) (node (lf 11476983971) (lf 56630687899719) (lf 8389607532) (lf 139653278580836))) (node (node (lf 22541666164741) (lf 129205167022243) (lf 53332287348761) (lf 3195211)) (node (lf 1543675923) (lf 34088551759894) (lf 468429893160960036) (lf 12215091254)) (node (lf 4228128799) (lf 69823216672815) (lf 15906676909) (lf 12482895930)) (node (lf 125905692565667) (lf 8560262142083443769540) (lf 140203706269886) (lf 125905692565667))) (node (node (lf 92919001391241) (lf 11745452199) (lf 68725987057741) (lf 3342687)) (node (lf 12147957909) (lf 101716973658265) (lf 495452590436827174) (lf 105564391079976)) (node (lf 35736342749209) (lf 140200551866527) (lf 17114718439) (lf 139650862661696)) (node (lf 1368103) (lf 5436448837) (lf 3293443) (lf 1368103))) (node (node (lf 918828891648401540) (lf 97318390276241) (lf 69825364418591) (lf 12080701492)) (node (lf 100615985504407) (lf 12550840493) (lf 7047028777) (lf 1695916)) (node (lf 123705863938201) (lf 17248559281) (lf 1007715) (lf 15436734566)) (node (lf 127005875298467) (lf 909391) (lf 3211543) (lf 127005875298467)))) (node (node (node (lf 11074084997) (lf 6789194545579406164104) (lf 1810629) (lf 3326257)) (node (lf 3288604689) (lf 29140413874196) (lf 9445746396616225063072) (lf 109961363914776)) (node (lf 7969714099905612644488) (lf 35738356244527) (lf 1941613) (lf 105565330604086)) (node (lf 55528088969251) (lf 113263121064070) (lf 140754468831452) (lf 55528088969251))) (node (node (lf 40133852274697) (lf 8707655931444491223180) (lf 6510288969) (lf 3342667)) (node (lf 3422740499) (lf 104465954168998) (lf 127558718357668) (lf 1278031)) (node (lf 4228112407) (lf 96114251522628260181950494) (lf 139104127590605) (lf 125356808634426)) (node (lf 125905692598437) (lf 8560262142083443769480) (lf 141304358772929) (lf 125905692598437))) (node (node (lf 6198790635083801870468) (lf 16040452263) (lf 16980386013) (lf 3211631)) (node (lf 810733705035423876) (lf 864792845361676440) (lf 127558852591782) (lf 11274993704)) (node (lf 53328528744465) (lf 9371810785588751483038) (lf 9372022478413690945710) (lf 123158724870216)) (node (lf 56628003282983) (lf 7315497029) (lf 3227913) (lf 56628003282983))) (node (node (lf 647185) (lf 106114751733905) (lf 140202833862815) (lf 13422878792)) (node (lf 18143619768341) (lf 16980074669) (lf 15638257865) (lf 15436447846)) (node (lf 123705863905425) (lf 55530236715013) (lf 8523849851) (lf 17047347326)) (node (lf 8486322024707295297670) (lf 1958095) (lf 3195163) (lf 8486322024707295297670))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e7e39384350e51 0x1e8621a84410d49 0x1e8e3c084390ebd 0x1e9621a843f0eb9) (w 0x11c421547a38f46 0x10dc21647a781de 0x70400647a981d6 0x1eb62bd82b08f57)) (q (w 0x89a3d7c1e109a2 0x1eaa3d8c50103e6 0x5ac04a47ab8362 0x72428647b382f2) (w 0x19ac30c47b58376 0x1ede04382690bc2 0x176600285db0bb1 0x167a3dcc5850b2d))) (q (q (w 0x19a431c47bb88be 0x1ef600283cd0b9e 0xf4a3dfc2870539 0xa2414d45398a72) (w 0x173e2e885ce8f83 0x19b42f145d1800a 0x1f0e00280870b9a 0xa0c11480ad0ae9)) (q (w 0xa2414e47c58a0e 0x1f260b083668f8f 0x89a3e5c1a50535 0x12f23e6c28300ae) (w 0x72425e47cf8a6e 0x78415847d18a6e 0x7fe0cb81fe8fa7 0x17aa3eac06b0169)))) (q (q (q (w 0x18cc2f5c0870bb6 0x13442bd82b48faf 0x178433585dc8fb3 0xde2024c0870092) (w 0x12f23edc28102da 0x13b43b147dd8336 0x1f7e06b82a68ec7 0x1d723f0c51f0b2d)) (q (w 0x5541b347e3887a 0x6e40e6800c8fcb 0x1fa60b083688fcf 0x13023f5c46f0855) (w 0xe4400647ed883e 0x1fc61c884c08fdf 0xd923f9c4210981 0x53c07c47f58652))) (q (q (w 0x18da3fbc2bf0586 0x21c1e685e30cda 0x1fee19885aa8ff3 0x1b5a265c4cb0b51) (w 0x1d823fec2d505ae 0x323ffc6d90a0e 0x19fc3d548018cf6 0x201633e800c9007)) (q (w 0xefa403c3870975 0x6ec37e48098826 0x20361c384be9017 0x1424407c1bf097d) (w 0x19b430a4811870e 0x204e33a800c8c2b 0x1bc240ac6770019 0x49240bc2790502))))) (q (q (q (q (w 0x19b42ff48198892 0x146628c83d28bff 0x74a40dc5051019 0x74e11482270326) (w 0xefa40ec2710129 0x89a40fc3f907f6 0xaf2410c27103de 0x7ac1614823868a)) (q (w 0x252413c00d104b 0x20ae12a8829828e 0x208a416c1eb0579 0xd242d8482383de) (w 0x128427284b6905f 0x20ce143829e9063 0x89c11481930019 0x20de2c28598906b))) (q (q (w 0xa9a41cc2730129 0xb5c06b883b8f56 0x20fe2ab85b0907b 0xb02420c1f30449) (w 0x6cc112484386b6 0x9e40df8228908b 0x21260f78094908f 0x212e11381930451)) (q (w 0xd361a5834d0129 0x108a115c22b0331 0xd3c15e484d870e 0xd4c160484f83de) (w 0x214e23785aa90a3 0x17f41e685db0c7d 0x17f61a882c08bb7 0x25242ac177023d)))) (q (q (q (w 0xdaa1aac35506ae 0xc7417348578136 0x18dc1e64859851e 0x217618d82c090b7) (w 0xaca42fc5790b31 0x9cc2b948618662 0x15e42d548638ab6 0x219e2c582e490cb)) (q (w 0x21a61d6809d0751 0x21ae04d809906d1 0xe7a436c57f0b2d 0x1732437c3a10a06) (w 0x128425a48718cda 0x172c31a83cc90e7 0x18d620b80948b97 0x9d614282750129))) (q (q (w 0xef2142c349107d 0x12ea43ac0530712 0x154c26d48778a4e 0x21ee299859e90f3) (w 0x21f60e28391097d 0x17b243fc4fb1019 0x1406485c90cd6 0x179c33186248bdb)) (q (w 0x220e043833f1103 0x5f413f82d906f1 0x73c00481d4910b 0x784277820c8013) (w 0x13a40f0820a839f 0x13be2bb859683ab 0x13f41104887896a 0x222e0a5812c9113)))))) (q (q (q (q (q (w 0x8ee12b81970475 0x17561e685d50c75 0xe34260463b8c96 0x223e0f582be911b) (w 0x12f2448c113043d 0x10c086489389fa 0x225e18d82be912b 0x12f231cc6390799)) (q (w 0xf9c260489989f2 0x22760f982be9137 0x133a0a6c14d0259 0x178c043489f8942) (w 0x22861cb84d28bc7 0x1fda451c0eb0565 0x75c16147f783d6 0x39c07187c2914b))) (q (q (w 0x229e143829a81cf 0x22a625384a90f79 0x22ae1b3831d0e89 0xb0c160825d1051) (w 0x22b620383ae9053 0x22be23084450845 0x22c63c884350f11 0x1abc459c43d0f11)) (q (w 0x22de18e88a2916b 0x130a45cc2870569 0x18fc1e648bb8a6e 0x22f622684228c7f) (w 0x1362411c2cd1045 0x19a42ef44d98aae 0x22fe070842c8bbf 0x12316c6690c59)))) (q (q (q (w 0x16aa460c66b0b92 0x11ac21448c38afe 0x231e42f829c918b 0x2326141805b044d) (w 0x252465c2310331 0x15fc2cc467b8cf6 0x233e28284ba919b 0x23461ff83f90ae5)) (q (w 0x252469c0570169 0x207246ac35906b6 0x1d8c36c481d84fe 0x13dc27586e48ec7) (w 0xd1404a47638ec6 0x3842154345868e 0x15d41f48518868f 0x3dc42445198ae6))) (q (q (w 0x1f2a424c2c1057e 0x155c2b948d7850e 0x14f42b848d989fe 0x1f5620b87d491b7) (w 0x1cf43a2846f0e75 0x237e14387d291bb 0x88a470c1a50df9 0x134a471c1d70336)) (q (w 0xabc21648e5884e 0x179e33185e691cf 0x220619e8881010d 0x23a61fe83f90939) (w 0x15b2475c55d0b61 0x19ac30248ed8a92 0x21c0b286058bc2 0x1816302808691df))))) (q (q (q (q (w 0x23c62de85570ad9 0x23ce23b84750ff1 0x166a47ac88b023d 0x15542d8459b8afe) (w 0x19ee39c867a91ef 0x23e601780310579 0x23ee0178031058d 0x153c31b866d0cbd)) (q (w 0x173c3004637879a 0x6622e7c129000a 0x1643ea46018466 0x9f413780948fab) (w 0x1724335860884df 0x12d22e4c0050356 0x2bc41548fd8af6 0x23fe2a484d09057))) (q (q (w 0xad22e6c5cd0009 0x68c2e8490181d6 0x16da481c28d0516 0x21c42fb49058a92) (w 0x179c0434871800a 0x241e075842a8bcf 0xde2484c4a109a1 0x252485c3490b7a)) (q (w 0xffc2af490d882a 0x12061fe84808abf 0x7e2241c3fd0905 0xc40fd41f98062) (w 0x7f601881fc83f7 0x3ea0ffc25703fd 0xbc07c40fb805e 0x106e1fc841a81f3)))) (q (q (q (w 0x182032c02d00c9 0xb402f4061805a 0x18e016806280bf 0x102a487c3530b6d) (w 0xfd423d440b87e2 0x11e61fa847888f7 0x153a23ec3f508f9 0xfc4204454f87ee)) (q (w 0x15461fb85508813 0x211a410c2cd1041 0xa3c43048478a0e 0x21ce272887290c3) (w 0x232243ac44910e9 0xb643ed48c98a16 0x18de1fb86368fb7 0x212228cc8d10a31))) (q (q (w 0x174c002484985a2 0x162eb80048ba7 0x21a2ebc5e5010d 0x17a404345e18bc2) (w 0xf3631e83cc810f 0x17ba2f0c66b0bc1 0x19b432345e58cda 0x173633685cc8bd3)) (q (w 0x18c22f7c66d10b5 0x19a42f846318cd2 0x17e633485f88be3 0x183a305c6690c15) (w 0x198c2e9460f8cd2 0x1632a80048ba7 0xf32043c655010d 0x18a42fa43cd8caa))))))) (q (q (q (q (q (q (w 0x180e31486028beb 0x187a309c6290c25 0x18a4313461f8c52 0xe661f983988c4f) (w 0xe721cdc3f30735 0xfec1cf439d87e6 0xe861fd83a0873f 0x320ffc03103fd)) (q (w 0x1a0400646298066 0x191e34183d28c7b 0x3232ac3fb10dd 0x19cc00646638cfe) (w 0x19ae347800c8cd3 0x32336c6890019 0x1a2c00646718ce2 0x216e342800c8d07))) (q (q (w 0x32337c66f0019 0x1a1c006486f8d1a 0x18e429181aa91a3 0x244646085d10c12) (w 0xaca489c2870561 0x6943634915850e 0x3ec08e49178d62 0x246e252857c9233)) (q (w 0x174248ec4a30af9 0xbb248fc28b051a 0x110c35242ed86a6 0x1f8c34f49218872) (w 0x110c3b347e39242 0x10f435349218d5e 0x216a3d0c7a10f02 0x662491c66f087a)))) (q (q (q (w 0x249611881af03d6 0x15d2493c63d0f85 0x127a494c4190b76 0xac2495c4190b76) (w 0xe72496c28f03ba 0x24b21cec3f30fae 0x11a42d9432f865e 0x1430b822c8faf)) (q (w 0x153a30bc517000b 0x14e2496c0870cca 0x128426945398dee 0x24c60f084e9125f) (w 0x24ce2eb86310735 0x3e249ac58b10a5 0x24de15f82c3029e 0x214a49cc70f07a5))) (q (q (w 0x190249dc58b0646 0x12d249ec4090b96 0x175a49fc4a109d2 0xf4a4a0c32b065a) (w 0x38416349438e96 0x251e0968130928b 0x12ea4a4c4690855 0x233a4a5c38509f6)) (q (w 0xcd42d54385870a 0x25362048490866b 0xf4a4a7c3230b55 0x11cc19a49518dba) (w 0xfd42d343358b16 0x4e42d5495387ee 0x21c407a4955826e 0x99c0ae836890e3))))) (q (q (q (q (w 0x11e6327847892af 0x193e132831f06c9 0x25660ab832106cd 0x256e1f883f50921) (w 0x257618883130d65 0x257e2dc85c10f21 0x258618383130d75 0x1e2a4b1c0430419)) (q (w 0x83a4b2c6fb0392 0x432105c20b0026 0x4224b3c03d02ba 0x14c449c4969827e) (w 0xb02298c6eb0a8a 0x1bf22a2c42b01c2 0x1dec1e949398a66 0x8440c4820e92d7))) (q (q (w 0x25be037802a92db 0x6b24b8c15d0bad 0x1bd43fc41ad8c12 0xfc41fa848c8c13) (w 0x25ce0dc881287e3 0xb9a0e4c1cd0392 0xc0c359413b8276 0x18ec22c4975860a)) (q (w 0x25de0c7857c8c77 0x25e63c585bb0f2d 0x1b144bdc30f0df5 0x99c0ae836a92fb) (w 0x14941e6865c92ff 0x260619188c28cbb 0x136a4c1c28f0fa5 0x178a4c2c4ff03ee)))) (q (q (q (w 0xcac1b246158c2a 0x12942e8498784ca 0x15542d744a58c72 0x6b646081ac9313) (w 0xb9a4c5c2490c6d 0xa5448d41338266 0xc840998366852b 0x246e18d85b48267)) (q (w 0x1baa4b9c1cd12e5 0x1b124c6c6b50612 0x18fa4c7c6fb0612 0xb9c28a81290c06) (w 0xb9c05e899185ca 0x265623785a69327 0x23da4cbc3050d71 0x236a4ccc5bb06a6))) (q (q (w 0x1732208c27d0822 0x1f0a46dc2910526 0x6624cdc0e901ca 0xb2c161499d846e) (w 0x26862bc85a8933f 0x126424f847f1219 0xa1c19482b2921b 0x20e614188389347)) (q (w 0x16c214fc1a9053d 0xd9a12ec25d04be 0x269e19389a582b6 0x26a60db81cb0019) (w 0x10b24d5c3db0ff1 0x3ac21d89ad872e 0x26c60b0836a935f 0x16bc2d881530901)))))) (q (q (q (q (q (w 0x26d61cb84ce9367 0x10aa49fc1a5127d 0x1fe24dbc0eb086e 0x58c1b549b98b12) (w 0x26f61bf891e9377 0x220a4dcc5871371 0x17b24dfc46f08e2 0x2dc07849c18032)) (q (w 0x130c01080609387 0x271e0eb84d4938b 0x240e15189030539 0x2726195832d0ff1) (w 0x272e0cd80c30545 0x27361c3887f0846 0xee24e7c19b0545 0x247c2be40b18162))) (q (q (w 0x23f647e829a8773 0x173448f80c50539 0x247a4e8c5e30bae 0xa8c14d89d3818e) (w 0x275e145829a93ab 0x1fe24ddc2671375 0xdac4d3832502c6 0x122446149d986ca)) (q (w 0xac4101829a93b7 0x277622a86388407 0x277e2cc859707c2 0x278622a85830b31) (w 0xd924f1c4550b39 0x244a101c2870406 0x15e42cb49e58652 0x27a646d82b493cf)))) (q (q (q (w 0x67c13380e70bc6 0xc94106820f034e 0x236c2f149eb864e 0x7740ec87c293db) (w 0x27c61cb842e93df 0x228a0acc1590215 0x5541bc49f3850e 0xc9c3db49f58636)) (q (w 0x62414d49f7864a 0x27ee13c856c93f3 0x10a24fec4ad0af9 0x26424849ff872e) (w 0x54c2d84a01813a 0x1362501c5570b5e 0x280c31a4a0589f2 0x6fc25e463591b2))) (q (q (w 0xb4c1104a078a6e 0x13e43e84a098502 0x282e0d282688fa3 0x12da506c1a10ba1) (w 0x284614d8a0f8af6 0x1f2a509c42b0e75 0x16e441f4a158af6 0x92412284d0942f)) (q (w 0x28c0a185d69433 0x286e1238493091e 0x48a50ec5b90b3d 0x120250fc127028a) (w 0x155c26d415182a2 0x288e16887b09443 0x289616880f70249 0x88a513c1430921))))) (q (q (q (q (w 0x28ae2858a2983ae 0xe02420c2d11081 0x18d2315c8c10c56 0x280c41f82750696) (w 0x18d62aa882e84eb 0xb1241fc1a50545 0xd1404a82c581ee 0x9fe16c827f04e2)) (q (w 0xb0a252c4a30949 0xe7c26c48c183e6 0x1604290859689b3 0xfae1f5889a945b) (w 0x169a44dc3290b55 0xe5c23784cf0aee 0x28c6014800c945f 0x137a360c6c107a5))) (q (q (w 0x28ce0e281b30c52 0x2ae11080ab0449 0x43251ac1f70585 0x108a01cc0c70072) (w 0x3e251bc0d10892 0x90c3e1414b8296 0x58c1b182e50316 0x28ee02e82289473)) (q (w 0x28f61ff83fd0b5d 0x28fe1a5855b0b61 0x29060d881c10cd5 0x16a2521c1c50451) (w 0x8a2522c32b0a9a 0x7c1134a47837a 0xd6415f4a498442 0x3740064a4b83de)))) (q (q (q (w 0xbc01882c2949b 0x1aec18a86f0949f 0x294e1a985b094a3 0xafa52ac57f0b4d) (w 0x10a252bc2c3029e 0xdfc3de4a5988de 0x28b44ef4a5b86fa 0x139c25088a094bb)) (q (w 0x297e20384909143 0x298620381630925 0x24ba531c46f0d49 0x7b426d492f89ce) (w 0x7bc1a782be94cb 0x299e1a082be869f 0x18605580610449 0x1b7a1cfc033073d))) (q (q (w 0x13f426f4a6988de 0x1dfc1e94a6b83e6 0xdfc0d484b694db 0x260e18e898294df) (w 0x3ea054c0a900c5 0xdc4f64a71943e 0x65c0fd49ed807a 0xe8601983a083f7)) (q (w 0xf4a32ac0330ca9 0x1bdc1e947398e72 0x24e629d893894e7 0x14e24c6c9751319) (w 0x14d41c245398a76 0x28fe2de8a3e870b 0x28ca3fbc00b0fed 0x293c4144a3389fa)))))))) (q (q (q (q (q (q (q (w 0x29d635f87f89053 0x243213ac5b904e9 0xfd447948e991d2 0x24361fa89be91e7) (w 0x14724dfc95b1435 0x8d611a852b0aa6 0x286e29e852b12d5 0x69c133826501cd)) (q (w 0xadc0e7820f0522 0x27ac0f080430fa6 0x232a4f5c1e10086 0x21943e948cb835e) (w 0x59e302816694ef 0x181629a852712d5 0x29e60d1819d0ba1 0xafc0cc825906bd))) (q (q (w 0x274c52e425994ae 0x1fe24e9c2a30536 0x21b42cc852308aa 0x167253dc57f145a) (w 0x3d253ec52308ae 0x3d253fc5e70bf6 0x2a06085810d016e 0x12f2541c1a51221)) (q (w 0x149c2604a858a4e 0x2a2622988cc950f 0x42a545c0870cc9 0x169a01ec15f007a) (w 0x1f1a546c5ab04a2 0x233c45e4a8f8186 0x15cc1f2856c919f 0x2a461f1842287cb)))) (q (q (q (w 0x22b2549c3310561 0x150c1e948ad8082 0x15fc4294a958a5e 0x6dc2a1888c952f) (w 0x232e0f688ca911b 0x25254cc2df126d 0x2a4a54dca57069e 0xc6c1b24a93851e)) (q (w 0x2a7e07589ac953b 0x282251ec5b91479 0x16da504c5070386 0xc8c1b24aa18636) (w 0x2a9605b82b49547 0x15fc39c890f0efd 0xff41e783ff0b0a 0xbf4360490f87a2))) (q (q (w 0xf3c2cb85850e72 0x14ec50d851f07a2 0xe2402f4aa78dee 0x83202fc3b7103e) (w 0xa242be481f834a 0x2aae0eb84e09553 0xf3c36083090ded 0x10aa556c74b07a2)) (q (w 0xee452e4aaf855e 0x2ac625083ef14de 0x1bda559c1e1056d 0x1dca55ac6c1061e) (w 0x1ddc3fc8a050a46 0xd943e9816304ca 0x269c1fd83ef06ce 0x2ae60b185ea956f))))) (q (q (q (q (w 0x2aee1fe83ff1541 0x2ad61e883cf1569 0x16d454ec2631539 0xff41ff85bb0ae2) (w 0x1dda55ecaa707f2 0x141427c875b136a 0x144c28885210ee6 0x23343bf4abf89c6)) (q (w 0x2dc4884ac1957a 0x244c48a8ab70312 0x1c94550801707de 0x1604487877f0536) (w 0x1664466885f0b06 0xff41ff88c70b3a 0xa6a392cac10ede 0x69450a8a6f123e))) (q (q (w 0x13fc3b9875b14ba 0x138c3b783ef09f2 0x197455f876a921f 0x8041f7850d0956) (w 0x20c400c891e956f 0x29740d2829b0546 0x1ddc55b85050ee6 0x115c22a83ef121e)) (q (w 0x1c3c3b787250b2e 0x1d6a487caad156a 0x142c3b987771562 0x243c36e85070a02) (w 0x138c55a870f0ede 0x1dde17e87388ee7 0xf3c36087730b0a 0x144c2be477387a2)))) (q (q (q (w 0x1dac55f863a921f 0x1dda558c3e107de 0x113c36088c30646 0x12141e883cf1562) (w 0x1dcc55e877f10da 0x2ab455a870f0e4a 0x177c2eb47258dee 0xc443bd4047808e)) (q (w 0xd9c05c8a388ee7 0x162c173801706ca 0xcd43e087c70646 0x28e61f787778512) (w 0x1dfc51c82ff0e71 0xf441e7876f147a 0x1bdc3bd87730e1e 0x1eea387caad0e4a))) (q (q (w 0x1dec3878aa70b82 0xc04360470f8e4a 0xf441e78aa30e72 0xf3e3bf874b04c6) (w 0xf3a1e8c1df041d 0x15bc2b585c30b72 0x1c3c55383f907fe 0x1c961318364879f)) (q (w 0x171c55d827b0e96 0x15bc2b583cf04f6 0x1c3c55383f907fe 0xb2c15347398dee) (w 0x114c0aa84968ee7 0xfe41fe88cd06d6 0x1dfc3a582631473 0x17142dd84470ef6)))))) (q (q (q (q (q (w 0x1c3c2b5856f0e72 0xf3c1ff83f9154e 0x10a41cb854e8e73 0x113c3b5875b0b4e) (w 0x121422c84450796 0x25542f5864d0cce 0x261c436897f07c2 0xfbc51c88cd06d6)) (q (w 0x1d2c39c86a304c6 0x16ec3bf857f0b8a 0x1b741e7877b0ad6 0xffc387856f04f2) (w 0x1d6a1f7caa707f2 0xfbc218844300be 0x15bc1fd808f04f2 0x2a9c1fc83ff0e1e))) (q (q (w 0x17e37b87390d46 0x1d2c2e38aa10fd1 0x98c1fe83ff04f6 0x17c37b876f0d46) (w 0x2a9c387856b0ade 0x1ce41e783ff07f2 0x23e14782b080bf 0x321e7c1890f85)) (q (w 0x17621f7c2a70362 0xd921fcc0c5018e 0x3ac21643fb863a 0xffe191836687fb) (w 0x176623384630d81 0x1764365846512d5 0x123c1ec849088cb 0x1a8e29b88988bb3)))) (q (q (q (w 0x89a36ec9390c09 0x108a37bc0ad0166 0x6f41118021003a 0x1ce651988888e1f) (w 0x1eca1e9c05f07a5 0x17c04a474b80be 0x1d6e02f8828812b 0x2122137c05f04dd)) (q (w 0x17c1a6476b80be 0xd5602f8354869b 0x20aa3b7c05f11a9 0x17c1a2477b80be) (w 0x1dfe02f8838868b 0x9fa13ac05f04e9 0x17c54a427f80be 0x1f0e02f881c8f67))) (q (q (w 0xf4a02fc05f1535 0x113c23e47e9871a 0x2384367481d8926 0x7e60c981f89053) (w 0x42a415c24713a1 0x21261b38839827e 0x23a2294c5290a71 0x156c04a45398e96)) (q (w 0x23562dc887a9113 0xa12470c19b0981 0x150c26142858b7a 0x2a4424f44c3871a) (w 0x25ae0cd87c091d3 0x12fa51cc5011441 0x7bc04a4a3d8fd2 0x2a561a982c69523))))) (q (q (q (q (w 0xeb254dc3dd0751 0x15245294aa1806a 0x2a9e2ae84e09547 0x1372556c50109bd) (w 0x136a558c5010aae 0x262a32ac4e10caa 0x5cc0934ab58a22 0x12c093405980b2)) (q (w 0x714033802a8097 0x21160f58844956f 0x2aee527876f0ed5 0x130255ec1f709bd) (w 0x2cc2b64abf8a82 0x5cc3ea40b38ad6 0x2b062a486548fab 0xb0a55dc2d11575))) (q (q (w 0x1dfc3d84ac385a2 0x2b1e05c85ec958b 0x25ba564c1730129 0xc6c1b3496f819a) (w 0x27ee28089fa9597 0x5b60be816d0129 0x2b361c881cb0981 0x236213fc1f304fd)) (q (w 0x10041d44acf882e 0x112568c37b0ade 0x28e2569c3ad10d2 0x221455d4ad583e6) (w 0x7c01483ba95af 0x4ee09d899295b3 0x46e08d81730eb5 0x169a4c9c0cd10b5)))) (q (q (q (w 0x2ab256dca8d0c6e 0xd1c1614aad83e6 0x11241cf8aac95bb 0x23440fb899e95bf) (w 0x1b7a069c0d30222 0x1c42570c6d51276 0x1bba571c7071276 0x1c0c572c6f91276)) (q (w 0x2b6a573c3150602 0x115422b8ae98a22 0x21b4237899515d7 0x1c0437c857f119a) (w 0x2bae575886c95db 0x2bbe3c3893b0e85 0x276e19189db07fd 0x276c46e8ae914a9))) (q (q (w 0x2334436845508ae 0x1e5a578caef0afe 0x66c0d2851f1132 0x1d142c287c10b2e) (w 0x131457886e90f3a 0x2bc4571871a95e3 0xbf42628aec95e3 0x2b9c57882fd0e06)) (q (w 0x1b0c49d86b895cf 0x2bc617f86b295db 0x2b9c5788aed0d99 0x115c288863695e7) (w 0x1b0c4ca8af588aa 0x1b2c2bf88cd10da 0x1b3435884c5130e 0x24ca573cae715e6))))))) (q (q (q (q (q (q (w 0x2fc14e493387e6 0x2692579c9c301e2 0xbf437d4af7865a 0xd9404f816695f3) (w 0x162c19183ff0266 0x3f457c873d0512 0x1e4437089870eda 0x2b9c57dc7130d8a)) (q (w 0x30609580c095cf 0x27c0208aab041d 0x46e08a811a8257 0xa6c21580b714f1) (w 0x5942bc8607053a 0x130203ec07d151a 0xdec52a87510dba 0xec42a4819b034a))) (q (q (w 0x104203812b0422 0x1f4477412b813e 0x1f409a842a80fb 0x13dc23787490256) (w 0x15fc180875480fb 0x162422d412b8eae 0x17a42f38a8d0afe 0x59657985f70bf6)) (q (w 0x4fc399812b10a5 0x101c2158165066a 0x1f424785d90922 0xe7c3a6874708de) (w 0x1d2415480fd0892 0x1d5c36b87090862 0x2b9c35d8ae70e9e 0x4ae00b8ac680fb)))) (q (q (q (w 0x128c18f86150459 0x8b62be82e705d6 0xd9a19ac0cd1029 0x2b7c03e44a3912e) (w 0x17a60f98adc80fb 0x2b92303c74d08de 0x1b7617c8615861e 0xc3c381489780fa)) (q (w 0x25ec03e88971557 0xc3c378489780fa 0x225e03e8897158f 0x2b7e18882fb15c9) (w 0x2bb4573c2f70d65 0x1c0a57ec89700fa 0x16044d54aff8622 0x225c57e86cc9357))) (q (q (w 0xc4618886fa95fb 0x2c060da81c711a1 0x2c0e16582a70df6 0x1f657e807d01a6) (w 0x1f603e88970d75 0x24f2069c2610ca9 0xda42ec849104ce 0x9941cb86368cab)) (q (w 0xfcc1b485d90caa 0xc541808ae48bb3 0x225e1cb86bc8cab 0x2bf652c893d8d92) (w 0x1f421884490d86 0xc543814b058caa 0x2c143668b05160f 0xc8c04f8364960b))))) (q (q (q (q (w 0xffc327813302ce 0x1bea584c58b0512 0x2c363628b0b862a 0x8bc0cc4b05960a) (w 0x2c464ff8746961f 0x2c4e3a6846f0892 0x10c403e8b158ea6 0x2c143a78757162f)) (q (w 0x2c6623789fe960b 0x2c6e37f86f90de6 0x2c763c38b190ec9 0x6941338a010421) (w 0x29542a5865d0ff2 0x2c7c17e88dc963f 0x2bdc22b89db08aa 0x2c7443688cd130e))) (q (q (w 0x261c57a8a549643 0x1e64237886d119a 0x112458d8b210f0a 0x1d6257ac43100fa) (w 0x1dd43b48a2f945e 0x11243b18af507ee 0x135257ac07d160a 0x9940ef836504a2)) (q (w 0x11c457985fb0bce 0xe5c214842d115a 0x1e2427684490ece 0x3f457a877d0f36) (w 0x2bd6218807d0552 0x2c6e4ef85f915e5 0x26541cb854b085e 0x112436f86d908de)))) (q (q (q (w 0x1b6c3738af70afe 0x3f457a86e90dca 0x2c1403e84310552 0x11244ff870a95eb) (w 0x1c6c38b871108de 0x2bd603e843115ea 0x115c22a8b1f0d91 0x2bdc36588cd10da)) (q (w 0x1dd2590c46f130e 0x1b0c59083f7145e 0x1ac421884490ec6 0x1f457a86b50d9a) (w 0x99c0b34a2f960a 0x1cf257ac36506ce 0x2c865848b0595f2 0x23ba517ca2f15f5))) (q (q (w 0x123c24689550142 0x2c543a74afb951a 0x1f42188a2f0eae 0x7ee12b81fa945f) (w 0x1be212bc48906cd 0x28bc58ac6c3061e 0x115445687f89647 0x23341cb854b08ae)) (q (w 0x1b2435f86bd14aa 0x1d8c36e846f0d96 0x10c44c38af70892 0x28bc03e8adf1646) (w 0x1b5417c86b08dbb 0x1b7451786df1276 0x133a591c7810dbb 0x1ed411e84a111da)))))) (q (q (q (q (q (w 0x21b428f86fb12ca 0x35c153875f072e 0xc443c785c70892 0x28bc16584ed1646) (w 0x1b74370807d0f1a 0x1d3c2188b12847b 0x8f603e823d0ea6 0x28bc36ecaab0d99)) (q (w 0x162c4a7423d847a 0xaf2476c7410f6b 0x2b2247cc8f91522 0x5cc08e496582d2) (w 0xe5c1d64a2f80ae 0xb402888269523 0x2c6439d482785a2 0x5541ff8aab8e6a))) (q (q (w 0xb440688827023a 0x16ac2c58aaa904f 0x10c418088269557 0x2c6442d4827847a) (w 0x2541a8882d0cc6 0x213c016805100ae 0x1f9408e4ac985a2 0x10aa564c2d11592)) (q (w 0x21745644b1395e6 0x2c643884ac985a2 0x219414e4b238e16 0x198c4ff885a964b) (w 0x354592831b105a 0x2c8c1688ac90186 0x8f44138aed0862 0x23b418086c8904f)))) (q (q (q (w 0x2372413c07d104e 0xfd438883010eee 0x1b0a416c82708de 0x1124413882d08de) (w 0x20b62c58a12904f 0x284e39a89f10e75 0x23b441685ab0646 0x11bc3bb8710905b)) (q (w 0x2c9641688dd07ea 0x1be2593c42b0d85 0xc04593846f05fe 0x3842248431164a) (w 0xb02413c07d104e 0x230c3464b2985a2 0x2ca418d8351012a 0xb440688a2f109e))) (q (q (w 0x254c2a585da9657 0x295457983e108aa 0x2bdc43688cd0afe 0x20b44768ae315de) (w 0xe5c4ef87648bb7 0x26544a984290a96 0x2b24061829d0af2 0x2bdc3618af30bf2)) (q (w 0x1b2415480fd1646 0x3f42ed8b2b164e 0xc6c59445db8552 0x1e1c466848906ce) (w 0x1f421885db08de 0x297a2edc827047a 0x11542a587f902c6 0x29545228af708ae))))) (q (q (q (q (w 0x1e1c3ae857f119a 0x2952416c42b0ed2 0x23b62bf88cd15d6 0x1eda416c82d0f32) (w 0x1daa52fc47307ea 0x291418d8a5f012e 0x2334244836b06ce 0x11bc3c387850afe)) (q (w 0x176c070802f105a 0x1f421888270892 0x2522edc23d0402 0x28bc4278b2906a2) (w 0x2523c2c2d101a2 0x334517811d02d2 0x14cc2b740cd80a2 0x2543ea81d3082e))) (q (q (w 0x142c06685fd0efe 0x1ccc2a48755109e 0xb4449a85ad1186 0x1d320e9c05d0cfa) (w 0x1d4c21884491622 0x1d322fec5db00fa 0x176e2ed85fd08de 0xbec42e88c31639)) (q (w 0x10c42ed823d05a2 0x1cfc0eb88a08bfb 0xc8c15e873b0e6a 0x10c42fe8aab0636) (w 0xb4406b82a70386 0x216a2fec5db047a 0x70437f85fd08de 0x35c15381b10376)))) (q (q (q (w 0x176c11e82d100fa 0xb4441d45fd8892 0x6c40e0885a8fab 0xbc08887d4904f) (w 0x2c5c2ed823d0bfa 0xb940c5812a8223 0xa243e082e70f8e 0x1cf4095c58b0646)) (q (w 0x176e34380fd0f0a 0x17f62e6860d03cd 0xc6c2d289c70579 0x20b62ed86c48fab) (w 0x1e0421889ad0ebd 0x1c4c41680e10892 0x1d3c03e878d047a 0x704468482d8222))) (q (q (w 0xb4406b82a70362 0x4464168111047a 0x23e2416c1ef043d 0x4740aa81691596) (w 0x1daa427c2d1145e 0x8a415d8ad9082e 0x174168877f044e 0x9dc04a441781ee)) (q (w 0x6bc10f826d04ef 0x297e0c484d2938f 0x10b2555c8a90bda 0x6c5558ac9816e) (w 0xebc3e087c707ae 0x1e1401a8745075a 0x1a3c3be80fd109e 0x231427586cd072e))))))))) (q (q (q (q (q (q (q (q (w 0xe5c45f4785872e 0x1e6c2248767109f 0x3443664ad98862 0x11243b38ad90f0a) (w 0x8f43c4879b0862 0x4443ab879100fa 0x2b6632f855080fb 0x1c6c06b8a41054d)) (q (w 0x44411e82d100fa 0xf8422a8b1e80fb 0x15fc466859708de 0x13b438086f50df2) (w 0x44617e8af7130e 0x10d411ec2fd0df1 0x2c46180811115d7 0x230c3654b1795e2))) (q (q (w 0x11bc21a8b1e963b 0x23341f084550d86 0x1afc365857f0b2e 0x2c4458b898715ee) (w 0xe240154b1189da 0x2c7e0518490962f 0x152c3fc816306d6 0x11545228a5515ee)) (q (w 0x11bc21a88cd08ae 0x1b9c36f8b238afe 0x2c4436d8301164f 0x1baa588cb110d62) (w 0x2cae1658b1105fe 0x2cac38c8b230e21 0x2c461658b110e1a 0x2bb4572c31515c9)))) (q (q (q (w 0x1cea596cb111657 0x23344a989db1646 0x2c9a597caef0afe 0x2cb45974b278db6) (w 0xf7c3154b119622 0x2cb628288068c57 0x1aea58cc4331631 0x2cce5888b318602)) (q (w 0x124421783970811 0xcec03d8955027e 0x172c2ea86410c4a 0x2bec2a5845708aa) (w 0x10d454b8995151a 0xaa407e874d08de 0x1d542bf82e10e92 0x2bee5888b330677))) (q (q (w 0x2dc3d187eb0e99 0x108c3a885ed070e 0x114c0ce81a50346 0x1d543e388370536) (w 0x2bec399828914a2 0xb2c384807d01fa 0x1aea57dcb110dae 0x2bee5888afb01a2)) (q (w 0x2bc2588c93b0e0d 0xc043584b338602 0x2cde0888710966b 0x44438c870d1645) (w 0x2c8a088caeb166e 0x2bae36186cb0d7e 0x10d436141118222 0x44417c8aea966f))))) (q (q (q (q (w 0xeda088cb33164e 0x2caa575c3870a0a 0x4460888b2f0222 0xcee088833b1662) (w 0x1512593c2f90d75 0x11bc21a89350636 0x2bec19d87330e9a 0x2be436241118222)) (q (w 0x16ac23b8af48677 0x1db4191858b148a 0x1e0419d873d01fa 0x446088874f0dc2) (w 0x10aa2a2c23d0d85 0x2bdc57cc5111636 0x2bee2bf886d14aa 0x15fc4368af914a9))) (q (q (w 0x10d423787010dea 0xbf415480fd15ee 0x2c6e17e86ea95f3 0x2be62a2830115f2) (w 0x1afc5788afb0d95 0x11bc21a8af90d6a 0x151615480fd0a8a 0x2cb41c2852707a5)) (q (w 0x2b9e17c8ae695f3 0x1afc3bb45458a8a 0x2b9257dc6b50d72 0x5942154ae58a8a) (w 0x237439d84351376 0x233422b895313b6 0x2b945778af70afe 0xaa407e8afb15c6)))) (q (q (q (w 0x6e400648dd8a8a 0x237430a8aec93b7 0x17ec58945458a8a 0x2cd457046158bce) (w 0x1b9a570c54511bb 0x1b7c2378ae111da 0x276a2a2c5450222 0x280410748ed8722)) (q (w 0x2b8617e86f093b7 0x150444c4ae58d76 0xa6c0cd81a50ea2 0x150639986f10512) (w 0x201417581f70455 0x17b43a883910172 0x66c0ce81a50846 0xa6c061801708a6))) (q (q (w 0x15043aa87c7106e 0x2b94399858b0512 0x1b5c03e80fd0e12 0x4462a281110ea6) (w 0x15140888ac70d75 0x3f459086c48223 0x1d3c38986e10eda 0x6d4468422b8222)) (q (w 0x114c21180290df6 0x1e3c06b82a7119a 0x44411582cb0622 0x10cc214411180fa) (w 0x1e8c57e422b872e 0xc0437744338d86 0x10ce32a84328a8b 0x49416081551595)))))) (q (q (q (q (q (w 0x1dfc20b88348cab 0xb4432a80f70a16 0x10cc52783a100ba 0x105e03e811105a2) (w 0xef2219c02d0245 0x17432ac3870a12 0x1dfc43a88349597 0x17a241ac05d0a16)) (q (w 0x10d4237811105a2 0x15c06980948bd3 0x17a62f486c295cb 0x7cc27e8a331081) (w 0xb445728ac49467 0xafc0f98ac301ee 0xb4452781f305a2 0x74a20bc111082e))) (q (q (w 0x5cc0b488f90636 0x27fc3a3805d024a 0x74e168846f086a 0x48c572c0d51009) (w 0xd1c02e82d1104a 0x11bc21a89ff0e8e 0x44403e87530e9a 0x2bee07b8ac495df)) (q (w 0x181e3a684350c0d 0x444168841715de 0x484517875a882f 0x2c92577c0d105a2) (w 0x5cc04a834f106a 0x3441d082d1024e 0x2bf657780f701c2 0x17404a834f1649)))) (q (q (q (w 0x38407b8afd00ae 0xb4403e8a4f15de 0xbc41a4afd8222 0x34402e8123143e) (w 0xb4403e8afd0f46 0x2c7257ec3a10222 0x11bc1a382d110ba 0x44457e8b370d86)) (q (w 0x2b0452a485d882e 0x1e1c46684a30912 0x1cea251c7eb03e6 0x2540aa834f07fe) (w 0x1e8c02e8059024e 0x38407b84a3086a 0x17a416880d115de 0xb4403e885d149e))) (q (q (w 0x1d1a20bc4170222 0x74c4ff80f7106a 0xe843a6846f086a 0x19f408882d100fa) (w 0x105c30386bb0ea6 0x2c2c0e9c11105a2 0x1f543f28124882f 0x27fc1cb84eb117e)) (q (w 0x74c20b86c48947 0xe5c55084a2882f 0x20d43af44a389d6 0x108c07b837b0946) (w 0x3442ed87810742 0x114c3c6868705a2 0x44403e86c5119a 0x287c41a44a38e9e))))) (q (q (q (q (w 0xe843d185db80ba 0x1b1434382d101a2 0x1f420b878f0946 0x105e0e987130222) (w 0x234404a80d3111d 0x14402b82c301ee 0x34e0f9868705a2 0x7cc0698afb0585)) (q (w 0xb440e98687082e 0xbc3d540d38222 0x74e06b8123054e 0x14401680d707dd) (w 0xfbe16881d383a6 0x34e03e811101a6 0x4461c581cb12dd 0x1d1441b8abf0f39))) (q (q (w 0x2af21c5c2fd036e 0x25ac10f441789f2 0x7bc17e826d0e8a 0x179c12080948947) (w 0x47c2fd816902e6 0x10b423880e115e6 0x1f407e80d10852 0xaa43c8877d0d1e)) (q (w 0xe5c45686cd01a6 0x13b43b3843f0f12 0x90606987910f36 0x28dc229838b0019) (w 0x1a3c1c381110717 0xa2c14689c08223 0x20c42f4c29b0546 0x444303c797034a)))) (q (q (q (w 0x34c3cd870301fa 0x44606986cd0482 0x2dc00c8aab0535 0x114c463885f085a) (w 0x34418a84230f3a 0x1c0c276807d01fa 0x34c3c888c50efa 0xebc20186cd06f6)) (q (w 0x1e442768397075a 0xe1c1c5424181a6 0x1c0c07e86070d1e 0x14c36680d30f36) (w 0x44401a82410ece 0x1ba43cd88b10f12 0xbf43a2405381a6 0x1fbc2114111906e))) (q (q (w 0x105c3ce811108a6 0x3443478703062a 0xa2c14685ec8223 0xa6c1518a6f0483) (w 0x4443cb81a5142a 0x3f43b3839f09ee 0x1e72088c07d01a6 0x114c233851f0b3a)) (q (w 0xe2e27d89cd100e 0xa2c14680190c55 0xa6c15184b7096a 0x13cc20bc1a5142a) (w 0x4441d1838b0f2e 0x14c36680d300fa 0x34c38d80d30dd2 0x17b2029c0d30dba))))))) (q (q (q (q (q (q (w 0xe2e00b81118312 0x181e1cb88bf0f09 0xe8430385db0ecd 0x1a3c3cd87891162) (w 0xfbc38d879105a2 0x128c04a45db81a2 0xb44347812702e6 0x232c0d782588947)) (q (w 0x1c0c25180510cd6 0x176c0f98aef01ee 0xfbc38d82d101a2 0x34c3ab807d00a6) (w 0x82a029c0d30d9a 0x17ec46d85e704ce 0x153423980f30bee 0x1ebc149886507ee))) (q (q (w 0x1f60f087d31566 0x34e19483230e39 0x3ce0e681b90cd1 0x1f6276832900f9) (w 0xfbe2be85a309a1 0x16b42c383f71259 0x75c26e44739136 0x27c58f44a38a92)) (q (w 0x2acc3d688e48b47 0x176e0f084ed14ee 0x226a2fdc16308e5 0x941c946078afe) (w 0x10ac57b81648cd3 0x17620b2c8cd08ae 0xac40ee847302c6 0x21942d685870b12)))) (q (q (q (w 0x11ce3d3885314b2 0x1b9c2ecc46f0c0d 0x1cca303c6d30dbe 0x1e1654b833115c2) (w 0xcbc57a47ab8eaa 0x1ebe0ad8ab8865f 0x1c4a3eac1e11141 0x93c15843118622)) (q (w 0x9244d082b08fd7 0x78454947ef848a 0x21760f08908906b 0x22c618983150dd5) (w 0x226a472c3290405 0x15fc19488cd04ae 0x24b618086b684af 0x25ae39187770e3a))) (q (q (w 0x1f619485db00f9 0x237402988e512d5 0x26ec23781648bb7 0x1c8c39787270f3e) (w 0x176c30388e501fa 0xbec38e416580a6 0x1c1402987271276 0x11ca2edc16500a6)) (q (w 0xca4388846f086a 0x59407e807d15be 0x10142f544738bb6 0x10162a786370cce) (w 0x16b4248824f099a 0x162415887a70852 0xca444d85790b0e 0x1ac22edc43508de))))) (q (q (q (q (w 0x59423986d10626 0x2a5c17c80d288e7 0x1cbc39387050d6e 0x1c642ec871091bb) (w 0x24ee12b87868bb3 0x1e9c0ee85fb0bb5 0x15e42bf82b10ef2 0xca423784351136)) (q (w 0x237407e807d1276 0x14c0b284730c0e 0x2a4c0f0875280fb 0xc0438487330a82) (w 0x596029871f12c2 0x1c7c0b287ab0e99 0x596029807d0dae 0xcc4239cb310e65))) (q (q (w 0x1f40b286ba8a83 0x59606187be80fb 0x1b8402988e50e51 0x1f4188807d0e9e) (w 0xcbc17e873c8623 0x1db4362878108ee 0xca446186fb01fa 0x1d3c188878f0dc2)) (q (w 0x1f6029807d0e52 0x1852188c4e5113d 0x16b41b282490b46 0x2bdc393846f0e46) (w 0xcbc49680d2865f 0x34e02980fd0f3e 0x268c45380b70715 0x3f4143829d13ca)))) (q (q (q (w 0x1b0a069c0d3065f 0x2c421c5c7110626 0xc4c069838b0602 0x1ad417d8aec8717) (w 0x226a069c0d30716 0xb5c0e9438b8b16 0x2654574886c83a7 0x11bc591845708aa)) (q (w 0x1cbc393857f119a 0x176438245db8e46 0x176419785da8bb3 0x20ea197c0d300a6) (w 0x176616b80d70cf2 0x1b2c17c838b0e85 0x176412b878708de 0x1f402980d3065e))) (q (q (w 0x62407685ec81a7 0x150400b8913122a 0xa1c07e829d0536 0x34c029871f0e9a) (w 0xcbe061829c84af 0x1d543a687850d75 0x1c24029871f04ae 0x34c33e883d01a6)) (q (w 0x1b1458580d380fa 0x13141d0425781a6 0x15f426589e48717 0x2b021d0c2870652) (w 0xca44f285a903ae 0xe862bf83a08997 0xe843c6857f0995 0x1d3c029872900fa)))))) (q (q (q (q (q (w 0x95e06982570f1e 0x1a1c12b883d0e25 0xf3a03ec07d01a6 0xd9c489809f048a) (w 0x1044f740d386ca 0x95e58386cc8083 0x5c48a80b701a5 0x1c0c17e86cc81a7)) (q (w 0xbf438143a18e8a 0x34c18e83cf8e8a 0xa7436689a7114e 0x1cc414387910efa) (w 0x14e03e875700a6 0x132e3a282f70e05 0x1f402986dd0e35 0x162423685aa80a7))) (q (q (w 0x11b60d2865c80fb 0x87a2a0c24d09a1 0x27b22ecca570efe 0x13dc10845db83ba) (w 0x14dc2ba45fb8086 0x18560dc84bc8c0f 0x204a343c15d0bc5 0x1e160dd81b10382)) (q (w 0x3ca3cfc2f70d29 0x142c40440f38386 0x2026452892e8f57 0x25c241ec057024d) (w 0x4e40b3489f82ae 0x3ee04580fa914b 0x29ca46ec2630ad9 0x266c21548e58a7e)))) (q (q (q (w 0x1a1e0ab8686925b 0x20261cb88bf1011 0xaca49dc26d0129 0xa3414e496191b6) (w 0x25be02b821e92d7 0x18121f3c3e70cd1 0x14ec50d46058a66 0x33e06783348a77)) (q (w 0x2ada19ac4f9140d 0x11744744669809a 0x25c600589c691d3 0x33242ec4e910b9) (w 0x293c02f40cd800e 0x566074815880bf 0x10122ecca4f0bb1 0x13d44f5440587ee))) (q (q (w 0x56621b815889eb 0xd9c1b2809f1149 0x25542bc82b2886f 0x268445148a5826a) (w 0x230616488c09343 0x26424e0c1f3058d 0x97c0fe499187c2 0x7f611b899d0a3a)) (q (w 0x283a0a2c14501f1 0x12a12fc29b06f6 0xec020404b81aa 0x3444683d28083) (w 0x271e3f4842301aa 0x226425d8abd1461 0x35421149cd89f2 0x5bc51249e58722))))) (q (q (q (q (w 0x27be5428a3c93d7 0x3ac4d084a3056d 0x281e23a84288947 0x962507c44f0851) (w 0x240a12cc1990462 0x286e4ea8a79018a 0x28f628884a7099d 0x102a52cc5350975)) (q (w 0x4c2205c5e10c82 0x5e43ad40a5814a 0x29de1f0863a8c83 0x23341f0844f1569) (w 0x14a43dd4a7990da 0x2a8614788a28f77 0x1ad2555c1a50f81 0x1b3a55acae71636))) (q (q (w 0x228a55bc6b1061e 0xbf437f4ab990be 0x2b0623789b6957f 0x2b7e0d28a15096d) (w 0x254c2f7847915b5 0x19be003866e88f3 0x2ba64a9857f0ef1 0x16cc2d8847f1111)) (q (w 0x4dc4b448898b76 0x2bb618e872e92d3 0x2bbe39e831d0e51 0x19ca579c2df0581) (w 0xafa57aca4f0592 0x114c42f4afb86a6 0x2c2e55f874095fb 0x1c720a3c14706b9)))) (q (q (q (w 0x2222589c2870512 0x24ae49588898ede 0x13602681bd0055 0x283258ec7b30981) (w 0x218c29c4a0d8352 0x2c7e0c485c88a73 0x2c8631c858313bd 0x882591c5070979)) (q (w 0x24f42174b258366 0x2ac60f98ab0927b 0x10ba52cc7e914b1 0x1302595c0e108d2) (w 0x24ec1104b2f8fd2 0x1f144e2493b8156 0x6fc29b8507108e 0x211e1c388ba8f8b))) (q (q (w 0x104c22284610a71 0x15458b45398a16 0x126202ac1bd00de 0x1b0a45dc131029a) (w 0x1ecc3f9493d927a 0x271629a85748f67 0x27da58bc1430855 0x42c1b583670136)) (q (w 0x22de14788b6966b 0x1be435982f90dde 0x57459a4b378dda 0xc94193818913a2) (w 0x31c4f982b5114e 0xa1c075843d053a 0x1bd437686eb0df2 0x40c48a4b35966e)))))))) (q (q (q (q (q (q (q (w 0x2a2c2a8410386ce 0xf742594a8b87ee 0x20e609b8838966f 0x2ce61cb84eb09a5) (w 0x2cee0bf816d00a5 0x1eda15fc193057d 0xb9409983650486 0x85405a4b3d8b0a)) (q (w 0x1dbc0c981d10426 0xa9416082c3149e 0x84e098888b061e 0x8041648af51075) (w 0x16ca152c0db042b 0x1bba57ac5b70ac6 0x2d062cc8b3f8b0a 0x19b634184e50cd9))) (q (q (w 0x114c5a1cb410e01 0x2d1618782f908ce 0x115c22a864f0c11 0x1c04377895912fe) (w 0x1bf25a3c6950df6 0x2d1c3808b49945a 0x2d0e37886cf1686 0xb2418282f9061e)) (q (w 0x222c0984b478596 0xdfc45786f29117 0x15ec0d384b706f6 0xa54215822d1336) (w 0x25644bf844f08a2 0x1484291863b0c9e 0x13cc2c28b410b2e 0x1bf436786ef087a)))) (q (q (q (w 0x1a5437887010dea 0xb2418280db0df2 0xc3c5a384850596 0x194015422d85f2) (w 0x22e096812f0116 0x4c4015817900c9 0x194033888880cb 0xb2c16488af0116)) (q (w 0x7345a280db05f2 0xfac01540658722 0x113454383b507a6 0x108c0328391097e) (w 0x36c0068391039a 0x204a032c2cb168a 0x8b41878065000e 0x22e0218a9080cb))) (q (q (w 0x1b9c35687870eca 0x1b3c04586f2825f 0x1f8c37f86f90d2a 0xdec1c3839f154e) (w 0x146c30a84c109c6 0xd6415c81990472 0xc3c17c82cb0592 0x22e11680650372)) (q (w 0x22f42dd85610b61 0x138412d8238839b 0x7dc1cf8199154e 0x14d4260425b90fe) (w 0x2a1a14ac7e907a6 0x73425f42b9870e 0x54416341cd8982 0x16dc2d881970b76))))) (q (q (q (q (w 0x54625c85550a3a 0x1cec39a8b390e81 0x65e2cb85770b0a 0x75c0cb812f0f31) (w 0x12f428f851b0332 0x1d8c0e6837b02a2 0x96c14a82b90fc6 0xbe403281b90116)) (q (w 0x2d1406d822d061e 0xc4c032c2cb0592 0x1d2c4b28b428117 0xa940e882bf06b2) (w 0xf9c1c983e30426 0xbe45278b45060a 0xa9c014830f0626 0x3e2014c0db0116))) (q (q (w 0x1dbc161841d00b2 0xa9c15f819306b6 0x28c40458a4f01b6 0x22c1538a4f0052) (w 0x36c15388ed01b6 0x4c2014c08b149e 0x1660b588430296 0x4b407c86410261)) (q (w 0x47202cc44d00b2 0x16407cc11b1116 0xc3c0e8801f0046 0xa9c52787e71076) (w 0x22c17c80290846 0x2d0a02cc0db168a 0x8c07c8059115e 0xbe418281d1003e)))) (q (q (q (w 0x108c41d830f0626 0x293c5a280290fce 0x7e06d808b054e 0x1bf437c88090de5) (w 0x1b41e98aa70dfe 0x45c51b80f9073e 0x64c3b782c3126e 0x10c43f3801f057e)) (q (w 0xbe418780290846 0x2d1404582a7149e 0x144006401f81b6 0xbc2194023805a) (w 0x16653881228053 0x1512036c2011669 0x1662045c6f50eee 0x256c249859d1356))) (q (q (w 0x584220848f0286 0x32c05d857c81f3 0x46e084810b0022 0x25c2097c5070c0d) (w 0x14d44a1415183d6 0x3bc49941978a4e 0x1bc20dcc42b0852 0x7360138805036a)) (q (w 0x7360e689cb0e11 0xe1440385271285 0x84e237890683a3 0xccc172824b0b51) (w 0x96e1cb874c845b 0x1f0414ac9fd0b2d 0xf4a152c2890b0a 0x28f432e42b98706)))))) (q (q (q (q (q (w 0xafe2cb859907c2 0x149c199c53507a5 0xe0e17f869486ff 0x162c1918a630b55) (w 0x29e41b243858d36 0xe4e2bf88c30b52 0xe4a1dac2fd0d29 0x14842ca43eb8646)) (q (w 0x3ec03144338b02 0xad412889ec81f7 0x12e60f08ab310ba 0x27c225fc7c10e65) (w 0x155c529454588d2 0x150c29789428ac3 0xb0e45f82c28c0f 0x130230ac5c10f75))) (q (q (w 0x185a320c387139e 0x219c2d480b70312 0x5c19888611526 0x2e40024617845a) (w 0xb9c2d485170316 0x16116801710ce 0x100c2e6803b075d 0xee45687f90bc6)) (q (w 0x74628581d10ea1 0x8b62c282890529 0x145e02e85030449 0x6943a5cae1097d) (w 0x1bc435187508f77 0x1f9e56485ec8d47 0x1d3421c83970f8e 0x1bc417e87330e8e)))) (q (q (q (w 0x141442348098ea6 0x1bc43a886a31012 0x1d2c0cd81a3033a 0x3144b546a38f76) (w 0x181e30384c09013 0x110c021825b0759 0xe1c3a987470ec6 0x66c303889906f6)) (q (w 0x1a8c10082fd097e 0x96e3dd87510a6e 0x1bc225fc387115d 0x6744eb425b84b6) (w 0x944076803a8c0f 0x12a425387ad056a 0x231426a84710af6 0x7841cb822b1672))) (q (q (w 0x78453f403b89ee 0x2b1c384439d873a 0x28344ea425b84b6 0x1eb642b810c8d47) (w 0x15fc52e8a0d13a5 0xf2e1e585248f77 0x1b241c983231615 0x2f422889908a4b)) (q (w 0xb9c09985970b32 0x161418e828f0566 0x2aea173c775017b 0x210e16881eb12de) (w 0x211e364830f0dfd 0x27a2433c5290b3d 0xe6c499862f03ba 0x104c2228aea90ff))))) (q (q (q (q (w 0x1fee2c587fa9117 0x1b24457c3150dfd 0x26c009882a917b 0x4341b3836b027e) (w 0xa2c15181610212 0x243c32e482b853a 0x165c152845708aa 0x22bc3cc85850b32)) (q (w 0x1c5c14486c90eea 0x1b2455f8741108e 0x22fe50d85d6915f 0xa2417548ed8f6e) (w 0x24de0f58b249267 0x2b5a4b5c0511485 0x283431c496f8b7a 0x17416c82289323))) (q (q (w 0x1a0c3b7888e9337 0xb44345805100ae 0x26ae2248aca8d07 0x4560b681151045) (w 0x124e5c099075d 0x162c30b40058b16 0x22240bc892a8c2f 0xc24364492b8f36)) (q (w 0x1f143c949cf8dfe 0x1b243e08539045a 0x1e6c37f868b0b76 0x1c5c457878d07d6) (w 0x1d4c45e8799108e 0x1f844944539939e 0x14943cd88890506 0x22bc3c6868b0a0e)))) (q (q (q (w 0x1bfc17e86c88f8b 0x14e629c874113a7 0x1d0432789590bad 0x1d4c50d897f13a6) (w 0x1b943558775139e 0x14e642387170a72 0x1aae42382a50e2d 0x266419949d79616)) (q (w 0x22243a082831252 0x14943e2879b0b0a 0x1a2c4eb87930a0e 0xb7416f88af0f1a) (w 0x211c4e787530a72 0x22f43cc43338d92 0x1aac3a043338666 0x149645e879913a6))) (q (q (w 0x14e629285070f25 0x894114825304ed 0x1e6a13bc2d113d6 0x1cb4199868307d6) (w 0x1d0445e879905ce 0x14e413b468393a6 0xccc457878d0d16 0xb9c39686ff037e)) (q (w 0x22f43cc85250f26 0x1e3422389d30e82 0x9de3418333115e 0x1a2c3648b091255) (w 0x3f4457878d0eea 0x1c5c13b86e50666 0x1e64173872d108e 0x114c4e98741117a))))))) (q (q (q (q (q (q (w 0x1e644e98741106e 0x22bc3c68447117a 0x273c3a942778666 0x38c060427784ee) (w 0x18842e885ff018a 0x2a5433c833d0c46 0xc400580070cd6 0x224049867b005e)) (q (w 0x29dc43640c18122 0x11d44298681119a 0x15fc2d4854b0b56 0x2a5434782c70636) (w 0x1a2a071c02f0062 0x16a42a480e309c2 0x15fc342831b0066 0xc454a868f058e))) (q (q (w 0xc0434640e3805e 0x2c003867101c6 0x24c04880890cf6 0x5dc33840e38cf2) (w 0xbc14e80c3023e 0xa24016800b000e 0xbc4cf8677088e 0xb9e07180310cf2)) (q (w 0x26ec327890f0ff1 0xcce14481330d02 0xb4410f8a9d0579 0xf8422a83330ce6) (w 0x1f042cb85990336 0x2c00382e711a2 0x19dc0718585005a 0xc433c802f133e)))) (q (q (q (w 0xc6c47d42e78d1a 0x25fc32788be8667 0x133a292c68112b2 0x283c31d88a90a22) (w 0x9dc33f839709d6 0x8b43448a6b097e 0x19e40198681090a 0x2c071867107c2)) (q (w 0xccc3e444bf800e 0x30c06384bf11a2 0xa7440487c10ce6 0x165c33c82890a4a) (w 0x19bc00389230b32 0x38c2c286850016 0xd7c03286708667 0xccc33b82c7149e))) (q (q (w 0x1c017836105ce 0x24c04880310016 0x1a3407182e10cf2 0xb1c1b68a4e80cb) (w 0x19f433c8031005e 0xc54338406580ca 0x19400580071026 0x1a1421c867e80cb)) (q (w 0xcc01687aa81c7 0x10d434240e381c6 0x1efc33b42e791a2 0x604197811e8667) (w 0xa1c218802d005e 0xcbc014436d80ca 0xa1c21882a905b6 0xcbe33b836d00ca))))) (q (q (q (q (w 0x38e197843101c5 0x204c18e82f70cf5 0x24c048808906ce 0xb54402815500ca) (w 0x38c06b811f0052 0x2c016802f0862 0x2c0038923000e 0x38e005800705ce)) (q (w 0x1202173c0b70855 0x2bd4111432f8122 0xdac1b382630636 0xc40ba880505b6) (w 0xcbc00580070552 0x30c08f81550052 0xa6c0cd802d005e 0xcbe0328677050e))) (q (q (w 0x22419783750309 0x30c08f80290122 0xa1c14e802d005e 0x47a197c0650cee) (w 0x14c33880d102ea 0x1c016802f065e 0xc3c33a432f8016 0xa408f82d5030a)) (q (w 0xb4017832f01ae 0x10aa014c0910112 0x19407581090912 0x19ac2de85b2830b) (w 0x200418e88610cfa 0xc6c032800b000e 0x19c417e8812865f 0x3ac0488481065e)))) (q (q (q (w 0x194014866f0d0a 0x19c2197c00b000e 0xc041b6c00b000e 0x174c2f980ca86eb) (w 0xa4c244810b0022 0x228c4db89f30522 0x2344342806501d6 0x614197800b000e)) (q (w 0x19bc00388d10d0a 0x616071800b0052 0x19c2197c39704ed 0x12fe0058007060a) (w 0x149603280e30425 0x155c019803109c1 0xa433785250cd6 0x14e6005800711a2))) (q (q (w 0x1a2414fc0c7053d 0x11ac33f80c10caa 0x1ea4215839708e2 0x27cc1268033005a) (w 0xad40f0867303c6 0x30603280eb050e 0x42408580110ba1 0x220419e815f0c46)) (q (w 0x20dc06041e38d02 0x9dc338830d0d1a 0x12fc33b85250a72 0x38c00388d10cfa) (w 0x2c014866f030a 0x3e41ba868c8183 0x22418e83250cf6 0x24e03280930122)))))) (q (q (q (q (q (w 0x25841b482450bc5 0x11ac04e8093056e 0x42c24784930022 0x3040b087a70212) (w 0x1c468868101d6 0x38c00580290cde 0xa6342818500ca 0x12ca049c21300c9)) (q (w 0x19f2060c8730036 0x20cc0b08677097e 0x38c00880130212 0x20dc346401380ca) (w 0x19f419e8671061a 0x2c00381610912 0x1a0412685e70c4a 0x282459a8804830b))) (q (q (w 0xad440782870cee 0x19b42638673070e 0x2c00384e309da 0x131403282a90062) (w 0x19448287d88427 0xc6c00580070cd6 0x149c2068646867b 0x2742498453119e)) (q (w 0x142402483bb02be 0x9340f086730026 0xb43408387067a 0x11c423483a30066) (w 0x24c3d482130856 0xa4226800711a2 0x19bc03280e301d6 0x159c2db433d8016)))) (q (q (q (w 0xcc01683bb0b66 0x164c50e868c86d3 0xda41bd84b30a3e 0x27424984530a16) (w 0xaac024857d02be 0xe8c0328681049a 0x12633984a10636 0x249c0f1868710ad)) (q (w 0xa4c14788db04a2 0x12415a87d90522 0xcf434484b90026 0x24c33586810426) (w 0x10ac23884690f52 0x19bc0758029089a 0x1c468806501c6 0x140c26f40498016))) (q (q (w 0x21fa04ec0330062 0x274339803d006e 0x1ea41d180490d16 0xa4226842b08e2) (w 0x194071866f01d6 0xde005800711a2 0xf603286810bb5 0x1940f2809d0d15)) (q (w 0x57c2f9811a8093 0x12400989270ba6 0xa44149803d0ce6 0x27cc15b85790af6) (w 0x10ac23880371146 0x19bc0758029089a 0x1c468806501c6 0x2ae403240138016))))) (q (q (q (w 0x217c0c282b4806f 0x11c403280eb006e 0xc34346848902be 0x2c33881610cfa) (w 0x10ac009810b000e 0x2344337809301d6 0x2c003806501c6 0x19c406d83328027)) (q (w 0x2c00380130186 0x1a32009c68500ca 0xbe41898801017a 0x1c40286810ce2) (w 0xde03284bf0016 0x138c1d78501065d 0x27dc11184070136 0xc4016868104c6))) (q (q (w 0x7a201ec20100ca 0x2dc56482b5072e 0x179430780c90006 0xdac0b185e30bae) (w 0x66c00b8325007a 0x80414e829b01a6 0x112433f80fd0d02 0x1a1440287a7050e)) (w 0xdc33b80290026 0x1c46880e300ca 0x3d8016 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,4685752250338071846933),(4,1026919682631073957),(9,15033630855),(15,140200014946461),(17,92919605436553),(20,15034155143),(27,1482887),(28,3246955748884884955141),(29,255044967790932804413021413417),(30,123158188597383),(32,193140711054053807001964789769),(35,193140408490507962174721302532),(37,7969822190145161535621),(38,59243748495756043683463301),(41,139653010686105),(42,7416370333286044696709),(44,7969822202239789465736),(47,6899911046515465175184),(48,574464631308560197744541761668),(49,900812294115631236),(50,1105974),(54,819749701523349529),(62,69825498669118),(67,1824000733125787664),(69,76470904477721618381545525),(71,34088820334630),(74,95668115996806),(82,66496823744058005491163273),(84,900812295256481924),(85,8560118005452542083217),(88,65289410742128095838478472),(89,1153052362330144913),(94,562992838737354807),(96,3984965150914137309189),(102,55617007930405251917725829),(103,729669461565677620),(105,193138293460732052867383541781),(113,1106009),(115,193135270555792614949463916548),(121,125906229436456),(124,2535541388632694724605089060954128),(125,7379517376985113370756),(129,3283813213184631152665),(136,1439012684131106701316),(138,65591346981557735961862278),(141,683379777538986341737875841046),(149,571992890763812888),(151,9445764404414980137129),(153,549474892626935839),(157,2474723869777776980333808287367191),(162,10805772439),(163,7084410014100092207265),(165,10403119255),(166,14966800539),(168,55617339989819574940057736),(172,436896994691325960),(178,9999671349),(179,29017097570010325697363984),(182,869290396399902854),(203,130307497394240),(214,3689583022265780551684),(220,252568181017997329591599218704),(228,15369412773),(230,105564190449728),(231,3800358072196287201288),(232,905329089559953472),(233,118759403888793),(234,3800484172986323378212),(252,819750800968704165),(253,126455314186407),(254,584378731420946396319946408099),(255,126456052408487),(257,292768064330965033),(261,468400752277372933),(266,100617462030484),(277,463924094242054217),(278,563005482718371877),(282,129208119943341),(285,128655344099495),(286,12550643798),(288,238718819407929348),(299,17047724158),(300,628931575185540754824962015395),(301,105563652882473),(302,140754602549415),(303,887266307975061540),(311,97318390186118),(314,9408979015304679530630),(315,1884262),(319,69822587350213336656715910),(322,140203236270263),(330,563017030409011237),(335,454892702778204165),(338,68726255214645),(348,15705120965),(351,309521885896230007989437317190),(353,6789226069122295193670),(354,7010591510957521100953),(371,423386749323091987),(374,1148520721598988442),(392,60480052568134),(410,127008962355369),(413,15033917536),(418,869299743725060230),(419,83019436851287),(422,1148524020670529670),(423,842274297670394025),(426,1148522920890466438),(438,1278087),(447,1941733),(449,139100771516440),(450,6862873412388811972632),(453,1630311),(457,572025878998425662),(460,179226167279687),(461,179227241021511),(462,14290783158438320202267231978667524112),(463,1638599),(464,17046683706),(474,102814874533912),(476,1787996128852484100),(485,1639370194458206284),(486,1824016129241759820),(487,139648513851450),(488,3837386664484639416328),(489,1917132),(498,1153052362061488304),(499,125357748953229),(501,572025878998425659),(503,38387232159456449800847398),(504,53332488683599),(508,1842001386934575125),(509,35738087776304),(510,396364600662482969),(511,69823350923296),(514,274854729019146898384798203934),(516,1513254010118275088),(517,29017208394613596604317712),(520,1153052360249286801),(523,468429891416006697),(525,1008921229187940496),(537,68726658211932),(539,29017724903441614231683096),(562,15705284732),(566,269902968419197943424791945253),(569,139101106339898),(572,2576168109073645564602134200680478),(573,12913288357932669026334),(574,12913288357382577635358),(576,15034212510),(577,17047478430),(593,574474000999981850562608422937),(594,30529029805962833669799940),(609,1044961021390069924),(613,139650124464186),(620,1148545463832084614),(631,8389492835),(634,255046176347754480025188245529),(651,69822882502617717389164697),(652,1153049062788432048),(660,2072813),(664,139104127189044),(669,15906218108),(672,4058752127208773902383),(674,8227711776020429873174),(679,1648378493627318318),(680,1648386740300103726),(687,1144045712696983726),(688,1153061707843068087),(717,69827377856604),(721,436900846807425041),(740,3689528979070252105732),(741,1751958535203831884),(742,216056316706820),(743,3320567072149536391172),(744,218255339962372),(746,1806001730732277836),(747,1783468336479453200),(748,6789226070776797757576),(751,3252489),(752,1751943139087859728),(753,1765453937969971216),(755,1805986334616305680),(756,37936708223000),(757,1842015131635269648),(758,153135582879563780),(759,1769972933713313868),(760,3252501),(762,3350805),(764,3252503),(765,328789163828871193),(766,16322195845417702990692356),(768,1058441031329284259),(769,3350811),(770,15906676860),(771,3557105699),(772,51987721358538431929761808),(773,3252517),(775,3252519),(777,3350823),(778,2072801),(779,4685738737340166479893),(783,3350833),(787,3350847),(788,13355991172),(789,4021714505177285935108),(790,3252549),(792,3252551),(794,1153061708111552695),(795,4095654622005155168302),(796,1783483732595425356),(797,3911142140323983638604),(798,10872717391),(799,1837526928123871308),(800,1062975419630133268),(807,35738087710761),(814,4021867644610805350476),(817,109962035494984),(820,69218235057809073017856133),(821,139648849444990),(823,89070643503128),(824,10872914052),(835,14462598670296438546457),(849,1787984580960264210),(864,15705145500),(878,17047134334),(891,8560230603689764896913),(903,574470677118281420653844545669),(914,11878801470),(924,8523427187535362990246),(933,864777444413317156),(941,828762947555868816),(945,126457260343401),(949,7010586999660439797894),(951,1148522920622030982),(953,824258248618221716),(955,4685909886771397091381),(957,105015240040582),(959,97318121750662),(962,12148088997),(975,102816485146648),(976,15033630809),(977,15034024025),(978,13422567513),(982,3246919708542524096529),(983,15089873544343584096289),(984,8523224525002375504008),(985,125905692557461),(986,69825297129531),(987,2877912777171883245584),(988,8389492795),(989,314474552637028741923781943314),(990,32039854985043495507607556),(991,3691421716),(992,3959857188),(993,869292046204256390),(995,3959857172),(996,53330676531225),(997,55528894382121),(998,8560118005452541993105),(999,127558718169252),(1000,127008962420909),(1001,463904850171019305),(1002,3800484190580187258921),(1003,140754602672223),(1004,4058752127205888016406),(1005,9445602264932320272537),(1006,129757943210021),(1007,101167217803417),(1008,15905824890),(1009,13423018073),(1010,10805059646),(1011,26599578080261334529908740),(1012,15705350341),(1013,499933647189983279),(1014,129757741818020),(1015,571991241227903023),(1016,129757741351045),(1017,129757741351061),(1018,69823350890544),(1019,828762948092846232),(1020,32039854985043496313012240),(1021,69825297080375),(1022,833265447134036008),(1023,1049448671051579432),(1024,102265454100538),(1025,900819442619162696),(1026,105563988983872),(1027,129757943210185),(1028,3556974611),(1029,1026920232185536612),(1030,127558718398628),(1031,1044961020786090153),(1032,125907571679401),(1033,11544051844),(1034,98966919217204),(1035,11879653440),(1036,7416419867933875028104),(1037,15369576612),(1038,7099155351487940967603626408411166),(1039,3837377660033761067016),(1040,8560158545546373832840),(1041,869295345141883030),(1042,828762948092846230),(1043,99517145063510),(1044,1026915284315185189),(1045,29319698103928238987485204),(1046,55617340003333672759754888),(1047,1153061708312879287),(1048,56631627382820),(1049,30240126828564),(1050,572013781484757033),(1051,8389361723),(1052,396351403905458184),(1053,828761848581095558),(1054,65288783422205408773832849),(1055,55528894308372),(1056,70126220757662197494259848),(1057,77075773301490041740353689),(1058,70126146975197199200444552),(1060,3246919708542926790664),(1061,8560118009301034098824),(1062,1031445275444060308),(1063,680100174488068169),(1064,1148520721666203798),(1065,572024229395619902),(1066,68010047053911997807755400),(1068,549474892626976794),(1069,10872717398),(1070,495452590638030889),(1071,8389361715),(1072,69822948237334),(1073,9445881511201578803369),(1074,69825297104947),(1075,17181941980),(1076,3837319124235667931153),(1077,35738288791561),(1078,8523849836),(1079,138549337817212),(1080,25993897523213369436422148),(1082,1044945627757355141),(1083,129208187396292),(1084,129208187412646),(1085,140754468774108),(1086,127558718136453),(1089,311984466277949306299178270736),(1090,9445602264932320223377),(1091,563009334029361188),(1093,125909182521542),(1094,125907840114851),(1095,855785096552456355),(1096,455615133428830169469295992983),(1097,1062976521021759652),(1098,3246955742287815188500),(1099,900805694293991495),(1100,129757876101284),(1101,572024229194113079),(1102,1040435979876753577),(1103,14610172622886114959385),(1104,463926292795432998),(1105,391847256133091353),(1106,571991241227771935),(1107,3691421732),(1108,31133492715770148257153028),(1109,9371783728248738209824),(1110,31435650374687562276347921),(1112,16979828788),(1113,139646433173529),(1114,139648178307161),(1115,391848905669009433),(1116,30240126844950),(1117,5192853998051395959656150228697228),(1120,1040432131384615062),(1121,69827377741886),(1122,436899197540294726),(1123,68725651185684),(1124,905324691513983121),(1125,1040434329870999715),(1126,8523849820),(1127,71335072974976156246933652),(1128,123156175028320),(1129,62870636635070971071570060),(1130,140204712960220),(1131,55529028624425),(1132,9445881510651823202480),(1134,1153052362330144817),(1135,463904850171043881),(1136,129757741613093),(1137,8560081976653508829221),(1138,1139541013557977260),(1139,3247018808627597598759),(1140,9445746394416463216788),(1141,1153061708111863998),(1142,23576009058058754641305616),(1143,23576414872910430543740944),(1144,9408902454662783312048),(1145,38387305910397901178519568),(1146,65288857168646558186635400),(1147,140754603040958),(1148,57430765657765662059315344),(1150,486445941139087396),(1151,1076417492459208742),(1152,391843407506751513),(1153,218256615219220),(1155,423386749323370521),(1156,495453140528439334),(1157,9408708773487305949344),(1158,240189082819596848264777154576),(1159,67077525037106),(1160,20771398479256600583512382829347618820),(1161,34088551882790),(1162,34088551882774),(1163,1026913084486623269),(1164,55617303037778584380014728),(1165,1153061708313116735),(1166,67077390770226),(1167,218256615301124),(1168,1144024266716463193),(1170,842273747243442339),(1174,1906764406487185722657383341228036),(1175,463926291855884326),(1176,463926291654434857),(1177,549471593689333786),(1178,572010484828979259),(1179,70126146975197199670255779),(1180,16980484196),(1181,574459795199453369606232850566),(1182,8486403079600083763222),(1183,486445391383273513),(1184,14610393306415957008400),(1185,128656552230976),(1186,104465886920727),(1187,66497782988262836897218700),(1188,122601452789782),(1189,1062976521022054601),(1190,831925026319285443900576366608),(1191,572024229194113083),(1192,128656552034344),(1193,8523825231),(1194,69827175915551),(1195,292768063391211537),(1196,35738087579673),(1197,53332220174368),(1198,2072757),(1199,141304223744096),(1201,3837251552646923583513),(1202,783714856385847430),(1203,3246919713490326421521),(1204,396351403905458196),(1205,70126146975193350909665413),(1206,468400752277348360),(1207,9408708776785840775321),(1208,55616971036922052972101768),(1209,125906229493925),(1210,1581237),(1211,67073565040675),(1212,1157550457016320096),(1213,123157450301536),(1214,15033868384),(1215,35736879570961),(1216,572025878461554747),(1217,463906499706937385),(1218,1071983718397567139),(1219,69823350825001),(1220,140754603040990),(1221,4095654622005155168305),(1222,1581108),(1223,15033966688),(1224,262473817026211143488928784402),(1225,729669461565677654),(1226,572024230268117079),(1227,106115355811898),(1229,70125113998057619821199513),(1230,1058448727910678691),(1232,4685968438514153873433),(1233,571992890495377430),(1234,53330676531231),(1235,53330676473887),(1236,125905692565638),(1237,1031434828875374745),(1238,463919145969852438),(1239,463918595274367001),(1240,53330676416537),(1241,140754603065568),(1242,4058752127208774099017),(1244,38387933023129164310626320),(1245,53330676359185),(1246,14647169698224553762867),(1247,119687235224578136406892576),(1248,1040435979809530006),(1249,10256632915856673923093),(1250,9445777926760882086064),(1251,70730610047152242583347334),(1252,314468809833471633321965903888),(1253,31435318297265438485389329),(1254,8707903660212201382022),(1256,193134666092882810383789850628),(1258,218256615178265),(1260,262472608100391528860559532080),(1261,257520848090868980952139612177),(1262,119688268305301608740798540),(1263,14610384323408709820494),(1264,8389402715),(1265,68726725288027),(1266,1031445275443667077),(1267,8389492787),(1271,15571132580),(1274,9445602261634254364705),(1275,23576451842971867531247632),(1276,29140413898787),(1277,9445804952208480247977),(1278,549499084701319205),(1279,463922444571959369),(1280,436900846807162889),(1281,140754603008159),(1282,140203236565190),(1283,572007186361409606),(1285,91882088771732427979923472),(1286,1787984580960362514),(1287,418884799030812742),(1288,468429891147571236),(1289,60453153633449323260231702),(1290,55531981414441),(1291,140204712976574),(1292,468430992672432175),(1293,218256615219225),(1294,140204713017564),(1295,7969822189595405746312),(1296,140203303690406),(1297,8523220017553987543176),(1298,65288746528717261757423752),(1299,3579064711051554848799),(1300,8560081976655388672039),(1301,7416383844085396471847),(1302,8389484645),(1303,55616823408919120069165201),(1304,108312969625734),(1305,8523427186985137283208),(1306,1040432681274597526),(1308,140203236073638),(1309,70125113957525223174865049),(1311,17114341551),(1312,1144013822497169534),(1314,572024229798092847),(1315,70124486732196270763475077),(1316,8560118009301034123397),(1317,1148519072331587753),(1318,99516675170438),(1320,16980115520),(1322,69827377872990),(1323,101167352037535),(1324,128658431582413),(1325,262473817026211141840735059986),(1326,14610384323408374276174),(1327,3837386691973973581859),(1328,3579082729848782200849),(1330,1071984270166532259),(1331,869297544769233062),(1332,756674562896945192),(1333,1040457421293019305),(1334,139653681873022),(1335,3837377684774920298501),(1337,15705145516),(1338,47152018080079915230937104),(1341,314474552637028741923312222224),(1342,68726255525965),(1344,688321261383786147337877004296),(1345,170159296342097310289177201956797303373828),(1346,129208187396260),(1348,14832099453),(1349,4649079464410648657936),(1350,69827176415279),(1351,9999704117),(1352,31435871735624143573909512),(1354,1148520721598955670),(1355,572025878663061566),(1356,7084373982003598770328),(1357,31435502800738821360656454),(1359,3800425643785031442457),(1360,391847256401567769),(1361,1153061704890245231),(1362,247725469846380563),(1363,1148547113099509926),(1364,67076786446389),(1365,55529297059881),(1366,127006882062505),(1367,3468384250457588424743),(1368,1148544911861538985),(1369,463904850170945558),(1370,1531956),(1371,12148080680),(1373,1148518521636069520),(1374,1044962120432017571),(1376,572010484828921881),(1377,824251651682672790),(1378,69822255308815611099938950),(1380,396364600662204435),(1382,129757741424773),(1383,9445881510651353235601),(1384,4827797863492606607893446817030214),(1385,5354813653491273922465216791248900),(1386,140203236188329),(1388,1765480330611736622),(1389,38387896255756103330775116),(1390,6789226069122697855063),(1391,468429891147571241),(1392,105565666910272),(1393,6862999513178378346548),(1394,864780199165861952),(1395,1532085),(1396,16912474191),(1397,1031443075883933894),(1398,9297978736455878959163),(1399,8264979114614571147327),(1400,16980074652),(1401,58035449928507909146345622),(1403,69825498456095),(1404,1876169),(1405,1148520721666203814),(1406,14832082995),(1407,139654956753022),(1408,1008905833944490080),(1409,8264965603269759107168),(1410,123155839189050),(1411,139654956556414),(1414,16980377696),(1415,788225053687054499),(1416,56221692011957276891422772),(1417,102266795630643),(1418,1482838),(1419,396364600192524310),(1420,572013784035156041),(1421,102816418078772),(1422,125907236135076),(1423,3689528980169965060100),(1424,14610384314612012662860),(1425,129757741392036),(1427,105565667106880),(1428,855784545856987286),(1429,1004385735937810502),(1430,15839568073),(1431,129758077427876),(1432,139101107347520),(1433,2072763),(1434,819749694543822873),(1435,3984965149814424313933),(1436,463924643527991334),(1437,9371729704300569567366),(1438,309508586273183539191775297552),(1439,102266125131899),(1444,125355869315179)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2471089,get4 s2471089 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2471089 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc46b8a050d11 0x19cc01d868b00ca 0x19fc4688681007a 0x19dc01486850892) (w 0x2c00380e3006e 0xf6009806500a6 0x10ac2378a050cd5 0x1a2c34485ed016e)) (q (w 0x19cc01d88d7033a 0x19c40ba891905b2 0xa7414d80c3002e 0x244019802d0d02) (w 0x2c00388d10552 0x1a14224867f01fa 0x19dc14380290026 0xf403280e3006e))) (q (q (w 0xb401788548027 0x22ec18480768053 0x19ac0bd85bf11d2 0x3ac45b88610cfa) (w 0x22434280290cde 0x2004338846100ca 0xa600980070016 0x2a9c28f8b2f0d11)) (q (w 0x1a2c2cb819b045a 0x1a3454f85850f82 0x218433e866b061a 0x19fc34280eb116e) (w 0xc422384450cde 0xdc33b80130066 0x2c338806501c6 0x2a3c0144013800e)))) (q (q (q (w 0x200401b86770026 0xd9a003c00b000e 0xbf433a400b826a 0x167a003c00706da) (w 0x13e413b401388c6 0xb63d882768053 0x9da017c4c50abd 0x137c13b40318aae)) (q (w 0xde26d82768067 0x9da01ec4dd04ed 0x13140ff404989c2 0x1de27f827680cb) (w 0x1432044c4fb04ed 0x140c13b4091898a 0x27627e82768127 0x9da071c50104ed))) (q (q (w 0x154c13b418583e6 0x7ce2ae827683c7 0x9da0ffc55904ed 0x7b413b41f783ee) (w 0x7c60f8827683db 0x1d8a109c8d904ed 0x261413b422d898a 0xcbe47882768557)) (q (w 0x9da199c94b04ed 0x9d413b433d940a 0xda6501827684eb 0x9da1b6c84104ed) (w 0x226413b4375942e 0x101e43c82768777 0x9da206c7d104ed 0x232c13b446389b2))))) (q (q (q (q (w 0x8d611a827688d7 0x7ea25cc73904ed 0x2af413b41fb898a 0xa161428276897f) (w 0x9da263c8eb04ed 0xcd413b44d9958a 0x136e4fd8276866b 0x9da26ecacf04ed)) (q (w 0x9fc13b44df913a 0x138651a827684ff 0x9da27cca3304ed 0x29ac13b44fb955a) (w 0x13fe460827689fb 0x9da280ca6504ed 0x13140fe4503939a 0x14264e0827683fb))) (q (q (w 0x9da251c4a304ed 0x131449e450d9446 0x14965588276898b 0x9da29cca2104ed) (w 0x2b5413b45539472 0x145e28b82768aaf 0x9da2acc89304ed 0xd2c2da42778ac2)) (q (w 0x1c006455d8ab6 0x160c0d08a82801b 0x16642ce829b053e 0x157e516880910be) (w 0x9ba04ac0070129 0x1c3b5426f800e 0xd36003834c8ac3 0x1dba1aac00706a9)))) (q (q (q (w 0x1c3bd4567800e 0xd1600383448ba7 0x26a22edc0070efd 0x1c13a45e5800e) (w 0x118e003846284eb 0x29322ffc0070f85 0x1c26c4621800e 0x5b6003816c89b3)) (q (w 0x20ea13fc00704fd 0x1c2814625800e 0x191e00389c68a07 0x28c232ac0071275) (w 0x1c4b2466d800e 0x19c60038b3a8cdf 0x11a003c0070229 0x75440f82470136))) (q (q (w 0xa1c15a88df027e 0x7c404a404783c2 0x3ac43041158442 0x2e00580d283ab) (w 0x334069c0f70129 0xb440c2851683e3 0x19ce16884de8a2f 0xb641b982c50bfd)) (q (w 0xb3e167890a86e7 0xde233ac34912dd 0x15c1a24677868a 0x159c1ae467989be) (w 0x2cc0a9835504aa 0x38c2d885af0ada 0x27440b340b38062 0x2c343c742558eda)))))) (q (q (q (q (q (w 0x15c1a2856086bb 0x19f602b81248cf7 0x201a25cc1850971 0x38c01e467f8112) (w 0x1a0e01885ae8d03 0x16a2342c0310b61 0xa429c46898afe 0x1a361c589aa8d17)) (q (w 0x1a3e16c817506f1 0x137a355c2510aa1 0x61416688c9068a 0xbb40a588508d93) (w 0xd2444285608297 0x1b961cb878085db 0x149426c805d073d 0x35c31246ff85a2))) (q (q (w 0x12f412981f88e2f 0x18920fcc68b065e 0x5f441e425385ae 0x7b60f6855282fb) (w 0xa9a396c3290725 0x141c3e747398592 0x1cf23a0c6fb037e 0x1e2c1ae82fd054a)) (q (w 0x1bec4bd87130e82 0x1d4e2858a3a8e83 0x1cf43948aef011d 0x1d8e02b8aba811f) (w 0x229c14e800b0565 0x1e8c548400b850e 0x1dae3af84eb0f02 0x1d3a3b7c2a506b9)))) (q (q (q (w 0x1d0436247758606 0x8fc11d82228e83 0xb2053c0a7015a 0x2244411423b8cf2) (w 0x1bea33cc16d03de 0x6dc468477b85e2 0x16d43c841cb8396 0x152421584690b4a)) (q (w 0x3ac55987d90636 0x78427487810f42 0x1ca435387410dc2 0x64023477f8f16) (w 0x69427488311066 0x1d0437083a30eda 0x152442e404781fa 0x1e363a086e11366))) (q (q (w 0x1c4c3c6830300a5 0x1bec394877f008e 0x263c02940478f16 0x108c57e829a8eff) (w 0x1e360d2883106f6 0x1c4c1658b01054d 0x1bec1ae84490f1a 0x1b12165c7410dc2)) (q (w 0x69c496478f803e 0x1e84418818d11e6 0x108c1bd857d0f02 0x25fc466852308a6) (w 0x12843b6886d145a 0xd742bf8a450d4e 0x26020c6c7410dc2 0x1e3c2f7879108ea))))) (q (q (q (q (w 0x165c38985e30a46 0x1614555864f12b2 0xd744bf8a2d0eda 0x1cf20d3c7410dc2) (w 0x1d3c3c081a70676 0x1dbc39e41a78d4e 0x1c4c16581a70ef6 0x11c16581a70606)) (q (w 0x1b12023c78b0df6 0x20fc38941a781b6 0x1e2c02380c3034e 0x1b82023c7410dc2) (w 0x30c3c58741107e 0xb2c0d387128597 0x1ca427a8774834f 0x1b843c586fb0eda))) (q (q (w 0xb2e023875f0e82 0x1e3c3c8844d0319 0x1a9c16583030e9e 0x11c0d3878b0df6) (w 0x69e0d38b02831b 0x69c39487d50f01 0x1e2c3a086e1031a 0x24c20c6c0470ebe)) (q (w 0x1dfa0d3c1cf074a 0xe9435384cf1546 0x1ca43e0873d0086 0x13a425084b7034e) (w 0x1d7c0c68713034a 0x1d04370878b008e 0x152437284ce834f 0x69c10882630ada)))) (q (q (q (w 0x1c4c0d2893f0a3e 0x1b842748091031a 0x1d7c3c584a10e82 0x3a42164047808e) (w 0x83412280a30816 0x10c1cb84ed0bf6 0xeb41eb837b11c2 0x1db43538043075e)) (q (w 0xe5c3d186fb0a6e 0x1b842768af90ebe 0x1302048c0470e82 0x159c047418d86f6) (w 0x1d3c02985b506ae 0x15c413d827d04de 0xdec23483a90802 0x13542a484c113fe))) (q (q (w 0xe5c3d186fb0a6e 0x1b842768af90ebe 0x23e04880470e82 0xf6432b859b08f5) (w 0x102c2f583c507b6 0xe5c21689ff0282 0x1d7c3d1835d0eda 0x1b840ef804715f2)) (q (w 0x2c7437d40918e82 0x21a404841a7808e 0x23c0d3837b0752 0x2be43af83970f46) (w 0x11c3a086e109da 0x1e0402386fb0396 0x20e41b3826a808f 0x42c438808100f6))))))) (q (q (q (q (q (q (w 0x186c44f826a8103 0x3a458b408f813e 0x994133843d11da 0xa3400885ec8123) (w 0x81c14d82a30516 0x1e8c1c3878a81d3 0x464215878d0846 0x2bec09f814308a6)) (q (w 0x217c39480c3152a 0xa8c0eb873d1106 0x8343e0829b114e 0x1d0437084ed0eda) (w 0x4662d0835d0f02 0x14dc596818d0ed5 0x66c0d2878b031b 0x24435380e90232))) (q (q (w 0xdac1b3826704ca 0x16443b6874f0b8e 0xd743a086e10df6 0x1bea023c781008e) (w 0x1e2c12a8099031a 0x193c0cd81a3033a 0xa243e08aab0266 0x11c3a086e10b0a)) (q (w 0x2c141ae898f0e9e 0x25f438940478d8a 0x6dc3364047808e 0x14dc01483bb0976) (w 0x1cf2023c0470df6 0x25f417e87131556 0x1d0437086fb0d8a 0xca023c0470f16)))) (q (q (q (w 0xeb41ca80490ac6 0xe3420d812e8067 0x26ec46786b1070e 0x1b1c06188ed012e) (w 0x20243dd882b0d66 0x147c13187c90656 0x1afc4d88af708a6 0x11c3488441119a)) (q (w 0x14c35d86cd10da 0x1972048c5910b8e 0x29c20d40999322 0x744283812f0986) (w 0x2642878a2d0ea2 0x1d2c0cd8ae1102e 0x21b422a83e10a3e 0x96c36b8809119a))) (q (q (w 0x1d24023869d0de2 0x2442c885c70eae 0xc841e740a780a6 0x11c05387c90122) (w 0x1ee4487809881d3 0x1d142c282890f82 0x124c22a845705fa 0x24438188ed0146)) (q (w 0x20241b587c9048e 0x29c0b0844112b6 0x15f204cc0e9008e 0x11bc08588710516) (w 0x19742d1809b0a26 0x1eec22a845711da 0x2334194832d10da 0x20ac06380990afe))))) (q (q (q (q (w 0x20241b587c9048e 0x1104053816112b6 0xbf434d4099808e 0x1a84023877701d3) (w 0x29c04c86af0d2a 0x1ab2048c0530122 0x1a6c04880998706 0x11c35086af0eee)) (q (w 0x22c023405380a6 0x1c02045cb07062a 0xffc053c74305fa 0x14c3ce804702c2) (w 0x1ae2045c0910116 0x22c36583ff1666 0x11c029809102c2 0x1d52029c08b0d9a))) (q (q (w 0x14c048808b94a2 0x100c22b849280a7 0x1d0c55586e68123 0x109c23e41198f2a) (w 0x26c2d184d70216 0x624134855100f6 0x2754329861d0cca 0x17541e687bd1152)) (q (w 0x91c22b84551642 0x31c404836b0f92 0x584220895b1056 0x160c1ed865c8267) (w 0x16742cc84930abe 0x11040b0895b0266 0x26fc22b89dc8267 0xfdc267418d92b6)))) (q (q (q (w 0x10a43b441a787e6 0x73e21c89fe8397 0x222a0e8c4ed034d 0xc3435f42558716) (w 0xb44453872284fb 0x17411182270336 0x86e10d880c8597 0x8940d981c50c79)) (q (w 0x141c02e82cb0436 0x11040b0895a8437 0x30c28f88ce8597 0x1cdc3e387b9070e) (w 0x21ec35f877905e6 0x16f402383f108a6 0x110416587490efa 0x954023821b0d42))) (q (q (w 0x9f412a80528437 0x1d6410d85a115d2 0x69c26b84eb03ae 0x74436d83f707e6) (w 0x1dc427281a683a3 0x73c3b441d183a2 0x165c3bc421b8eb2 0x15dc596851f0a66)) (q (w 0x86c0e884a10ee2 0x10c1d741d187ea 0x1da210dc4f70886 0xbd439b42558872) (w 0x9f657489530b16 0x72e1fa83f30395 0x6fc2ac425584aa 0x7441a983748607)))))) (q (q (q (q (q (w 0xdb219dc61500a6 0xb2c0cd86a100ba 0x9543ac80930f82 0x1d2419d873703a2) (w 0x1d643648615008e 0x1df219dc1d104aa 0x9543ac827504fa 0xd5c2ed427583a2)) (q (w 0x13741aa427d86ea 0x14c13e83750b72 0x1d6430a827503a2 0x238c3e0427d84aa) (w 0xc741fd82631226 0x1a8402e827d0e6e 0x1c8c13a87490596 0x9543ac80930676))) (q (q (w 0x9d630a804703a2 0x201a13ec53f0665 0x9f41e942cb8a5a 0x9f612a875903a2) (w 0x14e2dc85c100a5 0x2aac39b82ff0de9 0x9f213ac2750db6 0x9d43b880890596)) (q (w 0x22612a875903a2 0x11a0e8c445008d 0x16fc023417b82f6 0x9f62e0804684eb) (w 0x11a165c45f008d 0x1714023433b888e 0x5e60bc804686af 0x11a0bbc177008d)))) (q (q (q (w 0x16ec023435d88c2 0xdd622e804686db 0x11a1c1c40f008d 0x104c02343f188fe) (w 0x103e20a804687ef 0x11a209c419008d 0x60402344158896 0x5c60b880468303)) (q (w 0x11a0b7c16f008d 0x60c023416b82d6 0x5fe0bf80468307 0x11a20cc49f008d) (w 0x12640234445892a 0x112e24d8046888f 0x11a226c497008d 0x12142404047893a))) (q (q (w 0x106e242841a88bb 0x14a22fc4850b8d 0x141c40740538b86 0x11fe046867088c3) (w 0x5f2240c5bd0ab9 0xb6411d417d85b2 0x121616c86788477 0xe7209bc1371149)) (q (w 0xa40fc439d87e6 0x1fc1898a7483f3 0xf1c1e180850106 0xfcc214407f8792) (w 0x224386408387ea 0x9543ac407f80fe 0x2261fb8574810b 0x9563b484350105))))) (q (q (q (q (w 0x72a189cae90ef9 0x10e404141cb8862 0xe0c1ba84448107 0x174c2da83128787) (w 0x11c1e9851903c6 0x21403b83f7088a 0xf1e03f81cb0786 0x13940d3c4a1034d)) (q (w 0xf4a1e3c3c70ee2 0xf0c1c3850510ee 0x72e04283c70396 0x2121e1c07f15d1) (w 0x9bc37a408595f2 0x1df41f881a70426 0x2143b883f70786 0x20c3ac41a78396))) (q (q (w 0x1062041c769034e 0x2540a483d306ea 0x16e0e881cb00b6 0x16e02d82b90781) (w 0x5261fb81d103fe 0x5242b9827300b5 0xc4a02dc3f703a2 0x78c2b985db07e2)) (q (w 0x1b6c3ac83f700b6 0x138c27984f109ca 0x2143b8807f0106 0x35c129405b8396) (w 0xf0c1b6877c80ff 0x140202dc25500b6 0xe2400682b903c6 0x2160e1880a8107)))) (q (q (q (w 0x39a0a4c05b1105 0x16c45440e780b6 0x70e02d8910834f 0x18e20e5c05b0bad) (w 0x16c2f0425380b6 0x21e02d808684ab 0x179a139c05b0bc5 0x16c2f5431380b6)) (q (w 0xf1e02d863e8787 0x17521e4c05b0bdd 0x16c2e543f380b6 0xf3602d83cc87eb) (w 0x1972222c05b0c75 0x16c3fc449580b6 0x126602d8940892f 0x27da09dc05b0275))) (q (q (w 0x16c4ec449b80b6 0x127e02d89d0893b 0x296a25bc05b13bd 0x16c52e44d780b6) (w 0x13a602d8a7a89bb 0x1dda0b3c05b02cd 0x16c47744f580b6 0x14de02d87ae8a67)) (q (w 0x26e2252c05b0949 0x16c236453f80b6 0x156602d87b688db 0x227a21bc05b086d) (w 0x16c343455d80b6 0x10602d80408abf 0x102a2bac05b1391 0x16c59e440b80b6)))))))) (q (q (q (q (q (q (q (w 0xafe02d82be8b77 0x20aa01dc05b0075 0x16c3dd45bf80b6 0x2f602d80bc8b83) (w 0x2a2e2c05b11d9 0x16c047400b80b6 0x16e02d8b20811f 0x9bc1b283f11235)) (q (w 0x125a2e3c36d04c6 0xd9c227813904ce 0x94a2e5c8c306ca 0x115c1c0c3810c5a) (w 0x175e1ba8a6c8bab 0x178606b82d50241 0x178e09080f70905 0x149c28e81950cd9))) (q (q (w 0x6560f18a8510ee 0x179e1f085110929 0x15f22f5c6610a9d 0x17be50684ad051a) (w 0xb9409e80b90b9d 0x67423685151266 0x142c044413d802e 0xd9c04f85ba8113)) (q (w 0x23420d43fb87f6 0x104c0234615805e 0x18b61fb83be8c3b 0xfd622d83f50c89) (w 0x125a31cc3290205 0x60c04a463b864a 0x9bc2b8417182e2 0x104c01885708307)))) (q (q (q (w 0x9be18d834d0fa6 0x88231ec3211349 0xb240c280e304f2 0xc41af41bb8376) (w 0xa0428c435f83fe 0x142c43145198a16 0x104c1a684c68c7f 0xc41f285730a8e)) (q (w 0xda422e432f865e 0xc7400543e58d06 0x26241f88182898f 0x13ac4da45478aaa) (w 0x16c420985668ae7 0x157400b85d08caf 0x1f1c40482430316 0xb941b283670f82))) (q (q (w 0xc941b242e58512 0x269c4dd81cb04ca 0x167e165859e8cbb 0xa8a338c2cb10cd) (w 0x2b6200dc01b0032 0x11fc04a46798792 0x142c1fb83c088ff 0x1a1e0aa836a8d07)) (q (w 0x16ea350c0db0c49 0xa3c18e836702ba 0x2bfc3ce46a78d5e 0x8043ab84cb0d4e) (w 0x22d235fc73100fe 0x27d408446c580fe 0xa3c3c480eb0566 0xb4c06182ef0e8a))))) (q (q (q (q (w 0x1cc403f86af0d8a 0xb4c31286bf0502 0xbec45541098d7e 0x1fc35781610e62) (w 0x257c3ce83070eae 0x132a084c79d0212 0x1cc403f82010d4e 0xc1436641098212)) (q (w 0x19aa084c1090eae 0x1fc39c80dd0fee 0x37652081090592 0x15ca084c3970fcd) (w 0x165c169c5130a22 0x295c2ed44cb8b02 0x12e60c284b90a27 0xfdc0bb84150831))) (q (q (w 0xa440ec81908d4f 0x6462e884a5033e 0x67e0d180c71065 0xa6c50889bd00b5) (w 0x1b0a0ecc8870a42 0xca40054291912e 0x1afe23785a2894b 0x1b161ab818106f1)) (q (w 0x276a364c2f10d65 0x17aa36dc46f0d7e 0x161c214839b0c62 0x11bc21a88530b5a) (w 0x17ae050848c8737 0x28041d883dd07e9 0xf42718a970736 0x12340eb8549072a)))) (q (q (q (w 0x93c21484cd080a 0x10ac07788650562 0x214c2c485ad0b0e 0x7a21cdc46f086a) (w 0xec402080450002 0x14fc2ee861107ba 0xe6c12a80870372 0xf420284e3091a)) (q (w 0x75c1278395099a 0x161c2a482b10852 0x219407780ed0b12 0x10d421588530b5a) (w 0x1cca020cac108de 0x49a022c2fb060e 0x2cc21cdc05d0892 0x1a3c35c43f585ea))) (q (q (w 0x1a6c39982810b86 0xca418d83f50daa 0x26521fac0410662 0x11bc21485770992) (w 0xfbc156842a880b 0xfd40f084ed080a 0x241c020846f086a 0x1242156c46f086a)) (q (w 0x6e21d3c3a70a66 0x83a1f7c33708de 0x10a4157826b074e 0x95430c83ef0856) (w 0x11bc19b83390652 0x83c55786da841f 0x11bc56082ad0082 0x14442a7420f886a)))))) (q (q (q (q (q (w 0x1d4418586fc84d7 0x138c49c84bd09e6 0xabc104819b09e6 0x11bc35f8a010856) (w 0x83c21a80410652 0x10d410784f70372 0xab4020833708de 0x8262f5848e8373)) (q (w 0xa043ed88850229 0x1a6a08ac2d90b86 0x1c1a107c69d05ea 0x454022819b114e) (w 0x2b0410782f501c6 0xc6c1948331055a 0xca419884730082 0xbd436a40458082))) (q (q (w 0xca40dc80450dae 0xf4a022c0410662 0x9c40b6411587d2 0x83e28885968373) (w 0x1ad41988b1b0e0d 0x265c39942718082 0xab41778b26855b 0x1041988329055b)) (q (w 0x96c35d427184e2 0x1a6c1da869084b7 0x1a6c1798690855f 0x104194869d0662) (w 0x14cc24742ef9582 0xbc438042098412 0xcc419487550e86 0x322022c0450082)))) (q (q (q (w 0x14441e385f505ce 0xa6c14e886d002e 0x3b6076842a85cf 0x82422b845505cd) (w 0xbbc07e804514aa 0xce419b8271050e 0x10d423780410652 0x1f0400287c68083)) (q (w 0xa1c35c8331008b 0x129435d42098d92 0x27c0b342098412 0xd9c2d4854d026e) (w 0x15fc19483930fea 0x1fec23a813a826f 0xab4198828f10c2 0x233443683e1026e))) (q (q (w 0x82435a80fd0082 0x1ad44ae86cb0afe 0xbec35c41378412 0x4dc34880eb10c2) (w 0x3ac43082ac8277 0xe4a0b3c1370d22 0xff44d082b7099a 0x3ac21e81670652)) (q (w 0x4ec36581370d22 0x59e36486b88277 0x1ad44d186bb10c2 0x4dc34880eb0276) (w 0x7441fb8418826f 0x82609a85588277 0x51a138c2450ab1 0x16cc2b3835504c2))))) (q (q (q (q (w 0x103c04a41478b5e 0xade0bf809484c3 0x1744d5838b09f1 0xb0e1cb82c285cf) (w 0xbbe16884b903d6 0xbd60bf816f0129 0xbee1ef83db0751 0x12da19cc1c50fe1)) (q (w 0x165c29081d90bde 0x7662cc84f108ae 0x19da1d3c185006d 0xb4410f848500ae) (w 0x8ee13f823a876b 0x3213fc0d510dd 0x15c2b043ef8672 0xddc16885070452))) (q (q (w 0x2c6433543f586e2 0x2ca2202c85b0cc6 0x354202440f86e2 0x228458c87968853) (w 0x19c03486c30de6 0xb3c2b488d3080a 0x7bc0f586c5012a 0x45c10f822903ae)) (q (w 0x1c1fa840f01ee 0xb441b883770476 0x19ec10f40078892 0x482033c2d106e6) (w 0x5b4168817d01a6 0x45e06a885a80d3 0x1a40f580d50019 0x1e03381ef000e)))) (q (q (q (w 0xbb2033c4391359 0x6e42424069800e 0x1a4202823a8373 0xaec4428094859f) (w 0x14408e82ed81ee 0x7bc0f58429059e 0x6e4034823b05a2 0xdbc1624069800e)) (q (w 0xb441da82c58bfe 0x1c17642cf800e 0xb3a176c2cf03de 0x17440c406980d2) (w 0xbb40dc82d100d2 0x15c10c867680d3 0xb3c0dc800705a2 0x8662838714800f))) (q (q (w 0x1c09280690675 0x1e0dc82ed05a2 0xb44411816d0239 0x6e60de86f280d3) (w 0x24d419d42cf800e 0x5f406182a085db 0x223c18d834505da 0x1cd414482cf0cc6)) (q (w 0x85c0cd82d114ce 0x19d43b3875d000e 0x1c0d8817d8e16 0x198c0e0817c8543) (w 0x49a0bec0070542 0x1be20e0c1810676 0x8ec00381bd1632 0x1e244d6823a8543))))))) (q (q (q (q (q (q (w 0x10fc07086750542 0xb4401380690382 0x8ea0e0c17d000e 0x18741a242a19632) (w 0x120c0c086c506ae 0xa840c0833b144a 0x1684003821d05a2 0x216c0d786f8843b)) (q (w 0x7040be8007043a 0x85c1688a6682fb 0x1f043a24217800e 0x6c433a871b042e) (w 0x19aa0d8c0070336 0x7040be81b10cea 0x17fc425417d8a16 0x112443a8a25001a))) (q (q (w 0xe2c410816d05a2 0xb14425416d8476 0x6c600382d10326 0x38437c80670de5) (w 0x3401381bd00d2 0x6c4003823b02da 0x104c20c400782fa 0x1e33d8006804f)) (q (w 0xb440f58513126d 0x1a4028866280d3 0x354343811c82db 0x25ac13185db01ee) (w 0x1d84034816d0cc6 0x138c27584e50e8e 0x1bca0b6c00705a2 0x144523417d84f2)))) (q (q (q (w 0x7ac0d782208363 0x5f437981b10cc6 0x6bc379417d85a2 0x6e60dc86628383) (w 0x200c06b82d1054d 0x6e60e081b8842f 0x35450f82b7024d 0xb443ae8431086a)) (q (w 0x25242db41c180a2 0x1d742a480e10576 0xc6c02985b0843b 0x55415283670eca) (w 0x874428811d0e6a 0x1284268854901aa 0x7bc0b681c103ae 0x1443798279043e))) (q (q (w 0x706003874705a2 0x87614483230089 0x8ee37982ff0e6a 0x19bc17e80f7128d) (w 0x114c35e806f019a 0x7bc11d8765119a 0x3543798279043e 0xb4402881c10ece)) (q (w 0x1c2c100817d0ffe 0x6e40038747042e 0x1cd410e876682fb 0x1bcc13c89251086) (w 0x2aea0e0c0070e8e 0x198a11dc8430506 0x1c2c0dc817d0382 0x1074093417d842e))))) (q (q (q (q (w 0x6e628d84c10842 0x17220e0c26d1059 0x85e59c88a10952 0x93c2fe41118222) (w 0x4ac11e873a84db 0x1e2407e8b150e22 0x4ae36180070e9a 0x2aec4c983910cd1)) (q (w 0xb441a9888f10b6 0x1b0a11ec6c30256 0x45e08b83910cd2 0x2aea0f8c2d103e1) (w 0x45e42d812b022e 0x87c11c80af0371 0x292c52b819912e2 0x7ac0d987631576))) (q (q (w 0x8f409582d1022e 0x45e3e08710815f 0x8ea0dcc2410535 0x1340f84239835e) (w 0x1b0c0e0899300de 0x4ac168876310b6 0x216a026c12b0472 0x1be411c804d037a)) (q (w 0x15a42d8404d8256 0x7c406680b50576 0x87c11481c10cde 0x1524361827905a2) (w 0x5b425081d709a2 0x9e40168753043e 0x2bc3c1812b05a2 0x4ac3b1804d004a)))) (q (q (q (w 0x134336800d0df2 0x66c4138116804b 0x1d8c57d873b0bb2 0x4ac168802503d6) (w 0x1ad40678a2e804b 0x15c0bf8124805b 0x94588871a809b 0xd4423f811c80df)) (q (w 0x2054037805101aa 0x2b0c0f581ef05a2 0xb8c2bc82e880df 0xb42b340af8486) (w 0xb4456181eb00de 0xe440e2802a805b 0xb60168b288057 0x38438589ad0dfd))) (q (q (w 0x9421a802d01ee 0x7ac37b406f8a16 0x112443a83bf102a 0x89a05ac05705a2) (w 0x1c2c45081d70506 0x94168838b016a 0x3dc37f80570e2a 0x1be55d806f005a)) (q (w 0x11bc21a83470059 0x1be012806f0e36 0xe7c385806709f9 0xb4070806f05ce) (w 0x1054316402d804a 0x1a440a406f80ba 0x1e205ac4ab0432 0xd740bf83d30a5e)))))) (q (q (q (q (q (w 0x49c01587ed06ea 0x71419d80d513ca 0xb416880b500a2 0x87c2e985608057) (w 0x49c0bf809503de 0xb44016833b143e 0x1e40de86ea80f3 0x2d60a886ea80f3)) (q (w 0xb4450f8079102a 0x2c3a03cc02d0676 0x1bac40a81ef035e 0x482066c07900a2) (w 0x33404a80f702de 0xcec168807900ae 0x184c1e34079805a 0x152c1be81e7019b))) (q (q (w 0x24bc26783ad0a9a 0xe5c21c89ff08ea 0x138438d84a109ce 0x15c087870b1576) (w 0xaa4100803500ba 0xac38a802505a2 0x1e406a8815030e 0x1343ad81248057)) (q (w 0xac016833b05a2 0xb407b80b4805b 0xb4403c80d5102a 0x6d4006402b8056) (w 0xe7c024402d838e 0x14e401880770093 0x1de4ae86ca809b 0x12a03cc2790ea5)))) (q (q (q (w 0x12e22483890162 0xde2037c50b00dd 0x2c616682bd028a 0x5dc19d835d088d) (w 0x33e0a9845c816b 0x219a08bc52d11c9 0x78445c411d88ce 0x10b405f84d6824b)) (q (w 0x1a1205fc1db0afa 0x2ad4377412b86da 0x152c1f085ca828b 0x165c2d48a45119a) (w 0x1c0c2c5832307d6 0x1acc55a801f0dde 0x1b3c37887010dd6 0xb243508318803f))) (q (q (w 0x1be200fc6eb003e 0x2ad400f4151887a 0x188200fc6eb12ba 0x1e1415380d70fee) (w 0x20e40a4416d8592 0x5be123804304ce 0x1aca0dac88f0c41 0x42a0dec6eb05f2)) (q (w 0x61c40941c7928a 0xa9437e85c90672 0xa7406280c70d9e 0x165c28f87c10512) (w 0x7c38086ef0b0a 0x14c3eb85a283b7 0xd9c18d831f0ab2 0x13d41b5870312b2))))) (q (q (q (q (w 0x1bbc378844102c2 0x167a0f8c1db003e 0xc8c38185b9022e 0x1446a8702822f) (w 0x1bbc144829d0f82 0x1bc437e81170dfa 0x7c416586ef003e 0x173c057400583b6)) (q (w 0xd9c1b2815d093e 0x31406382e50b1e 0x2be4ac8289053a 0xc8c38185b90ce1) (w 0x143e081a1015e 0x7c37786f103e2 0x29455d400583b6 0x2d40bb814d024e))) (q (q (w 0xb442dc831701a2 0x178a052c33b0596 0xc5c06880b502ee 0xb4405280530676) (w 0x29600f82970d2a 0x15c093866f0d65 0x45e1688abb1496 0x17b4564839709f5)) (q (w 0xa7400b83a3073e 0x1f040d08289086a 0x1bbc34a8025014a 0x112408b414d803e) (w 0xa74061814d0de6 0x1bbc27a87030512 0x1bc400f8695014a 0x53658f8216822f)))) (q (q (q (w 0x1bcc1cb81db9592 0xb4437e82e70972 0x45c00b86cf004a 0x2943e08435053a) (w 0x9400f86ef0512 0x29636780050d2a 0x45e00f82a50ddd 0xe5c14d801703b5)) (q (w 0xe7c21c84fd053a 0x45c37e82e70de6 0x1a5401280a50e02 0x1bbc14486cf000a) (w 0x1c9410f4005803e 0x19cc02f831b00ae 0xb4400286f1030a 0x2b2413640a58d9e))) (q (q (w 0x128445083970ae6 0x5c0cd81a1014a 0x10e4154829d0536 0x29600f86cf004a) (w 0x45e450826d0ae5 0x17c52b805709b1 0xa345378117030a 0xaa4052857b0516)) (q (w 0x9427882d1000a 0x21d2052c01f0d9e 0xe2c0f588130a16 0xef40cd825e83b7) (w 0x6c31541f1844a 0x284447e828b051a 0x142c0f842198536 0x13941c5844903b6))))))))) (q (q (q (q (q (q (q (q (w 0x1bcc02e82d1003e 0x17a0edc6cf014a 0x76c0c280930f9a 0xb4400280a50de6) (w 0x71440940a58d9e 0x17c02b80ab108a 0x1bf4367800505a2 0x29437e8507014a)) (q (w 0x141c37e40ab8d9e 0x204a0e2c6cf014a 0x7ac05286fd10fa 0x2960e286cf0156) (w 0x1b3c006850710f9 0x2ac0d989ee8157 0x27e2055c6cf0a0e 0x6ce40485fd0516))) (q (q (w 0x79a0e2c3010d65 0x76e26784d3049e 0x1734317860d0732 0x20c40d481a11012) (w 0x12842728443087a 0x2940a8869483e3 0x934122836482a3 0x9241b2422583ce)) (q (w 0xfdc2b7422784a2 0x21b42e082630a3e 0x89c2ae855106d6 0x183411284d10a92) (w 0x8640d481a10b9a 0x28b41d184e50942 0x89640486a30cc2 0x9a418d809b038d)))) (q (q (q (w 0x1bc42ae836b06ce 0x186c0a880a50d2a 0x84e1b68212838f 0x1f241c983f70e06) (w 0x1c0a11cc263048e 0x26c418d832b0256 0x6140e3823906ca 0x142c40486a3044a)) (q (w 0x1b3c378801f0552 0x2ac37e80a50d2a 0x160e28004844b 0x202112c2250e02) (w 0xe404d857d0516 0x126425089ff06d6 0x2a34461854f0aba 0x148c22c844f0b4e))) (q (q (w 0x15fc43688cd0b82 0x1984324861b145a 0x1542040c8090d46 0x24240c24239844e) (w 0x9341b2423b83ae 0x8f625084d11432 0x71c11e839f0a49 0x13c436782390476)) (q (w 0x20243518661145a 0x1438080810e06 0x1bf40a882250de6 0x7c05286950156) (w 0x127a002c2a90de2 0x247c132808f1092 0x110c02185fb0516 0x25fc10c829b0036))))) (q (q (q (q (w 0x1bc427981a515be 0x2b7a040c01f000a 0x13cc052c1a50bd2 0x20400f80050157) (w 0x5464bf849e8103 0xd9450d8265011d 0x7ec0a5408f86ce 0x52e57d820104ee)) (q (w 0x171422b8409144d 0x26c44df826502de 0x52c1b6844102c2 0x286c32184990e06) (w 0xb7c154808f12fe 0x14100829701fa 0x52e17086f1003e 0x52c0e3c1c50e01))) (q (q (w 0x7ee23383168297 0xc7c4bf8a1b0395 0x21ea047c08f0642 0x7ee380805303f6) (w 0x1bc40a5808f0ddd 0x7ea0a5c005003e 0x113c0e741fb852e 0xa6c0cd813d0776)) (q (w 0xf8459686f3053a 0x165c37c82890a3e 0x1bbc0fd88370b0a 0x283c24a41fb8dfa) (w 0xf8428182d3072e 0x10e404086fd0a3e 0x68c0ce8108844b 0x1c0c14e829b067a)))) (q (q (q (w 0x8942cb886d0af2 0x1bf437c839f0872 0x141d180810296 0x2964539414b803e) (w 0x896282838710ee 0x1bf4112814b0de5 0xe5c17d414b8102 0xeec37c84390477)) (q (w 0xa6c28f84950336 0x217c2ce85810b06 0x1bf400284f70b32 0x52e0a5801f0102) (w 0x1bf40a582250de5 0x7c0fd81c70102 0x29ca002c081000a 0x20bc2aa85290026))) (q (q (w 0x2aa2009c0050b7a 0x1c0417986ef0b0a 0x1acc2de86850942 0x4e00280130692) (w 0x1f0200fc5bd0c69 0x73c37c408191c2 0x1a1429a8b2d0de6 0xd242de85b308d2)) (q (w 0x29cc00986fd000a 0x1c0a009c005003e 0x1bf20a5c01310da 0x13dc27986f3165a) (w 0x2cb41cf8502838f 0xbec503849483f7 0x90621c839705a6 0x90e1ef83db0761)))))) (q (q (q (q (q (w 0x71c37982410df1 0x7ec59684ab0a3e 0x4ea0e3c51f0d9e 0x7ee1ab817b06ba) (w 0x1acc37782f30009 0x1c0c0e388290f82 0x18220e3c14b0026 0xf8422a815f12aa)) (q (w 0x15bc200848d0922 0x11bc2a485110a9a 0x10f428f857f132a 0x97e1ab808882bf) (w 0x142c12f815f0df1 0x137c00386950a3e 0x141b08817059a 0xd5c0eb80b082bf))) (q (q (w 0xe5c1208b19125e 0x57c37984eb0df2 0x1c40b82cd09be 0x141b0814b038e) (w 0x1aca058c0130e06 0x1c04002814b861a 0xa2402240b18162 0xd04377831b0e06)) (q (w 0x4e00980b1000a 0x1bac00283050d65 0x13dc4b140058026 0x1161498aa48027) (w 0x4600880170419 0x2c62c0858304a5 0x1bac14386170f81 0x1be20afc0050dda)))) (q (q (q (w 0x2d42f6846901da 0x2d600286ed01fa 0xb72076cb390df1 0x205c0718221065e) (w 0x17b441480fd00da 0x75c0c480b70d16 0xa5c2c88913122a 0x5c0cd80050dda)) (q (w 0xc6c34241c786da 0x71e1b681c7041b 0x1bb437c89af0211 0x1b434a4109800a) (w 0x140fd86a70de2 0x3b20fdc36d06ba 0x5c0848189031e 0x7ec426882881db))) (q (q (w 0x1bca084c35d03a2 0x30c0e3810901da 0xec564811081db 0x1437689af072e) (w 0xa6c07686f9002e 0x1bcc00286ed050e 0x1a2c2a98828831f 0x75c1068912838f)) (q (w 0xa1c14d818f038e 0x118a0c7c0050dda 0x228437c41c781c6 0x1be20fdc3a3038e) (w 0x7ec414420d8872 0x10e421641fb8956 0x154c03386f88483 0x1c0a033c4ab1052))))) (q (q (q (q (w 0xa7425286b3031e 0x1bb414387010de2 0x61c05a426d800a 0xa6c1ab8813002e) (w 0x129419d86f113ca 0x1bb41438041053a 0xec08840b5800a 0x1efc0768ac9002e)) (q (w 0x1c0c19e8397114e 0x3f410686b3016a 0x1bb41d1839f0df2 0x1bba05ac701000a) (w 0xa4367883503fa 0x29cc4f781d30a4e 0x108c4098973071a 0x1bb4020833b13ca))) (q (q (w 0x7f2076c0d7000a 0x25cc1c68a730a4e 0x279421181d31026 0x1b3a088c0d7000a) (w 0x1bb416b803b8076 0x21401d41fd800a 0x44419d81fd054e 0x35c25580050dda)) (q (w 0x1be40768703067a 0xee1d1839f041a 0x13ac25588c5057d 0x11a40e74085872e) (w 0x108c1c68a731312 0x1614042833b06da 0x1c0c19e803b0dde 0x2d437580d701da)))) (q (q (q (w 0xe8c1cf86f9041a 0x9c04a403b8e02 0xda4026825d05ea 0xdb40e986cf0faa) (w 0x1be400286ed0676 0x1bc405e8144804f 0x1437683e50b7a 0x7f431286ce809b)) (q (w 0x1bb4013804d0faa 0x1c0437c820d000a 0x1bac06b803b0dfa 0x5fc0198418804f) (w 0xec403181930802 0xa9c01a80210cda 0x74c211837b00b2 0xce19d83a301ae))) (q (q (w 0xcc16a872d0de1 0xcec0e986cf0faa 0x1bac01387030082 0x1be410680050dda) (w 0xec37e84f10e02 0x15fc4fe886c804f 0x1360c786b28067 0x75c2f680b700cd)) (q (w 0x684019870303f6 0xa1c3df829b002e 0x1c0401d86fd004e 0x9e07e80050dda) (w 0xce013805310cd 0x9a01dc27d0ce1 0x9e01986eb12ba 0x1bb2019c0cf0b61))))))) (q (q (q (q (q (q (w 0x1bc2033c0051146 0x1acc55a82f3094a 0xcf2042c0050dda 0xe7c381842d072e) (w 0x1bb437c80eb0746 0x1a5410680b5800a 0x1302042c085004e 0x16143f487e10392)) (q (w 0x33e04286ef0e02 0x1bc418e88a30df1 0x9c34a80cf060e 0x1bb404286ef051e) (w 0x1f8404040cf800a 0x235438080ed8b0a 0x1bbc3f480cf0dd6 0x19c37c40cf810a))) (q (q (w 0xa3c06787030662 0x9c34a80850dde 0xf1a033c0050dda 0x21621985950a46) (w 0x1be2067c58503b1 0x38448a4111886a 0x5fe0f985b6828b 0x101a0c7c2f90dd5)) (q (w 0x64c42680090126 0xa5c21182b90cda 0x108c1bd819b1062 0x22c2004c84d0dfa) (w 0x1437686b3098e 0x24c05e87008127 0x11a049c0050dda 0x71437741d387ee)))) (q (q (q (w 0xc9c15941c58126 0x7ee19287ea83e7 0x13040cd829b0379 0x8ea0fec0930dde) (w 0x107c0fe423b89d6 0x1c042ce885f0a3e 0x2cd20fec453038a 0x24402d81bd1436)) (q (w 0x9c287869502c2 0x89437981fd00ce 0x1c0404986ef000a 0xcf2033c111038a) (w 0x125437c839f0476 0x16042c187030b3a 0x9c2298599119a 0x1c0411286f3041a))) (q (q (w 0x108a048c4ab038a 0x1acc1ae818f02ca 0x1437681d1070e 0x19e03380930dde) (w 0x1a5455a84a50169 0x1bcc00286ed041a 0x24404986ef00ce 0x218c17a813a80cf)) (q (w 0x822048c3f706da 0xd941b38245013e 0x1bac46b8913122a 0x1bf404986ef05f2) (w 0x1437686b300ce 0x156446b8ab4816b 0x2d419283270dfa 0x1bb403380930dde))))) (q (q (q (q (w 0x28a40224165800a 0x1efc4538a0d0012 0x112402e818d031e 0x9c379850b0122) (w 0x2d2437e80930dde 0x3441b1826300ce 0x99c367806d0d2a 0x2d4194870302ca)) (q (w 0x1c0435980050dda 0x124c1ae4009838a 0x594051800908a6 0x2605a86b306c6) (w 0x1a5435380270de5 0x12742af836d06ba 0x16742c185230792 0xc9435986fd0b32))) (q (q (w 0x2d2405a83290e06 0x1c04004836b00ce 0x9e00286ed038a 0xdb409d826d031d) (w 0xca438186b306c2 0x55404986ef016a 0x1bb40e2800906d6 0x2460138453000a)) (q (w 0x24422b84550939 0x19c5a48009004e 0x1437681c50e02 0x24c0c786ee8013) (w 0x44400440278d66 0x1a541b686a680cf 0x1acc1ae86f9087a 0x19c004820d0de6)))) (q (q (q (w 0x230c21286f880cf 0x1c0c1948027122a 0x714380800900ce 0xa6a004c0050dda) (w 0x9e2bf886d13fa 0x57c37782f30d65 0xa5c00486f10f7e 0x1bc2033c0050dda)) (q (w 0x132048c0090296 0x1c0c00486f10b7a 0x1efc048870100ce 0x1437686f3041a) (w 0x42459f84b6809b 0x3143598a0d05e6 0x205c285899b0d2a 0x1bc437e8b491052))) (q (q (w 0x13403387030012 0xa6c0cd829d0186 0x206c00286ed050e 0xa1c14d819b009a) (w 0x1c02002c0050dda 0x2437880050296 0x10641f88260800b 0x1bc2026c171088e)) (q (w 0x14375800912ea 0x260eb88b8800b 0x1260fb82ab0091 0x19e09080a90245) (w 0x38c05985ff0ad9 0x2622048c3690062 0x79a019c5550066 0x9442a04093849a)))))) (q (q (q (q (q (w 0x10b40a081ce8153 0x93c0ed8611010e 0x9ca059c397099e 0x124205ac15b02c6) (w 0x42a084c493089e 0x44601f83af0142 0x12091c1370d85 0x14ac2a341378616)) (q (w 0x52e17880048283 0x5020afc5310b3d 0x120a0c5550cae 0x10f4388416584f6) (w 0x1c54278870a831b 0x15dc4738b38831f 0x272a0dec3970872 0x9d41bc40a18142))) (q (q (w 0x120e2c2d90302 0x45442641bf837e 0x6de0db8004822b 0x57a015c02b0e09) (w 0x113c222415f84fa 0x8260b6869683fb 0xe4a106ca5907a5 0x8962bf8a450656)) (q (w 0x3a211dc4370b55 0x1a4411d80e98646 0x1ab4002857f044a 0x144452a423b8076) (w 0xdac0b184890aea 0x16aa12ec45706ca 0xd9a130c3630912 0x1412e826101d2)))) (q (q (q (w 0x27842cc886d0d22 0xe1404c857f0476 0x104400240998476 0x16c42a4857281d3) (w 0xc4211dc3490942 0x115c09e425d872e 0xa3c18e83fa827b 0x9b618a800484c3)) (q (w 0x17b2139c0990d39 0x460088277808a 0x125a13dc43d0f05 0x27842cc89bb07c2) (w 0x2074248427d8b2e 0xa8658e80048507 0x452155c39709a9 0x66c06184c10a5e))) (q (q (w 0xade1c3829b0f7e 0xaee34880eb0d85 0x1a74162c0050612 0x3ac162874c8597) (w 0xa3c15a89830596 0x67413b42cb83c2 0x9de3e387c10346 0xecc056802100c5)) (q (w 0x34420c8423023e 0x1ad2010c33b06ba 0x60419d80210bc2 0xdb4010406384ea) (w 0x9dc03186bb02ee 0xa3c15a80e10402 0x4dc365402181fa 0x47e4c1825a80c7))))) (q (q (q (q (w 0x7844c680fd04ed 0x3208fc2cb023e 0x63434b42778722 0xb3601287268597) (w 0x862167c5f50191 0x19e418842d589ca 0x17bc0f283990b06 0x9c02d80450c62)) (q (w 0xa1c21a85230bda 0xb5451681a90342 0x175202dc43f0882 0x16c2ce84b313c6) (w 0x6a427284a1145a 0x128a02dc43f05aa 0x1b20f2c3fd072a 0xc3c002406d85ee))) (q (q (w 0xb8e17e800485ab 0x12174c3090009 0x6bc002427984f2 0xbb629e8004835f) (w 0x12178c52b0009 0x1c400242f38a86 0x1ce039800480e3 0x1211fc23f0009)) (q (w 0x14bc00242318462 0x8ce119800485ef 0x12117c22f0009 0x2494002406b80d6) (w 0xbf62f2800485f7 0x1217fc88d0009 0x1c3c00243018a76 0xc1e19a8004860b)))) (q (q (q (w 0x12184c4c30009 0x191c002430b92e2 0xc3e4088004861b 0x1218ac4610009) (w 0x4bc00243178caa 0x96612c8004825f 0x1218cc6010009 0x1034002432b89b6)) (q (w 0x8d611a8004865f 0x12198c46b0009 0xc0c00243358f66 0xce62e380048607) (w 0x120ddc1bb0009 0x2b34002405580aa 0x60e0c180048683 0x1203cc0790009))) (q (q (w 0x6c400241c18382 0x5060a080048363 0x12016c02d0009 0x3a41e94005856e) (w 0x1d603a823e81d3 0x147211fc5071509 0x2c38e42338466 0xd9c589809f0b76)) (q (w 0x50418d835506ca 0xbc42b884130b62 0x15f215bc5550672 0x1adc2508287037a) (w 0xe720dec6bd0d86 0xd9c085883912fe 0x13442af83a50366 0x110c2b9823d0622)))))))) (q (q (q (q (q (q (q (w 0x19842f682190472 0xa2c05d891f0b9a 0x20c4151829b0036 0x139451684a1114e) (w 0x1aac04984d08037 0x286404f8a0a8177 0x2ec11ec36506ce 0x173430d86610c1a)) (q (w 0x1284272828d123e 0xd160d281a10352 0x8f627284a10479 0x16742cb83dd0161) (w 0xd4627284a10966 0x25421aac5151265 0x51c02343698706 0x7ca0a3c09507e2))) (q (q (w 0x29f405840ef81de 0x202435181f389ba 0x20dc09e87b886df 0xa242c287c10f8e) (w 0xcca1b9c9e106e3 0x21dc536838b0a6a 0xfdc282838715d6 0x1cc06f433383a2)) (q (w 0x29b421183ed003a 0x7614b80fd0bae 0xd5c131836b0ead 0x740f1856b0ade) (w 0x760e883f70782 0x7417682f114d9 0x78c024800c803b 0x235c04186e880e7)))) (q (q (q (w 0xe2415c80730e62 0x761998797003a 0x97c05d823d0ead 0x3ac333861b0c1a) (w 0x17442e682f104f2 0x43408586e907f2 0x6940d081a91012 0xdec15c88310a1e)) (q (w 0x12841df83b7006a 0xfdc459838b09ca 0x1e24199879703a2 0x105c374401d803a) (w 0x741d184e30a16 0x156200ec3330f2e 0x22540868969007e 0xa941e74035848e))) (q (q (w 0x1b34583879d007f 0x20e17486cc80e7 0x1f1c06fc14b0e89 0x99c0d9821684bf) (w 0x25640cd85c50776 0x20241bf87c1116e 0x1e241e78367048e 0x1d5c1b580390d9a)) (q (w 0x743b388b30106 0x271200ec0730f2e 0x4f43e040398706 0xa243dc8585106e) (w 0x2532039c25f01be 0x197422b814302de 0xdcc07c81cb0c86 0x1f2413282671436))))) (q (q (q (q (w 0x2784039875706d6 0x20e12b879c80e7 0x1ce00e88b300e6 0x3e628381bf13dd) (w 0x1cc374836f0f2e 0x7600e82570f3a 0x74039c2d50e35 0x19fc3b3401d8d9a)) (q (w 0x1d9a09ec4ed09ee 0xeec33f819b0bf6 0x97c0f188dc84bf 0x29b20f1c5270052) (w 0xe4453819b047e 0x37414085070e36 0x2964536403986ae 0x1e244d7802903c6))) (q (q (w 0x1d9c1ab80390dd2 0xc9410140398666 0x229c0cf819d093e 0x2f43a282f90e36) (w 0x24030419f8eae 0x229c3df819b01fe 0x141c43e871b05ba 0x1b340cf86e901ba)) (q (w 0xe43ab815d02ae 0x95c3ce801d0552 0x19aa004c0fd0666 0x1e241cb8029097e) (w 0xe541c883330ece 0x1d9c27b837b075a 0x6dc15040398666 0x19ac1bf834080c3)))) (q (q (q (w 0x1ba4021803900c2 0xccc490876701f2 0x26004873101fa 0x1b34039803f0d99) (w 0x95c3ce80090f2e 0x58417487568013 0x2600e80090d9a 0x16742c0846d0535)) (q (w 0x1b0200ec59910be 0xf4201cc2f105da 0x9e4044403f84ca 0x2262c6891c80e7) (w 0x1ae206ec1230d99 0xaca091c6b704c2 0x1c5c18e828f0576 0x53c1af8036833f))) (q (q (w 0x1adc26f818509fe 0x1aec07186b9033e 0x1b403f8690806f 0xde35d803702da) (w 0x4ac4f089bb092d 0xf84327831b0642 0x1b342c285990f72 0x278453a406d87d6)) (q (w 0x16643dc83e10c7a 0x104c0c1414f8b0a 0x4ac1b6835b0ace 0x1b41b28267029e) (w 0xcbc01886c7145a 0x1adc3dc851f0c9e 0x1ae41f586cd017a 0x1ac403b806d95ce)))))) (q (q (q (q (q (w 0x169a01bc6bb006e 0x21c22786650a9e 0x894466832d0aea 0x2b9c35c40878afe) (w 0x1b2c03686ba829f 0xb24573812280db 0x1aec365806d0d62 0x37201bc95d006e)) (q (w 0xc8c172406d83da 0x113c2d340dd8b16 0x1ae406e86908247 0xe7c0d783310a2e) (w 0x1b3403686b709f6 0x1aec01b86b503da 0x7dc18c86c080db 0x1b1c17f84c70d6e))) (q (q (w 0x67e3e0819b1556 0x245c0d7c37f0775 0x7dc35b88a703c7 0x67c35c82310332) (w 0xdc35a806d0d62 0x654106419f8d76 0x2a62106c02903db 0x1adc53785ed01fa)) (q (w 0x13cc10c8a15051a 0x1b1c14d88a70546 0x67c0cd8193036e 0x1ad403686b1030e) (w 0x8040f1406d806e 0x64e0cd80370d6a 0x27454283090d81 0x67e57886ca813b)))) (q (q (q (w 0x183c50681e90089 0x153c09181c283c7 0x15fc112886d119a 0x1b341a9812a8247) (w 0x1b2c516836f0246 0x19840d481a11666 0xb443488809141a 0x66c07182790442)) (q (w 0x1b32091c6b1030a 0x48c35c80dd0aae 0x88436382d10d22 0x6140718279035e) (w 0x66c35d80370d6a 0x7ca091c1930d62 0xc940d0812b03c6 0x2c36686c70636))) (q (q (w 0x1ac40cd872d013a 0x1ad435d87bf0326 0x131c35c409d806e 0xdc35a809d033e) (w 0x27609186b70d76 0x165c28f83410019 0x2ccc365829b0af2 0x2743e086b900da)) (q (w 0xe0a091c0370d6a 0x1c448f83ed03e6 0x34360800f071e 0x165c28f885f08a6) (w 0x1b414d82350af2 0x1ad404e87c10d72 0x67c09186c7006e 0x1ad404e87c10d72))))) (q (q (q (q (w 0x16e42cf400f806e 0x1b60e786bc806f 0x283c22283d91535 0xbcc17b86c080e3) (w 0x48e0e786c2813b 0x64e3df81e10021 0x68c008897f01cd 0x2c0928325033a)) (q (w 0x13b43df88a703c2 0x39e0ab85c48023 0x10b42fc89c31205 0x4e426241258396) (w 0x225c21c8125026a 0x39c59686bd0d86 0xd94132826706fe 0x3e4358801106ce))) (q (q (w 0x1312092c6bb001e 0x1b0c21c8143027e 0x283c15f41358d7a 0x4d40a4857f119a) (w 0x1af436188970872 0x4d61bf84ab165a 0x94412682ab0d85 0x13b459681350d7a)) (q (w 0xb8435d800f0022 0x3e4358819f024a 0x10e4050401186fe 0x2cb435e86c3112e) (w 0xdfc008826706d6 0x3c07c86b109da 0x225c12040118d76 0xbdc08a41258d7a)))) (q (q (q (w 0x4941c384490982 0x1a442f680b70d86 0x66c0ce81a3011e 0x4435c87c70f82) (w 0x1aec07c86b1001e 0x110c14883ac8023 0xdec1c386bd0086 0x1dc3dc851f0982)) (q (w 0x47c35b87730d22 0x1ad40e48ae70d72 0x3e435884ed0022 0xbf419a4011801e) (w 0x113c2f340118022 0x21b42bf85a91186 0x4562ae87ac81f3 0x165c25881a503e2))) (q (q (w 0x186c11e8499044a 0x15e41a2828d141a 0x1efc151829d145a 0x3c00886c70d76) (w 0x940378124826b 0xe5409a869101e2 0x183411e81db065a 0xd1430d84b70bee)) (q (w 0x6940d48a0d0b9a 0x15e4145828d122e 0xa741518a2d0d6e 0x3c25084e50f7e) (w 0x3c635d80110d8e 0x287401b803308c9 0x14c35c821d0d9a 0x1b2c35d85291666))))))) (w 0x48c10c40338d6a 0x1664227857d0532 0x3c25084e50b06 0xde07880110d8e))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8449581673783096680498),(3,106115154387097),(4,17046683673),(5,35738289102901),(6,1327236),(7,12886179942),(8,15369502876),(9,328785315336847385),(13,38085775467805537710022692),(14,4612100399076229947433),(15,140203504705719),(16,631395664990207324732155830310),(17,92919605436553),(18,100616656592982),(19,572025878931218482),(20,15638241382),(21,6641589058989466239028),(22,1482917),(23,1144045712696524903),(24,17114718310),(25,105565197140092),(26,26599061539910320144982036),(27,864776898751455285),(28,1941660),(29,2072672),(30,1071984267951915110),(31,3837386673830488252424),(32,69825498636343),(34,30239120072723),(35,9445732883617782431840),(36,130854165962854),(37,60755828175034758819020933),(38,633902377252655413823825887328),(41,17249050677),(42,905316444371320965),(44,7969822202239789465736),(45,309516143387879346411172962325),(47,6899911046515465175184),(48,15369535651),(49,12953288828),(50,100067035111527),(51,534850550051423518200377278596),(52,8560320675132556468377),(53,10537279629),(54,900805694294048855),(55,905332388095271008),(56,262474723942004343939086753862),(57,1153051260469190752),(58,584369360253519451893135442052),(59,12147982460),(60,905324691513966745),(62,69825498669118),(63,12148088985),(64,1062975419294638133),(65,17046683772),(66,15053106181177403474010),(67,314474552821518699560308301840),(68,58830650564658),(69,12885917760),(71,292766414929207321),(72,1153061708178464870),(73,10846969271807239315490),(74,11678236816),(76,83571407069208),(78,15906676892),(80,3837319124235667644433),(82,468429890140839960),(83,138549002207290),(84,468430992672546863),(85,55528894308376),(87,2398355985198288748569),(88,217711691915340),(89,141574580437450176494235446152048429776912),(90,1765464384605634593),(93,498222236856945090953020394872150673391650),(94,68723839295543),(95,11145132064356775537102026716849021002300954845223),(96,3984965150914137309189),(102,162185079373900),(103,4612140935320965701685),(105,824254399589310608),(110,571992890763812889),(111,139650929770554),(113,15637749862),(115,19647000144311210024837136),(116,140753462182033),(118,1031432075196457013),(119,391848905400533023),(120,864776898751143956),(121,125906229436456),(124,572025878864437310),(125,7379517376985113370756),(129,3283813213184631152665),(132,436899197540237344),(136,31435318265738588806365201),(138,119686903061564527401402385),(139,17115859211763305212328337772254478340),(140,9298185936130511175733),(141,683379777538986341737875841046),(142,17181941917),(143,56628808704041),(146,900805694293991446),(149,140200484061280),(151,1153047412648313001),(153,2555893127110266504437837280378905),(155,2072769),(157,1153042464376094816),(158,9372008964859049615401),(160,1153061708111470688),(162,83017289097269),(163,633902377105045427488052871264),(164,38083487868852574695440400),(165,1581243),(166,255045874448340955949563002884),(167,12147982394),(168,160948225071494450633163087876),(172,436896994691325960),(175,139100301295668),(178,1581233),(179,12953288762),(181,88521357631584),(182,12282405033),(183,20937125966416439450017518172783321113),(184,106114550341728),(187,88521223381088),(188,88521223315552),(189,106113677893728),(190,7379521881134630494280),(191,1148547112495464550),(192,106113677860960),(193,1153052362329948318),(194,100616656707686),(198,98962019614745),(199,1026930678283706420),(200,8052366703741283899272020667547652),(201,31435871586986662025248792),(202,129208187396198),(203,130307497394240),(211,3800475185030400983044),(214,3689583022265780551684),(215,15369273446),(216,8560118009301034016901),(217,16322454126856882780053508),(218,7010591510958527815829),(219,15369281699),(220,238710573070721028),(221,100617462030438),(222,60453006298192462509236277),(223,15369314469),(224,6789226074075533967496),(225,2535571103424877829778603610619908),(226,77076142299425759340732512),(227,140201155698790),(230,105564190449728),(231,56631157776457),(232,14564270176),(233,9445732883617312669792),(234,572004985391734809),(236,4612235513113774465077),(242,574442565386721367666364702745),(246,15571132518),(249,217711691735137),(251,100616522457190),(252,77077728895065830550995046),(253,499935296457424943),(254,477434343435509836),(255,16040452198),(257,292768064330965033),(260,824251650742321176),(261,468400752277372933),(262,1876070),(263,68727664926827),(265,9408776336827094974560),(266,100617462030484),(267,255041944922769754453662908420),(268,468429891416006692),(269,360328107062009881),(270,69823350923317),(274,69827377504303),(275,7449616431),(277,463924094242054217),(278,109962437927015),(279,11745452195),(281,130857723322531),(282,15772115046),(284,1648386740300103745),(285,633902376256382561173562384457),(286,91882162774890302098808869),(287,129207985578148),(289,4021858630813608386568),(297,217710416576588),(298,213858098855952),(299,17047724158),(300,76773873924016204953190563),(301,12885426217),(302,495452590638293065),(304,562985691509088296),(309,1648378493828644910),(310,2072733),(311,42540468463932275369824750559830622249),(312,220698374591201296),(313,105563317854232),(314,141304358510688),(315,15369543842),(316,1450153),(317,125351037181977),(318,309521885969989943442104721438),(319,1134996176808091772),(321,866596112242148767599620784158),(322,140200686051430),(330,563017030409011237),(335,454892702778204165),(338,68726255214645),(342,12147228730),(343,10201022488),(347,633902377805647850736070336552),(349,85772107964439),(351,37783433336942139647148102),(353,55617339958258088631001161),(354,106113073078295),(357,98966247776308),(358,92919000907830),(359,1841985443143499780),(361,490951190168395849),(362,1482909),(369,1532061),(371,1031434827868741785),(372,1581213),(374,1941709),(375,567031852584685202960177356873),(376,1941739),(378,95668317397088),(379,15906726117),(381,102816619503779),(382,1876133),(384,1941628),(385,129757741391974),(386,70125815077915212213698693),(387,15369314406),(388,127558718431396),(389,6789163018732545753224),(390,1053968221651796121),(391,15369576617),(392,60480052568134),(393,220455168622608),(394,15369535657),(395,8560118005452542083230),(405,1153052362329628774),(408,102815679930470),(410,15369273493),(412,1148548758742237249),(413,14563876960),(414,140203102093414),(416,15839568005),(418,2555846084482005364178889004703781),(419,83019436851287),(422,140200686117008),(423,842274297670394025),(424,1783494179164053605),(426,4501496505172345921562),(427,17248559200),(430,14832345184),(436,1053957223044874280),(438,17249067104),(439,563005485268508697),(440,4612122917073225949225),(441,563003283695116329),(442,14832738400),(447,1941733),(448,3911115109379162546180),(449,14027432032),(453,1630311),(457,572025878998425662),(460,179226167279687),(461,7416419872882147139732),(463,1638599),(464,17046683706),(467,1071984266945306726),(476,1787996128852484100),(477,129757741351014),(481,224853215133712),(483,224307486343244),(484,216061149134924),(485,1639370194458206284),(486,222658218901580),(487,139648513851450),(489,1917132),(499,125357748953229),(501,572025878998425659),(503,129757741392034),(504,140202699120736),(505,220459195646028),(507,14027399264),(508,1842001386934575125),(511,69823350923296),(517,3542139695506580029456),(521,14026940512),(524,9445723876418527690848),(525,941364485729419361),(539,3542202739855123136536),(546,477434343301267532),(547,9445732885817342558304),(549,9445732885816805687392),(550,8191345279406278180960),(559,1157564759123951713),(572,2576168109073645564602134200680478),(573,12913288357932669026334),(574,12913288357382577635358),(576,140202632290479),(586,490950640211279948),(587,3911115109377417396240),(588,1783495275789672464),(589,2398360486598624477200),(590,32040113293503725050454064),(591,16019964363487499526471684),(593,574464024742419781414476505113),(594,69823350890549),(603,1783494180103602273),(607,1044943977483362406),(613,563008784206323785),(619,32040260867454665727688722),(628,38388006913699795450445840),(631,8389492835),(637,108863933456486),(640,1071984266005733478),(641,1062975419429871718),(644,855784545856962662),(646,6752301057431114416230),(652,9445728375619639058601),(667,1842025578270933025),(674,8227711776020429873174),(679,1648378493627318318),(684,220701673193193488),(686,1783461189653897241),(687,1765446791144415257),(688,855784545856987280),(697,495452590436966473),(717,69827377856604),(721,436900846807425041),(735,3579064702804546494484),(738,1955575573485734535184),(740,3689528979070252105732),(742,216056316706820),(744,218255339962372),(745,12819243169),(748,6789226070776797757576),(751,3252489),(755,499959488733487194),(758,153135582879563780),(759,14647264293610085326885),(760,3252501),(764,3252503),(766,16322195845417702990692356),(769,3350811),(770,15906676860),(771,3557105699),(773,3252517),(775,3252519),(777,3350823),(778,628945781908712744723743039585),(783,3350833),(784,12148031637),(787,3350847),(788,13355991172),(795,4095654622005155168302),(796,4685873850826881409049),(797,262470491963639815252983660560),(798,53330676506655),(799,9445881498006969508009),(800,1062975419630133268),(807,35738087710761),(821,139648849444990),(822,13221798050),(824,17181941856),(825,855784545856987238),(830,65288783422205408773849233),(832,1071965574308085862),(833,7969898771131109802080),(836,69827377872958),(838,1031434826929086567),(849,1787984580960264210),(853,1648386740300103743),(863,4685909892270431543313),(864,15705145500),(878,17047134334),(918,572025878998425655),(924,824258248953856148),(937,7416419876731041906841),(953,824258248618221716),(962,12148088997),(975,102816485146648),(978,13422567513),(986,69825297129531),(988,8389492795),(991,3691421716),(992,3959857188),(995,3959857172),(996,53330676531225),(997,55528894382121),(1006,129757943210021),(1007,101167217803417),(1008,15905824890),(1009,13423018073),(1010,10805059646),(1012,15705350341),(1014,129757741818020),(1015,571991241227903023),(1017,129757741351061),(1022,833265447134036008),(1023,1049448671051579432),(1026,105563988983872),(1028,3556974611),(1030,127558718398628),(1034,98966919217204),(1042,828762948092846230),(1048,56631627382820),(1051,8389361723),(1052,396351403905458184),(1061,8560118009301034098824),(1062,1031445275444060308),(1063,680100174488068169),(1065,572024229395619902),(1068,549474892626976794),(1069,10872717398),(1071,8389361715),(1075,17181941980),(1076,3837319124235667931153),(1077,35738288791561),(1078,8523849836),(1079,138549337817212),(1080,25993897523213369436422148),(1086,127558718136453),(1091,563009334029361188),(1099,900805694293991495),(1101,572024229194113079),(1104,463926292795432998),(1105,391847256133091353),(1107,3691421732),(1110,31435650374687562276347921),(1121,69827377741886),(1122,436899197540294726),(1123,68725651185684),(1126,8523849820),(1131,55529028624425),(1139,3247018808627597598759),(1145,38387305910397901178519568),(1146,65288857168646558186635400),(1147,140754603040958),(1148,57430765657765662059315344),(1151,1076417492459208742),(1152,391843407506751513),(1153,218256615219220),(1158,240189082819596848264777154576),(1161,34088551882790),(1185,128656552230976),(1191,572024229194113083),(1195,292768063391211537),(1196,35738087579673),(1198,2072757),(1199,141304223744096),(1203,3246919713490326421521),(1205,70126146975193350909665413),(1206,468400752277348360),(1210,1581237),(1211,67073565040675),(1212,1157550457016320096),(1215,35736879570961),(1219,69823350825001),(1221,4095654622005155168305),(1222,1581108),(1226,572024230268117079),(1230,1058448727910678691),(1235,53330676473887),(1240,53330676416537),(1245,53330676359185),(1247,119687235224578136406892576),(1258,218256615178265),(1264,8389402715),(1265,68726725288027),(1266,1031445275443667077),(1267,8389492787),(1271,15571132580),(1279,463922444571959369),(1286,1787984580960362514),(1287,418884799030812742),(1288,468429891147571236),(1289,60453153633449323260231702),(1292,468430992672432175),(1293,218256615219225),(1295,7969822189595405746312),(1298,65288746528717261757423752),(1301,7416383844085396471847),(1302,8389484645),(1311,17114341551),(1314,572024229798092847),(1316,8560118009301034123397),(1323,101167352037535),(1327,3837386691973973581859),(1328,3579082729848782200849),(1332,756674562896945192),(1335,3837377684774920298501),(1342,68726255525965),(1344,688321261383786147337877004296),(1348,14832099453),(1349,4649079464410648657936),(1355,572025878663061566),(1359,3800425643785031442457),(1360,391847256401567769),(1370,1531956),(1371,12148080680),(1380,396364600662204435),(1384,4827797863492606607893446817030214),(1385,5354813653491273922465216791248900),(1389,38387896255756103330775116),(1390,6789226069122697855063),(1393,6862999513178378346548),(1394,864780199165861952),(1395,1532085),(1398,9297978736455878959163),(1401,58035449928507909146345622),(1403,69825498456095),(1404,1876169),(1411,139654956556414),(1417,102266795630643),(1420,572013784035156041),(1425,129757741392036),(1429,1004385735937810502),(1433,2072763),(1435,3984965149814424313933),(1436,463924643527991334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2471089 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ec03982a90379 0x1ac411e836d0342 0x187c32f86cd0036 0xf24466801d0c26) (w 0x147c2918445078e 0x28b400784a109ca 0xdc00886c70d76 0x111200ec6b50066)) (q (w 0x74259859d07ba 0x3c25084e5006e 0x1b1c35a8033145a 0x494361401d8022) (w 0x28341c080b70746 0x139425a80c10966 0x28b4078800f0942 0x86201bc0110d8e))) (q (q (w 0x164c0ec81238bde 0x7cc00784e5006e 0x443638a7d13c2 0x124c051849a806f) (w 0x2ec29b849d00b6 0x6940d0823d0152 0xdc466885f0536 0xf1c1e4861f0cbe)) (q (w 0x7cc4f08a7d0c1e 0xcc0788a2d003a 0x128427286bb0d6a 0x7600886c7001e) (w 0x1664019c585029d 0x35c10a4037803a 0x49618d87c881e3 0xce00e80330b2d)))) (q (q (q (w 0x4a435c88590d6d 0x30c05b8ae70e72 0x1ac404d8785021a 0x2a409f827d0ab2) (w 0x5843e489b10236 0x3c25084e50882 0x164c0f985f1052e 0x28b41e386030066)) (q (w 0x4436386bb003a 0x1ada019c03708ae 0x2b9c3b986b9017a 0xb400e80d70d76) (w 0x278400e80330d22 0x72019c01d00ee 0x10f41a3403792ba 0x1b0a03bc6c3058e))) (q (q (w 0x1b61b6813b00da 0xbd40eb80770d21 0x15c42a4855b09a2 0x98c47b86c10706) (w 0x5541b3836b0636 0x253c366836d00da 0x16642298445089e 0x161428f85230d6e)) (q (w 0x28b435c87b9017a 0xcc01b86cb15ce 0x128427286bb003a 0x3e00886c7001e) (w 0xdcc35c40118296 0x182c25b401d8022 0xc05c81ab06aa 0xce00b87b90b0a))))) (q (q (q (q (w 0xf8401981a70af9 0x20dc14489e1002e 0x16143e387c10f72 0x1ac4181898d0d72) (w 0x1ad2019c4ab001e 0x3c019801d12ea 0x76007814b013a 0x147c142809103f1)) (q (w 0xd8435a82ad0f72 0xce00e800f04ea 0xa1c14d819b035d 0x3c14280330d6e) (w 0x12ec0ca87e88067 0x1b34436851f0052 0x3b435c40298066 0xce35a800f0296))) (q (q (w 0x10e4038883702cd 0x13ac36188970996 0x3c01983870d7a 0x3c4ba8029003a) (w 0xa60df8b22803b 0xce3658137001d 0x8ec095401d803a 0x1b1c0b8813b0d7a)) (q (w 0xdd41a485bd003a 0x1b0c007801f0d82 0x9ba00fc00f147e 0x1adc00785bd0072) (w 0xb1415a4037803e 0xdc09581e10042 0x1adc0078361051e 0x59400886b9003e)))) (q (q (q (w 0x7440e94021801e 0xc418886c3112e 0x12042da81710a92 0x3c2de801d0d8e) (w 0x18fc28c804c806f 0xe62de81d107ee 0x10bc01c8897038d 0x11a436182bb087a)) (q (w 0x1adc0e28691006e 0x843588281003e 0xb6433e4037801e 0xacc07082bb0676) (w 0xd3435c8171051e 0xdc18d83430696 0x7c35b80210d62 0x2634007401f801e))) (q (q (w 0x165c2f781f28043 0xcc01bc7c10b0a 0x7436380110d72 0x9a00fc021003e) (w 0x1b3401080338512 0x18c00e86c7003e 0x4435c400f801e 0x1394018400f801e)) (q (w 0x1e1c55087428023 0x24357401d8d5a 0x860bd800e803f 0x3a01cc95f0ce1) (w 0xe5c038404d81b6 0x10e4281850f106e 0x1e241cf830d0e8a 0x1e7419d835d05c6)))))) (q (q (q (q (q (w 0x3c3b3837f160e 0x18c1b983ce80c7 0x1c6c1bf813d15f2 0x3c583879d0dba) (w 0x18c055879680c7 0x1cc407e86dd0e36 0x7d4117819880c7 0x18e031801e80db)) (q (w 0x49c090805701a5 0xa9438d407785ea 0xbbc1f7409d8dba 0x1d9c21c85970a3e) (w 0x2743cb8585004a 0x18c374879d0e62 0x1e7404e879705ce 0x27639880630dd2))) (q (q (w 0x3a05cc34f00ed 0xcec05c40d386ba 0x30c04e874505a2 0x27639880630dd2) (w 0xe8205cc2e3001d 0x1b7438d829d0512 0x276599801f013a 0x7bc0e082590045)) (q (w 0xb44003833b00ee 0x1f1c3e080c30336 0x24357809d0e8a 0x1c6c03186e90e62) (w 0xbec33540078dba 0xa94068874500aa 0x1e741738797001e 0x1abc36e871b04ae)))) (q (q (q (w 0x18c37487310012 0x1d9c06783ce8047 0x1c12b879d0046 0x19aa003c6dd0e36) (w 0x1cc4283806910fa 0x1c3cb80630dd2 0x1e00780090d5e 0xdfc184806500e9)) (q (w 0x88402b830705d2 0xb64140896b0452 0xa6c0cd85070552 0x1b7438d8007050e) (w 0x18542b640098f2e 0x9e41bf8309025e 0x117c11f8507060e 0x66c283880d0012))) (q (q (w 0x1c14387970536 0x2636e871b0b22 0x1c00780bd079d 0x1d9c06780de8047) (w 0x1d5c16c81750736 0x2400780d10046 0x3a004c6dd0e36 0x18e0298055823a)) (q (w 0xe4004c0090105 0x30c0a281208073 0x1b7438d80070f7e 0xb6414083790636) (w 0x8e011875680cb 0xcec01c879d00ca 0x5dc00740658012 0x196004806500d3))))) (q (q (q (q (w 0x1e7400483570045 0x6ba004c0650072 0x66c07e84f70326 0x1e5c143829b033a) (w 0x24374800711ae 0x12011c6dd0e36 0xa1c01187670892 0x1ba400388d70f2e)) (q (w 0x7c36e871b0012 0x1e174800e800b 0x108c004c0d1001d 0x144314401f88a6) (w 0x1fb40db800c8047 0x13ea01cc1970682 0x10436f40518942 0x1961fb82128083))) (q (q (w 0xc6c194812b0009 0x20e07982a680eb 0x1b5a04ec38700c1 0x142457940d184b6) (w 0x2cc072811081b7 0xe5c45084f1022e 0x2741a0885a8167 0x3ce2548a5e81bf)) (q (w 0x1d9208bc0fd0fc5 0x265208dc4f70076 0x179c436411d8afe 0x1f841dd412193c2) (w 0x4d617b8340824f 0x70a09bc26d001d 0x1cd209cc1a1034a 0x4419c806505c6)))) (q (q (q (w 0xf7425984f109ca 0x1409c859d088a 0xa542bb857f0b06 0x2024152829b053e) (w 0xda42b84011945a 0xc404882b70672 0x28b42d0836d068a 0x165c0d2851f050e)) (q (w 0x45424c40918af2 0x24400282251186 0xa6435181c3089e 0x28b440481a50352) (w 0x15e42cb885f0516 0x42c05988708123 0xdac272809b0432 0x127c330855d04d6))) (q (q (w 0xa8c06388090d46 0x169c1968151044a 0x31c2cb82251186 0x8d458940b38546) (w 0x15c41c183d30282 0x6c1b680310672 0x111422780b3000a 0x165c28f85230122)) (q (w 0x15ec145828710be 0x3a00dca2d0af2 0x11e2008c01b0022 0xcb42fe844f09a2) (w 0x18e42d488cd0b4e 0x1524002857f044a 0x142c039856f06da 0x6a40d2843d04f2))))))) (q (q (q (q (q (q (w 0x4408b83f70342 0x12b429085230a3e 0x10f436f84af1012 0xd4200dc1a50022) (w 0x15e414e80c50d46 0x89c2a740918b2e 0xd4c08187268167 0x14095873b0636)) (q (w 0x10f42cb857f0b0a 0x2461b780910022 0x169c13180650009 0x1394059844f06d6) (w 0x19840588253020e 0xa8c14d821910be 0x148429188090d46 0x110c08b80910036))) (q (q (w 0x1b52008c36f0022 0x6e076831505c6 0xc1c03a80db0da5 0xeaa032c31b06c2) (w 0xa436f86d9072e 0xdfc00d837b00ca 0x4042e2897f0146 0x91c00780e1027e)) (q (w 0xa5c57c87e306d6 0x284a014c36701fa 0x50c002833d05c6 0x26c2e28959065a) (w 0xd9c12380290216 0x1f8c1cf800f06d6 0xe4a014c0fd15f2 0x66c00289d50932)))) (q (q (q (w 0xf2a032c1af067a 0x13ac1214075878a 0x1662048c42b0eba 0x11ec04880b108b2) (w 0x196c328864900ea 0x2ce27583b08123 0xf741ec842b0eba 0x16742c180b108f6)) (q (w 0x157411280910b2e 0x3f43f180110ca2 0x61c13b409182ae 0x24450d85d10036) (w 0x57408280ff00ca 0x31c57c839f0052 0x1200dc00f018a 0x12240fe402986da))) (q (q (w 0x157424c836680cb 0x246112897f1436 0x2c62bf80f90b31 0x191432c807508b1) (w 0xf84058832d04aa 0x1d62bf85970b32 0x36e13c80e30361 0x2d2076c1b90545)) (q (w 0x9ea07cc2b1048a 0x443c340ff86fe 0x3fe21e80ff0203 0x37c21e81010f05) (w 0x37e08b843d01fe 0x894058832d0ab1 0xb8c39f40b18122 0x3fc06e800481ff))))) (q (q (q (q (w 0x29c0074101801e 0x4409b80a68207 0x1406e800f0202 0x1d9410b81c681bb) (w 0xfdc31f81468203 0xdb407a810103a2 0xdac04b809b0216 0xc7c0f3855f093e)) (q (w 0x2bc2fb860d063a 0x1f0408c81a10b9a 0x31c0628959011e 0x37c0088361053a) (w 0xa2417080dd026e 0x4409b800f014e 0x4dc0088102814f 0xf4c188817e815f))) (q (q (w 0x116c04483d50472 0x4240858469084e 0x28c04d85a30506 0x19243288661137e) (w 0x1f040d08a0d093e 0x1684057863d0512 0xd9c123831b1012 0x16fc063816106d6)) (q (w 0x37405384410022 0x1f044bb85c88023 0x20242c28289011e 0x1e5422085bf018e) (w 0xf4a044c1370022 0x22407f40a785da 0x1932044c011001e 0x114422c81290c06)))) (q (q (q (w 0x17241f0818b05d6 0x1f0441b87b9018e 0xa244ac87c7011e 0x2024171873f0b0a) (w 0x4dc00887950112 0x2be408b4011801e 0x147c4f340898022 0x21340618641053a)) (q (w 0x2be069801103a2 0x147c151819b0fe5 0x4414e85790b2e 0x75c47f81f6818b) (w 0x3411b899d0a3a 0xe341c883d309c6 0x440628423097a 0x1f1c39a857b01a6))) (q (q (w 0x1efc39082a30336 0x15e42cb851f015e 0x107426040af853a 0x15e42cb851f015e) (w 0x44151819b053a 0xd9a057c0110036 0x4400d80af006a 0x57407340358112)) (q (w 0x13ac2bd8a19006a 0x15e4151819b024e 0x2bc008801b053a 0x2a403a8148806b) (w 0xdac1b2815d02ae 0x66c09384eb006a 0xa8c3df85790af6 0x2bc00d829d0f8e)))))) (q (q (q (q (q (w 0x83a00dc0110956 0x6cc09984d10b02 0x2c41938839040e 0x1f2412384ab0b8a) (w 0x440cd81af1362 0x6c04485bf018e 0x165c2c08132806b 0x62426885e70b4a)) (q (w 0x28c2d185c90926 0x1f24255803504ce 0x440cd81af1362 0x5844f085bf018e) (w 0xd600d80891012 0x12a425385d1096d 0x66c0d780350aee 0x20242df80c70022))) (q (q (w 0xe6201ac01b0112 0x5bc102833f02b2 0xafc26881e70122 0x188c45387c1048e) (w 0x15e42cb85e70af6 0x1f244d889d5137e 0x18cc00884ab13c2 0xa2c2e6860d07f2)) (q (w 0x16fc06380350536 0x224404801b02c2 0x4201ac011041a 0x1d601a84e303da) (w 0xcfc085811d01e9 0x1ec04d85e70bee 0xa2c13485970b9a 0x186c31189bf0af2)))) (q (q (q (w 0x27543e088a70536 0x1f2412380110956 0x27842df80c71362 0x6c044880902c2) (w 0x1f7401a807509da 0x441bf803509c6 0x1d0c1bd80808037 0x1e1c1cb82e3075a)) (q (w 0x46c00780890c0a 0x4dc00d87650086 0x53201ac01115f2 0x1e1c0d78035018e) (w 0x1d0c3e087c70336 0x12ac57c876505c6 0x6c09b8809001e 0xdec05940358022))) (q (q (w 0xc54051809b0eca 0x1b9c2ac81af061e 0x1f0431e808f0336 0x6c09b8367048e) (w 0xd40b0836b0022 0x4dc00d81030112 0x6e13c812e8023 0x1afa01ac1b700d9)) (q (w 0x13c025406d886a 0x13e0db89ee8097 0x1fba03ac2d100ed 0x12840604077866e) (w 0x2062dc800480f7 0x12044c3530009 0x155400240318062 0x2462ad8004811f))))) (q (q (q (q (w 0x12054c35b0009 0xfc400240af86b2 0x2ce2da80048163 0x12060c5b10009) (w 0x16dc00240c58b5e 0xbe2d0802e800b 0x3a063c5a108bd 0x36400740dd82e6)) (q (w 0x1ae035800e81b3 0x3a06fc169001d 0x5ac00740e782f2 0x3fe16a800e81eb) (w 0x252007c131001d 0x97401841018122 0xbc40c141038a92 0x240698422820b))) (q (q (w 0x42604480c0820f 0x4561cb843b0759 0x1a0206cc0d90019 0x174c15e41198062) (w 0xc2c10f80f7144a 0x3de0f5844900ba 0x734412810f0bb1 0x43e57281eb05a2)) (q (w 0x1cca08dc03b0ea9 0x12fc00641278172 0x38c0c282208253 0x31601480c48257) (w 0x4be1f482f107a5 0x2b8a098c16d0e5d 0x3fc031803b1666 0x4ce10e871880c7)))) (q (q (q (w 0xa1c07780770ab1 0x98c04f850d0e5e 0x1e1c02e836706ca 0x4435684f10eca) (w 0x1c6427986e709ca 0xca4339872e80ef 0x1b9c03b80ef8636 0x4435684f309ca)) (q (w 0x15c28640778e32 0x98c168818500be 0x44052405786ca 0x73c23b855880bf) (w 0x66c07b827e814b 0x2943b282190736 0x27c02b84a11432 0x1d0c1b3836502aa))) (q (q (w 0x1b9c16880250266 0x1dc252872f00be 0x15e38c80110d5a 0x21bc50f804b0129) (w 0x66c0e082fb04fe 0x1d9410c844900ba 0x16942b9404b85a2 0x12841c5804b039e)) (q (w 0x1b9c012805701de 0x1dc252872f00be 0x4435681330e86 0x3fc03187950e32) (w 0x1d0c18e87548097 0x44388401d803a 0x2f439540578e9a 0x1d0a03bc79500c7)))))))) (q (q (q (q (q (q (q (w 0x23c060409f95da 0xdac2d18558814b 0x2cac00240ef887e 0x1cba002c2d1057a) (w 0xc442a4800511ce 0x1e1c450839703ae 0x12ac02586e70636 0x6d439c4005887e)) (q (w 0x1e14573809f0592 0x1435680110e32 0x1ba002c6e70636 0x1be1c586d110a6) (w 0x11e0c08357008d 0x1c2454487e50899 0x1c642d58469008e 0x10e438583f70076))) (q (q (w 0x212023c8530862 0x23cc1e18523166e 0x1a5a042c47708ea 0x2a244ab844d00d2) (w 0x84225409f83a2 0xd5c0b28571025e 0x15241fb809f0e12 0x8601d87190d12)) (q (w 0xe5c45080bf10d1 0x11d404280210e16 0x16ac2a5854d08d2 0x13b401d87190d12) (w 0x8638a84a110a6 0x8601080470595 0x57a023caf90e15 0xe5c15f409f90a6)))) (q (q (q (w 0x11c27685ab08ea 0x84255809f0e32 0x11e429803a8043 0xb2c21c806f0e15) (w 0xdfc568409f8042 0x2fe283831504f2 0x6041ab8a89088d 0x28419d83670e12)) (q (w 0x2fc38a84a1010a 0x15242a5854d08d2 0xe5c54b86890b56 0x1c64037870b09d6) (w 0x84368809f008e 0x244c13883648043 0x295c18b40478406 0xb2439c862103d6))) (q (q (w 0x224160406f8f0a 0x400180ca8113 0xe00387508003 0x2e439f82a900c5) (w 0x18e09b87950006 0x1ac05688f5001d 0x54c03480af012a 0x1064031872b043a)) (q (w 0xcec05c873f088e 0x1aa403480d30012 0x3fc38a80030022 0x87405283d280c7) (w 0xf8c05c873f00c6 0x34c19d81070832 0xc00886a900d2 0x1d42031c0ff0e2a))))) (q (q (q (q (w 0x18a035c06306ae 0x2e439f821d12f2 0x18e07f871500d6 0x1b8a035c13700ed) (w 0x1e5403582d106e6 0x443548063026e 0x1cfc07f87150006 0xb4c24a40778172)) (q (w 0xe6c09587b90ec2 0x66c371845704f2 0x1f041b9859913c2 0x1c5400886a90012) (w 0x1dc09b87950b0a 0x18c05c873f00d6 0x27e3c1800301fe 0x1b8c47c81130381))) (q (q (w 0x1e543e083730336 0x1cfc03580af026e 0x37c04a80630172 0x44354809f01ba) (w 0x1dc07f87150006 0x47409085988007 0xc3c1806b8afe 0xe03181370f2a)) (q (w 0x29a031c84f0111 0x3fc384407785e2 0x2e4096800e8113 0x4ec22383e70162) (w 0x2406980690052 0x250a004c33b020e 0x244082818305da 0xfdc07a80e7012a)))) (q (q (q (w 0x3e06980290276 0xc0d287c1024d 0x2e438340698112 0x1ab204fc7b90123) (w 0x3fc38c40a18076 0x17e279805e814b 0x15a056c1010305 0x12c400981d715ba)) (q (w 0x4e27980430762 0xfdc07a80e70159 0x113c009870b0276 0x147c29184450816) (w 0x193c4ac87050b32 0x1c1c05e85850f72 0x63405c897f145a 0xc069805f0d2e))) (q (q (w 0x4405040138052 0x3fc16f80130e32 0x4e0048069026e 0x44034cab70da1) (w 0x1b5c00486930143 0xb43b940138026 0x2b608280e8805b 0x125a016c0d70059)) (q (w 0x104c05640b18c9e 0x30405780a9012a 0x1a6405e869a812b 0x2b6018832a8153) (w 0x1cca057c1850231 0x151434040bf854a 0x3ac18d81d70166 0x2ce14388a31202)))))) (q (q (q (q (q (w 0x40c05980950e3d 0x1d1c08b874d073e 0x2434e8029001e 0x3fc38480030026) (w 0x2563fe87de801f 0x2ba059c1d70089 0xaba057c39f02fa 0x3c009820104c2)) (q (w 0xaba060c0090d5a 0xe9a065c209054a 0x32c34c40dd8062 0x4c00486ad0182) (w 0x2f404840098006 0x2400880ff0183 0x2b9c00e40cb801e 0x32c07e80110e32))) (q (q (w 0x1c1a00ec00f0012 0x40c0388109106e 0x1c2c0c78711072e 0x14840148073015a) (w 0xb2c382809f0a3e 0x3f4001801301fe 0x3c00e80090022 0xa409887188053)) (q (w 0x4c0048011003a 0x26003803b001e 0xa3400c82cf078d 0x1f2c1518a1113c2) (w 0x69444385210a46 0x18f424b400f89e6 0x28b453e89e10c9e 0x3c55a87071376)))) (q (q (q (w 0x3fc06880090006 0xc05587188027 0x1b52009c01301fe 0x1b4401b801d8172) (w 0x2400986e70006 0x2ad2009c013156e 0x256405840298022 0x25fc4f08a2d14fa)) (q (w 0x3fc00880290e0e 0x4c06880090006 0x1d5400880a48053 0x1b5a014c0290026) (w 0x4dc00980290142 0xa604080548027 0xde3aa80370e65 0x7c02ac84b0cd9))) (q (q (w 0x112402e850b0ea6 0xde05c8036803f 0x1e1404a40738e12 0x2562c981d88103) (w 0x2400180ff00e5 0x27e060802a80e7 0x1ce405440a181fe 0x3e2026c04d0f3e)) (q (w 0x15cc23e40a986c6 0x91c35580ef03d2 0x32400580a9008a 0x12744d384ef0352) (w 0x221c3df81a1050e 0x94c30785f10792 0xf3433283f30ca6 0x91c19f40ab93c6))))) (q (q (q (q (w 0x1224238836b06ce 0x32405b82cd0856 0xf1c2f886270156 0x1ee421f820104a6) (w 0x221c0d4845713c6 0x28b42cb8579053a 0x3fc3dc859d0122 0x2ac3dc82ae8157)) (q (w 0x269c31d80468157 0xe5c095404793c2 0x2e438e82d1004a 0x9e410085df15a6) (w 0x66c258804703e6 0x217c2bb829b14de 0x148c29088370b32 0x27c04a843f14c2))) (q (q (w 0xaba023c0ff0156 0x1e1402640ab819e 0x11c055804d8d2e 0x16041c084b2808f) (w 0x6a422b84550aee 0x2ae443859d0b2e 0x286055804d0142 0x7a4051805b0925)) (q (w 0x114192849b0152 0x17b4005849d0c1e 0x231c4f081f30792 0x217c14d81a10352) (w 0x27c29185210402 0x1e202dc0a101fe 0x2e438e873505a2 0xa6c0cd805b0147)))) (q (q (q (w 0x3fc04f883710be 0x164c09181f280b7 0x28407f809f00b6 0x1614157405b808e) (w 0x13410c81f30bde 0x11e02380a100b6 0x75c08c80230445 0x17b40188501008a)) (q (w 0x6a40d087bf0047 0x13613c88a70336 0x15e414d819b0145 0x13602687b90b2e) (w 0x2ba02dc0b90e39 0x217c02d82d1003e 0x12bc453829b0f82 0x13942718279009a))) (q (q (w 0x984048401f89e2 0x3fc00f802b009b 0x2cc110401f8402 0x1efc453819b141a) (w 0x9e415482dd03e6 0xe9c34c405b852e 0x139401884e300b6 0x98434d405b803e)) (q (w 0x8040378ae70d32 0x24402d86968123 0xc02384e3003e 0x7e03980130012) (w 0x66c0d481a10045 0x1ab4071829d114e 0x1745154023850e 0x142f68765008a))))))) (q (q (q (q (q (q (w 0x2c0cd81a90342 0x1c6401188a70f7e 0x9e4356820101fe 0x12406d886e8017) (w 0x1562011c2d10062 0xd94124816302b6 0x1284002857306ce 0x8640cd8078800b)) (q (w 0x8c27280050eca 0xb4401280f10e32 0x7c356800b0e5e 0x4c10080090006) (w 0x804026400580e6 0x372005c01101fe 0x4086401f81c6 0x125c32f809b0176))) (q (q (w 0x17c43078a7d0792 0x27840f989591432 0x1c1c4d88367145a 0x7c25084e50172) (w 0x110407f800b0e0a 0x4400982010006 0x1cc002800902c2 0x1cc0028011014a)) (q (w 0x4438240058052 0x1c00240098d32 0x1c42005c86d000b 0x47c3a140139632) (w 0x12c003811a803f 0xffc3834023800a 0x4405f40298e12 0xc600282730006)))) (q (q (q (w 0x29143da8a2d0109 0x1c1c014870902ba 0x1284002857f00ae 0xc407f800309ca) (w 0x13ea014c00504e6 0x426b4045873e 0x21a42f9810d01ca 0xfcc0ae886b0222)) (q (w 0x27fc2d28475010a 0x152c038859b0a46 0x1c2c52283970ae6 0x128408b857f0e12) (w 0x600184e5000a 0x27fc23a83b904a5 0x152c038859b0a46 0x1d1c2b98a6f072e))) (q (q (w 0x2b9c02b80010022 0xc25084e50052 0x1413981170afe 0xa60038023008a) (w 0x1c1c38280bd0e11 0x2a7c38f40458062 0x11e08b87470e9a 0x24040eb8a490019)) (q (w 0x9e4384871f050e 0x9cc022833101c6 0xca42514045800a 0xb7402b80450012) (w 0x38c1cf800504e6 0x3fc0008056808b 0x1413980470022 0x407f80448003))))) (q (q (q (q (w 0x600380230052 0x62423a80cd0125 0x152434484d10b4e 0x147c29085230ade) (w 0xedc1bd88310966 0xc25084e50716 0x2012014c0050afe 0xc419880d3060a)) (q (w 0xa40dd81850e12 0x7441fb82790e9a 0x1c00082a90a16 0xc1400640318046) (w 0xfac3838a890662 0x1bc3888029030a 0x8c15480310022 0x14003827304f2))) (q (q (w 0x428581d107ee 0xc614380268053 0x11638f8003000a 0x1ec22783dd0701) (w 0x15bc28f85950966 0xca434485490a96 0x12842bf80091136 0x11e002800309ca)) (q (w 0x1ccc0228ae70e11 0x1d34002871f03aa 0x11e07f8046808b 0x240c6832903c9) (w 0x3fc139801100ae 0x142c0148045008e 0x9cc00083a307ee 0x8c002800704f2)))) (q (q (q (w 0x2621c82c28003 0x2407181ff0079 0x1d1c087807503de 0x941cf82d10676) (w 0x93c2d284368013 0x5f40e788a10ae6 0x9407e80050006 0x38c06d8128804b)) (q (w 0xe7c0288009004a 0x416880070006 0x1e402a86828013 0xb44004850b00ba) (w 0x26000833b04f2 0x1c7c00280310e11 0x1c01180810006 0xaa012c0090002))) (q (q (w 0x2c4a014c0050e5a 0x1400180270172 0x1c441948020804f 0x142bf80270056) (w 0x8401380288043 0x4011802500fe 0x1941b340018012 0xc8c3da88cd0a46)) (q (w 0x2600280030f72 0x8600080070dad 0x14010821d0039 0x600080690002) (w 0x1c002804b0115 0x1c240198126803b 0x1400e800301fe 0x243834021800e)))))) (q (q (q (q (q (w 0x17c07f80b9145a 0xc000801d0042 0x453480048003 0x15fc001852115b6) (w 0x422b8455000a 0x25409182528013 0x142bf80030a42 0x76000845708aa)) (q (w 0x152408e80ff0e21 0x1400080218656 0x1402587548047 0x40638020804b) (w 0x1a40038025000a 0x47445387268043 0x4063832b0a92 0x1b4a013c025000a))) (q (q (w 0x1425780270082 0x9e001851f0002 0x9c00ec01d1199 0x94002851f0042) (w 0x2c0124021800e 0x86010800b800e 0xd942d4807d1315 0x4407f87050652)) (q (w 0x14000825b0afe 0xc29185210042 0x642013c007004a 0x77412582930416) (w 0x262c31b825303f6 0x13cc194868900fa 0x148c29080050002 0x3fc38240298006)))) (q (q (q (w 0xc013800f0052 0x1c010825b004a 0x1c012886d0002 0x1c0444021800a) (w 0xf2405a8366804f 0x1c14194807d148a 0x15fc000802701fe 0xc29185210042)) (q (w 0x740028007004a 0xc01084e5000a 0x4dc0058007004a 0x31c01186d08043) (w 0x1400380250a3e 0xaa011c0ff0002 0x13a2014c06901e2 0x44c389bb15ee))) (q (q (w 0x8c015c0050006 0x8e0138007004a 0x17e404d806d1501 0x94c4d88af709d2) (w 0x584291852108aa 0xc00080050882 0xaa404c8a45119a 0x9c002857f0042)) (q (w 0xa400380250046 0xac01380210552 0x8e0038025004e 0x8c00380370001) (w 0x158400440278006 0xc6c04388cd012e 0x148c29080050726 0xc0008011001e))))) (q (q (q (q (w 0x2600e80048003 0x9cc00484e50001 0xc01180270022 0x1c0128021000a) (w 0x12ac000c1370016 0x1657c80008007 0x2004c2fd0001 0xe1c000400b841a)) (q (w 0x762838000801f 0x2010c4c10001 0xe340004023897a 0x9e00187fe804b) (w 0x2014c7e90001 0xc3c000402b93ca 0xce18a80008063 0xafa00dc01b0001))) (q (q (w 0x18400040378006 0x10619a8000807b 0x6b2022c68d0001 0x6dc00040478006) (w 0x12e02780008093 0x2026c3410001 0xd4000404f837e 0x14604e8000806b)) (q (w 0x202ac0830001 0x4d4000405b847e 0xe001806a80bb 0xeb2000c0390001) (w 0x8201cc4f70086 0x29c02640098012 0x3ec033402180ba 0x32026c02b00b2)))) (q (q (q (w 0x1c1a010c03d0042 0x2c38286d1023e 0x14406c8422807b 0x3e00781d101a6) (w 0x1c2a011c04f0045 0x4e00580050026 0x1dc028c01d0045 0x1c2c008874680b3)) (q (w 0x443aa405d800e 0xba02fc0070e32 0x16c2b6841b011a 0x13c13c8031004a) (w 0x7403b801b0066 0x1c068401b8016 0x740088012803b 0x164413980c70036))) (q (q (w 0xdec0104013800e 0x1b5c0218057022a 0x2c002805d09d6 0x25b4023401b800e) (w 0x99c56480190422 0x11dc1eb840b12ce 0xe5c0e781150436 0x2914368804300ae)) (q (w 0x13ac02c801b0022 0x4c002811700ba 0x1c00582730afe 0x4c09b805e8027) (w 0x4e07f800704e6 0xe4004c37b0011 0x45c02e8057072e 0x1dc34e800501fe))))))))) (q (q (q (q (q (w 0x164003800b0dae 0x1c00088668033 0x6e04780c48003 0xb0200ec0b90079) (w 0x42c070801d024a 0xb7c002805d0086 0x11040b080590da2 0x8600380190022)) (q (w 0x1a6a012c1930015 0x1a4c4f080b906e2 0x86010869700b2 0x102a017c05f0d59) (w 0xf5c383897f12b2 0x86c01c8063007e 0x1b4416f801d0086 0x6400887e300b2))) (q (q (w 0x4c02b839709d6 0xbc010800f00ba 0x46003800b026e 0xb4c1f08a0f0889) (w 0x2c1cb87b9106e 0x4434f86a5055e 0xbc010800f0fc6 0x2a2a007c0ff026e)) (q (w 0x16042b98b3903be 0xe5c27580370aee 0x3f400740118016 0x1dc02886de8027) (w 0x9c01186d88033 0x17b200ec077000a 0xa6c00b8ac901e6 0x1b4401b8579053a)))) (q (q (q (w 0x13ac1cb88c500b2 0x4c0058019003a 0x6600287a4802f 0x10fc21a80450eb9) (w 0x10d436f800b001e 0x2e439a4017802e 0x76002870b06e6 0x27841b880b90e75)) (q (w 0x73a010c0170e22 0xc005801108e2 0x841cb88ad118a 0x2c00b801d09da) (w 0x12402040038032 0x3c16b80548023 0xe07f8002802f 0xc09b80590dcd))) (q (q (w 0x1d5402980008033 0x600380030e12 0xebc00a820701d9 0xc4a00ac0130752) (w 0x116c217864b027e 0x17b200ec8c5090e 0x240c3e08ac90346 0x7424789bf121a)) (q (w 0xd9c13280150806 0x181c01289bb06d6 0x4c1cb84ed087e 0x122c11540138016) (w 0x2400583970752 0x1d9421f87870026 0x13b400181370e32 0x14180800b0032))))) (q (q (q (w 0x1b9a000c0010006 0x7c3974009802e 0xc000802d15ce 0xc004800f0016) (w 0x2574007800101ae 0xcec02640018002 0xda001c00f0002 0x11a400d857f08ea)) (q (w 0xcec2118029039e 0x3c00583970002 0x1b6436f800101a6 0x1402c86e7045a) (w 0x26000803b0016 0xe00382db0005 0xbd42b185650831 0xcec01a804b0466))) (q (q (w 0xc00782f10002 0xac211800d0052 0x1400482010676 0x4069800f0002) (w 0x35400888148003 0x102001c00f0002 0x30c00182a30336 0xff0002)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  intro h3 h14 h22 h28 h30 h33 h56 h58 h59 h60 h64 h73 h94 h105 h107 h109 h120 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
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
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471089 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z970,Z2011,Z3445⟩,⟨(R u7 Z314 7),(R u120 Z1226 120),(R (R Z2430 u107 107) u109 109),Z3919⟩,⟨Z548,(R u94 Z1536 94),(R u120 Z2680 120),(R Z4015 u22 22)⟩,⟨Z803,(R (R Z1734 u33 33) u42 42),(R u57 Z3110 57),(R Z4140 u107 107)⟩⟩,⟨⟨(R u65 Z65 65),Z1018,(R u106 (R u105 Z2152 105) 106),Z3608⟩,⟨(R u7 Z343 7),(R (R (R Z1313 u30 30) u58 58) u154 154),(R u57 Z2490 57),Z3949⟩,⟨Z595,Z1556,Z2758,Z4038⟩,⟨Z873,(R (R Z1817 u97 97) u107 107),Z3211,Z873⟩⟩,⟨⟨Z160,Z1129,(R u60 Z2242 60),Z3689⟩,⟨(R (R Z410 u41 41) u137 137),(R (R Z1390 u89 89) u123 123),(R (R Z2592 u113 113) u122 122),(R Z3970 u14 14)⟩,⟨(R u7 Z723 7),Z1580,Z2797,Z4060⟩,⟨Z904,Z1870,(R u120 Z3304 120),Z904⟩⟩,⟨⟨Z189,(R u71 Z1175 71),(R u106 Z2368 106),Z3821⟩,⟨Z493,Z1447,(R (R Z2646 u113 113) u123 123),Z3992⟩,⟨Z777,Z1606,(R u120 Z2886 120),Z4108⟩,⟨Z926,(R u37 Z1913 37),Z3382,Z926⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z991 u28 28) u148 148),(R Z2034 u56 56),Z3488⟩,⟨(R u71 Z319 71),(R u57 Z1242 57),Z2439,Z3928⟩,⟨(R (R Z569 u28 28) u140 140),(R u94 Z1540 94),Z2689,Z4019⟩,⟨(R u1 Z814 1),(R u106 Z1753 106),(R u57 Z3117 57),(R Z4146 u107 107)⟩⟩,⟨⟨(R u65 Z71 65),Z1022,(R (R (R Z2191 u41 41) u59 59) u171 171),Z3613⟩,⟨(R u71 Z365 71),Z1341,(R u57 Z2503 57),Z3954⟩,⟨(R (R Z621 u5 5) u14 14),Z1560,(R u120 Z2781 120),Z4043⟩,⟨Z884,(R Z1839 u164 164),(R (R (R Z3233 u59 59) u64 64) u191 191),Z884⟩⟩,⟨⟨(R Z164 u3 3),(R u7 Z1139 7),(R u106 Z2264 106),Z3745⟩,⟨(R (R Z462 u14 14) u42 42),Z1422,Z2606,(R Z3975 u14 14)⟩,⟨(R u71 Z740 71),Z1586,Z2806,Z4068⟩,⟨Z908,(R u37 Z1880 37),Z3317,Z908⟩⟩,⟨⟨Z285,(R (R Z1205 u22 22) u56 56),Z2382,Z3854⟩,⟨Z500,(R (R Z1471 u30 30) u157 157),Z2651,Z3998⟩,⟨Z785,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2902 120),(R Z4116 u107 107)⟩,⟨(R Z940 u3 3),(R u101 Z1939 101),Z3388,(R Z940 u3 3)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z996 u28 28) u148 148),(R u120 Z2053 120),Z3505⟩,⟨(R u71 Z327 71),(R u57 Z1250 57),(R (R Z2460 u64 64) u176 176),(R Z3939 u14 14)⟩,⟨Z576,(R u94 Z1544 94),(R u37 Z2703 37),(R Z4026 u107 107)⟩,⟨(R Z833 u145 145),(R u106 Z1758 106),Z3158,Z4152⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1054,Z2223,Z3645⟩,⟨(R u71 Z369 71),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2560,(R Z3960 u14 14)⟩,⟨Z700,Z1566,Z2788,Z4049⟩,⟨Z892,(R Z1844 u164 164),(R (R Z3259 u123 123) u125 125),Z892⟩⟩,⟨⟨Z181,(R u7 Z1149 7),(R u37 Z2285 37),Z3753⟩,⟨(R u106 Z479 106),Z1428,(R (R Z2616 u59 59) u179 179),Z3981⟩,⟨(R u71 Z749 71),Z1591,(R Z2830 u56 56),Z4073⟩,⟨Z913,(R u101 Z1896 101),Z3322,Z913⟩⟩,⟨⟨Z292,Z1213,Z2389,(R Z3898 u14 14)⟩,⟨(R Z514 u3 3),(R u94 Z1528 94),(R u60 Z2661 60),(R Z4002 u22 22)⟩,⟨Z794,(R u94 Z1636 94),(R u120 Z2909 120),Z4120⟩,⟨Z950,(R u37 (R u7 Z1962 7) 37),Z3415,Z950⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1002,(R u120 Z2057 120),Z3545⟩,⟨(R u7 Z339 7),Z1296,Z2484,Z3943⟩,⟨Z582,(R u94 Z1550 94),(R u101 Z2729 101),Z4032⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z1787 u3 3) u33 33),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z4160⟩⟩,⟨⟨Z156,(R Z1073 u69 69),(R u60 Z2231 60),Z3665⟩,⟨(R u1 Z392 1),Z1372,Z2579,(R Z3964 u14 14)⟩,⟨(R u7 Z714 7),Z1572,(R u120 Z2793 120),Z4055⟩,⟨Z899,Z1866,(R u120 Z3292 120),Z899⟩⟩,⟨⟨Z185,(R u71 Z1169 71),(R (R Z2351 u14 14) u42 42),Z3810⟩,⟨(R u106 Z484 106),Z1437,(R (R Z2641 u113 113) u123 123),Z3987⟩,⟨Z765,Z1597,(R u120 Z2839 120),Z4103⟩,⟨Z919,(R u37 Z1907 37),Z3327,Z919⟩⟩,⟨⟨(R Z297 u69 69),(R u120 Z1221 120),Z2404,Z3906⟩,⟨(R (R Z541 u73 73) u107 107),(R u94 Z1532 94),(R u120 Z2674 120),(R (R Z4009 u22 22) u107 107)⟩,⟨Z799,Z1657,(R u57 Z2925 57),Z4128⟩,⟨Z964,(R u101 (R u71 Z1988 71) 101),Z3425,Z964⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z971,Z2022,Z3449⟩,⟨(R u7 Z315 7),(R u120 Z1227 120),(R (R Z2434 u107 107) u109 109),Z3920⟩,⟨Z553,(R u94 Z1537 94),Z2683,(R Z4016 u22 22)⟩,⟨Z804,(R u106 Z1749 106),(R u57 Z3111 57),(R Z4141 u107 107)⟩⟩,⟨⟨(R u65 Z67 65),Z1019,(R (R u106 Z2169 106) u122 122),Z3609⟩,⟨(R u7 Z344 7),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u57 Z2493 57),Z3950⟩,⟨Z596,Z1557,Z2770,Z4039⟩,⟨Z878,Z1818,Z3226,Z878⟩⟩,⟨⟨Z161,(R u7 Z1132 7),(R u60 Z2243 60),Z3691⟩,⟨Z440,(R (R Z1391 u89 89) u123 123),(R Z2593 u122 122),(R (R Z3972 u14 14) u107 107)⟩,⟨(R u7 Z725 7),Z1583,Z2798,Z4063⟩,⟨Z905,(R u37 Z1873 37),(R u120 Z3305 120),Z905⟩⟩,⟨⟨Z190,Z1182,(R u106 Z2372 106),Z3823⟩,⟨Z496,(R (R Z1468 u30 30) u157 157),Z2647,Z3993⟩,⟨Z778,Z1614,(R u120 Z2890 120),Z4109⟩,⟨Z932,(R u101 Z1932 101),Z3384,Z932⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z992 u28 28) u148 148),(R Z2035 u56 56),Z3491⟩,⟨(R u71 Z320 71),(R u57 Z1244 57),Z2444,Z3930⟩,⟨(R (R Z571 u28 28) u140 140),(R u94 Z1541 94),(R u120 Z2692 120),Z4022⟩,⟨(R u1 Z817 1),Z1754,(R u57 Z3118 57),Z4147⟩⟩,⟨⟨Z87,Z1023,(R (R (R Z2193 u41 41) u59 59) u171 171),Z3632⟩,⟨(R u71 Z366 71),Z1352,Z2541,Z3955⟩,⟨(R (R Z623 u5 5) u14 14),Z1562,(R u120 Z2783 120),Z4044⟩,⟨(R Z887 u22 22),(R Z1840 u164 164),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z887 u22 22)⟩⟩,⟨⟨Z178,(R u7 Z1145 7),Z2267,Z3746⟩,⟨(R (R Z465 u14 14) u42 42),Z1423,Z2607,(R Z3978 u14 14)⟩,⟨(R u71 Z742 71),Z1588,Z2817,Z4069⟩,⟨Z909,(R u37 Z1885 37),Z3318,Z909⟩⟩,⟨⟨Z287,(R (R Z1206 u22 22) u56 56),Z2383,Z3866⟩,⟨Z503,(R (R Z1472 u30 30) u157 157),(R u60 Z2655 60),(R Z3999 u22 22)⟩,⟨Z788,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u120 Z2906 120),(R Z4117 u107 107)⟩,⟨Z945,(R u101 Z1941 101),Z3390,Z945⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z997,(R u120 Z2054 120),Z3506⟩,⟨(R u71 Z328 71),(R u57 Z1251 57),(R (R Z2461 u64 64) u176 176),Z3940⟩,⟨Z577,(R u94 Z1545 94),(R u37 Z2706 37),Z4027⟩,⟨(R u65 Z840 65),(R Z1761 u97 97),Z3166,Z4153⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1056,Z2228,Z3651⟩,⟨(R u71 Z370 71),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2562 u58 58) u178 178),(R (R Z3961 u14 14) u22 22)⟩,⟨(R u7 Z707 7),Z1568,(R u120 Z2790 120),Z4050⟩,⟨Z894,Z1857,(R (R Z3260 u123 123) u125 125),Z894⟩⟩,⟨⟨Z182,(R u71 Z1161 71),Z2329,Z3754⟩,⟨Z480,Z1431,(R (R Z2618 u59 59) u179 179),Z3982⟩,⟨(R u71 Z751 71),Z1592,(R u120 Z2833 120),Z4074⟩,⟨Z915,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z3323,Z915⟩⟩,⟨⟨Z293,(R u120 Z1215 120),Z2392,Z3900⟩,⟨(R Z515 u3 3),(R u94 Z1529 94),(R u60 Z2662 60),(R Z4005 u22 22)⟩,⟨Z795,Z1641,(R u120 Z2910 120),Z4121⟩,⟨Z952,(R u37 (R u7 Z1971 7) 37),Z3417,Z952⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1007,Z2059,Z3547⟩,⟨(R u7 Z340 7),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2485,Z3944⟩,⟨Z591,Z1553,(R u101 Z2736 101),Z4033⟩,⟨Z864,(R (R Z1788 u3 3) u33 33),(R (R (R Z3183 u30 30) u58 58) u190 190),Z4161⟩⟩,⟨⟨Z157,(R Z1075 u69 69),Z2232,Z3666⟩,⟨(R u1 Z395 1),Z1384,(R (R Z2588 u113 113) u122 122),(R Z3965 u14 14)⟩,⟨(R u7 Z716 7),Z1574,(R u120 Z2794 120),(R Z4057 u107 107)⟩,⟨Z901,Z1867,(R u120 Z3298 120),Z901⟩⟩,⟨⟨Z186,(R u71 Z1171 71),(R (R Z2354 u14 14) u42 42),Z3813⟩,⟨(R u106 Z485 106),(R Z1442 u124 124),(R (R Z2642 u113 113) u123 123),Z3988⟩,⟨Z768,Z1598,(R u120 Z2841 120),Z4104⟩,⟨Z921,(R u37 Z1908 37),Z3328,Z921⟩⟩,⟨⟨(R u7 Z304 7),(R u120 Z1223 120),Z2406,Z3908⟩,⟨(R (R Z545 u73 73) u107 107),(R u94 Z1533 94),Z2676,(R Z4010 u22 22)⟩,⟨Z800,Z1712,(R u57 Z2927 57),Z4129⟩,⟨Z966,(R u101 (R u71 Z1997 71) 101),Z3427,Z966⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z976,Z2026,Z3469⟩,⟨(R u7 Z316 7),(R u120 Z1228 120),Z2435,(R Z3924 u107 107)⟩,⟨Z557,(R u94 Z1538 94),(R u120 Z2685 120),Z4017⟩,⟨Z808,Z1750,(R u57 Z3112 57),(R Z4142 u107 107)⟩⟩,⟨⟨(R u65 Z68 65),Z1020,Z2177,Z3610⟩,⟨(R u71 Z361 71),(R u94 Z1325 94),(R u57 Z2497 57),(R Z3952 u107 107)⟩,⟨Z597,Z1558,(R (R Z2776 u22 22) u56 56),Z4040⟩,⟨Z879,Z1822,Z3231,Z879⟩⟩,⟨⟨(R Z162 u3 3),(R u7 Z1135 7),(R u106 Z2260 106),Z3742⟩,⟨Z443,(R Z1392 u123 123),Z2594,(R Z3973 u14 14)⟩,⟨(R u71 Z736 71),Z1584,Z2799,Z4064⟩,⟨Z906,(R u37 Z1875 37),(R u120 Z3310 120),Z906⟩⟩,⟨⟨Z192,Z1187,(R u106 Z2373 106),Z3824⟩,⟨Z497,(R (R Z1469 u30 30) u157 157),(R u60 Z2649 60),Z3994⟩,⟨(R Z779 u14 14),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u120 Z2891 120),Z4112⟩,⟨Z935,(R u101 Z1934 101),Z3385,Z935⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R Z994 u28 28) u148 148),(R u120 Z2049 120),Z3500⟩,⟨(R u71 Z321 71),(R u57 Z1245 57),(R (R Z2456 u64 64) u176 176),Z3936⟩,⟨(R (R Z572 u28 28) u140 140),(R u94 Z1542 94),(R Z2697 u124 124),Z4023⟩,⟨(R u1 Z819 1),(R u106 Z1755 106),(R u57 Z3123 57),Z4148⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1046 u5 5) u22 22),(R (R (R Z2194 u41 41) u59 59) u171 171),Z3635⟩,⟨(R u71 Z367 71),Z1353,Z2548,Z3958⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z1563,Z2784,Z4045⟩,⟨(R Z889 u22 22),(R Z1842 u164 164),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z889 u22 22)⟩⟩,⟨⟨Z179,(R u7 Z1146 7),(R (R Z2274 u107 107) u124 124),Z3749⟩,⟨Z477,Z1425,Z2613,(R Z3979 u14 14)⟩,⟨(R u71 Z746 71),Z1589,Z2824,(R Z4071 u107 107)⟩,⟨Z910,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3319,Z910⟩⟩,⟨⟨Z288,Z1209,Z2385,Z3868⟩,⟨Z509,(R (R Z1499 u89 89) u125 125),(R u60 Z2656 60),(R Z4000 u22 22)⟩,⟨Z790,(R u94 Z1633 94),(R u120 Z2907 120),Z4118⟩,⟨Z947,Z1957,Z3412,Z947⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z999,Z2055,Z3519⟩,⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1253 57),Z2482,(R Z3941 u22 22)⟩,⟨Z579,(R u94 Z1546 94),(R u37 Z2710 37),Z4028⟩,⟨(R u65 Z843 65),Z1765,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4156⟩⟩,⟨⟨Z141,Z1058,(R u60 Z2229 60),Z3661⟩,⟨Z386,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2563 u58 58) u178 178),(R Z3962 u14 14)⟩,⟨(R u7 Z710 7),Z1569,(R u120 Z2791 120),Z4053⟩,⟨Z895,Z1864,(R Z3262 u123 123),Z895⟩⟩,⟨⟨Z183,(R u71 Z1163 71),Z2332,Z3756⟩,⟨(R u106 Z481 106),Z1432,(R (R Z2619 u59 59) u179 179),Z3983⟩,⟨Z758,Z1594,(R u120 Z2834 120),Z4077⟩,⟨Z916,Z1905,Z3324,Z916⟩⟩,⟨⟨(R Z295 u69 69),(R u120 Z1217 120),Z2394,(R Z3902 u22 22)⟩,⟨(R Z519 u3 3),(R u94 Z1530 94),Z2663,(R Z4006 u22 22)⟩,⟨Z796,(R u94 Z1644 94),(R u120 Z2911 120),Z4122⟩,⟨Z954,(R u37 (R u7 Z1973 7) 37),Z3420,Z954⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1009,(R u106 (R u105 Z2145 105) 106),Z3550⟩,⟨(R u7 Z341 7),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2486,Z3945⟩,⟨Z593,Z1554,(R (R Z2748 u113 113) u125 125),Z4034⟩,⟨Z866,(R (R Z1791 u3 3) u33 33),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z4167⟩⟩,⟨⟨Z158,(R u94 Z1113 94),(R u60 Z2233 60),Z3668⟩,⟨(R u1 Z398 1),(R Z1388 u89 89),(R (R Z2589 u113 113) u122 122),(R Z3968 u14 14)⟩,⟨(R u7 Z719 7),Z1577,(R u120 Z2795 120),Z4058⟩,⟨Z902,Z1868,(R u120 Z3299 120),Z902⟩⟩,⟨⟨Z187,(R u71 Z1172 71),(R u106 Z2366 106),Z3816⟩,⟨(R u106 Z486 106),(R Z1443 u124 124),(R Z2643 u113 113),Z3989⟩,⟨Z775,Z1600,Z2843,(R Z4106 u107 107)⟩,⟨Z922,(R u37 Z1910 37),Z3351,Z922⟩⟩,⟨⟨(R u7 Z305 7),(R u120 Z1224 120),Z2408,Z3910⟩,⟨Z546,(R u94 Z1534 94),Z2677,(R Z4011 u22 22)⟩,⟨Z801,Z1724,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),Z4130⟩,⟨Z968,(R u101 (R u71 Z1999 71) 101),Z3430,Z968⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z982,Z2029,Z3471⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u57 Z1239 57),Z2437,Z3926⟩,⟨Z559,(R u94 Z1539 94),(R u120 Z2686 120),Z4018⟩,⟨Z811,(R u106 Z1752 106),(R u57 Z3116 57),(R Z4145 u107 107)⟩⟩,⟨⟨(R u65 Z69 65),Z1021,Z2188,Z3612⟩,⟨(R u71 Z364 71),(R (R Z1338 u89 89) u122 122),(R u57 Z2499 57),Z3953⟩,⟨Z598,Z1559,(R u120 Z2780 120),(R Z4042 u107 107)⟩,⟨Z880,Z1825,(R (R (R Z3232 u59 59) u64 64) u191 191),Z880⟩⟩,⟨⟨(R Z163 u3 3),(R u7 Z1137 7),(R u106 Z2262 106),Z3743⟩,⟨Z454,(R (R Z1393 u89 89) u123 123),Z2604,(R Z3974 u14 14)⟩,⟨(R u71 Z739 71),Z1585,Z2804,Z4067⟩,⟨Z907,(R u37 Z1879 37),(R Z3313 u124 124),Z907⟩⟩,⟨⟨Z284,Z1199,(R u106 Z2374 106),Z3825⟩,⟨Z499,(R (R Z1470 u30 30) u157 157),Z2650,Z3997⟩,⟨(R Z780 u14 14),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u120 Z2893 120),Z4113⟩,⟨(R Z938 u3 3),(R u101 Z1938 101),Z3386,(R Z938 u3 3)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z995 u28 28) u148 148),(R u120 Z2051 120),Z3501⟩,⟨(R u71 Z322 71),(R u57 Z1248 57),(R (R Z2458 u64 64) u176 176),Z3938⟩,⟨Z574,(R u94 Z1543 94),Z2700,Z4024⟩,⟨(R u1 Z821 1),(R u106 Z1756 106),(R u57 Z3124 57),Z4151⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1050,(R (R Z2195 u59 59) u171 171),Z3644⟩,⟨(R u71 Z368 71),Z1358,Z2554,Z3959⟩,⟨(R u94 Z686 94),Z1564,Z2786,Z4048⟩,⟨Z891,(R Z1843 u164 164),(R (R Z3258 u123 123) u125 125),Z891⟩⟩,⟨⟨Z180,(R u7 Z1148 7),(R u37 Z2278 37),Z3752⟩,⟨Z478,Z1426,(R (R Z2615 u59 59) u179 179),(R Z3980 u22 22)⟩,⟨(R u71 Z748 71),Z1590,(R Z2829 u56 56),Z4072⟩,⟨Z912,(R u101 Z1889 101),Z3321,Z912⟩⟩,⟨⟨Z290,(R u120 Z1212 120),Z2388,Z3896⟩,⟨Z512,(R u94 Z1527 94),Z2657,(R Z4001 u22 22)⟩,⟨Z791,(R u94 Z1634 94),(R u120 Z2908 120),Z4119⟩,⟨Z948,Z1958,Z3413,Z948⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1000,(R u120 Z2056 120),Z3524⟩,⟨Z334,Z1288,Z2483,Z3942⟩,⟨Z581,(R u94 Z1547 94),(R u37 Z2716 37),Z4029⟩,⟨(R u65 Z849 65),Z1773,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z4157⟩⟩,⟨⟨Z155,Z1067,Z2230,Z3663⟩,⟨(R u1 Z389 1),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2565 u58 58) u178 178),(R Z3963 u14 14)⟩,⟨(R u7 Z713 7),Z1571,(R u120 Z2792 120),Z4054⟩,⟨Z897,Z1865,(R (R Z3263 u123 123) u125 125),Z897⟩⟩,⟨⟨Z184,(R u71 Z1167 71),Z2343,Z3757⟩,⟨(R u106 Z482 106),Z1434,(R (R Z2620 u59 59) u179 179),Z3984⟩,⟨Z764,Z1595,(R u120 Z2837 120),Z4078⟩,⟨Z917,(R u37 Z1906 37),Z3325,Z917⟩⟩,⟨⟨(R Z296 u69 69),Z1220,Z2401,Z3904⟩,⟨Z525,(R u94 Z1531 94),(R u60 Z2667 60),(R Z4007 u22 22)⟩,⟨Z797,(R u94 Z1647 94),(R u57 Z2923 57),Z4123⟩,⟨Z958,(R u37 (R u7 Z1974 7) 37),Z3424,Z958⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1017,(R u106 (R u105 Z2148 105) 106),Z3551⟩,⟨(R u7 Z342 7),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2487,Z3948⟩,⟨Z594,Z1555,Z2753,Z4035⟩,⟨Z868,(R (R Z1813 u97 97) u107 107),(R (R Z3205 u122 122) u125 125),Z868⟩⟩,⟨⟨Z159,Z1125,(R u60 Z2240 60),Z3670⟩,⟨(R u1 Z401 1),(R (R Z1389 u89 89) u123 123),(R (R Z2591 u113 113) u122 122),(R Z3969 u14 14)⟩,⟨(R u7 Z722 7),Z1579,Z2796,Z4059⟩,⟨Z903,Z1869,Z3300,Z903⟩⟩,⟨⟨Z188,(R u71 Z1174 71),(R u106 Z2367 106),Z3820⟩,⟨(R Z487 u73 73),(R Z1446 u124 124),(R (R Z2644 u113 113) u123 123),(R Z3991 u107 107)⟩,⟨Z776,Z1603,Z2858,Z4107⟩,⟨Z924,(R u37 Z1911 37),Z3353,Z924⟩⟩,⟨⟨(R u7 Z306 7),Z1225,Z2418,Z3916⟩,⟨Z547,(R u94 Z1535 94),(R u120 Z2679 120),(R Z4012 u22 22)⟩,⟨Z802,Z1728,(R u57 Z3106 57),Z4131⟩,⟨Z969,(R u101 (R u71 Z2000 71) 101),Z3443,Z969⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
