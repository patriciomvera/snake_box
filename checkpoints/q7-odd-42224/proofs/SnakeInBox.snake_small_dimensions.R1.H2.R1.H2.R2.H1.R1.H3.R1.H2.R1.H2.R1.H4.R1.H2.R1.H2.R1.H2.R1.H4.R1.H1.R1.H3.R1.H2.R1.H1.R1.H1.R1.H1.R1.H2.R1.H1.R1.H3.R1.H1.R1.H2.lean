import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2296123 : Store4 := (node (node (node (node (node (lf 286739) (lf 62126769446953) (lf 121510330736797) (lf 3424613)) (node (lf 29139004497941) (lf 106115557073053) (lf 62129722466349) (lf 2031751)) (node (lf 4228112407) (lf 1477224663142154248) (lf 17114833137) (lf 109962706092076)) (node (lf 8486285992611741450374) (lf 990910679573102740) (lf 3309867) (lf 14362001475))) (node (node (lf 1630343) (lf 132503030800529) (lf 1843297) (lf 3482023)) (node (lf 1237015) (lf 69823216705567) (lf 69826572574767) (lf 116558433779736)) (node (lf 4362313745) (lf 5436448837) (lf 1144052860462170336) (lf 117659824472116)) (node (lf 1400875) (lf 123709622509781) (lf 3375425) (lf 139651399532616))) (node (node (lf 9887797112474236461060) (lf 12148048020) (lf 1612353545167495238) (lf 3441023)) (node (lf 119307280507029) (lf 1581121) (lf 974931) (lf 10469629980)) (node (lf 1368227) (lf 647239) (lf 3211529) (lf 15436529766)) (node (lf 11068532859376786292772) (lf 136903761928345) (lf 3195211) (lf 17047347326))) (node (node (lf 663569) (lf 104466222637210) (lf 136904835670185) (lf 12885426183)) (node (lf 1286173) (lf 117111747322053) (lf 16980353213) (lf 109962437656616)) (node (lf 99517145063587) (lf 8855446076609906966672) (lf 3473689) (lf 139650460008506)) (node (lf 12819243183) (lf 53332555767837) (lf 3473751) (lf 16644833376)))) (node (node (node (lf 872488965) (lf 106114751783085) (lf 53332690034775) (lf 3359079)) (node (lf 29139004465157) (lf 139100905971885) (lf 139104127639725) (lf 17046757502)) (node (lf 12819095707) (lf 8560262142083443769540) (lf 17114800353) (lf 123156845821996)) (node (lf 1333091880732508196) (lf 1761367) (lf 3522861) (lf 2031683))) (node (node (lf 22541666230281) (lf 3557187603) (lf 1585320401457348688) (lf 3391859)) (node (lf 84023517438318590189256710) (lf 106115691405487) (lf 8855513644349823500462) (lf 131951596797976)) (node (lf 6509764625) (lf 5167947789) (lf 3187075) (lf 16644472884)) (node (lf 10994520702001000833058) (lf 136903762043081) (lf 3522881) (lf 14362992726))) (node (node (lf 9961593105864873607174) (lf 12752183462) (lf 15638257863) (lf 10200743943)) (node (lf 972861642219094152) (lf 106115624304816) (lf 679987) (lf 123155772080156)) (node (lf 2751766563) (lf 1695943) (lf 3162383) (lf 17047142526)) (node (lf 6936768500368374268044) (lf 6241869907) (lf 3490125) (lf 131955623329876))) (node (node (lf 14027202705) (lf 106115557187757) (lf 1117024664621220008) (lf 1695879)) (node (lf 6241361941) (lf 56630687899719) (lf 69827243532351) (lf 117659019165736)) (node (lf 1368103) (lf 6107619411) (lf 3244315) (lf 13893107776)) (node (lf 12819226791) (lf 12839352759550854397980) (lf 3178845) (lf 16644882534)))) (node (node (node (lf 4630814725) (lf 106114751766697) (lf 69825498701855) (lf 3506535)) (node (lf 99516339658901) (lf 9298023808194401632412) (lf 139104127393965) (lf 98966247473176)) (node (lf 14966841503) (lf 8560262142083443753096) (lf 16980582625) (lf 16912842796)) (node (lf 1333091880732491784) (lf 12618104419007622332438) (lf 3473717) (lf 13893173320))) (node (node (lf 79791760533807327459983364) (lf 169328347856932) (lf 1925283) (lf 3252619)) (node (lf 118209782210711) (lf 140200686117047) (lf 62129856946225) (lf 92369446043676)) (node (lf 10625756948515482959888) (lf 14027432133) (lf 3285391) (lf 12886392896)) (node (lf 102815948431523) (lf 136904298930389) (lf 3342663) (lf 15436734566))) (node (node (lf 1433759) (lf 104465886920854) (lf 1071984270166769830) (lf 11274616839)) (node (lf 50031738724379) (lf 1613893) (lf 7986798679) (lf 16912711708)) (node (lf 3020234789) (lf 53331750395977) (lf 3293455) (lf 12482895930)) (node (lf 8707709976289488437388) (lf 14832853147) (lf 3391829) (lf 123159664394326))) (node (node (lf 3422724115) (lf 103916399665309) (lf 15906726059) (lf 14362402902)) (node (lf 990895282651873428) (lf 127008023060679) (lf 14093884496544902529086) (lf 16644374568)) (node (lf 10847144907794593103878) (lf 46734814781461) (lf 3326247) (lf 126456722931776)) (node (lf 62125695688749) (lf 121510733455517) (lf 3375457) (lf 16913399920)))) (node (node (node (lf 581639) (lf 132504104607917) (lf 105784551419033653416149022) (lf 3375473)) (node (lf 98966516727957) (lf 69823350956091) (lf 69826572574827) (lf 10201096216)) (node (lf 6509813785) (lf 1794255) (lf 16980385985) (lf 105565196386356)) (node (lf 1044931881915957412) (lf 999917878962077846) (lf 3391803) (lf 126457259802696))) (node (node (lf 900803498022609030) (lf 169328347742228) (lf 195720318058532) (lf 3416479)) (node (lf 1677910037) (lf 140200551833775) (lf 1657386792661942320) (lf 102265050841116)) (node (lf 11208532131) (lf 13758931085) (lf 3449251) (lf 1695926)) (node (lf 1053937981860438178) (lf 136903762026649) (lf 3457353) (lf 2031823))) (node (node (lf 1187857) (lf 11585104749883086422042) (lf 136904835915945) (lf 1490951)) (node (lf 102815008792731) (lf 46734143692805) (lf 8523833435) (lf 12215189544)) (node (lf 29140078338053) (lf 62127843385361) (lf 3227927) (lf 126456320278586)) (node (lf 3154468903) (lf 53332555817045) (lf 3539285) (lf 16913186902))) (node (node (lf 29138736029715) (lf 139100906021021) (lf 7584194667) (lf 15436144742)) (node (lf 253975) (lf 1646665) (lf 17114718399) (lf 12215222316)) (node (lf 127005875314855) (lf 1531270608053633044) (lf 3457321) (lf 139650862661696)) (node (lf 35737416605737) (lf 139103322218701) (lf 3514795) (lf 17047715966))))) (node (node (node (node (lf 9518817198302440767492) (lf 62125695639569) (lf 139103053717661) (lf 3457381)) (node (lf 46731190542357) (lf 139101174472877) (lf 7315497005) (lf 2064391)) (node (lf 6375596055) (lf 1477224663142137864) (lf 17114833121) (lf 11543371820)) (node (lf 8486322024707295297670) (lf 120960776315028) (lf 3391789) (lf 15033172035))) (node (node (lf 1122313) (lf 8855301943827497320592) (lf 53332690051153) (lf 3506545)) (node (lf 47830433718291) (lf 11732417495893935505438) (lf 69826438324327) (lf 117657945423896)) (node (lf 6509797393) (lf 7315529805) (lf 1144052859925168320) (lf 123157382692916)) (node (lf 32438747504683) (lf 136903762043093) (lf 3408193) (lf 14227767375))) (node (node (lf 95118293082253) (lf 103366241058964) (lf 1612353545167495206) (lf 3473791)) (node (lf 119307280507017) (lf 4362592305) (lf 974899) (lf 13892812828)) (node (lf 1400995) (lf 778319) (lf 3227913) (lf 16107618416)) (node (lf 11068532859376786243596) (lf 9150593986187843240136) (lf 3244363) (lf 117661971955796))) (node (node (lf 11879456909) (lf 855787295844155546) (lf 1117024664621465800) (lf 12886007872)) (node (lf 1946378253) (lf 13691846853) (lf 139104060407996) (lf 11274936360)) (node (lf 99517413499043) (lf 5839167571) (lf 3490073) (lf 12885450816)) (node (lf 16040468655) (lf 53332555702301) (lf 3490135) (lf 16913268832)))) (node (node (node (lf 1409359877) (lf 132503030849709) (lf 69825498701915) (lf 3408231)) (node (lf 46732801187861) (lf 139100905971869) (lf 139104396091597) (lf 85772107743256)) (node (lf 14966579355) (lf 7969930299079227113608) (lf 17114800321) (lf 126455380754476)) (node (lf 10920688686960707141640) (lf 47834326425623) (lf 3375413) (lf 2064451))) (node (node (lf 40134926016521) (lf 3959840803) (lf 15101321437) (lf 3424627)) (node (lf 100615985504407) (lf 106115691405471) (lf 9372026984762365821102) (lf 16644243480)) (node (lf 6510092313) (lf 7315628109) (lf 3195139) (lf 16912908340)) (node (lf 10994736874783114616866) (lf 119311441666201) (lf 3547567) (lf 15033172047))) (node (node (lf 1302673) (lf 12752183446) (lf 15638257831) (lf 10201653272)) (node (lf 118757524684936) (lf 565315) (lf 1666398940255895602) (lf 126454307012636)) (node (lf 3557072931) (lf 1827023) (lf 3211535) (lf 105565599039546)) (node (lf 8707709976289488486564) (lf 6376087579) (lf 3178833) (lf 16644735060))) (node (node (lf 936845489248239752) (lf 106115557187741) (lf 1925227) (lf 14227767303)) (node (lf 6241361933) (lf 98530627489893313900199942) (lf 69826975227967) (lf 123156577386536)) (node (lf 56627600613411) (lf 5839151123) (lf 3277083) (lf 116561118134336)) (node (lf 16040452263) (lf 139103322218715) (lf 3277149) (lf 16913317990)))) (node (node (node (lf 73735) (lf 97318390276241) (lf 69825364451415) (lf 3539303)) (node (lf 117108525703317) (lf 1564735) (lf 1080994218401956012) (lf 12215058456)) (node (lf 4362330141) (lf 12175328519692063703106) (lf 16980582593) (lf 139649520484396)) (node (lf 92919941079177) (lf 12618104422856248573974) (lf 3506485) (lf 116561655005256))) (node (node (lf 92919001391241) (lf 169328347856916) (lf 7315431461) (lf 3449251)) (node (lf 819742003801809030) (lf 105015911309487) (lf 62129856716849) (lf 94568469331996)) (node (lf 1335331) (lf 15906513101) (lf 3326211) (lf 1491011)) (node (lf 129205167038635) (lf 123709622493337) (lf 3375433) (lf 16107044943))) (node (node (lf 1695903) (lf 1531963) (lf 136905372803303) (lf 11275395112)) (node (lf 50031738740763) (lf 46734412161093) (lf 16712016089) (lf 139648446742556)) (node (lf 29139809902597) (lf 62128917192781) (lf 3326223) (lf 116560715481146)) (node (lf 3288719403) (lf 14967070875) (lf 3424597) (lf 126458199326806))) (node (node (lf 1812127763) (lf 139100906021045) (lf 16040943787) (lf 15033171975)) (node (lf 990895282651873420) (lf 963883583378350214) (lf 14093884496544902398014) (lf 16912810024)) (node (lf 96218610196643) (lf 51132995510293) (lf 3375401) (lf 131954281152576)) (node (lf 35737416622121) (lf 139103053766813) (lf 3408225) (lf 139654083887216)))) (node (node (node (lf 1122439) (lf 132503030833297) (lf 8265145767599913156766) (lf 3408241)) (node (lf 116558702772373) (lf 69823350956079) (lf 62129856929839) (lf 109961363914776)) (node (lf 6510092319) (lf 1925327) (lf 16712081633) (lf 109963242962996)) (node (lf 1044928033423917192) (lf 122060287959190) (lf 3522875) (lf 131954818023496))) (node (node (lf 900812294115631238) (lf 103366241058964) (lf 23891312676) (lf 3359103)) (node (lf 1677910025) (lf 140200551833759) (lf 1657386792527724592) (lf 105563585773596)) (node (lf 11476967587) (lf 15906480269) (lf 3482023) (lf 14228570196)) (node (lf 1417261) (lf 136904298930377) (lf 3490121) (lf 2064463))) (node (node (lf 1140957193) (lf 94905178124557991190806554) (lf 136905372803273) (lf 1491079)) (node (lf 120409073885339) (lf 4899512325) (lf 8523833403) (lf 102265856147496)) (node (lf 3557138469) (lf 62128917192721) (lf 3277079) (lf 131953878499386)) (node (lf 4228243495) (lf 53332555816989) (lf 3359063) (lf 139652339056726))) (node (node (lf 46730922074131) (lf 106115557138605) (lf 7315742765) (lf 16107044871)) (node (lf 516127) (lf 44535120453701) (lf 17114587327) (lf 102266124582956)) (node (lf 100617059360931) (lf 12544200348022960848916) (lf 3522857) (lf 13422362691)) (node (lf 26941055115281) (lf 123709890863261) (lf 3539297) (lf 26941055115281))))) (node (node (node (node (lf 1335431) (lf 62126769446929) (lf 139103053652125) (lf 3506533)) (node (lf 29138736029701) (lf 139101174472861) (lf 139104396091627) (lf 2064519)) (node (lf 6375858207) (lf 128106595147913) (lf 17114833089) (lf 116559775957036)) (node (lf 1384489) (lf 118761551593620) (lf 3440941) (lf 15435874371))) (node (node (lf 22541666164741) (lf 3959857203) (lf 6510338141) (lf 3539313)) (node (lf 47830836387863) (lf 11732696719070832476190) (lf 69826438291503) (lf 123155503644696)) (node (lf 6510092317) (lf 5436448781) (lf 1144050660901912768) (lf 126455917625396)) (node (lf 58827831877675) (lf 119311441764505) (lf 3440961) (lf 14228774996))) (node (node (lf 112710479126669) (lf 105015642742935) (lf 1612353544697462822) (lf 3506559)) (node (lf 84122707067016) (lf 175926223028272) (lf 1007699) (lf 116558702215196)) (node (lf 1351717) (lf 909391) (lf 3326217) (lf 2031798)) (node (lf 97318390292621) (lf 1794139) (lf 3260747) (lf 123159530176596))) (node (node (lf 11879456905) (lf 103366643761306) (lf 1117024664621465768) (lf 13422878792)) (node (lf 6241361947) (lf 14228750533) (lf 2089087) (lf 13892911144)) (node (lf 99517413531813) (lf 6107603027) (lf 3522841) (lf 109964048269376)) (node (lf 11745452199) (lf 51132995575837) (lf 3539287) (lf 139653010145376)))) (node (node (node (lf 2483101701) (lf 106114751783081) (lf 69825498701911) (lf 3424615)) (node (lf 46732801122309) (lf 139100905906333) (lf 139104396091565) (lf 92369177608216)) (node (lf 12819095703) (lf 8560262138234951729288) (lf 17114734785) (lf 131952938975276)) (node (lf 1333088032240467976) (lf 12618104422856248672326) (lf 3391797) (lf 17046683715))) (node (node (lf 40134926082057) (lf 3959840787) (lf 1925351) (lf 3506547)) (node (lf 118208171548823) (lf 106115691372719) (lf 1974385) (lf 16912678936)) (node (lf 6510092305) (lf 6241755149) (lf 3227907) (lf 139650057355316)) (node (lf 10994736881380318601250) (lf 136903762043033) (lf 3211591) (lf 15034081376))) (node (node (lf 1433745) (lf 12282282134) (lf 128108608413863) (lf 10469212167)) (node (lf 118757524668552) (lf 581699) (lf 8523800679) (lf 131951865233436)) (node (lf 29140078370853) (lf 1958095) (lf 3244303) (lf 12482797626)) (node (lf 8707709976289488486540) (lf 104576584825608357357961242) (lf 3342673) (lf 16913170516))) (node (node (lf 1543675923) (lf 139101174472891) (lf 7449976939) (lf 14228185172)) (node (lf 121506572230805) (lf 98531217785703672605851654) (lf 69826438225983) (lf 126455112319016)) (node (lf 56628003282983) (lf 1744981) (lf 3178785) (lf 117660629778496)) (node (lf 16040583343) (lf 123709890977949) (lf 3318163) (lf 139653412798566)))) (node (node (node (lf 188423) (lf 132503030833321) (lf 52232909938719) (lf 3359083)) (node (lf 117110136316053) (lf 35738356244527) (lf 1957999) (lf 102264782405656)) (node (lf 6509813789) (lf 1695949) (lf 16980517089) (lf 12215287860)) (node (lf 128104447402121) (lf 119311441649815) (lf 3522869) (lf 117661166649416))) (node (node (lf 110511187435657) (lf 1387137825643986964) (lf 23891640388) (lf 3187075)) (node (lf 963857191877664902) (lf 105015911309471) (lf 1657386792662171728) (lf 98966515908636)) (node (lf 2617548835) (lf 14832738501) (lf 3350935) (lf 13423263816)) (node (lf 102816082649251) (lf 136903762026697) (lf 3408201) (lf 16107823216))) (node (node (lf 1695919) (lf 11585104751532957909034) (lf 132506789404841) (lf 11543085063)) (node (lf 10404224882845128286226) (lf 5167980613) (lf 16712007896) (lf 94569274638376)) (node (lf 3557105701) (lf 62128917192777) (lf 3178773) (lf 117660227125306)) (node (lf 4228259887) (lf 122060556427418) (lf 3473749) (lf 131955757547606))) (node (node (lf 3422740499) (lf 103916399599773) (lf 1925291) (lf 15033491552)) (node (lf 990895282651824268) (lf 1035941177416278150) (lf 14093884496544365527102) (lf 139649252048936)) (node (lf 100616656707747) (lf 1531274456545771588) (lf 3408169) (lf 16644571200)) (node (lf 62125695688745) (lf 139103322218709) (lf 3440993) (lf 2064632)))) (node (node (node (lf 1237127) (lf 106114751733905) (lf 9371954918371161129118) (lf 3441009)) (node (lf 116560313385109) (lf 69823350956063) (lf 69826572574823) (lf 10201194520)) (node (lf 4362313753) (lf 1925339) (lf 16712081601) (lf 13893009460)) (node (lf 1044931881915957384) (lf 118761685827734) (lf 3277119) (lf 16644636744))) (node (node (lf 24740957921293) (lf 12617949348) (lf 195720318058532) (lf 3383707)) (node (lf 1261021641035644936) (lf 9371810785588751483038) (lf 16175194289) (lf 10469531676)) (node (lf 1351843) (lf 1695823) (lf 3514795) (lf 14362787926)) (node (lf 59926672416811) (lf 123709622395033) (lf 3539273) (lf 2064591))) (node (node (lf 139273) (lf 855787295844155546) (lf 136905372803241) (lf 12482723847)) (node (lf 119857371906203) (lf 5704884293) (lf 8255135803) (lf 105564391079976)) (node (lf 3557072901) (lf 101553310987325458780586000) (lf 3408153) (lf 16644522042)) (node (lf 7449468967) (lf 51133398294557) (lf 3408215) (lf 126458870415456))) (node (node (lf 29139004465171) (lf 106115557138589) (lf 7584194637) (lf 16107233392)) (node (lf 778271) (lf 1477224663142154308) (lf 140203706269886) (lf 105564659515436)) (node (lf 127005875298467) (lf 1531274456545656852) (lf 3195179) (lf 1695811)) (node (lf 62125695672361) (lf 139103322218653) (lf 3375461) (lf 62125695672361))))) (node (node (node (node (lf 1327238) (lf 97318524526761) (lf 1826911) (lf 3539301)) (node (lf 46732801155093) (lf 103915996946589) (lf 132507057873069) (lf 17046683655)) (node (lf 10671579287) (lf 128106595131529) (lf 17114800369) (lf 117659287601196)) (node (lf 22542605918217) (lf 120960574849172) (lf 3457325) (lf 16107044931))) (node (node (lf 40134925950981) (lf 3557187619) (lf 6510338129) (lf 3359091)) (node (lf 10256524826167014998022) (lf 106115691405495) (lf 140203773452463) (lf 126454038577176)) (node (lf 4362280977) (lf 6241755205) (lf 3162371) (lf 131953475846196)) (node (lf 58827831861283) (lf 136904298930391) (lf 3473729) (lf 14362001487))) (node (node (lf 112711552966797) (lf 104465886920854) (lf 13208400242012120989734) (lf 3539327)) (node (lf 118757524684948) (lf 12953575613) (lf 1007667) (lf 117658213859356)) (node (lf 29139809902627) (lf 1712335) (lf 3178765) (lf 2064566)) (node (lf 130304007577765) (lf 6376104027) (lf 3342667) (lf 126458065109076))) (node (node (lf 14026940553) (lf 106115557187765) (lf 1080992019110232232) (lf 1695751)) (node (lf 1946329101) (lf 1630279) (lf 69827243663423) (lf 116559507521576)) (node (lf 94569275629730) (lf 5704933395) (lf 3195163) (lf 12885549120)) (node (lf 16040452267) (lf 12839366271999406604316) (lf 3359067) (lf 131956831289446)))) (node (node (node (lf 4630585349) (lf 132503030849705) (lf 53332690001951) (lf 3457383)) (node (lf 83418980732527781374738436) (lf 9298023808194401697964) (lf 132507057627309) (lf 94568200896536)) (node (lf 14966579351) (lf 8560262142083443769480) (lf 16980582641) (lf 16644407340)) (node (lf 1333091880732508168) (lf 12618104422856248672278) (lf 3424565) (lf 13422420040))) (node (node (lf 79790579942186610048679940) (lf 1482805) (lf 1892515) (lf 3539315)) (node (lf 118209782161559) (lf 106115691372703) (lf 62129856946257) (lf 139648178307096)) (node (lf 10625612833327407104016) (lf 100344827939109294114897932) (lf 3252619) (lf 12483739706)) (node (lf 102816082665643) (lf 123709622493385) (lf 3227975) (lf 15435874383))) (node (node (lf 1695889) (lf 104465886920854) (lf 15503777959) (lf 10470088732)) (node (lf 1269787) (lf 680003) (lf 8523800663) (lf 16644276252)) (node (lf 24741763391493) (lf 1712209) (lf 3260687) (lf 109963645616186)) (node (lf 8707709974640019669132) (lf 14967087323) (lf 3375445) (lf 139652204838996))) (node (node (lf 1812111379) (lf 103916399665325) (lf 13355992209000642732074) (lf 14362001415)) (node (lf 846763051944411276) (lf 98531217821735768159698950) (lf 14093884496544902529118) (lf 131952670539816)) (node (lf 10846892702916925472774) (lf 51132995625029) (lf 3211559) (lf 123158187999296)) (node (lf 1450033) (lf 139103053766869) (lf 3342687) (lf 16644964464)))) (node (node (node (lf 319495) (lf 106114751766673) (lf 69825364418591) (lf 3285391)) (node (lf 117110136348821) (lf 35738356244511) (lf 62129856929895) (lf 105563317338136)) (node (lf 4362330137) (lf 1794253) (lf 16980517057) (lf 102266661453876)) (node (lf 792726454291169416) (lf 122060287959238) (lf 3359035) (lf 123158724870216))) (node (node (lf 110512261243017) (lf 1387137825643986964) (lf 23891640356) (lf 3219847)) (node (lf 1253401) (lf 140200551866551) (lf 1657386792662171696) (lf 12215091228)) (node (lf 2885984291) (lf 15906480325) (lf 3416479) (lf 1491023)) (node (lf 129205167022243) (lf 119311307448473) (lf 3424585) (lf 2031695))) (node (node (lf 927837191354318982) (lf 11585104751532957909018) (lf 136904835915977) (lf 11543830572)) (node (lf 10404368998033204142098) (lf 5704851525) (lf 8523833451) (lf 98967321215016)) (node (lf 2751766533) (lf 53331750363153) (lf 3211543) (lf 123157785346106)) (node (lf 7449485359) (lf 1810525) (lf 3490133) (lf 16644751446))) (node (node (lf 1220629) (lf 139100906021037) (lf 1941613) (lf 15435874311)) (node (lf 253979) (lf 1035945575865442438) (lf 14093884494345342271550) (lf 98967589650476)) (node (lf 100617059377319) (lf 1531274456545771540) (lf 3424553) (lf 16913006656)) (node (lf 62126769446959) (lf 123709890928797) (lf 3490145) (lf 17047683198)))) (node (node (node (lf 1368199) (lf 132504104607913) (lf 9371954918370892693662) (lf 3457393)) (node (lf 116560313417877) (lf 69823216705583) (lf 62129856897071) (lf 13892780056)) (node (lf 6509797401) (lf 128657491869900) (lf 16711950529) (lf 116560312827956)) (node (lf 1044931881915941000) (lf 122060220711062) (lf 3350935) (lf 16913072200))) (node (node (lf 24740957888517) (lf 12617949332) (lf 1892455) (lf 3408255)) (node (lf 84122774184073) (lf 9371810785588483047582) (lf 1007735) (lf 109961632350236)) (node (lf 11476983971) (lf 663631) (lf 3547567) (lf 15033876576)) (node (lf 11068262641749675245580) (lf 136904298930329) (lf 3162443) (lf 17046683727))) (node (node (lf 401425) (lf 104466222637226) (lf 132506789159081) (lf 12483354682)) (node (lf 119859250970779) (lf 5704818693) (lf 16980484317) (lf 11274838056)) (node (lf 95119098552483) (lf 132505178546321) (lf 3424537) (lf 16912957498)) (node (lf 7449600047) (lf 53332555767885) (lf 3424599) (lf 131956428636256))) (node (node (lf 46732801122323) (lf 139101174472885) (lf 7584194605) (lf 2031623)) (node (lf 6375596059) (lf 1477220814650114056) (lf 17114833145) (lf 11543273516)) (node (lf 127005875364007) (lf 120960776315076) (lf 3244331) (lf 14227767363)) (node (lf 62126769446957) (lf 139103053717709) (lf 3391845) (lf 62126769446957))))))
set_option maxRecDepth 524288 in
private def p2296123 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x80c42b459b8b56166a2cbc63d0b2d082e10d820b00ad096606b825892f3162c313c63d0c4d15f603f88168ad3198c09e800680d700d4035452d81ae000c29685688acf101c1cb40018c6e159c2be80d7000206aa448c8910465256633189588c1318f430484408baf007400f82468b2b16ac2ca85d692ef0554346497582fa001a46dc27511b525ce1b2880692e3105c209885692df0dc41ba456d8ada0122097c049025e15b62a486350ad925b6045881e8c2f127422145278a4e01222a7c6170a9d25ae0b4849508a10d7e3ab8761081a1d52035c35f00d520fe31e883e92d309d40d9c1b304bd259e409823492cb08d42bc818886e30dc421d496386c60dda33cc679000d2576173895c92c30f3c1cb495f855e0ab402b495d85a20c224adc01f00421142446c21d1119256644d824885770ae415d805692af02bc0654955857625224a9c15b086d25461358260929f0d8c1c8494d86aa12ea4a5c24902ee015c4a4c0ab0495251e057894582f209324a1c407073525060af81b1039124fe1b48409071924f602180f4927700dc0ce493981420b9c1c845438c62150a49bc3c108c200dc18845df85d20bf41c6859d0b6514e629c85de926b0e9c1cd4933903215ca2e3c23310560dda189c5c7062524c626a892f88b6148a496c16904a115de2d286330aee24ae0aa819087ab0fbc1ea435786ae0c02494c379113210d2493c3c108c200dc18649258046247a491c2d70869248611a889189920dda1cfc407073d15e64488578923f05a40c7491d82ea215212ec0d904b9246e17484448acb085c10480568abf18cc2af453f8a7e15922a5c54b009124662c685b4922f0ba42204915812a08fa489c097047d244609587e4921f011c0e7453788fe14dc2d1453b8a7615e2486c179049117fe23f85378a6e17fa485c6330aed170e2e183128ac315e43108560921322242ba4907815e0e72482c2d70879240e1d684d49203022c1f088fc91ff11fc21b48fd85ae0df247dc0af049523e604383788b8b05d4124414f829e0642298c3130a62171247bc1690889158e2fc856291eb09dc0d981ce91e70d5418048f1815e09322ffc5ff086d20e626384c31071176e04382388b3b18f42ed455587a20372152c049054a149e2a786170b39023e001808f0a4e18d42aa48ef8156015a31dc63b0c7a162a107c20f00ad122e2178006890b1214245831e8b7f0bc41cb45298a5216fc18948a3815e228a476c49d081a12fa475c6370a5513de102835b097504d60c3813502dd13d61b1838e897f13dc25f84f491d3136c12a48e78986131c27948e5898e238e21d8811046123860aa872883d707ac0f1819c8ba718cc2e948df8422232a46ec1b104bd236e468805711b3036415a826091a306bc46848d7893a12d246ac47709c517062e0831291a7025c45748d18566097a467c28b047d174629b85d106f1233611282369197057c0cb48c981b20992463c1b104c9231604988ae8557127425c42a985520aaa461c40d09e5209e413825e9183081c02b48bf812208fa45ec1770566091a45dc4610776135245cc293049522de0ce8139033d216642c8608916b20ac1bc48b384f20982458c2b7049522be2018382915b10c418f46038876180c29d85910471090e1448163048522ae0b1886e915321cc11c48a78282001a10ac215033d22960b2886e91470bc41ce48a19036111244fc3b509a922764168234913705d400342ab8556015a44cc6030c42175244bc007112b05d41264893841a05dc0ce48918a761642447c34706920c3a2c3c6210b0d223610680569117186c444c6390bfd221e0b0823c910b10f4441c5ff0a6e186c25d4881878221fe23084d486630f0426a42e5861e0c3419882e48a7314e42fa487d86c60de243cc6370acd160e31c85828b1f21e42c7467d8cfa001a43dc681000d21e631985849097212c2e8481d903a17fa43bc2350b2214ec301843a90eb0f5c1bf48738b1a168a32bc657000d21c631b857c90df0a2411e486d87820edc3e5486b8cc6001a300c6330c0121a632f800690cf1c6439585130e5121961e083ab0fad20e641c82c490c713bc430c8450be10cd619a82e290bf001c42ec13d0479216e09c800690b318f430c485780920c4c2a586370b812156124824d021a02d2429c2d1070921461fb8382909f0fd41c145f78bf217da426c3b909a9212e31c85f2909312dc2778847908a186241cc4f1105f20bc31d45a98b5220e4279460d8c661832270c4e1047d211631e863a90871834319864090830a4c225c44b049120fe3048442907b036c1ea483b893a12da41cc53f0c8d20de0bc824908a210b40f684aa906b0e3c419c641106318cc2ef482f8c7a1682416c53f0b2920ae29e85928c4f189c2654829812e090a413c1b1000d074602181d08aa716c429ac0490a6a154a412c14d046101ae021806a904704fc0c14821844a175e0aa82308a7b14f42eb481f844a08ca40ec6390b45206e2fe88198c7a182240bc003009214ac31b854a8a5f000c296c52f0a5920561188813886e20462c8880f8c42180a406c2250461202e29f85a8901318e42e8480780060c4c29686310b85201629c858e8a67000c29a85328b1b18e42c6480382c2001a22ac45502f20672400c74f0ea60b5c1ba47ff8276001a3fec3f3080a0c7a3fdc1ff0589) (ReplayFast.packedGroup 6 0x13340b689e5886e13bc23c89ac855708944d284db0a26021c0aa82350b16164429d880f0c2a24ac21d8023005a0b443b282ab06231db41b184cf0c4d0aae1d4830d06220bc41a782ab0ee1262e27f8511010e08044c589e4940716bc31c82eb046a1104307859094030a6c14e854c9317207c2c685a313160b124ffc9830ae927f644485b493f7054444c843693f3136c14c88c293ef06440c7814502d209041268077014202f24fac249049a043405a49f3887e119a4f8c12b13df047436449ed8e720c7a2d4c9bf0a26144428785a913d71dcc4f4c12b0fbd16a62888513137e16a43a589e582561d5a2ffc1510bfd276e125824d03d2219e09c81808b53144c4df85a90e62269443384db13b626942898771093a279414486fd03fa054423f843713cf222c25b49e5934a144c11e814513ca27841498249027221aa4f2c63f1112277e46a8436816302c420e839693b725444d2851313b61db44f288c30526277c12449e5934a254420684cf0a2619142f184f5014209344efc17d10d5277604183e106ed276e4ee85131372276c016876493bb144c0a2886f02a21bf24edc9510a2626e43b289d786aa0b5c18185b51307222421d45a9937e275c2d489e4927307a40c045a98a22277c2d4467189b6230a2d4c9dd09fe14444c5820109fe276c2d48457130616842d2859d108a242c338836312721a244f3493989b6133c2788495031205a4126893908a119c633889e7831205a442a45a989fe14443ca87970f42136c14c84cf081a16a44c149dd93ba279627f8511131613fc28889830b4221144f189e11221278e09587dc93c3136c4da49dd8a2227744efc12b028a1c8c0a8886f0e11277628889db137227624edc20109fe144401681910a76169c4c1898b853224424c1c511130604ac4c549d982561e5a4ebc51113ab04ac39f49d391861cf24e8c023061a2726168843a937f1a544e489be910b07f423f83551109273e1ec83df0625273626d8299105f0b1441789b48afb04b40a381530af9272628984ff0a1e1a5c35786a90532080416285a30b1a25dc40649bf8d221a4c34a85130a2213fc34b86a50d5e136c14c89bf0d46133c20684f30c8a178c27a80a1049609340f489c9087e060409c823d0482272e145809a93931a4c353817d0c612716250854c937f144c28784ff138a26fc4e3c14510de054434749c58d2e1aa410086af093a26d43218615096e11dc23f868f0512138a4dfc5130d2e144435289bf00ee270e11f828b1383049434549bf8a221a9427f850f0d4e26e434d86a907121abc34e869905ae26fc302843a937f0b5c1aa85bb0a7a0bf447e843b06f20bbc1ec83df0bfa13042d6884509e226f624c85aa93770b4417382fc9187133c46149b9875226de22b84d4936b133424e84f09367058c31849b18a9a16bc17649af8b6e18722c0c169031915ae0aa825b85ae10ea0d5c82d02aa08d206bc5b70c810126024854f0b0215ac0d580d704b526b6205841110ad26ae016819083f710bc3f4403d83f600f40e149a98a1e1f7a4d3c36706ed246611a89190605269628989a389fe1de24d0c57b0b79267e4c0899d8b461634412499b810208ca4ccc0870465265e23f8904932b1fac4c9c42f0c65264631981630479263e353842f0c612636455862a93171c8c4c4c8ab0c69261e1a98856930b051411e4983930204ac384498183f20b124bfc8ab10f523ce01688f28a5b0f2c29649518a262526288876e91ff054421b48f583fa12ea475c4bb12161872411c3410aa60bba336c15111fd19960ff84ba8ca711fc25d41d184ea0742327c15f02ea093412480ab0566015c0198213032d192e1538269059225242b2463d81b6208a31cc227045214ba12ec2b704bd08261348209042e0aa412e8056835f06bc0d8859f00ad18de0d8886a8a6f054429b46358cea001a319c685000d18c632580068c5f196c003462d8cda001a315c671000d18a632780068c431a24003461f8ca6001a2fcc665000d17b6334831e8b8300840034557803e155a17bc34905ed0bce1a482f285eb0d2417a459f8cd2001a177c34105dd0bb61a082ec85d70d0417542ef859a0bba176c2cd05d90bae16682ea8ae3167c2b845458b3e1512024c5ed0091156631885588b5f18c42d745ab8c6e1702295c6370a55152631a85488af716ac2bd45898b5616222e4c6330b9116de31985b68aa318e42a8432f8bf20cba2f1c5f90bc516ee2fc85ba8c2b188430f460f8c42183a2dcc6210b7111be31e846e879b18f41e644cb8c5a132a2f3c62f0995172631584ca8aa318a4265446f8c2a11ba1e6c5e707990cbe2e4832e8093154402445498a9201222a6c54d0091177e26885de90470a9c4a84135802604d220cc48911e905c600b817082df005c0b740a7802a029a1b0c343083100c60098030805f004c01742ef80320bba176c01905d90bae00c82ea86bb0cfc1ae40a9802a02a201dc01b007500e600d8038868f0d1c1b040b5803a02d2059c01d0165155e0f288228303007c0c044a9869a12a20c1c01f030510761a5841c89570d34255441b8696106a20fc34b083d155607685548a9f153c0244003800623ac2ab45278452089c0a9852e820b13c425b81f509de12dc08282030547149c151497d810e207a295c52b000516662cc86390c7d25ee25a84bb0932)) (q (ReplayFast.packedGroup 6 0xe34554c4c514fd21be21b88ff028a055437d886f0e2d2a9e16b8a06913322641ba4813902608e2552c15b04712a8e244831e940f021c5034aa1828213540cc819b076a019401c4a9f8bc6184254eca1d14fd2a6e10089aa866b0cd41c14a99862e0b8a54bc82b04652a5653b86fc95270e8c1cb4a918b5a0baa0dcc1e503712a360ae8234801b00340078a8c8443237431941b9827e06e2107c221041d2a3e0b2826f04792a2e545851f023a1dda546c8b50469281e0aa8a068aa7110c220816d0aa52a2e08f87e28aa7154c17548ef85c60dfa0bfc95f0492092c0bf88ee88f711ec47f441586d20dac40340a587220e4c1b5852f0b8610542a640a3814a028c40b4a898bb220b44cc4a8789de211c25a4a85880e0e5c1af4a8385262852434c86904792a06143823d02c618b253fc4cf081a13ba53ec37d14520b4c42b4a7b908e12e2431c863085129e62dc85d494ef0a1c11e816310d529d603b837894e703441e64a718f2e0bc43e84a6f86ce0de207bc29701ed075e0ee81d7031129b61ae84b8845708ac2a840f781ee095a535c64d0d7a215a12cc4c906ce09620f9c1f305360b12434c16310d1055e44482df02ae10ea534c67b0f0e215a19fc33f068a12d24c5c98b148e215a533c1ff0da9053e24b8440804b00940a74a6582fa18ca531c47d08f210cc189853306ce01ec1bc4a618f7a0c7a52fc29914bb08041624a5b891a12443da831e94b307f410086fc8293052421b492d852624b252bc52f140126f625d89bd06b6152a52ac139049108b611683670aa10f9e40582c4878f0f1c1bb853107cd126e295852f0a96126c2e14a5385322602528c02d0319293e144828b0d6529360fa81db03be062421984b68bd70d4c1ef84288a630ddc193837887cf14c42f583e6949714ac2b74a498ade05c2523c2cf05960de214ac1f3052a0b12522c4db14890f1e1b283c706ed0f361b283d908160f32522c0fb01fa13ca521c345068613ba511c4db0822288a4dec4bb096e0d4c4de4a4189b60a7c25084f0946f28ac21d82dd0b550a1614286f3146e1bc251fc6e5063d28f6321860f088117262e486409477143c377461f8daa22ac30f4a3988fa170a51bc68d0a26242436e4a3585322782501c15d0875242628882ab82561baa142c2850d5a1fd415587f10a3a1ddc3f885a98a362792155c7470ebe1f342d482aa831724240c545a98d5a16a45014a3382561dda2d4c5a903fa080438885cf8eee09ec4c845a989ca12b435685cf0eee148c14c82c5139a16943f5855f121628c42d4879e94630eec4db4a2f8e22275e0b186328b9f1ab428f87e31462173c3cf802d13ad173e356851f0fc61a1451787d910aa0d8c51985cf13ba1b4413e823d027218ca517c51f0fc6136c3dd878b0d060ea426a84570fd612742668a3502d2110c30588190c1e222430c8643145610dc25c8a2f09de11f41ad829f135928d628f87e304920a4c1638a2f047a18fc4448633086e058c23f871094671034267859d108a13d451780a1117128c60a28151047a09ec3884a2f89b6278446187eb145b26e43ec4a1582d20922155c6ad0556280e3fc850b0a121ddc4f2c12b0fc50aae35687cd0e56021c3af82ab0eee080440f829913c90aae3af872b0d5a1f3428f82ab03ea080c3f18225010e1eec3c5868302aa08d42c985910a7a203c51485e7887628ac16e8313023214d2155c75f0e561ab43e6851f0fc6089404387bb0f161a0c0aa82ab046a11f423c85930b2220b429e853b1452179c49589ab0b861f64012879f14060ea44db87ea8bcf136c2f342ab82aa259a142c2ab0eba285414245e786c6133c2f34a25893a133427742858d560a143f785170a2a288650d8774850b1ca435587cb010e28843ba85190fc22894142811f0d9d28ae23c843694530d941ec8376944f126423c84b6944b1f2c3558729044a021c271847711c2259a511c2a109e52886100881f0b1a04ac2d187e1058a140c14c87f6942b28543ba827f142e08f2424c49d1091285e09e887a942b1aac50a87ef0a2a286a50ac6ab0eba28543878537142d287e26787d6942b1d7450c87e90512080435584e308ee285414c849d13c2287642384b6943704ac3f04a19885e21ea50bc9810532285609587f7141b140c3f042ab85562832509c14d08fe2052508c8730461283e2d1858d1041283635085130a22282e3b58a0982561f122d4c02d13ed0aae15585a8940f10ec3038605105a14f411a84c911f126fe0b480a1049906960e181c100820694294854685570aac4df4395872a0932502c4dd06ca179a4f5c769063d279643982c49317005400980bc8623055421b43098af20642155c5130a22143c4f58513010e262c4a889a50cc21d8c3b3874b09b6089415581f504060c240aa82350b161644422880f08760b5c16e876508ae1dc424e84cd13c90c3614684e2816302c41ce43098a260aac0fe86fd040607d411289a509b625440438155046a162c2c8880f023e10ec35d82d105be0b5c14683110a261d9411282350b1621144d284db0ece1d8c330850f0a220e241d483090ee226d450182a10a990c26178830d0612019c2718491068d280e24e84cd14050aae11289a509b6254428987670ec6198404382ab02aa08d44b2858b0b22211429d880f025224ac21d802d05ba1d9422b8771093a) (q (ReplayFast.packedGroup 6 0x2a9c3754065833201940cd41eb82f207ac124845909aa21540f6c1ed097b05e422c84f915aa12f40ce485582f211643ac895b05e60f0442a41eb88b2135456b817915aa06740f584bd02f213e6216824909f212aa56bc179072a1d6256ac01b09151b0e361831e81ab03542144aab85d2133c2068aaa95a70e841fa88ee890b1ee424245ed8bda001a414c2871051298e0aa822900f208d2219c43314c60d941bc421d86aa10a2106c21d041a257c02b824f8156093a568c0af074a0e72566c47f12a50f6e1ed840b085127264e4837e959302ac0654ac587ea180e1c1837f00ee0b443014ac18296057431c852b00fb01f41194abf829614ba21ec15508792abe017875c950b0e8c26a4a7b82d2066a53cc3a3070502ce1d180b2935f12ec4d7830290a3025c4284a3d8b4a0b1250ec9b5093a287251cc0930701285621a89fd93fa0bf24dec45909a914e629c8428930f103c204885691ef183c2ea48b58a961534295863900f208ca43ac0b5049521c647b824c90df05540c44869916a08e2425c57b1255211e14d829d10ad20d6230889e9003128424c88568a4f08e429382328eb70d5446b475988b211423aaca7906051d461d4887e8e9f01b405345398a720e323a6c45309a91c5e26682ee8df7133c36dc49d122d00be017875e89f70e6c27d824a8d730c5c1e788ee8cbf12ec093835c8cbb116c26a45af80ee0e0a2a3c095048113a613d823c89cf05f4128447b953e0e4a059c39d01660e5a237c4bf108e2ad2059c10f01650bbe24e844080eb17d430e8641097e230c08d812d0942126426c8857137a261c195842880e709241268293014220d425f40418a92151c020402f80ea1444289874b0a1e13fc3b0875b0eae19743a6875105de046c0958125025a1a541e083ad07721d3c3aa875306aa0d8c1e684270a9a152c2a18879005e01cc2d54427853612840fb8a7b097d0f361ef82d30bd60356425837480e7133c26c83d9085217c42ce83cd09ea01cc06a402f86c60d5426b849914fe18fc3228643101216ec30a84b905ae08041818379001600ba1ccc4d715910d7e1b1838c85df14443ab84ff00ea0d7c289874b075a04ac34a41a985fa110440c85b280eb1444289874b0a1e13fc3b0875b0eae19743a6875109aa0e6403a874f08ae11843ac86db03521034205812d05dd0c0623c8a3885df0804266849d05360a7450085530b5e20641758619155e289c4c341a98a261d2c287875b09fe144426a80750e9e118436d82010ec2115c3ac84cd093a0e6414d829d05261cbc3ab865d0e9a1d440d482ef130e135c23c884885df133426c84ef142a190a0d4c5110eae144c3a5850f0eb604b410084ff0ec20a6c14e865d0e9a1d4425c88010c3613bc44484d709b22b0443740758a22144c3a58757025a13fc3b0850f0eb614443ab85130e9613541cc865f0eb2116436d81a904020d5403a85f30c3610a425d812507ae11dc23f86b9061a1bea03ac5130e9613fc3b0865d07321d4450085110eae143c3ad84d50cbe1d6422c86db04020d542c6888900ea12ec23f86fb0a22144c3a584d50cbe1d6422c86db0eae19743a681250d720a34434871702aa10ec11882db0c7101d6289874b09fe1d8432e83990ea228042ac85af0a221d5c287875b09aa197c3ac84590db606a421384eb0932139c1aa829b053a186430e86230b3a16dc2fb84290256049434a86b906020bbc444865d0e9a1d44437847d10ae0f242a8838f00ea029a213c20106aa0a6c14e865d0e9a1d4455a8801025a186c30e8a01111216dc2d7812b024a1a5435c830105de29fc26b84d910ae11f456241a984020a6c14e865d0e9a1d4427484ed156a186430d861d111216dc09683550a96109c438847b08f211bc0a481a88cbf0be427f87610a261d2c1cc85110a1e1d6c3ab865f087e0bd454284cd093a0d5414d829d0cba1d343a8880109de135c26c812d159a215a400c6430c2a0b0c25c439989fe1444289874b0a1e13543b0875b0eae197c32e874d0ea20e6436d845908c21d6417a874f093a13341aa8a3d100208140fb8acd159e191432185f70c1e185422184b502d211e455f89ad05a20b5c21488750ea52b3e24e89b5097e135c4d64acd86aa11f416a88d71597222c21a48018e9e0d5424e84b90c32186c4228809136a12fc2628407084a2a4c40043998a1e1d6c288875709fe144c3a584d50ec21cbc1f38399093a1d6422b874f06aa126425082010cba1d343a8811b0256049409686950d7215342d782c50b4a169c2db8615060212ec177847d11862b2626c8856958f16f403b889c958b0b5421a430185fa0c0416b80230ea62b0e04980cc884f10344d6882305aa0bf21ccc2010ec21d5c25f840706be109c3a78355156a18742db812b0d2a02bc1cc80cb05ce008c180442788221034100865d0ea20be422b8759099a109c25c8619103204b42a943e784020f9c3234ac188fa215a55fc63f0c8a190c44485bb0c2a10ec18184b9028a008c0f78196947b1d8424e87570eaa23b41748a3c957b0fbc1c14abb89b213ba4c3c35b130d28563078a1508852ae64998442956f23944bc4aaf955e12e255ac35509712ace23f84b69563186c4448922955f2164220481382b611fc4094aad871a061e2ee85e1111216e4307843b05fe061c2224aab8882184430685e30c82) (ReplayFast.packedGroup 6 0x2d9e0ff89e695e712745a18af313ce2d9c3834af3858207fc5798b6796521c020a1c279063e036c0a18264844709ac5b3804704452d9e27f87c0844709ac5b3817504452d9e27f874884470b045ab8b3304920adc396871303fe2b3423f86010c3a12b409e822308c21e8428884bb06aa1f92135cb57085e1ef43f580470e221cac5b5826b0eee2d9c0a082490e8d279e23f89e696d72d5c39587bd008e1c4421787eb0286097c5b38777054e1d1a5b3c47f03fe1d1c15b87f9093a279a5abc271110d279e4f38acc91930d4c56748c7950a227c17948c196362ccc02b48ad87760e9c179483b920a180430e8355096915863f4849d0fed0f1e5ab8436847708e40468638839f024411d41c9805a063c2b080bc838f133c3904047808e06c44638275038e0f1c0e741c784ea06c402381c7039109765ab8310838f09d446381b1008e23244568477038e23040f787f104ea097411e872a84bb06c40aa84370c02187421787eb04ba20ec3fc45679032211438b8a2505ce159a12ec25d0e8d078e0f184aa9283021c35543c7915a0f1a464c1b1008e09d40e7400380061d3a460c6f3119200144a0821311812a8e37781550e4d08264058a5c81db08241d880ec841308241dc80ec93a71c9c10086d6841309d410488dc84171bac10087de841309d402381b10412073e09e81ce84132d9c0028b6f0212082c0d8820913a62a8c13a8b6d04ba10bc5b58b650fc604ac3564b6d800a11dc5b38b6f0212082c0d8820903de0a4c5b68b710e7d2db65b6876e93a70e8c4e94b71858a169c30a8b71129a1cd25b8c12b0d512db65b6874296df06c413a826496db1cd41aa84bb0c4a202c162873096d71f443518b6982561db25b3c047036209d40e4c13d0391011e463804696cb1dbc3b987650ef22ca43b84aa3918e09d420184e3115b12445514047808e22b2414c16310512d7e37586e10dd22d7c37649d3918e03b45b288ac921f274c39f40ed836209d419a890f06fe03b4132490f836209d41718337027a243a5b2c2e108020dfa5b1c3ad07820bca5b0c7790a121dba1abc02b06ad2d7e3778b290de92d760448638918f09d406d88c68867021c54684330469269e043837680f701ec4d34b5b840607d430444af89b2102c27784af08512d662958a4894fb29f411e4b57893a279a5aac2d711092c8627981df09dd2bfe404892095af145c3a34a7d827a18ba523c13b0c5d11c6238825e94872c4c245456d81222bfa247c45b113d121e0a981470a5d04c62b6813086cb12641b243c7891e121c5304365948e0f1a12cc36504b122160a888848c9f0014327497b88b22b5a03ac40d00e904165218104867f0cfc4bd42c3858629f21e3c343078d126e1a2849a8c2313443084aa1827a2a8212cc4c504b10e462688390963f0b2c59049ad899e2c7a400c3451001261e1a1898681470054051400d811a0032424c4cd109125c61a189708c130d0c4d6441589a21822167c2cf082929a63d98a6894d71b045354285830a0a1248ec005123929ce26e8a72904700644114b53812218c252dc48914b529c63dc831e803f007c53842f780420bda17ac02105e9053e1b283670a66053a5a8c13f0301053e2d8831305d6053a5a7c20103112d362bc8230969714d44e748f786c60ba416b844511ee0de25a4c02301990e46174836305ae10ec2fe86050b3a16ec29e839105fe0de4050802300ee03225a3c35505f92d160b1862095f307bc57c4a0385b6280a5a1c71b16521c825a0c8870c412cfe2e2887a967b28643f44b3b82ea21ea51fc6f307de0ffc2168a3e93770be41d18b3b13760dfa59dc3a301622a6654c837e96730074010839c8867052c2194b3788fe2b3444588d6912705e44fa42f380420bca01cc04d0072224a59ac2a704912cce0bb82b304912cc613c84e28eab1d541ba4b2f903221142218a8311d92cb654283a308b20bd4595ca930d7202c2594c49d15552c9e2038862964b16741c64b1d9626001a032c06516392c8e0b0867895af2b5c26a4b2185aa0b6c4034b1f881a230c262838c963b00e40cd4b1b849a043412444cb8722178c2654b199136093258bc5e30c092c56443863292cf11fc0ad8966866b0cd41c24b13803a007c1264223833201941114b1185ae174c30088fd087601dc0a28240961f13442628445153e0e42253c4a709f1216642c84b6961b12745844b0b808603ca44dc01f113501ce2678072953b127454e4b098aa218fc53f4b07899a0a6c25284f0960b222c21b475d8eba0922581c1610c552c060b0865695ff09c411f4afd8d6e0a2c11e81610c5d1a16342891d0c652bee4d487e295f3008c0cf4af78fe213fc3f94af58f9a143c3e44af38eda07fc3834ae786c62b9a578c9a50eed2bbe38884ff0e252b9e268840d15ce12740b4807295db1dac0ff870495d71dc40ff870a95d322dc4354ae7893a133c22186110c1a0284320824b052623b2572cadf15c71474570c5130fe12b7e3b9850f0eed2b763b585130f9925464a887e295b7167427a4aa9882213ca0c1c8b70305205e26686168ebb05d43154611881a127422186110c1a178c3208aa9071d0b0e16782cb06f5074e09682c304aa04dc0e98816820f09cc13f875d05321dd205ac10701692b660be824c95ab00ec0654a71889a0bd24adc601086d215653886a50f8a)))) (q (q (ReplayFast.packedGroup 6 0xea422486e6816313340588855099a02c43ee812b0f61112622486e080cf019c034819c8163133426781ab0c7a26e405889bd0dce1b843dcc4c1098611265448052879f10bc31740b1816206ac36c84cd099e1ef431e40b18892133426781ab0c7a13943dc82f911f20bd454983cf085602c247cc9bd089206ac51f4449899a133c0d5863d089223e2491c5110e8d23e60d586d9099a1ef63a084591509112626684490f7a215628887ea8f7b11240d5851109aa1164379444989ca13340d584cf0c7a1ee417c84490dda0bd41ce801d1659112626684cf035618f41bf84e50f720be417183170162112426684cf03562a1431e47b98f721bb441a87988f73135422c84570dc118f637489bd0fa506ae0d586c2880310b44f5431b8746130c53c837f00ee0b4443b41ab86362b9418d81ab06970c7428f8950863b25243bb41ab863618f426687b10f7200b41b683550f7a06ac18e811f08010c7631e831b099a1ec43dc802d0f7a0d540d588550746144c0aa811f0f160f5c1aa842106da139418e8349016211ac17388f30b7a16d42db857b111217d44d5843b0852080c0fa82d50695215631e84cf0fb2100c08f86c68357130c42a83a314f20dfc03b82d1060606ac2de4855899e206e28987d88f7b1394267831b0c7a13343d887b906aa1084398876d0eee05543de84030f83047c35d47bd898626ec5638a788f631ec43b847b98f6a115c44f47b58eca1e46289879e8c7b13343c887b50c7a1ec628987ea8c7b1e4431e831b15b918f63da8791099e18f43d8851314591ec63da8791154e147c3cb463d810e130c11984210f6a1e4426784e50982164c29e89dd134e0f5c3d885130c7a1f623d8c5130f6118f628983a90e8e18f436847b58f220c6c26784cd0ee21db43b58aa713721d923d8caa70f3d1ce639c879a8f230c6c26187750f96021c3fa87910e1e053411a8591101e19b43d6c5170fdd1e4611788e106361dd43fa82830f9613042618087046a164c29e89a707ae164440789df0fe918f617880b7016218f4142406380c603d22bcc04f008e21ea1f6c17d10f50fae0aa8602863704ac26784cd09860fac3c887f50fc61f643f583ed0a361fc41008155063608d42bc85910f3e14ec40782f108ae2744495431b80ee021c18d47918d8613343c887a9825614443ee4579898608d42bc8a9a8f2304ac288877d885e18d2361c4cd16790c66100831887f72a0c52e43f9925a29721f5c12b099e130426183d707d60fb41fd87e107ea0fe43e543fb8256133c1fd87d107460ea43e28aa70f2d0fee1eb84c109860ec41d387c307f3021c2e343ed8fea1f8c1d387d887d7133436183eb0fd6047436883fb07da10b453043eb87f20fac26685110fd21da62168a708e732a9c3e4471d89862d340c846c38256061426784cd09ca02dc3ee87e30e7e1b0c08e86c908061f4442a80b08d870fcc4f8431d863a0fbc1a446098a1e1b32200c7470e76100c35b434d8f961b3c20187f48697102c208860914d61a0c201866a86931f34368840107e2298219dc40307de0ffc361431b8fb229e43e6405385ae23e2027c7b90f7a1ce40278349069a014c18d87b080cb116442640538f6a014c49b876906962ca43c88065009e11841e0833a86970d241a587a90e3a0eb41cb47398a221eb225acab109691c7649b87690f7a144403287ac8dcb2224566466984ee138a2cfc03706690cce40d892286370ccc3ac404f809e1b9218ac2e907190c4e0fb88b4835f2d7411c404f8f721ce402780538f8213fc3de404f862a167c38e866900a6013c18d87bd0a22144c3d6876906260a4c14c8aaf04f2097c12481af03710c6652e82931142092218ac7bd062a0c6418d86c30a22144c3d681250ed1167e18c831b062a24dc3b4859f0f7a0a2c28886c3024a1eb22cfc1850b3e1df249bc5130f791df611e813d02cd167e2cf823c8ccf0a2c45f448190722674162426b890209aa19ec52b09422922189c7b504020b142d386150b4a242c2d188890b1a1684422877d0cce0cf40aa892b144e08c411c88e7044e08a40058437081614cc23e83128f6b1ee43da850f0f79237616b8363081a0ba455648c9829a08e2450c16910dd0dce11a83730875223e139823e8a8700c42a1854c8f4b280c047469f82a206222cfc1630b3d163e17488a112450cee01b888e866705e439c42bf8b1e0702135c1f9029a0702111c8111019050e217826b0286088c28987688447144c4d18b57000a144c38c87630ece198402386fd0ee214443b7849d057e05d446085c500b20a4c56689e7166e17f40f88222857f144c3984223908a23220a1c26b085e088c02ac2790a2201542718403080a0fcc0a1831b0f621eb43d289ed02ea2b9c3d488f100cb04ac34f405586661ec413c85110f5a0154029831b062a139416084ad00ca0afc46e849280cb12b418a831b06760d241a5817500ca1ea45948ae70f2220d43d24065872e23c43a884d300c90cee0af849286670ccc0a1c43102850cce023827916ae101428884e308ee0cec19b8333126e0dfc26983b9154124de5758937013a03d2575c2c115d612745b581ff15da1c0449186010c3a1d6c3844b6b896e186c4448b6b13ce1c14491870096d71c7c491871a95d71c2c3928aeb0f8e1f743cc815b120a220e1aa888295e7127457987230e12) (q (ReplayFast.packedGroup 6 0x1c3c557814d15f12cb603f81d295f320344398a5295db0eb450c4aeb82c221ea563c4d508a6148a561c88710f52ad64558b550d1d2ab63e784cf0f852a9e36984cf0d8d296e31084cf0c55287e50f87f6838f00340e3872c93fb1704568406f80de074a022c04501e915ae444856a87ff0ffc216831e80a7011c3154021916e21ea006c05300421aac00689fd13a21fa426687f714b61d1251cca390e1d296e15888fa947315e436749fd80422862496c8fb0fad113e057839d089e09323acc7f3099e1f52010c00d00a6142c3ac8a3312be251c1d680af073a008417a824b0f7a00d406548f98ff2232e26687ea8eb3014c006850b0a261d6410d83ad0d591d6600685130a3a1fc43ac85130a3e232a00fc0af073a007c47848cb89aa11644dc80530de61ab43f1879f02aa0d543a3842b015e1f341ce825b05ae0b9c4fe47598a16144c10d471d8fca133c3e8421b8f621fe2006c00d04361d122a1c2d71429129e06380cd015a00cc02b43cf81260cd2006c21b11f2003210dc053079e1aac10d84a7015e13ee59d824c88ab083c22a44c38426232c43d43f9880628e210dc3cf0eea003427d83f90fe901ae10d806a87f3014c35580af0de208bc28087ef11c2130c1188591100a14ec2d283f9169d13ee1e784a7943227421e7c00d079e129c52d84fa894f129c38e42bb96260aec3dc44a789f605e428389bd16c6129c3ac44fb80a613fc35643cf801a142400683cf0e3a13fc27d854291c70eb448344fb815e0eb427d471d89fe24b21e7c00d079e13fc3bb43cf879e2a9c2a18457001a139447186f309a6114c3f18af702aa0804092871d0046033404986d0954f13fc0064aa1806a03320e9c11b03a52a2601a8056879f003427f83cf0a862134471c8e30de529ae1008ab4879f0cc42a1400d801a0f3c4a3c749099a1d023b4c749099e1cf2006c053001a1da43fb86ab099a133c3f489470fad29861df8a48914707ac4af476980a61da44518a5b875a2926057839d147f1354516c45908c20bd2451c05303d628ca3b4c95f08b205e451689bd16c607b622881ed0491003600687f5001a1fdc26787d7099a1fa437880530d5608bc26188e104621644407876910ca0e943ce825b0f951da63eb88a30f3a10ec16882d70f960dfc1f783ff0ed124d613c828d155e294c387431b8ee210bc435400d801a108446d8a49099a1fac0068a490a86133c3ec89b9015e0c6a215ca3f15090c6e37988e302aa0c6c2158934949314440064a2d8d5e133c35149038ef2133c3b6400d80a6003429189030cbb28cc4af83ad015e0e7432e82f4920700343fc800d0a46114c2a189030f61238e26187cd0f3e055416b88e28a87014c356400d80a6143c0068a3312be0eb405784d5073a119c275c3050195003628784eb089a003218cc6dd15ba2544572876516aa1bf20edc47f1429003628784eb00a613042618a4906321a1c3df87790dea1f944a487f304020554118871d0b22201408d812d001a14ec40785a510de10ec52e82d703b6150a18cc4c3099e1f0c37487d10eda19bc3d387810faa055451682310a7620142d2831894930ee452484cf0ef21bd43f287f30402055438e812500462b0c3694a498dd21f443b687d50402055438e812500462b0c36344eb80a6130c34686a50d5e1a5c3548977099e080411886a30b2220144dc86150b4a1a6c55a84eb14b911361d680af09aa11341ce4a3f95a2113622688f092bf257c26684cf0fa528ce35784cd0d4d28b626185a70b22297409682330462280403f84869443011c3184a0b8922101427149ed891229c24e8c7d709a21fa24d3c83d14b50d261b6833b069111261a6838280a7274402984490fee141422489a70fe926ee0be89f4934f26ec28189a693bb011c58e49d188921fd2200c3ff080126ee2248a20934f112402987f693471e8423086f4933b26745b0495f92be1fb24cec51f0a161f924afc4d10fb51126029844911b7236c4a5c4ff0a121f8a224c94b00a61fe422489a4929713fc2858a3292931f3c27f87cc926f0ffc4f5492d8fb213443f54911808e18ba47cc4ff0e8d236e3f285110ff12306146840309c6224e1bf849105c51ff628987f8809f013c3fe488d809e230241bc04f111903b602780ec808f013c023420d809e08320bfc04f02fd083e027820e8acb013c2b2464f809e193a18fc04f063d192e027864a8f7b013c4af42bb809e0aea3dcc04f129518f602788da8553013c15444f9809e20da02bc04f00ad12f60278047000d1126029851112210f46027804710d506ae02780470c6502c607780f507a2037a029c6c300a602c4267873d07461cec1d487b90e69014e26680530fd6133402980b1099e1f4c1d387dd0a2604ac3b84053816206ac26780b700a60e9c44986e880a718f4224845900a602c427280b70f620ea44bd84bd155e1ef427c84ad15c913e60bc8523007213e23d8c4cf0fb118f605b80b100a611240bc863d0f99112602981ab0de5014e0298afb02562b92029c0b70162112422c81790c7a144c26084c31416021c3d883a912f6125425e8aaf0f7a1dbc3b282d706aa014c2ec85d5105a16e430a8235060612e40a28af88f7b021c260881f0256164c3cb853d00a512f64bd8b3309791ec6267851316d21f4231ec3a313e9112605881ab099e130426186e90746) (ReplayFast.packedGroup 6 0xa6426d83ad07561e741d287cb05ea02bc5bd839f09e52dee2b5863e95f30eb41d287cb0fd21a0433f87890f6e02bc46c8b7b0e1e07e40a68af905260acc4c0848100ae16842d184a500b221142c688250472089c11488e7011a14ac208854a96f70eb42bc475387721d4a5bcc9dd0e1523461b683c308322de4039c363081a2c4c02388d10c7a060402c8249049a01cc14980a10182129427a893d0bba167441883d7101217c4320842906ea230c190811b07312de63808b7785d20d7c5b9c56b0bb9106658987950e0e011c468863d0302010c12680c1127a0f5c1f98405063e10640a2850f10d21f5430d849d14d52dbe26d82250c4d017602e813096c3136c112829501ee04c414c805f05892be609f8af8965b1b2c17486be827f09e409f4a8980362a2209fc251027e097a35ac6b50d8a15ac35f4af984a2097c0f2818095db0f84045896280c70934589888d0182018a4d8c11302421532243c487035d1e9e015892a8f031c24023863486bf10341af423b8f0208ea1a0c341136108ee3d387070a9a053411d88248ea71d4c3824adf802a00644a7866e835f06bc11843ff87de0ffa037c06f0dcd1d4e023862c80df1e8c3bf866b0ea6089426d8299101a207c12b82c502a601ba4b7c80d103e0b140a98b2c8afb15f440f41d383a60b12434c2d7111220244b788fc80e301c4434817903da0934060897595d60902434c07110d21f843ba897516990fb605783ed049900ee025803b018925d603888690cce1fd2434c86912ea143c3bb850f0fc62b2e28788e492eb21a41dc83c1075a25d43bc876d0ede1dac3b286bb0ee610341b183e105ae0d5406a497587820ee443483ad12ea1f443cb87c50d921f7c10583631596090411f81450fc6039e16b82890e1211fc4cb86070c0a162429e81c301ce0de2565c0c115b218d24bac975156f049436949758782209c1dc8905075a25d44728983847e0a24139802f0532260c05088330dd21c1c5aa87d490671034338883309e9260e11f8289048209340be816692eb2c4c0608975049921a645f8091050e0904217816688ab1fe41e6c7d9081a27e432285e309ea1f32038c07103da1a042928179049a2c6c061845483c7114421681e283db05e45b1845903d901c65768a1900e20f3439187190beb049435a43cd80e20ee41e083cd0ef21db43b7876b0eca1aec206836301160f841bb85d30bea087456f43cd87720f041e686f50fb61e843e788690da50f361dc83c1079a1f4437587970f8a1b24434c3630d67022c0aa82d710d10f361dc86e3078202dc472850f16de0f340178277120a1acc41343cd87720f34482c1250d890f361e083cd104d239609286d0904f049435f43cd816e0ee43718b6f005e1acc413829305ae05541e688e511861b1e09286c6904f2c4c41346b3920a0494359490596aa21ce09286cc8dc70494358407187720f0405b807110e61b8c39186d70e361c7c395828d0a1e1bdc5aa872690e71b743b7876b0eca1ddc146850f0dfa2d543b946e38dc61f9437a87f90f9e1e84146850f0e262d543f946e38dc61bac3f1828d04f2143c384802f0fbe053419f46e38daa2dcc36fc27904ea1f6456d87108dab1ba437086e70de60a3413c850f0daa00bc377815b13f218fc444899680e30ee41e080710e5a1f9437a80f98ff21f6c3e783630f421a2428787f302aa0b5c5aa8713097a00bc1128ab7101901c61dc83c100e21c8c375876f01f21f8a1e6c9830c7d03e63cb850f0fbe055419f80f9005d0cfe52f820990e6203207cc1550f8a2c4c25e870915f2265c14982090c0d01c61dc83c100e21c64390871f081a0d8c38f871b0e56143c4e9872706aa0b5c06a83d709c611dc56584ba80e30ee41e080710eda1b743bb876b06c610343b286610ec6143c3b98355079a055416b80d507ae0f6427184771076241425085fd0c02167430e84f501f20cfa038c3b9078201c437984278dd21b9c1b186e10a1e1bbc213865196c200ba213c6e9081a0d5421386e706c60f3432886df0dc62c4c46c84bd0daa2be40ff82930566015c02c811b0a6a0e6446186450c8617dc30a842909722dd624c89ce80e30ee405b807116e700bc5b7850f0dfd16562ca864696df1c0c507c7d5141e297a381c22509b610344fc86470c8a202c416859b0bc607cc52f80f7025a1ecc33d87c90a9e13d42ad874f103d1bfe14c822509b61f643c586830f761f3432ac9f90c8e202c416859b058a207c406807f011a074a038cb1307720f04038840d16de2dc446c84bd0e021c1437f86550e062be41b182930566015c02c850f0e1a08041aa83cd14ba11bc21385a10932211446184d90236215a5b8c1ab0e212dbe20681bb03f22be41498b6d858a16845b5c5a3108a1634473882495b710343c586830f761f340eb85a10b461674422858d09ea209405088b911cd075e0fc840d058a0a4c096824b16ba028456d407180e2014c383407191b21f0c3c087a70cde2c4c0dd81f9029a2be414982b3058a120402b85a10b46169402c88450b1a242c412823900e2089c473808d0a5610440eb854a95f3092412f842d037120f657c8728890b100c29288d909c6107c41e848496d32abc5b0c4db044a17244fc4b5d829a07e42c585a1104a08e41628a5780e2089c0468a5696af2be45a6c1250d9d2be63fa828d04f2))) (q (ReplayFast.packedGroup 6 0x83c17787de818b22dc31a406388ba1bec3ef405580d60f0400a807100aa018c06287710eca2ca457240c5859609040628b2285972c4c0608896818b0ee41e08241018a05841e088e50596143c01789f915ce1904366879b07c22c42062c6670a9e1f32031c3ad00c6030444a862a80c70eb41e1405580d6005403880550182225433c83c1048a0eb4315405580d60f041d6801500e2031400e80ab018601543b68b6508ba083c574405580d601c402a86b507820e7c565806286a31174031c827024a2ca43664055818a028403583b9075a005403880630f8e1f4c1b187eb081a0e3c418864113f22abc28787e700aa19e2031c0c5018602ac00e806b07720f0400a870300c61e4c59487c908ba1052031c3c100c61714122c5f9165219f4287863280c702ac00e80a1081a13d4418864113f22abc599805700b20d8c06183c10526091446188ed097e135c26c84a509a6067410787f10f3609e4174806307ae046c29c835114d11c0e06180ab07820eb4269875d03c30074122819d03c2083c02b82130be1031600a8895018a21aa37fcb290f911b7e5a187268d6b04943654629824a18a2062c015112a01c433c806b002a0314017889507720f041d6862b0c5a17e4359c9f905d219142f1835e8cdf2ca433e45f195e61f52062c0c5117a092c15a8b1300ad067e107819e80d701ac3f045eb8c9e18d20b7c52b0ade05ba242c8950c6905860b0862c87872c0c120406b8eea01c41e187e90f9621b41d2879d00d60ba420685eb01420e4c418864113f22abc09286cf090a1fd22f5c7cb074a01ac03887e910da1e742f586430c1e0ba443845eb91720ba44d685e10c1e21c220ac20f116e18b2062c03301890f0e3fa801500e20f0c20a80a1003a02ac3f48865081a049427a86cf0b3a20c42f8864113f22abc13c85eb00ae0acc12f8655836a21ea2f5c40d0cfe1e243db805900421fbc4768a250bd6128a010c03708be083c010455b828a066a251c4d709b2211a20acb1900290f0e00a836d07860d5e0578b18837b06f421b4015802a0d5c3f287f90ef20f763338ab686af01c41ab86dd0ede1dc43ba83ad07820ee43b6876511ba1daa1abc3570fc60d5c00a841505962abc33386c900e21f741d687d107821e5c1dc87c50ab60f741f284a30caa0902251c7dd05d2128c32285e3129e02844ed44a38532136c33987830f562c1c27984f1082e128c09088568ab7105400a8357075a1f441dc87c506c601c43ee83c10f2e156c32ac077018216de126816911ed156e3cb8241028a132e16b8899087510563f08357802a01c41ab83b9082a1f343338904882b0f0420a84cb11ca153e2b68aaf13f219143f5879f0bc60ba41af44cb882a126e1d687d8882b0f0433382cb155e10544fc86450bc60d7c0928b2c882b199c1cfc3ad0d8d0d5e3fa801505a7199c5a642cb84e608fc11e80c1049a04e458e401580e2005438c87750ef21b743b78771075a0f041dc876d0eca2ddc3b5401580e2005439187e50fc61f841dc87c5075a1f441b186eb05962abc26d822502aa25e440642cb8dd61f741e08797075a1f4417483b90f8a0d8c16586b30d910b2e13c841905261bac3ee850f0fbe127452e84150b41005603880150e521cb439286d7075a0f041dc81878e421c6c38f840d06c60ba41c6871f00e70b5c0c3401580e2005403987f881e3093449c824a80e701cc3fa83b90f9901ce37987f507820eb43f580f100e61e7a078c36d0dfe2aba039c3ad0fb20db4555834515b61e2c34188e50e221b7c039401580e202dc00a87f70dea1fb41d683c107721f6c3d087cf01e22abc11282e906c61efc3c686870a1e1fcc10082cb052a0b1409682970a96153c2ad82d3084a171c046807f0e9e14ac0b58b0f09950b4e1aa836305ae177a165c22505d20d8c2d085a30b4a169c2ce858d0b6e18541c6893f0462207c1ab8b4714d6103c0a3815300fe0b4c24d40f18fda0ba407886d307c2022c037860b0bba11144df894e81e31bd43f682e904f2106414980f10e2607e40a689810b4216942ce890b129e26fc0c440f184f2106415986f50fda0ba40238181049a02845b9894e802b01c400a86f1075a0f042878b5e802b01c400a80f1024a1b3c1dc86c481e32d341d683c1104e1b1c1b681250d960ba41af86b50bb901be2c6880911210056038839f002a01ac1658aaf09b60a6411289f90c8e202c416859b04ae033c07883b900dd03c643680e107860d3449a809301e10b2e035840d10da09e424282cb0ea5121613c8485078501ae3eb83b90f8500561cf8071002a0f0443287b70f1219fc41e806b155e136c14c82250ca901ae432840d00e20f04035870f0597075c149841883af07e45b6406b8d0218f40358524802b0db405b83c3002a00bc0eb836d0fa6143c38141d783ae089426d89f904770d8c2e441d78f2a2dec51a850f0fa9005613c84190526075c00a8019002e19dc3378adf1062190458788c283af2c4c13c88d908320acc02b8059052608ec3c287af0fa62de420681d716d62d7211dcb1304f2236420c82b300ae016414982cb037607e416284810b42168c25288450b1a209426388e71186104411d441984be09240f2c1e516a10b2e13c82cb0ef61e3c46842cb84f20db41e1841905d22aac1af834511a20b2c0c3439f80e20eb45ab8af9155e) (q (ReplayFast.packedGroup 6 0x143c18c80ed15ca1aec3b583e10676115c0a080550ee10cee3b280f106aa113c3b682d7081a0d8c06a4319812a13841c140ed80e2005400f850f0cce1354076845702821b1c15ac1250d8a19f4365414189aa02bc275890681db01c400a801f00a600bc14c84db0a1e199c076844f0282230c31f8809024a199c36286bf06c6260c16b8a7482831ba44c6855a81db0a6426d82f5120e1b1c46186450bc60494075c6c5165a0d7a029cb1d04e6217200fc0530eee014c38c86dd00e2005426a8ae5003e05043b6840d01da115c3b2815501d61d2c11282b50d760c643238645105a17dc11b80e904390c6633882930896135215ac76508060fe416888850dfa224c18640eb82821db426a84570eca05542068ae5118a1aec15a84df112603aa15ac6bb02aa03ac13b82b481d70d5437e8a5908fe12ec31286230b1217dc0e180eb04390ad627183ef080103b6029801500e2007c0a0876d081a2b9438c86dd0ee20554076874b09b6089451286470c7e20b4444843b05a20e1403b823681db1dc436e815507ce17f421b8acd087611dc37e82d104ee106427182b50c6e09942aa8384803f01c400a84d500a62b9438c86dd0cc21d9c05b876b01da1d2c26d82250632115c3b282d706aa15ac00f85b50be618fc3b6830314462904206802b08520f840974319802a2b943b8849d06321db41b18b08863302bc483818785ce1c5c306864112862892078c2f516ca241c3b640ed80a61c643b58071002a135457286630dba03b422b8765063215ac1aa85f3003e1db425e840d0d760f8421440ed8ed62b943b880f100ab2b9c3b6405380e2015442680530a46114c24786f30e560bd456880ed005e0a6411287d90b2a19c2076c18711ca2c4c1b680e1067603b4003433b82aa103405b833b052609241258169014211ec0fc81890aea163444488250472089c114878b0d061e943cf447b8e161c04213c91b05d211ea19dc40d03ae1c420c3c2f515a21f62029c05500a6005446286e280a7005402a8053118a17d2029c0710282143c029802f0532109c507405380e2015400a8141030e143c4628873002a01c44628141109a115c029812502aa193436086bd1082080403a8601085a0cec4e440538a1e1f543ca86c701260fe41688053110a1c1a0c3c50f030e1c9439089d30e4e10342dc802f09b6212423b847f0dee0c342fa45b98a1e1c9436f85b90be90f9e24e8b2e830f143c0c3802f05320f9c213c6710c8e202c4168a5f154620321f3c7d30cea1f520c3c1870a1e109c2dc88730d6a12740aa83e7052609240b48ab9169d0f9e1f388ec8b732c4c049827911b22a8420c82b300ad109e28787d30faa0554100849d13ce1c1c169c27708320a4c41c8a1114b9061e28784671099015600a8071030e0154563418780aa1bcc00a807109aa01c402a892f002a01c402a82d3084e061c39244278f9a1f643f5879f02aa0e42169c4d5120e24bc17a405580e2005426a80550dae0b4c22b801f0dc61b5421342d38a1e1bbc37386ed05a62b9c37442d38dda143c37780f1120e00bc1738a3505a6190a02ac01500e2290c02a455b8f861f543ca8b550e0d128e00a844e85a7183c38b40558a1e16e416986770f0a1ebc39287c70fce1f4c02a8201081a00bc09286cb04f210641498075121620c427a80a1049a249406542d38a1e19ec2ad85d10a1e1b1c381866b0efe1e8c57a86c5093a080416986250c8e12dc25c88ed14fe0d6c19184a28e07049433ecae70d9919ee01785d10cea2bd43ea867b0f0e1ecc02a4675840227322adc50f0ab6174638f872715ce1c822adc27908320a4c287855b00ee0bbc4ee87070e1a2b9c382455b962609e446c84190566015c28789dd154203342ad8539004616940fc814d121606422dcc4d5015e241c2bec4eb05e9156e29c8a53005e09e420c8293130114e6383870116521c32273c3ef126d0406080838e890f139c4354449901620b403e407180e22cf2177c14d11522602035c29900d509be137871085a720b440587a30cd61dfc03e4053882a014a038c0710fc101f60bd8487045201f20bdc1f3136101c63ba807102f600541b682ee82f7024c5a64141815e093458988a680e301c429c8077155e05043eb89f90c8e20b409286cf0122207c3944141815e21ec0a0824c80e31fd429c843f002a03c43eb82d30f961034378867f0f121edc39481250d9e112403840f1815e0e74078824d04960bd40bd82b51512032a2a7c273047914e63fa853905a61ca229cc0150a721edc3c4867f0de21f2c5578055082a1f5a29cc1250f96005420a87b70f1219fc37886cf0fae10340638449814213d42ce8449090b15e43874449825a2d7220ac0af018d0c36201830c85df049422487ca827f168c2c680c591c208e2038c07710f6011c387814d047220142d28981052604fc3fa406b844a202c416859b12dd01564fc8647101620b40f9811b0afa203200ac071002a01543f287ed018a1f6c17783c10f420ba41dc87cf00d60284061894f0bba178444485b90c1e0e7c16b891b087605a42ad439f88ba1fcc16b8b4685df01543fb420782be065c103821300ad0316057806b912a188202ac06b00aa005403887dd018a1212165c36300c6182c16b85d0818b0eb43e883c10f2e0ba41dc87c50cea028405580c3129e17843078063018a) (ReplayFast.packedGroup 6 0x2adc3f680910cce090420a8931028a1f6c1c887a080db008400d80150fca1de43e7801f0e5a01b43ed8ab700361bd43bc8015003e008c039803509aa1a2422d87f30402055449585750b1a22244068acd0ec218f438940738fda1e3434380030f4101b648382f5060a1352010c01500361f943bc801f004201b41ee8ac680db006c3f28779156e005400f8021089e014e4db801b0dea1cb400f80f90fc9008600d87cf002a007c3f2805300da255c3ed83630da60f8426a86f500e601dc31080210f4224c422d88ab0fe61c4c23f89fb06ed008600d87cf0dea0054039807712ae1f6c3f68021014216da039c015019901b600d80150fca1de402980910cce255c2b680c90ec2028422a405380361f3c3968779003e1f9400a8ab70dea1f943df878d016e255c3ed805307b21fe426a850f0fe6080423382f902aa032c050812d084a13d42f285dd0af622240ab892b146e15040184063903a2b32029c7db06c6033403b83770c421764416881f0ec2011c464871280430ba4039894e803f1fdc00dc015003e008400e801b10fe26f426a82f508ba241c0788523114a199c02987dd0f8a1e5c3e8870915f6018c23f833280a7117402982b50fa61f0c3ca87d5093a0d5423f84b4803b035400e401b8eea008400f801500da006c06a848b017d035601b8140817f005400f806d006e0bd448380210fc200dc019801b017e1fa4075887b02ea223205fc62b112a02fc1e1406d8042007c00a801d148601b200ec0950192090400e880280db01b400a801f01da0bdc06a87e10fae1fa43e58ae70fdd035622f82e480db1f8400a801f05ea241c589802100da1f5c20680d70f8e1e643f3836305ae0d5406a83e10d96199c3f540d781ae1e4c573879a81af2ca43f7406d8fd21f5c206879d019a01dc06b80a10156109c107806c81af093444a816911ee18b2036c169032e05141c881608043007c00a8021137a01b43b887630cc21c64081876b01ae008c01b82f50eca241c001876c820726f4426883508ba03c206bc87f137a29243b6876b0ee203c43b28391028a056c07386fc80db005400f8021137a2c4c06b87830ce61c8c3ee8a490fa205dc0118033006e1e5c00187c5109a11740ca80630fbe18343208a35111a1d5a001c2e9016e0d8c16b839105fe052c0ae85b30b6a1674404894f071a0de4081806d000505de00a801f004226f406b8a490fa21f740bb884d106a11743cb87df00c62bcc3068641146a17ac3ab41778f8a05dc43f879682ef26f452487d10fba135416580770199039e22e821481af008400f817701ce06740118033006e035a073c84d106a0e1422e80e6833b05dc00f802116260054524887f0e3e1c84392871b01ce0e4422e8897028a02ac0cf4177803e008400a819d006e05dc4268195049a02fc19a4177802a008400f819d006e0bd4483803302ee2c4c0e880a1015618a402b85c516660a4c01784d50d8e0d4441987c683a32254314419d82ee007c0108b13033a213441a838508ba074405080ab03c21ad44398b290c222bcc2fc8169040d07863e985f10c5605d410341d1912a18ac2fc866f0cf1067600f8021002a292417b819d08c20b920cec01f004200540bb8a4909aa1b1c1a886b482ef007c00a8177004600cc01b80d7006e0f3a06bc015003e03b40108b13033a02840558057166600bc14c81d107f21f4c3e187950faa0b5c1aa8a3501ae0c0a0e8cb33005e143c1e6419d912a18ac122867882ef005400f802102ee213422e88c50a4505de00a801f004221fc00a801f00422c4c0768897015602840bb80cd03c2074433c81750b8a067415e81430fcd07462068077048a07440ba85c5040e1794418819d0526014c416864102b60c8a0bbc177166600bc14c819d07ce0fe620689f9106619143e385e303a10f9e3e985f1040e18aa0cec45d0339074627a81d083c302ac3e9862b02ea171410381e108ba17c21c2c0af112a27f2010c7e10fea00843ba432391ce08da010ca4300410b4e24e8b66833b083c0ce41d187260ba43c94021969a007c0e88b13002a03b446287290fd21f5c3e5836316d209e457388d900421fba0e8cb4d003e005417a89071626231439487e90f3a1f5c3e580eb16520e4459982790fde05140ad88d9041e1c3c02b848d03a103b60578907112a1702075c79d0f961acc55740e78dbe1c92029c5390e15007e00f80530fc501c6406858b100a165c2d28b6080a7007c3b786eb00e2005426a8afb01d6199c18c86c90f8a014c3ab80ed08ae113c3cb87d106c6039c4c4870881cf0b5c33386c9040205444cb80e70c0a08fc29e8a7481db0a6426d82010ce61eac3ee849d146a2874321860f0c2a12e40908113064603b417c835d0b96110c0b6854881db1f7424e879705ea241c48b87d081d7007c375876f00e2005457d820109aa1c8c07584570fba127433a815513ce1d5c169870881d7007c375876f0e4601c400a84d515f619cc3d5879701d61f44076815508960a4c52e85a10b4621142c68889046228ac113822911ce10ec2098b1e8677131c40a40ed89aa143c23340eb802a241c25182f4803f01c400a801f09aa03b45638523095a116c17a890701d6050604a833481d72b940a087d9024a1ac436286cb0d7e2cb403980ea828302442b6802f079a028406340ed80e2005400f84d50cce))))) (q (q (q (ReplayFast.packedGroup 6 0x1d9c1bb84c509e613c420884a1093205dc3b281290585073e16f8638837f230c27889b50eda12544bd8770809f13c402784f282ef0ddc4b184c50eda13cc4da83a9080e05da0dbc2290c4d011602287e3008a06d609580150d59036e09488b480cf12b42914045808a1f1400a812b0d4101161878015008a1a940338afb01b60a344f840db8e120274017827913dd02764be8299100a16943fd4067808a0c3c4d48015008a1a94187809d05260a640178067008e27c2033c299005e0a4c39f825f00ce11d412f409d802a011435280870ce61e0c3d589f1013a1d5c4be84db044a162c2c98127022e165c422853d04ae290427983cb0a6a06a42f7836105ba21f204ec0e1039e021c0ff87fb0b42168c422858d1012266426488e706ca20e2022c12b0089019e0dc8248808f282c02389691166036c2f6404f88222002022c30f002a019c14c802f008a09e44e0404593820a6401786930526098406d88d904be08bc04e8631000a06dc0da804f063e011402b4159829a07fc14d829d140218e441285910b0e06fc135804080cf0c3c00a81590d2a0ccc1a1897700ce207c2c588450645019e32486990d3a023403f80670c8e0c8e191869280cf0894033432389b619c419186a28687136c10e880d067e1a8c2c5868d108a0c8c3494159802a270400a8a2102b10c8e4da84f10d4e12544bd4159802a0c3c347850f0d521fec2d1858d03fe192434c869d064601bc1198239044e08a441c81590a662dd2191c68f02b6023432486990d3a046c09683230667143c354432383fe1fec2d1858d046218e44e28838862f163457f430f802a286c355430594421a3a026c4d9081613ca00ac015009a1d2217fcb4504790bc603f8a970489039e08981d0809b0134073407389b628d44e68647040a07dc416859b046603dc03941cf8f021b22039c08b026101b60e78a84809b00543a3806d00d6005403983b900ca143c51f82bd009a0b2a170c3b911890b2e3a087430e7a2ca439a404d877200dc2308927061e0b8402642bd947e1d44549839d021e10740e9c31707de23ba0e8c54b0a9a2b040d741cf88ba148a036c06d03a1060e367872902ca073a033c80b105a166c0e9404d868e0134034818300cd0ad623f8a1c84cb11fc1aa866483a7136c0e9880c84a7023416f825310560df2129c08d1519091603f8a6e843b203431d89f881e30d141a184be80db01ac00a873100da1c540928afc80db01cc03580150e621cec03686f9043a056c078887f0e6908ee24e89e6845b056c07c421d8e760f0439a815b01e303c407cc47f03fe220c4cb406d802a1cc407c801500d601cc10e850f0e861cec398862f0266050c017806d09b60894116873d0476243a116c22509b61cdc39986590ea2135439a845906aa1d0424e89e1096a18fc116847908fa22242a88a0312e5087639d8731075a1cf41b181250d6e2444328406b802a1cfc00a806b0e6103ae22b833481bb103410e406b80d60742064c25f01ba0992035c06b019200540754215866e124a075c12501d5078604a84e114f1076e414887a83a300543a340eb918a1ada035c06b01d506b624e883e80d7005403586d8835320041cc84f0833f12fc27984d9100102a61b18367015101ae092806a821309cc42f40dd821203720cec29300da09cc12f8a47047906561a7895c81db115c19840d58a1e1c9a035c073002a1cec35b806b002a1d1c3338715081603b406a802f02aa0cfc078c50f0e85035639b87330cb2094c287874301aa08044c082ef133e12042d1808d044e18e425084990b0615fc2e181ad04d501ae00a806b0e8e01b413c80f101db0554036850f0e861cdc399865912221be40768607159901ae3a3806b0cce1c52035c7370e6619640eb806b0df22444017406b89b613cc035864682ef16fc3b8414186e2154209ac4db155d040e45580068193039c00a87310192005407cc1250d6d035e14589128193005406483b90e89032600a873f002a1b6403980150e621d1c39d83ad0e7a10341e0873501ae0a7414d806d04f20324078c8bf0e29032639b87330cb215ac2ba85f30c36143c3a182011256289c064821c81db20b41188239025a295a06bc3ad0e7a2d8c1e08667081a1cd439b87330cb21c542878743165208043a0807508de242c24a886f09a6035a075c0150e61039e00a873e81af05a422840d592221be2064c02b169502fe0b1887a80e700543a2406d85321cba029c8350669008638982890ff1005600d87e50ef2005455b401f8a1e1fe200ac003002a006c46287f88007006c3f280150f9e007c01089bd0fda000c396887f09aa1e8417a845d05ae241c29187f30fb622941aa82e903b61c4a001c01b002a1f3c00f8021137a1fb43c6868700a6008c01b87a105ea000c48387da80a7005400d801f0042061402989a309a9014e00d87cf002a008400f89bd14921f6c1b187e50fda1efc3c6868700060ba41c882d7028a056c38980e709aa1fcc1cf83550b6616d450a81a91032202423c849f12360dd44e785710269008600d87cf003e1f9400a8021004601b402984d5158e113c22984570cce1f6c3f987a10da60d8c1aa82d707c21d52029c01500361f3c00f806d0042008c37a87e50ef21cb409286d300a6241c17382f10f4215ac16b85b505fd01b600d80150fca1de43e7801f00da) (ReplayFast.packedGroup 6 0x1edc1008299155e1d14192872902421e2403e85910a761124045829306821f5c05788a104a10d0601f87b70cfe0a7414d85490b9618942f285d904020d8c4a7838f0a620de4276834306820bec25c43438c4a184c100804f08421b6c53643258526041c1a1823c864700fc3fa41bf8a620e620dac70f0c9e21ea0c1c6cf03061ca209ec04f01d20d92039c5d70f710176009805c807f013c28883c3007d01be31d897c807f1fc401f806f005e06fc0278073016e1cac4be858b108a28d40da4073837e013c21086830f761ab439583bf00e60d42037c03f037e013c03780b70e5604f40dac7eb068e1d1a09ec2d30e222a2c09e40e7822e06d2037c1bf009e1a0c3c587bb0d5a1cac1df89bd0fd61274169871100de06ac368808b01ce176432389b5098e131426b84d9046620142d282c5040a07dc089885705ba0f941bd40e7901620b4162820503ee039a037c1bf009e0efc4de87eb05261d1c530887f049609243ec879f014205a4191403f8fe201bc0df804f007e06fc02784e5064a00bc24e8a350c86185408e83710e221b441438b14807f00fc27283258fd60d143a3403f951e22ec01f406f837e013c037802f0fe20c940df804f0d5a0efc1a8c9bd0fd50c960df804f117606fc027879f09b61ab414c803d0fb229843a3406f91762a3c35687f106a200fe3cf849d06fa1c4201ec9b510861bea018c15103f20a6423f89810b4616942d385831216185401e81c3032212ec01f8325006201bc1ae42c384020b0a0dfc04f0a2206fa1f3c201101615ec22487a707b906fe0df83c38a36013a07ec0fd02610ef616b89ff15350d3e3f8820114621e7c01682c3947a157c48589f684df0a4c3a38a65049106fe02781bf087e0d3c3a34011802218e20dfc7470de61fac3f883bd0402273401781bf0e56021c1e141bf816e0db418f871104de0b0c0df4073844a01ca1eec1f314ba0a7409843bd8de60ef402786ad0e561fc43f583bf02aa080424e833f005e0f1c20a87d907221e7c1b082b3049205a41e6c443126621ba1e3c0770787055411c858b100a20642d283fb0c2d0ef637987f10fd608044e6831f005e1c441378990873f0804417438d93962b0a1c2c91d10f50df61b8847f15610dde01980cc86e307fc559436789aa146c233436594861fa43cc83bf10fd0d861de80c7019a02ac54440e9809e03a41a8cb3d077e26f442a40e9809e0d3c3f486f10fea0fb44bf870f02a2199c36782d70fae0d8c074843a869f144452187ea81d3181429e837901d20dd20c1c28703050b361668440862b0d8c18a434782f226f41d389f4868b11644de88ad09f10d0e43d813b04bd0c8e174894f153e111a18fc15108fe0f1a187caeb0de109be139826e82cb1be4455862e817f05945804075817e1c3a027c075009e1394160836d008a1c8c3f180150d4a0b6614589f0836b049c2a5404f8582139403a836d008a1c8c4c284e505820db403a804f0fc501d616084e5002a0db4022807502561a4203ac1b50582139400a812b0d5a1a3403a89c0836b04ac0da428587ae0a120dac2c109ca005435689c703690b0e1438990836b1394160836d009e06d2150ca2f04790a7e14c84bd155d04f60d586d0809f013c08e813c84d70a4c14c873f034f00bc13981a6837f026c11f41a784d6097a09ec1bf034e1b24145823d027a18d212cc2590c3d09ae11e8b130ffd096644388a50cad010656186f08013002402041bf8256013a0d3c04f008a05de095872280f708f43528b530a1e04e40b186a913ea1a3c52c8ab508fe1a6c1e381a6809f005402786a90a1e00543554075851601d411f404f802a011434886a502ee01ec02783e10d160a2c0df885d16a506fe00a80450d221a940bb807b009e0f84467868a80f70a4c14c8693005e0924139823d027218c2027c045002a1a94348807b009e1a344e080758516221c5a9404f80f601dc0228177002a1a9432486990d3a1a4410080750d46013c34d81bf047a26e413986a70cea00ba0dfc201002a26e435383c708fe26cc347407586c601d42e98376834f26e4353407b808a005435289c30d21013e10088690b460b12022c0450eee01ec027804502aa1b74398829312b105de256852481b712444f5407b80f6011406d407b802a011434b876b0ede176c2c8880f00f60f8435d83d907ae013c33087630ece04a418f874b053e0a8451b854a80f701143b7804f002a1dac34b8087062e1dd431f85db0b16164c2cb853d02ee1b743e080e1061e258c3b6807b06fa0ddc33087630ece290415087510eca0b64094854b058621e429581a704b105de00a86970ede021c18b81290c7e186c2f985750cc21d8c3b38a0705be0b7452681770bb21754416880f046a28ac31c8437095e170a0bbc0870cc21d8c3b38a291242164440785e6809f011402780db95ca0d0a037c5450b99013e00a80450ede013c34b876b0686055436e806f0e9625f42c58845064501be36e826b010e19843b1876700de18fc0bb85d9105a2664263822711ce1cc42788411037e128436e815301b509ae1f0826b0d750d0e0228774809f01143b58775009e2b92191c4db037e1cc2027c76f002a1a5c04387750bb6164c2c588450a7a05dc1f086bb07be0f5c5148591101e19843b18129009e136c3a5831f84f2277a187c74b04d7050c43541778cc2)) (q (ReplayFast.packedGroup 6 0x2ab204ec06300fe020c3e687eb012a21341dc80ea8107139416084cd002a146c28887cd0fe2025412089d700261c4203fc0630d421aac356898f06661444352807f11a6270203fc3a3076a1a8c594869a80bb01740c840198032005c222406389ca01fc26680630d56039450f406380fe133c266800109ca0274031850f0105027603f84cf099a000427280630106197422984d509361ab2041c6a90faa11343f3407f807e00043f7804f00e314543fa40638d261d144a387690e860eb43a640118fb202bc356400180c6003401f808300fe0044557867f0f6e25f426d809d044a162c08e81170b2e21144748257148213c427983cb01ce1264000406380e2018c008408380fe0a64557407f802201fc006807100c7029c031407f810601fc0388011007e1ca436780870af20484387408380c601c40088083001a029e394851102ed020e149807f00c601c4008803f0e521b3c043827904be068404185790e1e056c23f82bf0471020e0ff848480e3020c038806300221b6408e8afc81070044041806300e21bc405b836d071a25d2041c07100c6004425684e5007e13342678511010627c4070828b04b208f40a280a71372038c22c8179137a0e5427c40e38dd603e437040a78dda221c33c408391461ba203dc2930532069a038c0710022275403880630a221d12038c07b00e208043f48083139a2aba041c0710fd2080403f831f147101fe08e801080f72864038c01100c600fc26687a900f614444dc89d900c61394008803f099a01c45578299010501ee272801100c600fc266807b0f5101c62a781450f5201ec28889b9077a2762031c32300c6003439540638e8e0c8c2668b3d095a1394160807f00e2018c379407f864601c403f8aaf05321ec44dc879f0107004401682c280ff1394008807100fe12b4160834f0a4501fe03884e500220c8c03d89b904020a4c1258249014205a40be807f04e208fc03b81c90bf101fe008832300e2139403d89b90526092c050824902d21b44100808303921e7a03dc0b71376296a038c8cb064500462728011001a133403d80710e521c54392844d038d01c6038807b0022139403f89470ed21d141d68511137a26e439f86d90e6a2d540b2407f80f6004426684e5014e004403d84e500e2133c266807e80e31d1c00884e500e101ee00884e50d2628cc35580e300221a4c00686910d561ab4288807b0d4903963f483ed0e8901fe288866700fe039405783ad09aa0e74227857c81cb04943e840e383d61a3203dc2c1024a1a2c145823d047e051403d40a983da26f2053ca1f07da1fa203fcaa7089a1b2a038ca4311f1018e177852280630c143454011802200fc3a240118022029c018806300e216842d18597108a1634071807f007e2abc33f878909b6089440f880d09e6095412b808d026e02a2071c323007e034636786670e5101c601f8011009e1084018806300e20b1410281f7155e19fc3db80d080e301c401880a7002200fc16281ff03061c3a031c0a700620044191803f0d9e199c39485790e1e018c3fd40d1826203f426d822509e6166407b4071827e00c4053804f08420044191803f155e1bc433f87890f6e1b3c26d86670e52297c03882250b42168c0a381530b2e21142c6825709e601fc054c0ff0a5900c6053803f015200c406885a10b4621142c68aaf146a04f44b6872881a30c8c0548011058a07fc089805f006200fc557867f0f121c3c26d88a50e52089404582330b16164c2cb884504ae13c407280d101c612c4259880105ba0cba018c0a9002200fc55786f104020b142d1858d12da02a455784db00220e7c053804f08420c8c01f872901d200c406240fd858a017c07e414f86c6053a009c1fd063d00260098008867313442c7414f8982053a0d4c12b0cbd03c607881a8864b143c2d44315801a0f32135c26b0fc906b626681ac84b3293c12c42bd87460af2004c05b0011043626884268077043401d404784f2011a178c22905e10bbe28d8344840f133c1af4005800a081a171c4d111ed073e1468a0a837f134418a41b784fa29f20d7c27f110d05ee19c82e2827f02a41918011007e029c3c4867f0de21b3c33387290af21c3c10082c50b46163403f85a512160534177899f090206240468227093a0cf2054c3230022029c054803f027d05660198196827f04fc5618729011604840da413f84e609dc394870f011604863fd85a30b1a2a92062c70f12fe1ca2054c323007e02a4378870f04020b142d1858d12fe1ca404580c4815300fc0548a170a9d02a601f86f10e52022c17740a7807e1aaa03fc07f045208ca008c29905260c8c01f86ab155e1d141928729014e1bc448687e900221b3c2bc82d30e1d0046191803f05322abc3a283250e520a4c47d87d7024200fc33f87b71402022c1b18789053a0a6c00884c707320f942e340118cfe1edc1b187890022176441681d08023022c33f878906f200442c581cf0c4d00460d780110465029e01f8299155e0c9439487b70cfe1e243408293009e108405386cf07fa22cc13c80d904be068432a805700b228041ee85a30b1a149c03b808d127a056438740a7807e0a6455783250e52022c09f803f0cfe1edc3558299155e0c94394878908921764045829d053601f40bd858b0ab204840df8341014e02a40db41bf898a06fa1a0c03f0cfe) (q (ReplayFast.packedGroup 6 0xb542508971033d038e13c89f080f709cc28880b700f62752059c4e5058202cc0e3803f01c502ce05b84e5016603963b4803f0e7502ce139807b847a2c4c42d89f4808f002c0018299155e011c03d80b30746143c07480e19672100c4608279000e138c1bf8431042902d608e86088167139416080b3001a0382059c71f0002035203dc07b0339011e14980b3016e0394074851113aa011c05a40e589ca071c07240e98a2227c205ac40304f222cc271825f016a11c40dc825081cb00fc27282c101c71c7c070c511008902ce2728511025609aa005c00b0fe9029e0bd838680371c3c08e801a811f000428d87f080bb2c4c02e406d801a0112031c0010e8500c638f81c7007d002e001800b00c61bcc018806d0e8d020e03b833480db02dc27282c100da1a12018c0630de600c40058003011e05740a58083155e1bcc26d829907621a0c3c587bb137a029c28d87eb0c8e1fc441689cd024e045c18940838062002c03186f3011e056c38880830005023e001808f155e0a6426d880d0b162114053c3b1137a146c3f589b50fe1023e1d889bd0a361fac3f882d30e22020e0d5807c80c700c4001800b13ca000c08e86d107ee0ec41f54031800602dc00580630e5600c4059899305e900c61d184e5058200c403fc85100fb047436840638e8e018c3798003016e1a12031c74700c601c63f180658256000a031c1850016000c05b83b106ce26ec319405d923a001a018c3a300622b1c17a403187462caa005c00b064a000a013c51b00171fc400087cc800b139455680010eb1000e27282c10006009c39486ab001a005400287ef0a2a018a002c00b004e000c01888e10de200143a240318016009c35580030e52003427282c1002a00c41d988e102b61bc4387806307ea224c3348aaf05321d1455784db0f3a019403887d68017009c3a280270d5600c40018729001a1394160801507661a04005805d006e21ec564807d000a1fba03ec45f041e22da002c0270d5600dc01880030e52003427282c1002a0ecc43d817515920014387806b8d020b4c24587e880bb018c01386ab00061394160806b00ba1fba035c729001a145400a405d80c6002c02e80270d5600c403287d70f3a01ac55784db00e300f459e406b804e002c00187290d5621ec327870f05a607ea02ec0270d56000c394800d09ca0b0400a829305322abc28a890d0fde1fa416981b48017000c0138729001a139416086ab002a018c04e805d00d6009c378820100061ca43558031001a13941608015076621ec099867f0f1229742d185a5101616344858071047208c44378191087e08a441c81dd02e2002c525405d8006009c394800d09ca0b04355801500c6027400180270e5201ac3788031001a139416086ab002a0ecc21087b70cfe1e24100805d10f610bc038c6250c26181c25684e50fd2158423287170972065421d406b80c6009c3ce80030e52003427282c10d56005428a87ef004e1bc400187290062003427282c10d56005403183f5076610843db867f0f120f9c30389c880cb2b44057894505e9018e01387f480bb0a6c14e857b08920172018c0270f9600043f780030e52003427282c10d5601c400a4027800600c4031807d001a13941608015004e14443a3800d09ca0b0400a851b00ca22ec53085110f3e1f643f587f10df60b4c30687110c8228d4557864f0c65009e001803100c601f403580270582003427289230029009e00684e505820054210836d0a22146c3dd878b0d061bcc3f587f1085628c413787d90f3e08040aa82c507ce168c2d286470b1a242c118823912560624113822911ce20e4013802b03ba023c20b81d080d7000c018806300fa01fc36c82c1001a139400a806b02aa2b143a3407f887e003427282c1002a01ac288851b06ce1bcc3f881550402127419f83150ebe05a41e3824905660d8203ec4e5058201f400a85110e5501f627284cd038e1c94215871480c700c4031800d007e139416080150a221f32031c00300c61c7a035c3ad077e071c00a403180061ab403580310d1a1a44006803f0d42139443f84d5137a144434d845d0d4e1a9415e80a70d5101ae348800d007e1a841d180310d1a1a4c48e863080631a4401886ad00fa1a94006803f0d4201ac20189c080d7003401f806b0d4101f6006803f0d420fd4035c18512ee180a018c69100621aa428786ac806306144bb800d007e1a841d186a307621a9410e8695081a1ab403581d7024a00c2035c2010d3a1a6432482930d2609241258169016a21bc459857512161a2c2c685a500f9006e0ed86ce8007000c3a2807f00061394160801b00d6020c00a894700ca1b62041c3b9012a1444379859f019901ae03f801b000613941608185124601ac3b481e10e8d006e031873b0007018c27282c10106038400187cb0de200741d283b3143e006a001c0e10106018c16080030772007418c86f28007139437387cd015214443e384cd00050386041806309ca1a84355868d106a1a6c356850f0a221aa40f586a5057a1a9c053cb290d45020e117806309ca0b040c2807f01061f2c3fa8095018a08fc4478107155e136c05387e901c20fb450f884f0029038627283a50766287c03540a783f2139416084cd002a0ad404ec5150fdd020e03f818500c613941608083013a144403580a707720c62053c7c7089a) (ReplayFast.packedGroup 6 0xe62002c40d099e17ec2f2876501ba04640948005014a0e3a002c6470c0e19843b184c5079213bc40083270009029620685fb0eca2ca43b88129023203741aa84cf0c8e16f43308763014202ec39884870526067c19383028147000438785130df9014e1dc8052813b0edc1c14099856e0a9c3fc80010eed023e5428407145a2a4a03fc49113d901f60ad8223159901ee0ae8abe80e3051407c406b8e2622ac310406585162d02031ca2d0739013e15b8248808f013c023403d807a000402ec7f7009f04ac46d4047807a00043fb403d807a13fc0958a0d007b04ac01e403f88e6079c254403d8fc614243fa403189fe1caa00dc2210e21002e28087f4800b0cac21a400396e21b42000c00301ae006c000836d0006018c1a686cf0d0200141d7800b0e52003401884e3007a1c3c14f8579039e12245578a7109b6089455e8077103e162c2cb884504ae13cc067840707a900f600d800300161ca428a806b0fdd00c600d800304f20a34557870f008e0272005c005000600041d780630015009e04c8abc8003000c3e580010fde006c28a86c3009d006e00187f48017214436740038006002c3a880048017001400588350005002e27280e5000607ac0028003106a002c272895f007e00f4288803102c208f2001c0030256006c013877c8037009c00d805d0a1e000c03282ab000604ac00187df04161f7439182d304ba05543848477067e047455786c9080619a2032c00500ba0ed400d88d30006009c4f8405d804e006c160805d016a035202ec00500ba006c03e800b000602dc11f850f1372026c0328af50f8e2a04009870480cb000401f84cd0fcd0176001807b004f144400dc07100361cac379851b004e1fc200dc00500360ea427282c11262001400d83a90006023c03f87cc808b079412f401b80e21bcc28d87f100361cac013c2010d061e2c3dd800505f2000c0aa833f023a2abc36881ab0e2211fc29b812703e60b1414e80e70a92009c2e586070c4a06a421c83210975006e16084e5000a01141da8931000602dc002800b0e8e08f451889f50036219a022c4e501ca002c00180b7047a27d409c862d09ca296c01f401b93ea01440f488748017001400d83a910fe0194022805d00160b64001401b800a000c00d800b10fe0ed403dc12b0145006e00d8065008b017400580030dd61c8c0aa8afb067e047455782790d91006e00280a5076a0174005800304e60a2426a8aaf08b6115c03d801b13c500c627282c1038e01142728030814b002c03280a389ca02ca03ec0e10dcd01762728005001601741da82c112610176005800509ca0b04291845b09aa00141d4803d89ca1f3410d803e8017144400588bb0009002e28d87f1000a000c00582f90f761e2c34186f302aa080419f811d155e1b4413a871108fe14dc52e812703e60a742a585350b9a009c3038625087a12ec19081a8804f0554416857b14c608c401282270a55002e288800a803719d453389cc8017002c395801b00061c44143807c8037006c00283bb058206ec4288290803709c403186d0801714440134005800a000c005801b00ba00f40528a1a807b00140518729001a002c27282c10f9600f4022405d800a028c39480e300ba2aba071c0050006002c13c811d0d9d035e50d8002814700140018a1b000a028c00585150fde00043e5801b014b0e841fa837f15a60cdc27140a3800a002c14586cf00c7047400140478532011a02ec22509b60a64001800500160474367828d0e1e056c406858b0b2220142cb880f0b4a09540de82c4808f056c10487fa807b000404e401b8036001400180b7070a1d1200dc0050006286c005851500ba2abc26d829909ca001450f80470f3a1bc4001802d05e61f5c3f78469040200f407187e90e52018c4c0801a80c716842d28845121613c44b5818e80bb002c2728005143e011c1fa879d0de2000c3eb87b70cfe1e2402e88e1023a1b3c13c851509c61fbc23b8201153615cc2ba890b0b3a222430e8439029228ac25b84bb05b60b5417d84a106b2028c052405d801613940028a1f008e0fd43ce86f10fae09cc28a84e30fde11dc1008b3d0df6127442c4047800a002c3e58001013a013a002c00b000a018c023851109ca0af2023c0050016000c06b850f008e10bc0958634808f011c05b805c80c70014005800301ae143c5048001007e018c26681eb0fcd02d600080b5007d001600280031212002a070c00114750016005850f0009035638f800d01d102d600680d4800b000c002800b01ae02d455780e113d22764100802d0256038c39140e181ee0e8c46989f0816b03f405a83a301c227c205ac0eb016903f607b83a31672042207bc9e901d7000450440d78a22002a05ac7390e4d01ee3ef812501ae1b32023c2cb0e7d0016023800b0006139403d8aaf000a071c01f80b50dc21c6c3ca879302aa08743cb83b1158903a627280450e3d038e0aa8309104102d628780050a2227a4155802d02ee08042bb8a5e800b144400280d713e10016288800481671c7401f87c4800b143c002803f141101ee28780b300f614444ec84e501c61bbc3ea87270fbe103405a81d70e86100c13c88d90e1a138c20f89a681c7038c15584e5038e080401689f10806138c23b8177022e049c09587d10ce61e0c0aa892b0ae615d448588451112187421e8a2b096e)))) (q (q (ReplayFast.packedGroup 6 0x5c28e818f0a1605ec0de83b90142065c0a2881b04b20ba44a78b1704b5005e0e08209015606ac17c818f04d2005c071887b026e22da071c2690a16063c2898ae30ff2019e59487d8802f0334286851d031e05ec0cb8077041202840a281850f1219fc3eb830f10f61fdc17487290266057c20680e30e1e17742f0810d1112183c21b8a03088211b425280670452005a134c0e902861fd2104c193019613ec10481bc8327065c0c98033033e091a104c51d0a16082212cc6ff0f9d082644a818f0c4219bc31541a9875a21ea0cbc89b032d015e1bb8057018d065e0d48197038300cc0cf807280c3018409741b7819204ba0d1c037076e0332095c1af000d0186030842881a706dc35b401f8ff2007c46d405d84ca11fc02e861a803f007c37a802101b61cb200fc50f0fe6269406d801f0e5a034c17f871281a72d5413281510f9e189448a857b15361aba00fc0db0e5a269417c82890e2604ac00f86ae80bb22244a9402180421abc02e87f90ef209fc5a040218fee2d0401080d30ef2220400f40d3968209fc3fc40b983be07aa02dc3e9041217a2007c15506762084112858b0b22165c29d8587101e24ac0e081c3087a02e400781a30012016c14b81a501a6095a0e4c04b0391095601a819f11f501960fe83551356242c30e8652803f007c3d082c111b60194128c2510da501963f981e105c201943e78b550de9094609288da83db26ac4d088f2822b14bc0f640c98192045211cc0c90601039e06480e6814b032405242338192201a004c0c90011088e064839884430324151412f819204ba0a7c0c9029d087e0648432843b0324567421b81920b3a10ac0c90aa5083e0648856841b032451b41a581920692105c0c9131508260648528840b03242d541fb819214d20fbc0c90a9507ce06485c283db03242a64049819201220f5c0c90549079e4a087ca83cb067c12541e384fe08f20b7ca4114460d5417e83030056208a02fc09102de078c53b40298af614fc01480bd0142017c48f824c83c702440b78091007a18c40b18287047905be347803d0df903ae04a83b9066903263dd87b709fe1efc00080c880cf019c0754017802e05ba071c4cf01c5009e22f8026800b145c00241e18842148a0eec4210a41076e210841c83b3108420d41bd877e06f20ebc5030379050e28f81bc81d314640de40058a02145400240e1877606f206dc4ff0a26144400240c98a261d9a040c51101d1019e3db87bb00ce01b628881bc80cf1edc3dd84210a2613fc0024027843e24ea012c75f10421bca00ac16113e90016002800d002a035a002c0050eea019c5724005837a1de43ba8ae5001a00540368025155e089426d8027000a0e8c457800700ee08cc2c5856702c9001620180050b5e1db42068ae509b60894119858b108a28940c740278f821a5a012c77515ca009c1e880070dfa050c01286dc804f032403687750ef2003400a822f037a1aec040802701b5032603680c90dfa038435d8081801a005434b80810eea204c57240c980da09dc18680c8804f001401340c980da19a41f78637019103ee07d8aa883ab2a144fa41d180660aea0e7c15909a907260558ad4837b06f43f041c78306001a02bc0ab00ad06f646d800112a1048e372860a80c70e8c0318a848207048c08141b9824612f20c7c123031d06d609184a68357048c41b41a9824608320b8c12302e1069e09185648343048c325419f82461ef20cec1230551015e091805683330ee406341138e622b5c3a140078246001a022c43f008900fe21f803e81db03b408940a98152044a0cac9bd0225063e245811283072b6408941819376044a0bfc43f13a105f6486811282f710fc4af417983d6044a0bbc9b9022505c60bf811282cb10bc089416182f2044a0aec4590225056622b811282a710fc2ab414d887e06020a3c451022504fe2168112827b10fc17b4137887e118a098c43f05e9049e0428a8c82472c4c32d4121806e045a08ec35b040612ea089c7eb0fd2144c0894045966a0a9c134804481d30034074411586aa0f6c06e840d07c6048c08a8801014a12e208bc3ab12ad03a628980e882271dc400084ff0fd904260ba8159057502d6289851101d10096572814d08fe205400680b509ca1dd418e8421002a009205ac47f11fe181c2bd80b502d21cc4112874b009e1de2012c47f03fa1a5c0a686610ec623fc303882d0b1215ec53180b5004a1dd450982270a5615bc3bb847f038226940ec823b02e1041e4c3838e81ff2b943ba40fd801a2dba075c15b10ee08dc16a82db0b160b3c59240db81b61bf205cc48303860ca421c40058842139403683b501d60bcc269876515ca1db45948771095a148c34b80050af620b407e80ff017211dc1ff84e281ff08c411c822501021d2c13c86ba81fb2b94594877109ca12b40a281550dba1cc40bc81e3033102e65728b290ee210341aa800d01722a1c24a84510e6205a40bc8a510db902e600684c7098a08d421b85fd0b3a02e41c740f98af6160207bc0af116103ae1d183a700d9036e24480da81d313fc00a406d80da1de2073c20303ea215a072c86b01ca1ddc4d284e5002a133448187310ee205f447840e58a221dda071c40d072503862018b3081af000406ac03d0d5d02ee1d1837e816b07f434f40b39032211440b8a831369029627784bf03aa) (q (ReplayFast.packedGroup 6 0x190c1b4836b105a222430788cd062228ac086808908fa08ca067c6830a261982056c02100022b7200fc02100022b74010800101ae007c0408776803f144c37983b90286007c3ec875100c6031c05680ce81af000405b80310222245413f86f3002e1d1a06ac2671229031e09b8a928127024c08440b183460422010c0b101aa008439687f9001a02d43fb40b182d61fda055c1a301260ee406380ab034e02c41648043033d01460a28108804300843fb80d70d5e1ff402880e481af02dc0bf80d70ef105fe3fe87f682d726943fc412190422aba084c6cf0da2144c27f86d300021aea081c04d08162c8411040bf8a0e12b4287818315c9026e01e86ac80d7096c30285bb0bfa167416b82e907220d8c0df81bd05fa108c265405f83261bba003c10300d6001c02f80d70136144c0cd82a080bf001c081806b0a16017a04dca950135001e05b8121017e07240cb8111000200843a382bb035204240034121816e048428984ff00a20442090c103012202dc0e68a2f0da2065c092811080a300040288748820f00044a44103847e041c120406b80d6040c0cd817f0eed040e081806b0a1605aa081c10302c601ac0e6819715ca12b40f0406b800204843fc8121000201aa090c4ff024107364a581cc80bf017c04d41cd80da072e1a5818380021fe20b1c163000d009e0c18026820f041c0134045808a009a081c103004d01fe03f80268393229401341bb837629620d3c1a7004d06860d08026836706cc01341c791be009a021c043004d07160e28026836306c401341c1851a009a0dcc211004d059e0dd8166835b073401341ab8396009a0afc15f004d058e0b180268353084c01341a5842e009a0d1c281004d066e13d8026833306ec147419789d2009a0c9c7ef0317062c3b9800115ed062e0c980b70315064e35480170e85062e3f786a9007a2b92091c123102d060e04a8243000d05b60b686aa801f11fc007416d89fe144c0b6417f8512009a0bdc1fd156505e623f88f482eb004c0c7416d8d5e000434b416b8ad208f20b2c0310e51053624e835506b60d4c2ce8819108a03040a681ad097e13bc0b684c509ae088c220820502022a420a6c49d06aa0d6c20684110429038e07187d6828b06e4013413b80022b92090c121004d01960a88064803f1d1c0bc813b08ba11843f8879f0286142c594801e827705e4160850b02862b943fc8b290f3e227c57387cc827317245124137945a2a12090c1210b9e00f42a386ac8243058c003411181ca1a5a080c40f020104360b5861682170864013404b8096033e35c81da8097012c0878ad48063033c0188718819f144c39540c38506009a060c40b1575028e08d812d03ed02363fa81950de501f603e8aae80df23ac4d5406980161d12027c3d302160762019c3b5039d009e387871101462bba00ec0af074a2b44098839b11f623c408b81e902222a22005c6f1167600740058b3d004e00cc3e5872904921aac3fa829305620a9c55780050fde1ca43fb806f13c100ce013801d167a002c35582490fea1ca40028729054e2abc15887f709b6067c14987f50fde00cc323863f105a166c4448acd0e1e089412b80cf009e266c367404f8506100c585403385260ac44f087f6804f0c3c00e8249058e08f200ec775001600f4355400b8de2005c3ba80010fee007400587ee803b285c08686f1167a015c1c4813d02fe1c3c00b8775009e2abc00e836300021fdc15d803303fe11fc09080270e5221ec44a810900d2090403b80c106160b44494404f802e1dd400087f71676013a013c47f02b62b3430385890386181429e85fd00b21e2411280270c4e023404584dd034a0b741968374803b005c3ba80010fee1c3c3e58b3b009e21ec557813710da068c00e8077004e030a09bc0170eea00043fb82bb0066066c0b284ad026d04863ce84ad026e11fc53d8338821b1bc443d80170eea00043fb81d102ea130c15d41078512275a071c0af038d0146028801f0f41014602880af11f6041c47840518dea01443e780e304960934083c1e90219038e31080a10662116c3f980ed01c60904048825081c71f6c1b1817b04021e34343814502c61c4c336847f01c617f43008497093e167430e84bb11b613dc1a9810680a3213404a83b901d60334183838109c21fe201dc0ab12aa00043fb803b0f9e02540cc403b92aa00043fb8b1b02d202ac1258051021a1e840e4803b075a01dc31087db05c6060a086c1690dea0b041e080ed0662032c0a6845b00461fcc100810d0e2622ac0f088da821b19b40a8818a81c711fc21b888b06e1030e3948031800200c4396405786ae015c3eb84ff0fb1015e00b876d00021f6a01bc2af049d009e1128966802f005c0138791031e00dc0908461106a0f0409e82e4804f005c3ce8057004e024c0d14027830a065c1878729002e1e7409087d70f960d8c43d813902be009c38787ef159a17f459f82b1054e1fdc07e8aae80af06140cb830f0e52005c3ce81210fae051436780c3155e015c3e5808b119a164c29e8aed04d1015e0c28197061e1ca411280170f3a015c03b887b0272057c013870f12ce1fba02bc0170f3a0edc02b8377055a01ca061c87b054e065c09d825f04da1fd200bc017015e064c44a81a90195005e17c818f041202ac0d580170186038c43d88b7026e145c3fa40e38412) (ReplayFast.packedGroup 6 0x169430e8585130205e40bd81c302360d4c0ef800912561b942ba4027800601fc0838095004e05b204ac00300fe041c036809501430494041409582e605bc2718477003e05bc041808d0d562384100809312b60e0c30e886d129a1e7203fc0c500da020c092806d00060254046808302e605940aa800d003e1e2433f807f09c603540af8a7101b22abc11288210b222014416880f0b4a0a540518a05041901fe33f8789040205940aa847700fe256c1e285a50c3a04b452e84b703be046c05181eb041a2044410408d803e02343f74095803e1d1201dc7f1017e1fd2001c00f000500961da8852801f02dc04d40038de61ab4050877700060314041874700761fd405f87f1001e1e7c13285ff0c35003e04a80b50481000e041872b02aa1ab43c586830fea02fc3f88125000611fc007895b0b4a18740968a5d02f6046c05c40038fea02fc3f88201077205540498003004a164429d8b49032102d61db80b481431bcc3a38777020e020c0508165018a026c3fa803b017e1fc45aa879f0782049404880b5048102863a38777020e020c006815501361a0c3c587f5017e1fc410080bb005e00942c58591100a167429d880f0b4a062452e812d052a046c0b4829303ee091c10680a10022102427a40bb8fea02fc3f8878b0d0605540068099003a02ec12487d9014205a443785730aea16742c6888902ae13d411884370c72037e20482388107020c46d87f480db01b43ba40d9827206ca067c0d701de033c06f40cd83720b2201fc0d9007d02f6160819f00b204ba037c35500dd02ee09c824a816b03340b38a89028a2952056c2671629006e0588043033a006a02ac51300a900fe07981c504c5008609c8021007e097a027c04f04c1008609c802080db1ddc02ac05502fd0196112802d02aa08d42c585930ac616ec05e88f3071603f2031c3a314f20dfc03b82d1123101564d28055020e2b9405f806d01c20be40328b290eda0e8c031810880cb039405680650dba0054398406581c201b4088800700ca2b92056c11100da03845728355000e11fc02a8107017e0e8c0ca86dd015a00b44d782d1016a02ea070c055020e1d9401989a515ca015408383b5000e21fc070406380aa041c572887f0eca2ca43b680c700c6043c0e9815283070e74087815280ab1ddc02a817f81b61c6202ac31b15e22b94003805501c3004c36e40558e6203840bf8ae50ea20152070c17f01c2060c43f86dc83072674003801315c905fe578876515ca1274003847f096a0d5418e410993e61352077c0ef021103ce079810882e707040844043808604220b7c403021105ae13e810881230244084415f880a042206cc0d90211056627281dc82a713940ed414d89ca12aa010c4fd0041051615c802082730adc01041378a0a0082099c4cd0299048e2668138821b00d417240f7899a043201cc0170071007607b801c81d703ac56e40c5800e031208bc0bf0315041e075876a81eb11fc582826481d7041c3e5400f8402003a062c22f018a1fd206bc0f5021103561f98108819f0fc408440c9835e17e204dc09b0eed02b60fc81bb0ee5017e05f805e812f025c084404b809621740568167000d02b611e804b8de2012c36e8001004213fc379409f8a160082046c5010041020e0eb8020809709fc37940238a16007200fc4ff004100760108001017e00745708772803b0084000801d0a26039200ec02103960074011804b003e1bcc5aa80ed0f3d007e02580ed003e0232025c04b0062056c23f849d0246004c4f3883b02d21bcc0f7879f08c224ea011c02100021ddc3c58683039600740258031001a020c4ca849d015a1354230879f00ce0d5416b84b508ee11e423e809f00460c0c31985b30b6a04cc4228809111203041228a030465027e1b681b9002e18cc0af81c702a605cc0d581b50346027a056c3c1075a019a046c7d9075a0652041c08306621d1c0e58021003a012c01886830f161bcc3cf856b0b6a0b5c1aa82fd05ce18fc30d85f300021ddc006808d11c6019a046c355060600ac00080b703422abc0b78a41144606da041c02100021ddc04180cf155d020e010801d03961bcc0008777009600c400680bf016e136c112808313e61d1c0468363161902363ec8255022d020e3c58683001a00040ac879f0ad60d5416b85b50be6186c31f830302de2904511802b036d012e00080b70222050c041800708fe1f641d6804b0f3e0d545aa808d0157127425a404b8096001a041c007003e012e44080ed00261bca00fc38900ce265200ec021000202dc00f80ad003a00c4088804b0285019e033879e809702fc05b80010222245413f87f1000e07f406a8aaf09b611fc0758033153a28743ec829311f61d1a00ec0ad003a012c17c83b9079d012e0408021003a0be405683b9003e061400087770286012c05b810901562abc0418389073600443a34083817e1fc43c5868302aa0be400683b90fb2032404188cc8157007400f8021000202043bb8143017e1fc405580cf83421d1a064c58b0b26164442285f70c2a0322055c35502aa11fc5828178803b02b40108001003a02aa05ac13f09cd02ae01987b4803b00840008ae5093a008400080cf001a007405a8776803b007c0c28155001a02b401085130f161d1c00e81430fb2004c2068045155e02ac26d8225021229fc09c86470c7e))) (q (ReplayFast.packedGroup 6 0x53200ac15902160b240cf82af0086033a009c16f001202c404980d7014e024c0b7809c8023000400b4007822612b40ac4005809e080c08e802b10961892000c00300020014572804f0022047c0028003000201b428980370012001400380310022022c027836d002a0554001800100da1ab40d08aaf119a162c2c9853d1202000c00481a1155e136c3cf80b301d90046027836d002a000c0048005000e00c40aa800d000201b428986830f1600440438a0705ba004c11282350b16164c2c888450a7a203c0284013809e00441b68015001200140038031140e0b7c16e80870006000403680370a261e2c3418155155e2cd40b480130052135c23c8a2b00a6181c264889c805307cc31c89650232039a009c037009e0db400a8009000a001c0188011010e000c000806d0a261a0c0aa800d09b20f6451483170bb218fc01480fb0205004602b800300120db4000806d000a00dc28986ad03422abc26d804f002a001c01881550022004c12d80b30bf90046001800100da001401b85130d5a0f0400880cb006a0792008c04f00062b9c00840578012000c1b6800100da001401b85130d5a068455786830162013c0038031001a00540b880ed034a004c164856b0c7e290451180bc80a329045118129145228ac1074037800a000c000806d0a261d1a002c04f000a047c001800100da1fd43d68005009e0db400a80090006000403687f500a202dc0b28a39050a00da028c07503c500de027836d002a001405b8003001200340aa81e7140e0c5c16e855d0c7e04a451c8aaf044a291452082350b26164429e880f145228ac1054005801203140b280370116013c1f0836d002a238435587890fea000c000806d0e8a0684557800509b623343f7858b0b2616442ce8a730a7a203c10688fd0b5a02cc3558003009e038c1768206806f1aac001836d000201b402780150012031447081650fea030c33f87890e8a068428b8aaf0fde089402883d907be00dc2c6888906e500de006804f000615d431f8a41144600dc1648293033e01640784037801207bc0d3803710dd0146027836d002a1aac001800100da1d1400480c502ca0684557822509b6003447080570b1a222402840578fea1aac0048003000201b40d08aaf018a0594006804f0c7e288c28b87ef148217cc33f8061017a10344964053800610dc300861d0bfa00344228627044e08a41198499020900fe058803f034d01460a08234809f000c1348026808300240284027800201b2010c9610033060c1cb4015800600040368021001201a40038165002a036c4ca401580d2000c02f8001002a012c3e686ad023e002400381650d5a000c3c58683093a01b4058804105ae0d5425a847d08f21d1c094804f001a000c11280271446290400c4041801202c400381650e8e0104027caaf01320332020c79f010e000c3c58683093a003426d8225008218fc32180270aa2183c16e836f04a60c5c0a5814e8083000c26d8a7f0ea21f62013c6470c7e20b44048889043e10d200cc0c1041d005e07587ca802b000c000806d0042000c000806d002e0024062816500d202043a340138f6a1e72004c003001205d4013400980060004036801902860104004801900060004036804f0046004c0ca8513074600543a3401380060004036801300820064004804f00a6009c23f875b00ae18641d185130ace02b409a405780a62ca403381af0c55013e001804100120064000806d002603ac027805381921e7a027c003004e0064000806d06aa013c2898994809f009c23f80ab00050106001800100da00640a181650026013c020879e809f0064025c00300020152020c02700060d5459b8994807b230c43080dc80270064001800100da050c00180190026000403680230a26047c356401380260734001800100da004c07487f48033000c013817500d1004e001800100da009c00c803d00460104004801302ee144c0698047830218ca020c003000201b40b588870c66000c000812b00d900f60138003000201b400c81750079006617c818f02ca056c0068003004e11fc59b849d086e08ec1ad83530bfa07c42ce8819108a1c5c00c82cd0182087402082eb081a29fc05284c5020101062d685b1040a07ec26b8411144900f60b58040806f05a401b4027804e04ec00140278006000407f87ad0075003e0b181968007003c00140218de2007e28986f2803b144c3a2400f826e027c3fa400380da02840018185003e000c0c2800f022e01a2007c09b003a000c0c2806900da020c007809111020084083879f00e20902010c003012e014a00ec06d001e000c0c2808302ca00f40ad8069003a008407a88350d350086440805d0f3d007600780210332000c0c2808302ca01a4036803d020e1ab41168747003a04e40be8073027a1e7c23083c1021900860018083001e0594036803d0d5a01f40c28069095a1d1c00e8139004205f2007c00f0006061400fc01f00d100860278020801f003c04187770d5a000c01381250fea024c02940278e8e000c3568057020e03143fa8031022e1e2c34180830152009c440879e804f0d8c16b835505d201ac17885df0a8601ec06f400980961bc2001c0090006007c37840098012011c036400980da02840018009045e007c06886aa801301b4050806d004e000c0418165011a05440fc847f12b6) (q (ReplayFast.packedGroup 5 0x9c0048044800b063c00687f5000a004435540058006002401387ad093a013c33f800b001e05940aa800503422abc26d8225000e1f5c2068a7f0246191c31f8643105a22243078237062228ac07b808908fa086a008c04f023e0012005c00b0022012c02f804f00061bcc41a813100ce0e8c0108a990031004600180270016006c00f400d8e8e012c3a2400780060e94057818715a100160018027000a1e24289878a800b0024058804f0006001c002801d002200540b7800f00260594112800d0a2619fc00588e10046235421b825d0bfa181c0fa82031032211441680f71446049c5318114804700142898b3c803b007400240158a261eb2009c2c1155e015451c4005809e002400187470d061fd401d800f0062003400a80230de605540028035000a00243a380010f9a003c3fa80310076003400a80230de6055400184770056004c3cf802f09b60894059858b0bfa08d421d807700490016004874700021f3400787f50062001c01d800d002a008c37981550006013c34180b100661e7c01683550056001403781ef03ea00a401784db044a00dc1d180630692008423582e711e604642d985bd0b6a0b242cb8845105a22241498a63029201340244037809e000c3ec803d01ba0a4c2fd80f9049100ae027803b06aa001c3a387f5001200043e6800f0062003400a80230de600b40aa80030d0611dc23e8479002600bc26d822500561f641d1806300420b9c0f684b116b6218a015c04f06aa0034001840d01ba218c2fd84b11095004e0588099002606cc1a440238006013c00087cd008220d400d802f0f3e019c24e84db06aa2c9c063401580121d1c00787f5006200ec341804f0006005401186f302aa00ac01ac4370bfa180430e813311ad00ae004874700021f3400787f5006200ec00a80230de605541eb8007009e02dc05880330f3e00b41aa806f03de00a4017822500c6011a014c0990591008e0068003009e00043e68041106a00bc3cf84db06aa006c24e8067011e2a1a00dc835017e00a200ac3d700121d1c000800f0fea00c40038003009e00ec05b8477065611e402d84d908160f2400a86f3002600bc1128123044a05540068003009e1a0c00087cd00661e7c016835500c61f64032811900f2021400d89ab031a07d410184b116b20294115863e8037000c07e8572802702640094015800600043e68041005e0894091815d02c20752009c0b1003600fc31981b10359001e003816d00260042003c6ad000e0024058804f00060684015802301260052015c0010f99001e34980070002004c39d40078d26008c160804f000e000a014c16102ba00e44638147027e) (ReplayFast.packedGroup 1 0x8017000a012c0068003004e063c0058009001e059401d8003030a001c557812109b602cc2c540078006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296123 : (runProg 6 (evenMask 217) (s2296123,get4 s2296123 0) p2296123).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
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
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h30 h44 h50 h52 h58 h62 h64 h66 h73 h92 h113 h128 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u60 := (R (R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2296123 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1200,Z2373,Z3778⟩,⟨Z452,Z1540,Z2769,(R Z3934 u60 60)⟩,⟨(R u7 Z722 7),(R (R Z1843 u44 44) u52 52),(R u128 Z3292 128),Z4005⟩,⟨Z966,(R Z2165 u105 105),Z3524,Z4087⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1227,Z2435,Z3830⟩,⟨Z493,Z1569,Z2815,Z3951⟩,⟨(R u16 Z772 16),(R u37 Z1906 37),(R u128 Z3311 128),Z4026⟩,⟨Z1023,Z2250,Z3614,Z4113⟩⟩,⟨⟨(R Z269 u5 5),(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R Z2615 u49 49) u52 52),Z3883⟩,⟨Z576,Z1606,(R u57 Z2921 57),Z3969⟩,⟨(R u113 (R u65 Z853 65) 113),(R u37 (R u7 Z1971 7) 37),Z3352,(R Z4045 u27 27)⟩,⟨(R Z1098 u30 30),Z2269,Z3663,Z4131⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R Z1496 u89 89) u125 125),Z2693,Z3909⟩,⟨Z652,Z1749,(R u128 Z3200 128),Z3987⟩,⟨Z892,Z2061,Z3436,Z4064⟩,⟨(R u71 Z1163 71),Z2342,Z3721,(R Z4150 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1210,Z2383,Z3784⟩,⟨Z457,Z1544,Z2788,Z3938⟩,⟨(R u71 Z745 71),Z1865,(R u128 Z3296 128),Z4010⟩,⟨(R (R Z992 u28 28) u52 52),Z2170,Z3534,(R Z4097 u60 60)⟩⟩,⟨⟨Z158,(R u57 Z1245 57),(R (R Z2456 u44 44) u64 64),Z3835⟩,⟨Z515,Z1581,Z2855,Z3956⟩,⟨(R u16 Z776 16),(R u37 Z1912 37),Z3318,(R Z4031 u60 60)⟩,⟨(R Z1044 u5 5),Z2257,Z3619,Z4117⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R (R Z1389 u89 89) u92 92) u123 123),(R u113 Z2623 113),Z3895⟩,⟨(R Z596 u92 92),(R (R Z1653 u80 80) u92 92),(R u57 Z2928 57),Z3973⟩,⟨(R u50 Z868 50),(R u101 (R u71 Z1997 71) 101),Z3382,(R Z4049 u27 27)⟩,⟨Z1123,(R u37 Z2281 37),Z3677,Z4136⟩⟩,⟨⟨(R u71 Z370 71),Z1528,(R Z2699 u114 114),Z3920⟩,⟨(R u16 Z665 16),Z1773,Z3227,Z3991⟩,⟨Z917,(R u57 Z2076 57),Z3445,Z4069⟩,⟨(R u71 Z1172 71),(R Z2354 u62 62),Z3742,(R Z4159 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1219,Z2392,Z3791⟩,⟨Z478,Z1550,Z2799,Z3942⟩,⟨(R u71 Z751 71),Z1870,(R u128 Z3302 128),(R Z4015 u62 62)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z2194 u44 44),Z3568,Z4104⟩⟩,⟨⟨Z163,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u121 (R u113 Z2532 113) 121),Z3854⟩,⟨Z538,Z1586,Z2863,Z3960⟩,⟨(R u16 Z780 16),(R u101 Z1932 101),Z3324,(R Z4035 u27 27)⟩,⟨Z1054,Z2261,Z3651,Z4123⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1393 u89 89) u123 123),(R Z2645 u123 123),Z3899⟩,⟨Z609,Z1712,(R u57 Z3013 57),(R Z3978 u62 62)⟩,⟨(R u50 Z877 50),Z2022,Z3388,Z4054⟩,⟨Z1128,(R u101 Z2311 101),Z3708,Z4140⟩⟩,⟨⟨(R u1 Z395 1),Z1532,(R u101 Z2736 101),Z3924⟩,⟨(R Z701 u80 80),Z1799,(R Z3233 u64 64),(R Z3996 u60 60)⟩,⟨(R Z943 u27 27),Z2126,Z3506,Z4074⟩,⟨Z1186,Z2362,Z3758,(R Z4163 u62 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1223,Z2404,Z3826⟩,⟨(R (R Z487 u66 66) u73 73),Z1557,Z2808,Z3946⟩,⟨(R u16 Z765 16),(R u101 Z1895 101),(R u128 Z3306 128),Z4019⟩,⟨(R Z1018 u92 92),(R Z2218 u105 105),Z3591,Z4109⟩⟩,⟨⟨(R Z189 u66 66),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3875⟩,⟨(R u16 Z547 16),Z1597,(R (R Z2884 u52 52) u64 64),Z3964⟩,⟨(R u65 Z840 65),(R u101 Z1938 101),Z3333,(R Z4040 u27 27)⟩,⟨(R Z1072 u69 69),Z2265,Z3656,(R Z4127 u60 60)⟩⟩,⟨⟨Z334,(R Z1472 u30 30),Z2682,(R Z3905 u27 27)⟩,⟨Z628,Z1727,(R u57 Z3117 57),(R Z3982 u27 27)⟩,⟨Z881,Z2030,Z3425,Z4060⟩,⟨(R u7 Z1141 7),Z2330,Z3715,(R Z4145 u62 62)⟩⟩,⟨⟨Z443,Z1536,(R u50 Z2754 50),Z3930⟩,⟨(R u16 (R u7 Z710 7) 16),Z1818,(R u128 Z3246 128),(R Z4000 u27 27)⟩,⟨Z952,(R (R Z2141 u44 44) u58 58),Z3512,Z4078⟩,⟨Z1193,Z2369,Z3763,(R Z4167 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1201,Z2374,Z3780⟩,⟨Z453,Z1541,(R u50 Z2772 50),(R Z3935 u62 62)⟩,⟨(R u7 Z723 7),(R (R Z1844 u44 44) u52 52),(R u128 Z3293 128),Z4006⟩,⟨Z969,(R (R Z2166 u105 105) u122 122),Z3528,Z4089⟩⟩,⟨⟨Z141,Z1232,Z2437,Z3831⟩,⟨Z497,(R Z1574 u27 27),Z2817,Z3952⟩,⟨(R u16 Z773 16),(R u37 Z1908 37),(R u128 Z3314 128),Z4027⟩,⟨Z1025,Z2252,Z3615,Z4114⟩⟩,⟨⟨Z287,(R (R Z1339 u89 89) u122 122),(R (R Z2616 u49 49) u52 52),Z3884⟩,⟨Z581,(R u16 Z1614 16),(R u57 Z2922 57),Z3970⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 (R u7 Z1973 7) 37),Z3353,(R Z4046 u27 27)⟩,⟨(R Z1102 u30 30),Z2270,Z3665,Z4132⟩⟩,⟨⟨(R u71 Z363 71),(R Z1497 u125 125),(R Z2694 u114 114),Z3910⟩,⟨(R u16 Z654 16),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z3209 u122 122) u125 125),Z3988⟩,⟨Z895,(R u57 Z2067 57),Z3437,Z4065⟩,⟨(R u71 Z1165 71),Z2344,Z3722,(R Z4151 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1212,Z2385,Z3786⟩,⟨Z459,Z1545,Z2793,Z3939⟩,⟨(R u71 Z746 71),Z1866,(R u128 Z3297 128),Z4012⟩,⟨(R Z993 u52 52),Z2185,Z3563,(R Z4099 u62 62)⟩⟩,⟨⟨Z160,(R u57 Z1253 57),(R u128 Z2464 128),Z3837⟩,⟨Z525,Z1582,Z2856,(R Z3957 u60 60)⟩,⟨(R u16 Z777 16),(R u37 Z1913 37),Z3319,(R Z4032 u62 62)⟩,⟨(R Z1046 u5 5),Z2258,Z3620,Z4118⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1390 u89 89) u92 92) u123 123),(R u113 Z2624 113),Z3896⟩,⟨(R (R Z597 u80 80) u92 92),(R u37 (R u1 Z1666 1) 37),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3975⟩,⟨(R u50 Z873 50),(R u101 (R u71 Z1999 71) 101),Z3384,Z4050⟩,⟨Z1124,(R u37 Z2291 37),Z3689,(R Z4137 u60 60)⟩⟩,⟨⟨(R Z386 u80 80),Z1529,Z2700,Z3921⟩,⟨(R u16 Z667 16),Z1787,Z3229,Z3992⟩,⟨Z921,(R u57 Z2080 57),Z3446,Z4070⟩,⟨(R u71 Z1174 71),Z2358,Z3746,(R Z4160 u62 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1220,Z2394,Z3792⟩,⟨Z479,Z1553,(R Z2802 u114 114),(R Z3943 u27 27)⟩,⟨(R u16 Z761 16),(R u37 (R Z1888 u5 5) 37),(R u128 Z3303 128),Z4016⟩,⟨Z999,(R Z2195 u44 44),Z3569,Z4105⟩⟩,⟨⟨Z184,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u50 Z2560 50),Z3861⟩,⟨(R Z540 u73 73),Z1590,Z2869,Z3961⟩,⟨Z811,(R u101 Z1934 101),Z3327,(R Z4036 u27 27)⟩,⟨Z1058,Z2262,Z3652,Z4124⟩⟩,⟨⟨(R u71 Z331 71),Z1447,Z2678,Z3900⟩,⟨Z615,Z1723,(R u128 Z3095 128),Z3979⟩,⟨Z878,Z2025,Z3390,Z4056⟩,⟨(R u7 Z1132 7),(R u101 Z2317 101),Z3710,Z4142⟩⟩,⟨⟨(R u1 Z398 1),Z1533,(R u101 Z2742 101),Z3925⟩,⟨(R Z702 u80 80),(R Z1813 u97 97),(R Z3234 u64 64),(R Z3997 u62 62)⟩,⟨Z944,Z2135,Z3508,Z4075⟩,⟨Z1187,Z2365,Z3759,Z4164⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1224,Z2430,Z3827⟩,⟨(R (R Z488 u66 66) u73 73),Z1562,Z2810,Z3948⟩,⟨(R u16 Z768 16),(R u101 Z1896 101),(R u128 Z3307 128),Z4022⟩,⟨(R Z1020 u92 92),(R (R Z2219 u105 105) u123 123),Z3596,Z4110⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1335 u89 89) u92 92),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3880⟩,⟨(R u16 Z551 16),Z1598,(R (R Z2885 u52 52) u64 64),Z3965⟩,⟨(R u65 Z843 65),(R u101 Z1941 101),Z3335,(R Z4041 u27 27)⟩,⟨Z1076,Z2266,Z3658,(R Z4128 u62 62)⟩⟩,⟨⟨(R u7 Z335 7),Z1473,Z2690,(R Z3906 u27 27)⟩,⟨Z635,(R u50 Z1728 50),(R u57 Z3118 57),Z3983⟩,⟨(R u50 Z882 50),Z2031,Z3427,Z4061⟩,⟨(R u7 Z1146 7),Z2333,Z3716,Z4146⟩⟩,⟨⟨Z444,Z1537,(R u50 Z2760 50),Z3931⟩,⟨(R u16 (R u7 Z713 7) 16),Z1819,(R u128 Z3247 128),Z4001⟩,⟨Z954,(R Z2142 u58 58),Z3515,Z4079⟩,⟨Z1194,Z2370,Z3764,Z1194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1202,Z2375,Z3782⟩,⟨Z454,Z1542,Z2781,(R Z3936 u62 62)⟩,⟨(R u7 Z725 7),Z1854,(R u128 Z3294 128),Z4008⟩,⟨Z970,(R (R Z2167 u105 105) u122 122),Z3530,Z4093⟩⟩,⟨⟨Z155,(R u57 Z1242 57),(R u16 Z2439 16),Z3832⟩,⟨Z500,(R Z1579 u27 27),Z2824,Z3953⟩,⟨(R u16 Z774 16),(R u37 Z1909 37),(R u128 Z3315 128),Z4029⟩,⟨Z1032,Z2253,Z3616,Z4115⟩⟩,⟨⟨Z288,Z1384,(R (R Z2618 u49 49) u52 52),Z3885⟩,⟨(R (R Z593 u80 80) u92 92),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z2924 57),Z3971⟩,⟨Z864,(R u37 (R u7 Z1974 7) 37),Z3359,(R (R Z4047 u27 27) u60 60)⟩,⟨Z1105,Z2276,Z3666,Z4133⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1498 u89 89) u125 125),(R Z2695 u114 114),Z3916⟩,⟨(R u16 Z656 16),(R (R (R Z1763 u66 66) u97 97) u114 114),Z3211,Z3989⟩,⟨Z901,(R u57 Z2070 57),Z3439,Z4067⟩,⟨(R u71 Z1167 71),Z2347,Z3724,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1213,Z2388,Z3787⟩,⟨Z460,Z1546,Z2794,Z3940⟩,⟨(R u71 Z748 71),Z1868,(R u128 Z3299 128),Z4013⟩,⟨(R (R Z994 u28 28) u52 52),(R Z2191 u44 44),Z3564,Z4101⟩⟩,⟨⟨Z161,(R u57 Z1254 57),(R u121 (R u113 Z2525 113) 121),Z3840⟩,⟨Z526,Z1584,Z2859,(R Z3958 u62 62)⟩,⟨(R u16 Z778 16),(R u37 Z1914 37),Z3321,Z4033⟩,⟨(R Z1049 u5 5),Z2259,Z3644,Z4119⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2630,Z3897⟩,⟨(R (R Z598 u80 80) u92 92),(R u37 (R u1 Z1672 1) 37),(R u57 Z3010 57),Z3976⟩,⟨Z875,(R u101 (R u71 Z2000 71) 101),Z3385,Z4051⟩,⟨Z1126,Z2299,Z3696,(R Z4138 u62 62)⟩⟩,⟨⟨(R u1 Z389 1),Z1530,(R u37 Z2703 37),Z3922⟩,⟨Z685,Z1788,Z3231,Z3994⟩,⟨Z924,Z2117,Z3469,Z4071⟩,⟨(R u71 Z1175 71),Z2359,Z3756,Z4161⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1221,Z2395,Z3801⟩,⟨Z482,Z1555,Z2806,Z3944⟩,⟨(R u16 Z762 16),(R u101 Z1889 101),(R u128 Z3304 128),(R Z4017 u27 27)⟩,⟨Z1006,Z2205,Z3570,Z4106⟩⟩,⟨⟨Z185,(R (R Z1312 u28 28) u58 58),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3866⟩,⟨(R Z541 u73 73),Z1591,(R (R Z2880 u52 52) u64 64),Z3962⟩,⟨(R u1 Z814 1),(R u101 Z1936 101),Z3328,(R Z4038 u27 27)⟩,⟨Z1060,Z2263,Z3653,Z4125⟩⟩,⟨⟨(R u71 Z332 71),(R Z1469 u30 30),Z2680,Z3901⟩,⟨(R Z620 u5 5),(R u50 Z1724 50),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3980⟩,⟨(R u50 Z879 50),Z2028,Z3412,Z4057⟩,⟨(R u7 Z1137 7),(R (R Z2325 u105 105) u125 125),Z3712,Z4143⟩⟩,⟨⟨(R u1 Z401 1),Z1534,(R u113 (R u101 Z2745 101) 113),Z3926⟩,⟨(R Z704 u80 80),(R Z1814 u97 97),(R Z3235 u64 64),Z3998⟩,⟨Z945,(R (R Z2138 u44 44) u58 58),Z3509,(R Z4076 u60 60)⟩,⟨Z1189,Z2367,Z3760,(R (R Z4165 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1225,Z2432,Z3828⟩,⟨(R (R Z490 u66 66) u73 73),Z1563,Z2811,Z3949⟩,⟨(R u16 Z770 16),(R u101 Z1901 101),(R u128 Z3308 128),Z4024⟩,⟨(R Z1021 u92 92),(R (R Z2220 u105 105) u123 123),Z3610,(R Z4111 u60 60)⟩⟩,⟨⟨Z261,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3881⟩,⟨(R (R Z570 u28 28) u44 44),Z1603,(R u128 Z2894 128),Z3966⟩,⟨(R u113 (R u65 Z847 65) 113),Z1958,Z3337,(R Z4042 u27 27)⟩,⟨Z1080,Z2267,Z3660,(R Z4129 u62 62)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z1494 u89 89),Z2691,Z3907⟩,⟨(R (R Z647 u69 69) u73 73),(R u50 Z1729 50),(R u57 Z3124 57),Z3984⟩,⟨(R u50 Z884 50),Z2033,Z3433,(R Z4062 u60 60)⟩,⟨(R u7 Z1148 7),Z2336,Z3718,Z4148⟩⟩,⟨⟨Z446,Z1538,(R u50 Z2765 50),Z3932⟩,⟨(R u16 (R u7 Z714 7) 16),(R (R Z1839 u44 44) u52 52),(R (R Z3263 u123 123) u125 125),Z4002⟩,⟨Z958,(R (R Z2143 u44 44) u58 58),Z3519,Z4082⟩,⟨Z1195,Z2371,Z3775,Z1195⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1209,Z2382,Z3783⟩,⟨Z456,Z1543,Z2783,Z3937⟩,⟨(R u71 Z742 71),Z1860,(R u128 Z3295 128),Z4009⟩,⟨Z973,(R (R Z2168 u105 105) u122 122),Z3531,Z4095⟩⟩,⟨⟨Z157,(R u57 Z1244 57),(R u16 Z2444 16),Z3833⟩,⟨(R Z514 u27 27),Z1580,Z2850,Z3955⟩,⟨(R u16 Z775 16),(R u37 Z1910 37),Z3317,Z4030⟩,⟨Z1041,Z2255,Z3617,Z4116⟩⟩,⟨⟨Z293,(R (R Z1388 u89 89) u92 92),(R Z2619 u52 52),Z3886⟩,⟨(R (R Z595 u80 80) u92 92),(R u128 Z1636 128),(R u57 Z2925 57),Z3972⟩,⟨Z866,(R u101 (R u71 Z1988 71) 101),Z3372,(R (R Z4048 u27 27) u62 62)⟩,⟨Z1115,(R u37 Z2278 37),Z3670,Z4135⟩⟩,⟨⟨(R u71 Z367 71),Z1527,(R Z2696 u114 114),Z3918⟩,⟨(R u16 Z663 16),Z1765,Z3226,Z3990⟩,⟨(R (R Z913 u66 66) u114 114),(R u57 Z2074 57),Z3443,Z4068⟩,⟨(R u71 Z1171 71),(R Z2353 u62 62),Z3733,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1215,Z2389,Z3789⟩,⟨Z462,Z1548,Z2795,Z3941⟩,⟨(R u71 Z749 71),Z1869,(R u128 Z3301 128),(R Z4014 u60 60)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z2193 u44 44),Z3566,Z4103⟩⟩,⟨⟨Z162,Z1288,(R u121 (R u113 Z2529 113) 121),Z3841⟩,⟨Z529,Z1585,Z2862,Z3959⟩,⟨(R u16 Z779 16),Z1931,Z3322,(R Z4034 u27 27)⟩,⟨Z1051,Z2260,Z3645,Z4122⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1392 u92 92) u123 123),(R u113 Z2636 113),Z3898⟩,⟨Z599,(R u37 (R u1 Z1677 1) 37),(R u57 Z3011 57),(R Z3977 u60 60)⟩,⟨Z876,Z2011,Z3386,Z4053⟩,⟨Z1127,(R u101 Z2304 101),Z3707,Z4139⟩⟩,⟨⟨(R u1 Z392 1),Z1531,(R Z2722 u49 49),Z3923⟩,⟨(R Z699 u80 80),Z1791,(R Z3232 u64 64),Z3995⟩,⟨(R Z938 u27 27),Z2122,Z3500,Z4072⟩,⟨Z1182,Z2361,Z3757,(R Z4162 u60 60)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1222,Z2401,Z3823⟩,⟨Z485,Z1556,Z2807,Z3945⟩,⟨(R u16 Z764 16),(R u101 Z1891 101),(R u128 Z3305 128),Z4018⟩,⟨(R Z1017 u92 92),(R (R Z2217 u105 105) u123 123),Z3589,Z4107⟩⟩,⟨⟨Z187,(R (R Z1313 u30 30) u58 58),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3868⟩,⟨Z546,Z1592,(R (R Z2881 u52 52) u64 64),(R Z3963 u27 27)⟩,⟨(R u1 Z817 1),(R u101 Z1937 101),Z3331,(R Z4039 u27 27)⟩,⟨Z1067,Z2264,Z3654,(R Z4126 u60 60)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1470 u30 30),Z2681,Z3902⟩,⟨(R Z621 u5 5),(R u50 Z1726 50),(R u57 Z3116 57),Z3981⟩,⟨(R u50 Z880 50),Z2029,Z3424,Z4058⟩,⟨(R u7 Z1139 7),Z2329,Z3713,(R Z4144 u60 60)⟩⟩,⟨⟨Z440,Z1535,Z2753,Z3929⟩,⟨(R u16 (R u7 Z707 7) 16),(R Z1817 u97 97),(R Z3236 u64 64),Z3999⟩,⟨Z948,(R (R Z2140 u44 44) u58 58),Z3510,(R Z4077 u62 62)⟩,⟨Z1191,Z2368,Z3762,(R Z4166 u60 60)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1226,Z2433,Z3829⟩,⟨(R (R Z491 u66 66) u73 73),Z1568,Z2813,Z3950⟩,⟨(R u16 Z771 16),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u128 Z3309 128),Z4025⟩,⟨(R Z1022 u92 92),(R (R Z2222 u105 105) u123 123),Z3613,(R Z4112 u62 62)⟩⟩,⟨⟨Z264,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2594,Z3882⟩,⟨Z574,Z1604,(R u57 Z2919 57),Z3968⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1962 7) 37),Z3339,(R Z4043 u27 27)⟩,⟨(R Z1097 u30 30),Z2268,Z3661,Z4130⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z1495 u89 89) u125 125),Z2692,Z3908⟩,⟨(R (R Z651 u69 69) u73 73),(R u50 Z1732 50),(R u128 Z3198 128),Z3985⟩,⟨Z891,Z2056,Z3434,(R Z4063 u62 62)⟩,⟨(R u7 Z1149 7),Z2340,Z3719,Z4149⟩⟩,⟨⟨Z450,Z1539,(R u50 Z2766 50),(R Z3933 u60 60)⟩,⟨(R u7 Z720 7),(R (R Z1842 u44 44) u52 52),(R u128 Z3291 128),Z4003⟩,⟨Z961,(R (R Z2164 u105 105) u122 122),Z3521,Z4085⟩,⟨Z1197,Z2372,Z3776,Z1197⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296123 ok2296123)
