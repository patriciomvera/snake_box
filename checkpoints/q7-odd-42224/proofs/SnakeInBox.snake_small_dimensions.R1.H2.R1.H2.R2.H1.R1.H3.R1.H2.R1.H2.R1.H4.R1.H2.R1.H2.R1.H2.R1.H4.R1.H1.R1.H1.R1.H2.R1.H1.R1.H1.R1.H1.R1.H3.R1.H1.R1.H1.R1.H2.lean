import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2331718 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 9076653869361651925142) (lf 7584211051) (lf 131956428636256)) (node (lf 14161240211) (lf 1925339) (lf 16846250171) (lf 14161240211)) (node (lf 11208532131) (lf 66526426882133) (lf 3293535) (lf 11208532131)) (node (lf 59376849420300) (lf 1859683) (lf 12214460470) (lf 59376849420300))) (node (node (lf 10000343173) (lf 9224218816401005428890) (lf 1085498367919390896) (lf 10000343173)) (node (lf 117110136283269) (lf 647239) (lf 139104127525053) (lf 117110136283269)) (node (lf 99517145063587) (lf 14967070931) (lf 1695879) (lf 99517145063587)) (node (lf 925745) (lf 129757741859012) (lf 125356808634426) (lf 925745))) (node (node (lf 2751537157) (lf 1613893) (lf 1859795) (lf 2751537157)) (node (lf 5972877333) (lf 16175079633) (lf 141304157569248) (lf 5972877333)) (node (lf 100617059377319) (lf 8389369941) (lf 98967321215016) (lf 100617059377319)) (node (lf 12550840499) (lf 7315742763) (lf 16107724912) (lf 12550840499))) (node (node (lf 1695919) (lf 15503909063) (lf 140754200477880) (lf 1695919)) (node (lf 2080595991) (lf 396363501956268052) (lf 3326231) (lf 2080595991)) (node (lf 101716705222793) (lf 105784551419033653416149022) (lf 102266661453876) (lf 101716705222793)) (node (lf 103915996881045) (lf 8389533805) (lf 16913129596) (lf 103915996881045)))) (node (node (node (lf 1597573) (lf 101717107974313) (lf 132507192090855) (lf 131956697071716)) (node (lf 3556941843) (lf 5436448781) (lf 8389607516) (lf 3556941843)) (node (lf 15235113123) (lf 66526963769429) (lf 3252619) (lf 15235113123)) (node (lf 495422350444281894) (lf 15772459235) (lf 123157516910646) (lf 495422350444281894))) (node (node (lf 13221666949) (lf 105015911309487) (lf 1007699) (lf 13221666949)) (node (lf 2080563219) (lf 1695943) (lf 1139548160517701820) (lf 2080563219)) (node (lf 125906229469349) (lf 9224371956933029675162) (lf 14362402902) (lf 125906229469349)) (node (lf 132503030800529) (lf 1108016365720846534) (lf 138550948364346) (lf 132503030800529))) (node (node (lf 756683911430455428) (lf 11953940561512599404548) (lf 16712130775) (lf 756683911430455428)) (node (lf 5905760264) (lf 5839167571) (lf 3195139) (lf 5905760264)) (node (lf 6715398561535624495238) (lf 139103053766869) (lf 13087604776) (lf 6715398561535624495238)) (node (lf 12282388643) (lf 15906726059) (lf 16913031292) (lf 12282388643))) (node (node (lf 5435957257) (lf 13289160840) (lf 1024123) (lf 5435957257)) (node (lf 10671579287) (lf 117112082825364) (lf 3195179) (lf 10671579287)) (node (lf 828759099802173576) (lf 1843297) (lf 13893009460) (lf 828759099802173576)) (node (lf 846776247694688404) (lf 8389501005) (lf 15436775508) (lf 846776247694688404)))) (node (node (node (lf 1597587) (lf 101717040857256) (lf 62129856913489) (lf 16644882552)) (node (lf 434197) (lf 7315496973) (lf 141304224768221) (lf 434197)) (node (lf 3557072931) (lf 1794139) (lf 11275395112) (lf 3557072931)) (node (lf 12819226795) (lf 15772442787) (lf 136351656640566) (lf 12819226795))) (node (node (lf 319495) (lf 565315) (lf 679987) (lf 319495)) (node (lf 5838725143) (lf 62128917192781) (lf 999518) (lf 5838725143)) (node (lf 1026913085091496068) (lf 6510321755) (lf 15301927012) (lf 1026913085091496068)) (node (lf 3959857203) (lf 1108016365720617126) (lf 14362001475) (lf 3959857203))) (node (node (lf 630797) (lf 15369674949) (lf 16577650871) (lf 630797)) (node (lf 3959644179) (lf 14698586323) (lf 3350935) (lf 3959644179)) (node (lf 216195324652584968) (lf 139103053717709) (lf 117659019165736) (lf 216195324652584968)) (node (lf 3557179428) (lf 1941613) (lf 15034081376) (lf 3557179428))) (node (node (lf 14026940553) (lf 12175328519692063703106) (lf 1007723) (lf 14026940553)) (node (lf 14966579351) (lf 423386749323591750) (lf 3162443) (lf 14966579351)) (node (lf 7181033515) (lf 141302345490653) (lf 125356405981236) (lf 7181033515)) (node (lf 3691397142) (lf 139104396091621) (lf 123159664394326) (lf 3691397142)))) (node (node (node (lf 2483101701) (lf 67074169126954) (lf 141303419363565) (lf 138555109113976)) (node (lf 5704687637) (lf 15906611405) (lf 139105067049149) (lf 5704687637)) (node (lf 55528894308389) (lf 4501428942933745877018) (lf 12482723847) (lf 55528894308389)) (node (lf 16040583343) (lf 486445941139456068) (lf 13893058618) (lf 16040583343))) (node (node (lf 1368199) (lf 1614019) (lf 2023635) (lf 1368199)) (node (lf 118209782145171) (lf 12396644407632502292496) (lf 141304224751841) (lf 118209782145171)) (node (lf 10846892702916925472774) (lf 6510321749) (lf 16643981319) (lf 10846892702916925472774)) (node (lf 3691405347) (lf 66527500738601) (lf 15301640259) (lf 3691405347))) (node (node (lf 1302663) (lf 125908377182341) (lf 8121024600) (lf 1302663)) (node (lf 6241345549) (lf 8043744303020015894674) (lf 3244303) (lf 6241345549)) (node (lf 92919941079177) (lf 6510338135) (lf 131952670539816) (lf 92919941079177)) (node (lf 103915996995733) (lf 8389501035) (lf 16107823216) (lf 103915996995733))) (node (node (lf 10134659219) (lf 1794255) (lf 8255135803) (lf 10134659219)) (node (lf 123156108132496) (lf 999917328870719638) (lf 3178833) (lf 123156108132496)) (node (lf 128654538793122) (lf 1153045214564941984) (lf 138550545711156) (lf 128654538793122)) (node (lf 101717107859607) (lf 1080994218402152652) (lf 136353804124246) (lf 101717107859607))))) (node (node (node (node (lf 1106053) (lf 9076626847213796245654) (lf 7584210991) (lf 136354475212896)) (node (lf 7748434236364146507923) (lf 1053962173398220994) (lf 16846119099) (lf 7748434236364146507923)) (node (lf 11476967587) (lf 5973401685) (lf 3318163) (lf 11476967587)) (node (lf 3154468903) (lf 7181475939) (lf 13893025846) (lf 3154468903))) (node (node (lf 11074084997) (lf 9224227823600260169882) (lf 1153054011731607728) (lf 11074084997)) (node (lf 98966046916740) (lf 778319) (lf 1153060609606910172) (lf 98966046916740)) (node (lf 125905424130211) (lf 16846151899) (lf 14227767303) (lf 125905424130211)) (node (lf 7583703081) (lf 129757741858980) (lf 15436562490) (lf 7583703081))) (node (node (lf 2751602697) (lf 55531042086981) (lf 1728691) (lf 2751602697)) (node (lf 5972877321) (lf 15101206673) (lf 141303889133792) (lf 5972877321)) (node (lf 127005875314855) (lf 8389369933) (lf 100066832859176) (lf 127005875314855)) (node (lf 12148170915) (lf 7449960491) (lf 16643981379) (lf 12148170915))) (node (node (lf 927837191354318982) (lf 8486466157489704943750) (lf 16712122552) (lf 927837191354318982)) (node (lf 6375596059) (lf 414379549934518292) (lf 3211559) (lf 6375596059)) (node (lf 6789194545579406164104) (lf 123710025195735) (lf 12080144436) (lf 6789194545579406164104)) (node (lf 846777897163571364) (lf 7584194637) (lf 117661971955796) (lf 846777897163571364)))) (node (node (node (lf 1204359) (lf 136901614297269) (lf 1080995317913600174) (lf 136354743648356)) (node (lf 5704425491) (lf 6241755205) (lf 68727664902236) (lf 5704425491)) (node (lf 8338730055520019054755) (lf 6510288981) (lf 3187075) (lf 8338730055520019054755)) (node (lf 12819243183) (lf 15369789603) (lf 125356540198966) (lf 12819243183))) (node (node (lf 13221798021) (lf 105015911309471) (lf 1007667) (lf 13221798021)) (node (lf 3691175955) (lf 1827023) (lf 1153060608667254972) (lf 3691175955)) (node (lf 125905424130181) (lf 1810525) (lf 15033171975) (lf 125905424130181)) (node (lf 97318457376912) (lf 1108016365720846502) (lf 1695811) (lf 97318457376912))) (node (node (lf 1155085) (lf 14295867589) (lf 16712130743) (lf 1155085)) (node (lf 5905743880) (lf 6107603027) (lf 3227907) (lf 5905743880)) (node (lf 8486285992611741450374) (lf 123709890928845) (lf 11274936360) (lf 8486285992611741450374)) (node (lf 12282388627) (lf 16040943787) (lf 14228774996) (lf 12282388627))) (node (node (lf 360314359609655304) (lf 13960265864) (lf 8389615723) (lf 360314359609655304)) (node (lf 12819095707) (lf 990909030104334484) (lf 3350935) (lf 12819095707)) (node (lf 828759099802157192) (lf 53332622934104) (lf 116560312827956) (lf 828759099802157192)) (node (lf 846777897163456660) (lf 132507057873125) (lf 131955623329876) (lf 846777897163456660)))) (node (node (node (lf 1597603) (lf 136351858475176) (lf 508967238281003088) (lf 16913318012)) (node (lf 696341) (lf 14832771277) (lf 141304224768189) (lf 696341)) (node (lf 3557105701) (lf 6376104027) (lf 12080021511) (lf 3557105701)) (node (lf 16040452267) (lf 8634112179769926238370) (lf 138550679928886) (lf 16040452267))) (node (node (lf 581639) (lf 581699) (lf 67076786634802) (lf 581639)) (node (lf 5838921751) (lf 62127843418129) (lf 901214) (lf 5838921751)) (node (lf 1368103) (lf 6241869909) (lf 1884167) (lf 1368103)) (node (lf 3557187619) (lf 9076870067985174806694) (lf 14362894422) (lf 3557187619))) (node (node (lf 9961593105864873607174) (lf 14295801989) (lf 2039929) (lf 9961593105864873607174)) (node (lf 6107389979) (lf 14295916691) (lf 3211529) (lf 6107389979)) (node (lf 468400752277372964) (lf 1826911) (lf 123156577386536) (lf 468400752277372964)) (node (lf 3557179412) (lf 62129722712165) (lf 15302516836) (lf 3557179412))) (node (node (lf 11879587985) (lf 1695949) (lf 1007707) (lf 11879587985)) (node (lf 14966841503) (lf 423386749323591702) (lf 3195211) (lf 14966841503)) (node (lf 3959775267) (lf 141302345474257) (lf 15436513332) (lf 3959775267)) (node (lf 3691298838) (lf 132507057823949) (lf 125358687682646) (lf 3691298838)))) (node (node (node (lf 4630618117) (lf 67074169126938) (lf 141303419347153) (lf 4630618117)) (node (lf 3556941829) (lf 8707854109071898083468) (lf 141304224653533) (lf 3556941829)) (node (lf 55528088969221) (lf 14967087323) (lf 12483354682) (lf 55528088969221)) (node (lf 401449) (lf 486445941139456036) (lf 116560715481146) (lf 401449))) (node (node (lf 1630343) (lf 1630403) (lf 2023603) (lf 1630343)) (node (lf 118209782210711) (lf 12396716465226540220432) (lf 141304224686305) (lf 118209782210711)) (node (lf 10846928735012479320070) (lf 6510321741) (lf 16644104312) (lf 10846928735012479320070)) (node (lf 3691405331) (lf 66528037642281) (lf 15302418532) (lf 3691405331))) (node (node (lf 1433735) (lf 8412670172895966150788) (lf 141303956299961) (lf 1433735)) (node (lf 6174228500) (lf 1744981) (lf 3293455) (lf 6174228500)) (node (lf 101716705222823) (lf 6510338079) (lf 136350717116456) (lf 101716705222823)) (node (lf 103916265447589) (lf 68727060930661) (lf 16643981391) (lf 103916265447589))) (node (node (lf 10403094675) (lf 1925327) (lf 16980599019) (lf 10403094675)) (node (lf 15033704592) (lf 1108007568553951382) (lf 3211601) (lf 15033704592)) (node (lf 2885984269) (lf 9445746397716005126304) (lf 102266795671606) (lf 2885984269)) (node (lf 105015642742935) (lf 1135039063399416012) (lf 138552827412566) (lf 105015642742935))))) (node (node (node (node (lf 1204357) (lf 9076653869361651826838) (lf 7449960495) (lf 138553498501216)) (node (lf 1220629) (lf 5436448837) (lf 2072701) (lf 1220629)) (node (lf 15235063971) (lf 6510288983) (lf 3211631) (lf 15235063971)) (node (lf 7449468971) (lf 6778806307) (lf 116560447045686) (lf 7449468971))) (node (node (lf 13221568645) (lf 139100906021045) (lf 1153054011597390000) (lf 13221568645)) (node (lf 116558232961156) (lf 909391) (lf 1153060609606910140) (lf 116558232961156)) (node (lf 125906229436579) (lf 14967070875) (lf 14228185172) (lf 125906229436579)) (node (lf 7583703057) (lf 125909249589412) (lf 131953878499386) (lf 7583703057))) (node (node (lf 9740061023700435124228) (lf 55531042021381) (lf 1126035161941164210) (lf 9740061023700435124228)) (node (lf 5905760276) (lf 16174948497) (lf 3162371) (lf 5905760276)) (node (lf 127005875298467) (lf 123709890978005) (lf 102265856147496) (lf 127005875298467)) (node (lf 12148170899) (lf 4501501009324950700074) (lf 16644595832) (lf 12148170899))) (node (node (lf 1187857) (lf 13960265924) (lf 17181909176) (lf 1187857)) (node (lf 6375596055) (lf 120960574963908) (lf 3309863) (lf 6375596055)) (node (lf 828759099802173604) (lf 1008928926708908190) (lf 13087703092) (lf 828759099802173604)) (node (lf 846777897163571348) (lf 68726792429645) (lf 123159530176596) (lf 846777897163571348)))) (node (node (node (lf 1335431) (lf 136901614297257) (lf 1974385) (lf 138553766936676)) (node (lf 3556941843) (lf 5167947789) (lf 8389492828) (lf 3556941843)) (node (lf 1351717) (lf 8120901717) (lf 3219847) (lf 1351717)) (node (lf 16040468655) (lf 15772475619) (lf 15436529718) (lf 16040468655))) (node (node (lf 73735) (lf 105015844126878) (lf 811091) (lf 73735)) (node (lf 5838659603) (lf 1958095) (lf 8188182622) (lf 5838659603)) (node (lf 125906229436549) (lf 53332555817045) (lf 15033491552) (lf 125906229436549)) (node (lf 1466419) (lf 1071983720075411622) (lf 14227767363) (lf 1466419))) (node (node (lf 139277) (lf 15369609413) (lf 16577781975) (lf 139277)) (node (lf 1269787) (lf 5704933395) (lf 3252619) (lf 1269787)) (node (lf 1384489) (lf 139103322218709) (lf 13892911144) (lf 1384489)) (node (lf 12550824083) (lf 15772442795) (lf 14362992726) (lf 12550824083))) (node (node (lf 10805715081) (lf 13960249480) (lf 8389615707) (lf 10805715081)) (node (lf 14966579355) (lf 120960574849172) (lf 3178821) (lf 14966579355)) (node (lf 1400875) (lf 53332622901328) (lf 117659824472116) (lf 1400875)) (node (lf 1499191) (lf 139104396091627) (lf 136353669906516) (lf 1499191)))) (node (node (node (lf 873787397950718084) (lf 1531963) (lf 508967238281003056) (lf 136355548954736)) (node (lf 3556941829) (lf 14832738501) (lf 139105067180253) (lf 3556941829)) (node (lf 2751766533) (lf 6241869851) (lf 12080701492) (lf 2751766533)) (node (lf 12819226791) (lf 1876069) (lf 12482797626) (lf 12819226791))) (node (node (lf 1122439) (lf 680003) (lf 2056439) (lf 1122439)) (node (lf 47830836371475) (lf 62128917192721) (lf 8188182622) (lf 47830836371475)) (node (lf 30239321546787) (lf 8389369947) (lf 1884295) (lf 30239321546787)) (node (lf 3557187603) (lf 66528037642341) (lf 15033172035) (lf 3557187603))) (node (node (lf 1302673) (lf 15369543813) (lf 991336) (lf 1302673)) (node (lf 120409073868947) (lf 14698602707) (lf 3162383) (lf 120409073868947)) (node (lf 468400752277356552) (lf 53332690034775) (lf 125355600674856) (lf 468400752277356552)) (node (lf 29140413874196) (lf 68726792478821) (lf 1884239) (lf 29140413874196))) (node (node (lf 1812127763) (lf 1679555) (lf 1007675) (lf 1812127763)) (node (lf 10805821584) (lf 396364601467912214) (lf 3244363) (lf 10805821584)) (node (lf 7181131819) (lf 1153045214564942032) (lf 131953475846196) (lf 7181131819)) (node (lf 30239925518358) (lf 139104396091597) (lf 15436791894) (lf 30239925518358)))) (node (node (node (lf 2483200005) (lf 9224227824150620029098) (lf 132507057660081) (lf 2483200005)) (node (lf 5704687637) (lf 1695823) (lf 141304224653501) (lf 5704687637)) (node (lf 3557072901) (lf 14832853203) (lf 1597575) (lf 3557072901)) (node (lf 3288670225) (lf 468429893160960036) (lf 117660227125306) (lf 3288670225))) (node (node (lf 1122313) (lf 1728707) (lf 2056419) (lf 1122313)) (node (lf 819742003734659206) (lf 16174948557) (lf 141303956250849) (lf 819742003734659206)) (node (lf 100616656707747) (lf 8389402717) (lf 16912449543) (lf 100616656707747)) (node (lf 3959840803) (lf 1925227) (lf 1884227) (lf 3959840803))) (node (node (lf 1433759) (lf 1630279) (lf 17181909238) (lf 1433759)) (node (lf 6174179340) (lf 414379549934633028) (lf 3326223) (lf 6174179340)) (node (lf 97318121824393) (lf 6376087639) (lf 138549740404776) (lf 97318121824393)) (node (lf 103916265447573) (lf 62129722662989) (lf 16644694136) (lf 103916265447573))) (node (node (lf 14161191059) (lf 1794243) (lf 16980599003) (lf 14161191059)) (node (lf 2617548835) (lf 1108003719927611542) (lf 3342673) (lf 2617548835)) (node (lf 59376849469476) (lf 1153045214564843680) (lf 12214362166) (lf 59376849469476)) (node (lf 7010591510958326464662) (lf 1135037413930598604) (lf 125359358771296) (lf 7010591510958326464662))))) (node (node (node (node (lf 1335429) (lf 9076653868811560468630) (lf 13503521126143666798638) (lf 15436906596)) (node (lf 172051) (lf 6241787981) (lf 8389607532) (lf 172051)) (node (lf 11476983971) (lf 8120901719) (lf 3342703) (lf 11476983971)) (node (lf 7449468967) (lf 15504023779) (lf 117659958689846) (lf 7449468967))) (node (node (lf 11074183301) (lf 16912982196) (lf 1007715) (lf 11074183301)) (node (lf 1237015) (lf 1712335) (lf 1153060609606779068) (lf 1237015)) (node (lf 99517145063557) (lf 14698569883) (lf 14362001415) (lf 99517145063557)) (node (lf 132503030849705) (lf 129757741613220) (lf 136351925076026) (lf 132503030849705))) (node (node (lf 11342585993) (lf 11953868503918561476612) (lf 16712130791) (lf 11342585993)) (node (lf 48379988181000) (lf 1728595) (lf 3187075) (lf 48379988181000)) (node (lf 127005875364007) (lf 139103322218715) (lf 11274838056) (lf 127005875364007)) (node (lf 12550856883) (lf 16040960235) (lf 16912449603) (lf 12550856883))) (node (node (lf 5435957261) (lf 114362498449544) (lf 2056315) (lf 5435957261)) (node (lf 14966595743) (lf 120960574963860) (lf 3326247) (lf 14966595743)) (node (lf 828755251310133384) (lf 1004422578034032798) (lf 12080242740) (lf 828755251310133384)) (node (lf 828761849185206420) (lf 8389501029) (lf 125358553464916) (lf 828761849185206420)))) (node (node (node (lf 1335443) (lf 136901614280873) (lf 62129856946281) (lf 16108011632)) (node (lf 172037) (lf 7315628109) (lf 141304224768237) (lf 172037)) (node (lf 55528088969251) (lf 8120967257) (lf 11274616839) (lf 55528088969251)) (node (lf 11745452199) (lf 15504007331) (lf 131953610063926) (lf 11745452199))) (node (node (lf 188423) (lf 105015575691422) (lf 811059) (lf 188423)) (node (lf 3691241495) (lf 1712209) (lf 999534) (lf 3691241495)) (node (lf 810740302977712260) (lf 68725987057755) (lf 15301640199) (lf 810740302977712260)) (node (lf 3691421747) (lf 1108012517094375590) (lf 14228676692) (lf 3691421747))) (node (node (lf 106501) (lf 13758931077) (lf 16577781943) (lf 106501)) (node (lf 3959676955) (lf 14430150867) (lf 3326211) (lf 3959676955)) (node (lf 57727649128487) (lf 139103322218701) (lf 116559507521576) (lf 57727649128487)) (node (lf 1482805) (lf 9224444023324234498218) (lf 15033172047) (lf 1482805))) (node (node (lf 11879456905) (lf 876621) (lf 8389615675) (lf 11879456905)) (node (lf 12819095703) (lf 1761367) (lf 3227975) (lf 12819095703)) (node (lf 3959808043) (lf 53332488683600) (lf 123157382692916) (lf 3959808043)) (node (lf 3691397158) (lf 139104127639781) (lf 138552693194836) (lf 3691397158)))) (node (node (node (lf 1409359877) (lf 32438948806682) (lf 508966138500743216) (lf 138554572243056)) (node (lf 5704425477) (lf 15906480325) (lf 139105067180221) (lf 5704425477)) (node (lf 6778331173) (lf 8255135771) (lf 12214919222) (lf 6778331173)) (node (lf 16040452263) (lf 59930162274341) (lf 12482895930) (lf 16040452263))) (node (node (lf 1237127) (lf 811075) (lf 2023651) (lf 1237127)) (node (lf 84023517546408279781031942) (lf 12396716473473078771788) (lf 141304224751857) (lf 84023517546408279781031942)) (node (lf 30239724216359) (lf 68725987057749) (lf 16107233392) (lf 30239724216359)) (node (lf 3959873587) (lf 62129454227497) (lf 15033983072) (lf 3959873587))) (node (node (lf 1695889) (lf 125908377247941) (lf 991320) (lf 1695889)) (node (lf 119857371898002) (lf 14430134419) (lf 3211535) (lf 119857371898002)) (node (lf 101716168335525) (lf 6510338139) (lf 15436415016) (lf 101716168335525)) (node (lf 3557064724) (lf 7315742821) (lf 1884367) (lf 3557064724))) (node (node (lf 3025491222364862709779) (lf 1794253) (lf 8255266875) (lf 3025491222364862709779)) (node (lf 15033704606) (lf 1108007568553951430) (lf 3342667) (lf 15033704606)) (node (lf 10994736881380318601250) (lf 1013431976714698912) (lf 136351522422836) (lf 10994736881380318601250)) (node (lf 105015777091751) (lf 139104127590605) (lf 131955757547606) (lf 105015777091751)))) (node (node (node (lf 4630814725) (lf 9224227824150620029082) (lf 1153054011731837136) (lf 4630814725)) (node (lf 117110136283283) (lf 663631) (lf 141304224522429) (lf 117110136283283)) (node (lf 6778429477) (lf 14832853147) (lf 1695751) (lf 6778429477)) (node (lf 7583703081) (lf 486445941139210276) (lf 123157785346106) (lf 7583703081))) (node (node (lf 1140924421) (lf 1859779) (lf 2056403) (lf 1140924421)) (node (lf 963857191810515078) (lf 132506252353741) (lf 141304157634800) (lf 963857191810515078)) (node (lf 127004935774371) (lf 6241820749) (lf 16912539772) (lf 127004935774371)) (node (lf 12282405043) (lf 7449976939) (lf 1884355) (lf 12282405043))) (node (node (lf 1695903) (lf 1468216364241534982) (lf 140754200477880) (lf 1695903)) (node (lf 1302559) (lf 414379549934632980) (lf 3211543) (lf 1302559)) (node (lf 101716168319113) (lf 6376054815) (lf 100067638165556) (lf 101716168319113)) (node (lf 101716973625493) (lf 7584194661) (lf 16912449615) (lf 101716973625493))) (node (node (lf 10403111059) (lf 1925315) (lf 16980598971) (lf 10403111059)) (node (lf 2886000675) (lf 1108007568553853078) (lf 3211615) (lf 2886000675)) (node (lf 59376849469452) (lf 1153045214430625952) (lf 13087719478) (lf 59376849469452)) (node (lf 9076653869361651925158) (lf 1957999) (lf 15436873824) (lf 9076653869361651925158))))))
set_option maxRecDepth 524288 in
private def p2331718 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc5c2e482f8862f0d4c23a84b0842f06dc18182170bf619cc3094217860606dc185813b08ee029c22e84b90be217fc2e280fa82e3024c0658043008200b406281710b8e177c2d48217036e1c020b8c093018a032c0218041005a0c5c0b881b90e0105c62cb85950156066c04986cb0996131409b84ed03de10c416f82e1067e0ccc12484f5022e05c41eb817c862f024c0658043008203140db85c10e0202cc23b80af01560c5c34285ba88ef111c22485f4862f024c19c836f05c60a7c11886ca842f02ac04981b700021b2c0b7821704320c5c214847705be0cfc27b4701826a07ba37fc4470dfb12dc22e468589721172339c13b03de19ae05381330d5d1726053813a8b8b04cc0f745c1836e04dc0f745bf887e0b9a2ddc5b50b9e14ac26645b7861e17422d9c3070a1116be18785208aff0c3c18385f08acb0e242224549836606d42654537890614dc10f4433870a10ca29fc1af03e10eb61d68437076114de06a827c8a5b004428842eb84720baa292c2a90ce5005629b80148a4314b42bf45178a7e159228ac53b0a91143628b850c8a17145428545118a4a16ba284c5290a11140e29a85028a0314c428044eb8a2213aa141c521050508ee01d823a8a3b0aa433542638552098a12fc2a10466097a141c51d0505004e009828280130024141401180220a0a00ac5c1002915fe2db80148acb172400a45498b8a0052286c57f0029142e2b280148a1316cc00a45038b7e0052280c5bb002913ae2a4801484fb09f400a423b8476005211ec23d002909d613a8014847308e400a423f847e0052000c4eb0001139e27584e689c313ac27040538a06014a277c5030a01136e28484ee89b3143434244c98a1a132226ac50b09a9014e26d805289ab135402944cf89b2014a000c4cf00011ba637386e88d9700bc36544f3854a13ca33ec2390cf9064e15681928c4b08fc31240fb889a03ea339c23b0ce504ee0db81f0806300c409d4139806204e215dc29f057509261188248880f0a94203436185460d82123c231048d0116016804484bf00cc12f42b9853e0ae215bc29f056d02de01780b68d2b12f42324635889618d2335c23b0cd5012601a8048817f00dc05f40bd806e02f20a5c0390295052601c814886cb0aac1b242d9847a0b62205c2ad08150e4e11f839286cf0aac1b342638476098a192c2ab0649190622682610751137e000869509bd09c61b082710c8213fa264c4c900011bee1dc83bb0c11080605c82008a0b0b041ba44f384e2101c279850d0a091b2636481d28df3046430446f787fe0eca04ec09d03a50bfe15582a706f90be617c843905fd1bd6226826105fd1bce26384ec8ddf167c1ac859c8dd31ba4377425b8472096a378c2c905bd1bbe211842505320f1c141431d87fe12ba14ac31d06360bda149c29505260992376c24104c91bae08f81130aa91ba611c823b04c91b9e15682a708450bd616482f48dcb0eec22a46e3870e0ea2370c46909111b7e05382fa82d306a402381688dbb11a425844c58a16131400046db841e07aa36cc46f067a122227bc4f704e11b5e08c83b702a918d610586348dab0b3c17346d385d2110c0f446d1836e1b12367c42905bd1b360d781d08d9702bc05584cc8d9310c416f46c7827a18fa362c0b303e1135e26b80528d870c3c22c46c180a613e428584d48d67050c35946bf86560b8a35ec0b9040513d627a82708d770c2c06246b9886a117235bc09905c1045608a81548d6b10fc2784625887a0e2431284a28d67080c05380c48d6306c43154659870e113432c46af888e03ea356c39b084e121a355c42b095d19fe0d781ee8cfb19f425282950cfd1a9e1a486a68d5302640eb431f80f60c7c06b46a785a20baa352c3870cd11a8e095825907491a861b183748d3f0fb420f469d86c60b5417b41a7834e018a34dc3eb0d330e241d044f184960b92263c4c709e209c234bc1b103a11a5628684c88d2711a42434193878e102c0cc8193043919f625584a707da0fd433e40fb84c219c422083ae81ef03dc02a80fa864b03b419283648d2311d410c468f885612c2346c5eb09761792345c42b09111a2612883a08d0f0e2c1d1468589e609c2184c30908ad1a0e1ac84b08d031104173467f88f619f623e82828cf7112c2314673807619ca33cc387074119de1e884208ceb0fc41d146738cd6118a338c261089a0bf2337c4690cdb0f9c243466b888e1124131466984a20e92102c43b0409199e22383aa8ccb0a9c154826a8cc704840f14661836e07ba32fc1c303c5197616482e08cb70ed422a465984c20eba274c50d09d1195e1078655896e11922d7c5af0029194e18084568ca312e4232464f84a219361d0844105c9192e160837e8c93082c22584608c8f111c22e4645841e1192321c05304e2135c320c50d09e518fe0ff820301de02fa31ec34d05cd18ee223845e8c730b3c17e4637838a027c0f24635837e0802319c47f088918c61c383aa8c5f0d641b5462d85a2111226ec2cf05ed134602984d109b918ae08981d08c5306c40e9404f81ba036c02780d1019e133600080530992143426b44cb800213342654627835e074a312c347069e0a0a311c00104e2132c28484f48c430d342514355841e118a13fc27f00290cee158833b06dd0cc6198835506d5187e12882e48c3b181c30dc3b50c1d) (q (ReplayFast.packedGroup 6 0x43e1c2810e857b0f84243419f8e5e0af4321401b833e006c0d8854e822b010408a437983de1a140f84321871608fa08dc041023605520cfc01b033e06c42f742cd86420eaa045c3dd07a60e5c27b8001059a022c17043778d820ae2122c5e1002600240088516833f006c122859b033e0ddc1dc83bb0bce17a42f5842d07e20e1c23d847d00ee125a1bbc4750d8617941bc831186a612c20cfc59b033e0ee41dd85e70bd21a341c384750e2e0ddc257419f8b36067c361868c833f103423a819f0bd20f7c18885e7060e12bc1c383778bc60ffc320419f833e11d422984c30962105c1a982af06ed125e2e5852c885b0fc4251429f853e102e1f883f7065b176400980090022005214fc6090ba60fd40098009053d043e087839a86530eec1868458864304cc086815280cf105c03382b509ad0c66196836a805b00bc01680c8850b0a1c14282e286230eec22c42df847a08fc222424989ee131c00084ed037a10cc124428b85be0a2c17042cb8596034c199817106310b1e0b88360857b08d411882e0853711343854245803606c6186845681cb0394062417185960c4c16f40b789be02da068c2a5054612b2066c35b0961019e20b841505621c1a027c475080612ba00dc01b0a8a153c2ae855b009e150c03381b708ea04ec36284b1014e15441a9844906f20bec2a982c70e21014e2a6805280cf151c287854b097212dc2a980670ab102a61ff83aa810f04cc37b406788ea0c2c0db8093067207bc34884b1095e037419d836f030e0f0c03385c0809f151402787090a81013e027854e80a70024009801109d5006e0b8801b0b2617bc2d486190896013c38a8578809f0264314401b82e2102c2d3801b0aee06c404e85ec809710041e98414803717742f6805300361854018804b08ce11ec23e84970d960af418e841e8097177425183ed07ea1b2c066864b0c0500c62ee84ab094e0fb41fa847d0d95006e02985a70bba17b4027843d08f611f4365801b092e068c03b860b076e0f7c08b84170302012c1cf401b8bda169c029804f08f6177423e86cb08ce12ac1e883f70c16045c1db819f0a72170c0c0817d073e0e6c0a9817302de006c2178031043602a4271404f8b2206fc2ed85390b86128c1e881a30126021c30583b7022e1054026818102fa054c0c3805102e605d4018804f09c60ccc26c4087894617741fb83ef0d9618443588387088a0b5419085f90e2e0de43014077849a0e82029c5a70bda014c30a84bb0c061c5c185809306721aec18b80db01ba0dbc06780d100a20aec05b84e109f9012e0258241055e0a6a029c5910b4e176c29c85ed0b86068c188860b076e0f7c08b818102fa0e6c1cf8153082e019c0b9816f085e10b4122803109c613942648053010e01da066c09306160ce438880db06d60b1c066835306510c462d385ed06220434399849d09a20e8a399c5ed062204343588611037e07a41c383a5074600a4247844500fa0292188c3110d63113c3084311837e0c44249849d012618441c383a307421114096812504820b1c28a82e105ae0c0c2fc43118bba0c44254843d08f611f41d0824d0d950c460d185dd07a2123c1fb83ef030205f4365816f02ea0c4422284d1870e1842188c3110bb614e42e182d50bf20c0c049804d00a2031427b80b109a1102e0b8840b0b0a1c24358859a8a5b002429646b18d6215aa398c09103ad1bce379824688171cb420540a981a2132203bc0d1015201da397c02f005a031a396c0990b891c7638e82fc8e570974391c3ff0751171608981d6881705c420585c50e46157a2e2c6490b8a15ea10bc3f707de15a410b4729822e0e6a393c1ff040603bc392c079017d1c8e225845c8b8b1c842e285868e43112422e471f8b06004c00480110a19102e0b884b70816163c3848574881705c4205857b0e121582205c17108151c7605d836505ed1c46185809306720b7a205c40b088e112c2c6440b88161c4238dc19502951c661c383a28817102c38a84b90ade15b438bc4750d05102e20585730e2b082c231440b8e2a102c231820b022e15c238ac40b0346118c130820b0ae20edc386440b896e051e1c3846304c219641d4803903f2051c0a2867108160b5c13f83c704aa0e82389c20b037e078a388c1a30972162423a858d0e221a0c2c34711896e0984385858b076e045c386470f87520ebc0cb840a8e1b054c0aa8133007a0ebc134838104820e72385c261070e19641d48197081605241e3810107451c26105867a8e0f100426c4703899e136c12f46cb80121c0a2e0c35706b6190a18bc0430195067606580c500861b2a026c19d009a060214fc0110a01085e00980110012142a0b8c1710b4e06dc2f686c50bf218440498217018a0984053831705f105c614f85ef0b52085c0b8429f853e166c2e08170853f1c1c0db86c5027607bc0538133053e178c35785e88e0f06dc362847708b91c1613083a90ce7110417b466b8d8a07bc0f8866b0b390a7e0db86c509720a7c18585f10ce617fa14fc0930196031402080430e0e0ce41b782e3053e08c438247078b6a173c382c68503dd14b6009852c8d0b04dc34247038026004428a470184820abc1364685826a1b2a2e4c3390c5d171623a84b106a60d641bc85888b830c0c18582170b4e16a42ce859f0b77112434242178606085c2fc861104c2) (ReplayFast.packedGroup 6 0x17643a486e702ba199231dc30708ad056e3a485d90b2a178425b86e702b618ec2eb475385520ab422386e2808b0e1c02247518b961d3e12882648e9b06ac3734749875a175a19ec4bd0ba20cf42464747841e167239cc5590df6185239ac607023215ca263c54f0bce0ee42f642b9898e0ae237cc5590df215d2399c55303461802397c4690d051c8e2ab8607076e183a38fc12f004609b214cc4a50532129a38ec68b03a51c361a483510e3d1b0e1c4866887d70fac1d1424587e60fac12240a9826602a2325c64b074118f628e86c281ab002c06a4519859e18f21d6c2a9055a0eb2124c23104910bce1ac82f2899b0a9428c4479805e1332165c4790595170615185c0847f110411f42478462091a33dc4510e39120e106867a84cf003413340d589060352365c20d0b2d0ec622383b080ef0e1c03b45a787e601da287c4510a1d102e1f7840a89031774365446d890211b228ec03b0a39098e01d826286fb00642d340c7818e0c5c020837c8e1710dc33446e980e20122363c13103d114de1a2834b002506462f682cf0bf1035606a81cd001e001414085370322088235ec1cb0a291a660a1844f0de118fe12886988b5316a431f423f85ca0b9c0148079047d099e00782668cc703ac11640c986b20322077c20301de07fa32fc121024e08f22d4c0370072080a133c1c90d8d02fe157803d04cd01fe03f80be8b3b070c33144e1848213822bdc2250e2e00622a5c47f0382089410f44d7825219d212dc2e705ca027c11c4191832205e2066c0cd09ad07d60db81f482d705ac2f283050bc505ae18583030be103a6023816a817f03a405f4025804a096a28dc1c90475143e0e586bc840b071c2238387075e1c3c1d4814509020f1c1e584450e320e841118081005608f20fec20503f913b62ee83ef07ee1b2a262c5dd07ea0fb4365446d88fe120c1224385824a197a1c1c0110012028a19ac3830709026e19a846c811b075c0e8808d013610ac0d9868b0996121c19a83430a95091e26284ed048d11ae187845688b710241c6864087b7056413343d388d60f4a04ec1af013909760d7809103a5051e1f086928033051c2cd801904ba116c2bd85a304c2167418180b305e9051e28d80190a3a0f6c22e406f80ce0dc41734019803216a4234806f0b3a11240a3831105ed051e037859d088200642d484690892051a1bec68509ad01be22d857b016600642d484690b46111c0f98133063a0ec2036c4bd058209941358025009201b4037850f06fa0c6c37446ef859e11240d4863900ce03c4173831b06c919ae25e8720808b01141d745a588720ba2236c46d09110cbe2448487051e0cbc27a4597888e118a2b0c1d703a202542a4445b88b61cca22fc44b041a117a19bc3370d1602722a5c3d509e9151619586e088b70f6c2cd80190b52112c2318709041a15842a2854b013216842d1845b0b2b0f44349445b8e3204340eb43db88b6167c00c85a9097a169423484890d260cac1e883db0c9e168222dc0190b520cf422d451988061004321445b80321b842d441678042009c0b34411859e187a0eac3db0d25051e25787230b45032639c82f081170cf4370406785fa0bdc07880790179006639780190a8a083c2b0820d0af606bc33585a2808b04cc33f401980321ccc397845b096e16940a683b70b4616840228067028e1c2a033c7350dde12ca022c733096e169400c85a3076e16841c3872f08b61cd42cf83ff08220ea4130859d0dde1d1a00cc7330e5e116c25b85a50e6a167c28c85950b2e032400c8561041e082c2a2857b03461d342d187510e1619ac2cd85a108561a3c0dc830b0e1a046c257835b06ae022c201806680331ccc25b80c900321cbc22d80450b461ccc25b85a503461cbc22d82610e9e051c38685a0808b16942bd85a304c21d2200cc72f0e6a167c28c85950a8a08342bd81af0ea6166c18580990cfe14fc3a681d50196029c07e801905f20d4c02247538e661cbc106873508b61d343a8c2cf05fa06a40788365017a0d2403c82e68e9b09842d1474b816614fa064c59d0e6a1bbc064874b04ba1d323a7c72f0416158410681130a891d36178842909611d2e39a83050b3d0326399859d0e6a1bbc39784b701911d260d1867f0266168c1d783870b42046438640c98b3e16940d08747055e09ac01e8305019202cc2bd820d041615142b0811302a91d1e182836c8e8711c43a14745859e0b92397c72f08c51d0e23986428e830d24173473f84a60b9239ec0b305e51cee0cd815485e70c14179873988521a0a39bc47b09491cd625c873388ba1cbe22385a28e37076c108471584b2009c1d34711874610dc231467d87e2129433e843d07411c1e38d86348def0d3425c84a68de30e1c1d744d384a20ba2264c44305cd06a622484dc831f063c0d440458156132426980cb06da01a402241a9820e05e20d3c1a9034d1b0e25e845c89b7136c27a408f8082023c06546c18392072c11c44cd816202b42664685837206ec264465d84a20e94325c44105d1152e08c86a8895b0bc439584ac8a8f0f9c394452d832e0522287c4bd0c9513f6224846289d702e416b867089c30c0c32e44df86061bc2067c0cf01b510ce13085f0837b06f421944d1836e02bc0f8438589ea0e1426544ab889e0e3c0a283aa87a70f642434397880a12ba15cc4f90571))) (q (q (ReplayFast.packedGroup 6 0x15bc184857683cb01e4383850e839711440e54113837e082c0f240b7895e0e8c25840418082032a00fc01f046a02442e2854f016e189c2c240b78d9617a2017c42708e60e741cd83dd0de5007e11a801f013a162435485ff0d96044c2a9401f861602640e9842b086206bc0d981b50d0612c435b86a9040a00bc35d835b003e02da0c4c40303110e8e1ad84cc8643113c0a18630846b08d430185ed067208d430185ed06160264364423588d606c42f24205846a08c435b85ac805f00bc102852284ab0e9c1d182550641040e12881030d49194e12886d30207040c17440a9815212ba312c2d10e81178638b85f48bbb09842c645d788920d5411345d3839e089a2e8c3530af617a226bc38709ad17361ad836a854b0a9415184b28a1b0484093850c8223152408881d081d7087407582208b970d6428d45698ce209842b445ab899a1d0c25745a9896612c423984cc81d703ac06b459d87da125a117c4b7045d166635581ee835b10ec0d64583824a04b428a41ad835a110c36f81f08af7098437a8569814e09e2296c125025a140a043c35308821a3c259808703dd09e622681f303e204cc215868f095e0d4c1ff827880d301a41b7438386920e0a19ec1c1067913ce1d783a9020214b20fec1c10c65018609b84f280b709441344059806e00e402c805b03fa0184116454d811618322a3c68f03a10b6619382d88a6f08940f1435782321a5a18cc3570631147e09081270a41142609081270a110bae11e82ea8a371a3c31544618952129c1f884c286830d0437042a185421c0a119c233019216c2106c121024e14520e5c1cb05ae02e41068082876316740f283b103c505161c781448553003c1544421896e192216fc09f01420b7a1d9c38f07650f6e195836a8763009c28a43ad869612020a2c145075d0a761ff84b284030a741008514802f0d1400b438386a209621c0c38704a21a2435383ef07ee0c9219bc1cb0a35005e1a580170012004411d84dc864b002400880130a110966008800900261482097c009025d095e12c825705070a0c18fc011002608e217fc0110026002428142fd8716111215ec25304710ab61a68410855701e405142a9828a16a2153c25305d90a760e486bc850f0e1c34484ed05a20d2430f427b806e00ec17e41fd806e00e40fe4017802e14da139c017070508be00b867c834f005c0d34009802e0022008c0170021004e00b8012843f005c3124063802e018a106c32505f5081604c86ba83f3008417641f786920d44240415b80be09840ad41f588f611f4240415b8c7207e41d7414984c2165c32c81f7040902360428099011900a630885f90b2206442f6867104c2017c01b84dd0cf60c8c18d844505ca0b9c01486c0817b0dac143836c811b17ec36a85ee80c3071c101405f871e1104130867109ba19ec01b831b047d005e00b85dd00be172c0ad8061076a175c2e982a70ca61732030c01708aa177202fc0170bba0a7422a40178bae02f42c180170166175c05e858305520ab41d8813300be07d42cc40178b9a112400b82a90556018427e85cc80c308340a4405f8b060234139846d0bc2005c030805f045e19fc2b4820f044a09ec10f84a8856712e4230427b811a178411281c102b6103400b827b04e6078c09483f8853b056c1da85d7053a174a153c2a9055a1134371429d802e0eb415482a704a20f6c3524017802e15320aec1330cc102f600b854d02860eb2046c469057a056a02bc2b3082d005e00b85dd0dca056a00bc01702ba174a00bc0570ad2005c2f085ab0a3e0a7408c808c802f015c2b480bd02b612e42e885d70ea6174c1db801680af015c2eb4103824a04b407cc2d30479015e08180bd029a0aa402f805705560bfc2f084b9093e089407c85d10af617340d4801a85ff1d4c2e9815b076e0bfc15482ad0a8e0e041d44103820617842eb8753066d040e081815d8ea6175a081c2ff029a057413d827302b610341fc806100be082c0df871303ca009c0988103020207fc116847f04420c7c25442ff888e175a05ec4210b060bfc2e880bd0b9a17661ac873c85ff017c02b80f505fd108621086490ad102f6210856908920aa4155846105ee082c05e4149817a0bda083c107029102f6154805f055602f22dbc1130e6110862eb87530ba60be608c8730802f056c0d185ab0a3e0a7408c86d7009607440eb842f0d1e06cc0da801707360d5c00083dd09ed05760ae85d6817b0be416b80bc866f19bc2e9415b866e174c2db815b0bb20a9c156841f096e19bc2f0433780ae056c2ec82a7055a108403081ab0b6e056c19b8569041e04a438843378bb216dc15682a702b6107c25b85e1097a174415482ab066e172c0d4872f0b9916de2db85e10bba115c15482a7061a172c132866f04a2174a2dbc5dd0bb20ab4153815b0b6e107a205c4370215087e0e0806100be09ec10e821f02f20c7c08181e8867b08940f242798ce60eca0fdc1fb0765056e19e85dd02b609e42e983fd8772115213cc3d104f2102c34985e0867b056c1e885d904f209ec1fe85d3053e09140a6806100ae06ac19e86e687fb056c2ec839504f609cc1fe84b7029a018402b874c82bb0aa403082ad088e0ea41d6838f0291056e2a685d902b617740ae86650bc216de25d85b708ad199613d8273090a0ff42ee82a9054e115c186875082bb) (ReplayFast.packedGroup 6 0x19622682610af6021c2b4404f80660064068859080670ca400c80bb0066013c1be8475096212bc1a983ff0185013e1be85c30a7217e4181847501260314058804f096212bc18b835d038a1334171828d01b900ce05d8019005a06fc09a840d044a00cc04c822908fe113c13084eb0d3a03ac03284a509520d3c1b884810dea0e341e581fa80cb11fc0c983c9031e0ecc0bc40338176006429d85f9006608ac114806300ca04d4112847f012601fc27080d480ff0c0c0d1808f0126031405880ad0592176c2e18539005a0da409a860b09be0a2c1db804b0656071419984a90806067c1e88154806700642fc8303026a089423f80bb089e176c0df81a305b6152c10e807f010205b41038445012604cc1c380c50c1602c40c480328177006430840998a96113c13084eb0d3a035c05d80ed0de9020604082d88067024c1db83030346012c16483170516026401982f082cf06dc23a81670cc104de20181370b3103561c382250cf20e9427680d50b0505de13783e300a205dc0bf41c586660cfc0e2415b889e056a0ccc44f0331071615285aa833f08dc19a419d88a2080202fc44f00bd033625d80cc83330724154403380660a820c5c037047d0546228815082e30d341c14145889e05120b4c3f1048903960eb81d3023e0394355415d842e12a209ac341003206c430c40e58c1618441ff8320813303940b8819e803300b404c810f026a00640168099097a117c3358198826b00b400c809902c612f409a409d8b2a1c6204cc019005a026425c85bb08be06740c540998132006430986cb0b2602740ae409982ba02640b48627034b051c2c7415d8032057410781a482bb165c0ae41a5868215e20cec02d0972191c0ccc5f50e9616320c5c4b902ea04d20bdc093018905d6107865082d3120c00c4163841e1a520aac399082a104c12181a505710346181809302e5014e1f7805281571bac3984019803200b405584b90c8e155a00cc02d015612e432380d108ba1c8435c84650896084425c8155044a00642fa86d10b19055625384a505320d1c1f782fe81a31cb4055802d0972191c063872302d2006401684b90c8e034430340e38896082c15940d1805a0da43078117033611d41ef80d10a6612bc20184b103021ca40aa8417051210bc0b180e3043505a625c847f02d2129c2528299068e0fe41e48135000b070411080eb000a003c03d86c682d3089409ac6470ae502ae1a0802d015612f43238612821f12f432340c78c7a01b2055c3410aba1cb41a0815d0aba15e438485930c2e111c055860d070e031c14d85fa818f0c0c05986c505ea1cac35540ab83460edc025811b0bbe171c29e8093021e0f74063842b08e607c40f784f5015604d426540c78bbe171c29e84af0962100c1a9857b0bf60c0c05986c506be031a087c3b70236177c2e3810f082a0ffc201819d060617ec2b484410c8105260a480390cb1059e10c80ff027105962238387059a1c620b1c04306ed05761a0861280b31844227814302d201620a0c1bf03fe080c0778079041a025c11680a5031600840b140e9834e03a40a0816481d3069c074806280fb04a403e410789460dec23e8366819b00c41a783470902131439b40c3889a1c1203ec4bb00f902be25d846708ea0df41128031094a0d1c262407d87e2087c33a405980b207fc07781a700c60664211402d805a041c16d801f0ade0d0430282250b3e11d4057807d0aa616d42e784b102ba162406180cc82bb024c23a81b709a2086c362869101a60d840ba817b09fe037419f84d8820f00b403e855305b6007c2b783410c0a02bc08680cd041e1c4c36d809703c6162400c81c5014a05740b3407d805a033401682db003e15bc083814d06821814112801901ee01f42c4813b0cc21b440538133050a17c2083c02d019a00b410281170bfa0b6c00f856f021a1c4c2c4814d046a181411785ff088e1c641c383ef07ee0964083801908ea02a60548660820f11f40e081fd03260c9c1d5854b044206540834235805a1a4c1e887190bfd08c60928686840b0b6c01680af0682181204bc1c10a6d010604b804082a30b5c05c82fa82630ffc33b40af840a00b411880f7015e083c09881a10caa1802098c0c30b12083c0a686570c0204c4112815082e702cc0624131829a04c40a8c59f08ea06dc33084d10d221b44027821b096205cc069813906c213bc272413188fe070419e81e30a3e04a403d85fd04420f7c0b6817c81871b2c2ff40af8aa601f42c4819b012614ac2da85cf01860c5c04780c5046a0de405780b309fe0b1c34740c382d60c0c061407d80fa0894242801b093e192203ec20b037e112c24281130e26009c052800f00f201f40988635040606540a58649070e07f422284910035030e13c80a70186054409982858d5e17fa13cc5ff086609e2118c02d019b06c43014083824e048400a4069837e079c0938121041a080405c82d70a1e020c0ca8662805b0c2c049833900d20c2c2e6802c816f0a941bc823508560332034c069019500b6185836f06320c2c01682a505c61b3c1428231016d08d63428378816f02dc15d84fb09f2136426a8471072d081600f856f040a0abc19c8234855f0c2c25b87210b9215b211ac01f0ade15d418585630a260c641b7836b055e0ac415a8359016e15b42b9842904c21bb416e4205803e)) (q (ReplayFast.packedGroup 6 0x1c9c080801b0b2e052a00dc20b089606fc393805d032a1c9431a400181ae000404784490036120c1aa87210032124c24e849f003e193c36a8745059e1bbc042825304c215cc02f862906f9017e051800f039a01ec03c844505f60e4c14083cd06ca03cc111401b811e000406b801b0032007c07b805f02d3084427e405f8002023c224801b01ae006400f805f06fa11d40b484b106a61374130860706ae155a0b4c5730157056c2cb405f859e071c319805f015615ca07bc19b0e41006e04784490002035c112837d08ea1c2400d82cf0dde0984258835305f6029c09d858c8037035c00080f7044a023c242801b093e1c82047c0d702d2023c106818e811f023c0008225041e0df40d985970bc106ce06b8001044a0df40d981698906023e0008169011e066c22e846508961c6c385419b893a127c327408f81ae023c0cd818f039216dc0e8c5510bb2150a0cdc1690002035c112837d08ea06cc38b85870bea11dc32380a908c6127c0ee8680811f02ac0b4844b0e12072416d80010a8215b42b885670ac60c141ac81170336023c19880bd08ba12dc2ba83b707be012c379839e8393035c2a985fd05f215ba0b4c0d701c6035c0d78001044a0df438b80190bc5023600c854e8003035c00081690c0a04d424185930bb217ec22482cf06aa15e429f80a70c4e0bec04680c106a60f6a0b4c0010bae07440e48168844f17c43a5858882d308d406b81b481c7006400f400181c6035c00082370c0a185c09a8251044e09442fd87170bb20df42c9844b038e11741378263070e19e42d3816908da18b211bc00103a2094411b822789fa0b3c17481dd044d08de2e981d10002038c06b823704f2063c142828704de00ec292826303ba040a143c45d08ca076c38542858b1e17642fb42798e12089a137c2510e9e09a4162841b00921c54325423781ae17c42b78709046e1624195868b0d8909162c285d10db9074606b801901161792000c0d70452091400086050c1a157408c86cd0b26112c23181d102b6184a0e8c60d023217ec182861306b2171404281d106d610ac218832b0d0212b2000c245039e035c114800104de13f40ad821084df035c13785fe80030004137c66f0a9900062a985f10a5616d42e7800084b317ec2ec8592848b035c11482450af2181438485930bb217ec16785690c25091623482450cda15c2122c0d70e1208fc06b82290dde098411742438cde155211fc1b5046b19bc0ffc72f0be506d633785fc826b00642f740e381ae103401984c101c61c8409a81b5003e191c128846508ba098c134815f0e1506d606b840d0982191409ac0d7081a130409a81cf08ca11742258210826b035c20684c101c61c8409a846508ba112c38581db031d04d601985ef026a153a071c0d7081a1304323823481af08fc25c86470032038c06b85e881c708fc25c864701c607fc2dd8483039e16343a581b483ff02ac07141c98d261b841e8832b0c9d05d637c8730808b17a4130804481c708fc25c86470ae607fc11f84b90c8e0d3406b817501c608940b1837d0c1e181c2ab858d0da202640e485f4847f07fc11f822682c315e41218575058212f434a80c70c7a09ac0b085950849090e2bc81d50ae108fe01e8251047e076c0f085a508c508fe385865d03ba118a040c08106a908de128861f05da11040f08668807b058c01e80870c2d00f601e820f0b2e08d6309822f8cde181a01ec1a1028e18342ae83df076e045c0c48417073e00f438041ff83fe03b625c801901d907fe1148227003217bc0ff816382c6031a0ffc1ff0a9e17a4115c44706a908a600c85ef043b19bc2f34155837e08240aa42178e2e0df2106c095040f1d2c12e856c812b157c2c380950b1106d62f9811f0ad902ee222849101761d120a0c43f08f611f40a041b38be21b442c4401f803e15aa0d7c0190bc9055e00c85ea812b0d64048868f03a50006315851b0b8a06cc0da835d012a000434983e907b213da0aac6370761047e08f873081fb111c1c3810f0b2e1bc438783a902ae055200ec4690e5e161c2d88527035e1b34349867f03a6007407e84af0112132c1df832e840b11a4341856c84070fcc1d04201811615ba0d4c44b059e09ec31c81a90cf602e418d83230e8a1cfc11c86c105f901be1678449035201bc390409d8d2e043404e41ff803217ac09ac1a3026a17a20fec0190ad507ee2a685fc839309043a241c58e7e096a0c9c5530e5e15420c7c56d0abe17642b740158142027c00a4189822e1cea0c3c38907d505fe1a283ac82f315dc08f860a82cf0a1c3084165897610b20aac3c70e31035e1a684b901ae11720a0c25705c904d623484af07fe1a4c1e8840f02c903b632385e881cb00642f440d78872187a06ac11f0a8d034609983ff088e18c2061c625069a12ec26285bf0c4102ee1208099876e045c1ef839e810f19bc304408182521c2a03fc44b0d6101a60db86610d2212bc0c383c302ce101c2738506806706c40348093006601fc00c862701ca164203fc0190aed01a60d88033012600642bb85c50ab500ce0d880bb00d200cc00c80650b2101a601980190b2203442fc404f8d561b12019c019026a00cc2ad820905b6013c2fc84510c22050c0a0833d00d1013e18180190066156c10481bf0126184422786b2806706c401980190b22013c2fc80190c22) (ReplayFast.packedGroup 6 0xbc00d8015021e0692010c021002a00642f185850e9607f2010c01b0456001a00dc0210002039400d803b002a010c024c207031d010e010800101ca006c01d8027802a0252010c00101ca006c01d80150042001a00dc0e5002a006c013803d005e007600e85fb0e9615e200ec205003a0a8c36e403d844e15ba017c5890b26157c2c0801c804f005400380010043083c31b83550876078c28f850d0bb2142200dc01501ca006c2fa858d0e9615ca00dc0070002083c3a381630c6e02041aa843b03c6049c041850103aa145a00ac483000f0084013801b000e1bbc13080150aad005e1c582de802b006c00381690036009c22482cf04f6005c00a84fd0e42104426981df0936027c12a40158042005c013801b0092001c37782610bfe183c39181a30b7a14cc2c68607023604dc0214007804e006c01080ab0aae009c00d82cf0892008400b80070e4210440d484d30e120d441a4849b09221c5413983370ac9001e01080170036009c2248001002a001c1be857306ae181a003c2cf038e18cc0e3847f005e0e4c00780070212028c31280ea805f071c14083cd01d6088403d81ca802b000400b802700361124024864904161c4c0df81130c6e028401e8015005e140201ec2cf020a111423d847d09221ad4009402f859e140c08280ba8037006c01e82110b2e005c013801b007a084432a802100ba098c011802e807b009c0108017089600f402f85530aa2085c23f81c700c2155412883870cf218b41fb805280c3006c02f80210aa615441ac80d50a81017e013803d0c8e005c00d800100be094433c849b091e187c17682d1010a17140ae405f802e112c37e801b00be01842fb86090aea0d6406a406180be0a9403285b90be60c141ac80c90d0602f412f847100c1019602f81a3054a0edc0258065060a0d640648683046602f4030825e80cb006c032405f804e00f4010801b00bd01962b682f90be5017e2b78731021a046435285fc807b008400b802708961bf400d82630046155c017c72305b617fc01785f70b9615d2017c1a3054a17d4182868304661cd43038471023600ba00dc0270042005c000801b00ba00f422386ff08c6017c03285d90bee01b435281df070101b62ec81370be6149c2d881a3076e046c021c0b700860622032c5870b0215f42c7830506b203242598683017a097c200806188e6136a02fc0010036008402e803d002e1bfc2f886010e66162405985cf0b6a14ac02b804f0bfa03440f9405d83a2154a01ec02704c6008c000801b004200f40138017000212dc37e8435094a129c14c83ed069205c438685d9064900f6152803d0be214ac2da86010e6617f402b8588807b17d42ec858c804f008401e802701c500f601e801901ca01942c24049896e1c82013c03d0002082c38981130b2e009c052820b001e079201ec017004200040d780e302d600f400c85e30bb2161201ec08d0226021418b842102ae00642f185230b5a03141ac80b1067616a2010c0170002008401dc34d0dee10fc23d847d006b1cfc172824b0505008607680178042005c2bc85b70ab9005e0108035002e1c2400c85ef0dde09843094017804200d400080190bde005c01e4021806a008401d80e309fa08440ad8021009100ee01a80210e1200ec37782610093022c2ff403b806a1c2400c8244804300d401d80490042017422482cf04f6191c1308671010e01bc0a280b90579008616784fd0e420944208821105d20dc41b9815104da0084051405d818e00ec02e4049807600d40fe80190bd2098403685eb03aa179c04e837d02920a6a01dc03500be00ec130870900dd00ee0b18001006a017c079801788920b3c13d84fd0e4210443298371002e077c36140358076018430280350af2038c024860d0aba04642fd83590a8d018601a803b01c60184024c25100461474131852508ba1a9433c82110982106420d84ab0e3d008e128826904ca01c4024802300421972030c03b0cde07ea01dc0350076023c108859704c6184c0308251010e1192047c08f0aba00ec01a857908960be4306825108ba021c13186a5021a1cc2047c44b0076023c06b82510cf20f441c386a508d2112c257848d07fe0cac25583a90c3e0bb416980270475035e063803502c2051c0ba408f8076098c030825108ba021e134826500e201241b981f880c3031c01a805d82c2035c0ba403b826a031c02e4035811e021c38480350c8e165c260840d007603dc030819280771a9413781df00750186234814b00c219b40ff40618be216d403085fc829719bc2c54035811e021c384800104c600d411f80f784b21812043c08f0002006c07b84470b2e021c352838703be13cc01dc03b02050406220838f0389021e07b80010036023c04382430ab9021e0b180870bbe171c29e85fb0c2e18342c981a300af0edc02781370d8a100408d81b90d1e06ec265835d06be133c27a83dd00ad021e0b18101010d0186059869307ca0f5402781f301360182080c10106fa07542f986d10b15040622381c10202075429885f30166013c36281f307fe1a2c099832b0cce10f41c782df0d0104060ea858a81ef00040b1808f04c603dc01ac25104d2099401a80710ca6028402440f78c2603ce30780d783aa181a047c13508d200642f1805f0d0606ba02fc16300bb051c0ab401b88961c4c10581bf0226)))) (q (q (ReplayFast.packedGroup 6 0x151417340598002115c30840518002184401dc36900a200ea02bc5d50b7a14cc01fc46f08aa121c244828f036e07c40f7821b0432038403a8315030603fc1e0862309b2190c36c80d909c613ec01f81390dca053c15b806a80a7184c29a8307009a17d43a2805300ab12ec2828363009211ec1f6862080a7187422a4051861e17fa027c60707720f9c08b86ac809b0c3c18385ff055a17d2025c091003a17a422b871d060e0cac20885f48093094c125831e808b1134167844503860712021c2e705da0b3c16982530b6501061c386a50c3e1a8c09180f8807b009422682cf04c219c426e80f106ca0c8c18d81c50202070c222400188a6000201dc457000900ae169802b069a0712018c47f094d00be1a682e48057072c2bf40298d4a0494096823a804b15fc01285f8804f14fc06086268033006408e8560804b0c14301402184ae080a00cc54903a6022400c401f81ba0a44245401d8362001200dc4690d2604c425740198222132a00ac65b0009001e2b982610ad900160038001000a182c0b38014800b001c00080050b22006430185d905b600743084019802a00640038001019a1854002859105b6184400d801d8bf206442b4401b800200142c881a10bb614e42e180b30da2013c362805703e6100420181b90d1e04e41ae84e309d205dc26c4019800200642bb800504ba164200cc001000a164400382db002a08941be8475036e00640fb834d0932128430185d90bf2064409d8691095e12c4053816d07fe0d4c00d83ce803300040028591002a08941be81b708ea001c16d853b0032180c2ec85f903220b9c0e281e103b204ec33086910962029c099816d06a6042c00dc43705f500660038001000a164400a822506fa06dc23a82db0a7604ec33086c50d2212c405381330bf206440b683530a3207140d682fb03c2102a002c001002a001c0028019003a0d240fb84ed0c7d00660008015000e001400c841103ee128431f40198002006c2bb8015000e001400c86030bf20c141ac809104a21cc408686a501960db413180be8037000400a8007000a006430182db037e006c00e832b06a207dc01281f50bf206442288564803b000400a8007000a0064301841108c217e423f82168037000400a8007000a006c00cc251069a006430f82d109da0e82002c0010c160014010801f037e00043018015000e0b6c29d801b003a0cac1a881f703ea00942fc819108a211141c882df03960ba41298514804b0c14317401d8062009400e84a8804b14ec262841905a207142558610803f00043018615034207b400382db0a72170c1ef801b02aa156c08b83b7009a05f40c0839f02a604540258415030a03fc02885c100fe16a41238029016a0bca00dc0010c0607b400382db003617e42288028803700541128216800b000400a8007069a007c0028615018612ec16080cd010a188400d84c505a200942bb817903ad009600380010a7607740e281990c210016000860b000a008608f8576800b06840008015000e007c1a6800500420df2002c60b07be08940aa855b022e02640be824102da0b941688004804306fc0008015000e007c1a6853b08ea12bc308807f07fe040422282d309560b7c15382ea803f0d3400ec43f09e207d2003c015000217b40198615000e0fc400f8591005a12ec10f8675021a1aa400e8576803f00042f6802d000217b40198615000e00541f884bb043e19d4086801f0d5215da00fc015000e00042f680330c2a0fc425d821f0742090433a802b019a0b04212841f031a024c118807d044a076c0d5805500e608b40ce85f9020e0c0c35f4007800217b400380010b2200742bb81790d99007600080330c2a00b41608015097602bc066822506fa06dc00e86c50bf2006c25a83ff083d006e25d84c509421a82003c0010bda001c2bb81790d51001e00085ed005a00042f680330c2a0b0400d8303000d006e00080150bda00cc30a82c10976182c00d80078bf2001c308401d858212ec1b480930bb6170c1a9837506560d3c1a384df019e036c06e848101a601441de8270803700040198615058200540df80af019a08941be801b0ab6082402c401b81260b2400085db0a72170c0de82e105160b2c0bd8317008202b423c8249033e05bc1eb840507890066220838902fe187a00ac0150032094400086190dc21a4c19583d10c99005e1288129074a197421b843d002d0066000860b000219bc30c4015800217b41a08618800f0984275814504ca09ac28a824f004900060008007002a120c00c85bb0dde098422483550ae609740038001002a120c00c85bb0bba1bba00cc001002a0b3c00d825105d2021400e8627003100760008015059e006c12882e9010a10441958007090611241aa85930e3a157a00dc01b04ba00660038001003211241aa82010af1006e00384830296164a00cc00700020054224848306aa01bc130858d04ba15ca00ac007000211241aa8015003216ec00f4015800e0004224835503fa00641148483008a1612000c01b088e008400e80010076001c1aa80150092006c2238021003a000401d800706aa009a00ec0070036111c010835508c6191c00a802f003a00f4021825101fa1a94095812302be08ec13682d306e6187a021c02f04ba0054003801b088e0d54017801d02c200f2017c01b000e111c1aa80150b26) (q (ReplayFast.packedGroup 6 0x6fc104808103ce099c041403980ce021c01c82ec80971cfc15582e6808f0b3c173873f00ae028a020c01d0bd616dc2ac800d88aa115c18385f7059e00ec027800d00b601ac0ac8052807b01b430f403985a6094c031400d88a61ce4025804f007600e417b80f100a2003401e8065032e0104023826b061e0222006c00d00aa062a028c01d0bd5012e025805100790156048804f05260cb2026c079012500d601a80948087019c251403f802e166c01f85eb0b3615ac05384750086161405a831d00dd010e0138456807f11ac02185ef08de148c2d680230a9e00fc2c284af07fe01bc10e4043890a01d4034802d80f2017a00bc037002e002c002802d0086153c0948059074a0a5c026805507de026425382250b3611d425783ff00de01942c286d10bc5013600583fb078e019431d85e28087001401680a4806f11ac002402d802e00b403885ef0252165402c402d816e153a00bc21d0bde02bc20680b70172005c02e847b013201d200bc0af0bde153c20682250b3601d401680990b0a00340268017008600da05cc00108d617b205bc001004617b2034c08f00d2125a057c0af000902d600a85e6815f17ac32d85e6812300ec027829480eb00142f78075015e11ac22b83070bc601e4048800e80eb01d425185ee80eb17bc23e846700e902c602a842c80eb00142f780af094611ec24b8457061e01d4188800e815f0fd42ce405d8bd61a3425284a705320fb402e406f802e01ba04ec3070bc502660478069005d017604784968047115c187830d060e02bc01185e30dca17ac01d804f00f2017404c824d092e0b5404882f6804702bc183830f029a1b9400582510052014c011804f0bee169c34d809d011b0b44046861e815f0c340a680af08a6131c22a40af860e0c3c22a83b90df602b62f98049859e00ec027804905ed027e0df80170889011603d804480ab027c23d847d00aa00ba01fc2a5007d02ae15284d881530a9427a406f808601ba04fc09f08fa11ec1ca83f7053e00cc24b40a7803a153c052c6e50bd5027e23d847d04ae10f404f83a081430fdc017c01100260024017409f892a050204ec013025d02660278264809301e4048804f00ba0124132402980520944029826904ca04a409686e8804309dc010409586d2130a007c375001d024e1bf800e81230d8c007408f868e003a046c345001d0226161800e80f30b040074075857e003a036c34b001d01a61a7800e80cf0d3400740618976003a02fc04d0d3d00d625d8034804b10fc23d847d004900f601d804f006100ae0158061078e017a01ac00508d6003e01a800b003a1794007869307a21a2201ac1b5001d00a6014809f00e9003e002800f0ade00742f28453007a115a016c47500d100960b88034801f003c2db8552801f00b400780010c0a180c03384570c0601b40b8805d004901b62bf874500ba0122033c45705a20d242bf873f0c4a00e401d804f00f2019c0368520805b003c00086050c0600b400580890d1100b601685fc811300b42fe83ef02e2000a016c65b0c01003e01685e48007000c007403d800600f2022c00300890126001804880f7000c03d40878006071203ac00300e9020e00182de8103000c32f407f8006069a031c003047901060018062805f000c13a827d04fe010428b8001005e1202020c003003a1444020850b047a151412d4041839e00740208510805f00bc22b4041800608e411e80a305d100be0018239047a0c342d7802f0a21003e020800e807b00f40074045808a003a014c029001d01f6054800e80f7040400740778d32003a03ac103001d01c626b800e80df18c4007406d828a003a035c6f1001d0196320800e80c31c3c007405f8cf2003a02ec45b001d016638c800e80af13ac007405580ee003a029c6a5001d014609f800e809f0984007404d8812003a025c38f001d010e0a1800e8077113400740378756003a018c3af001d00ae1d4800e801b0e34007400b870e003a001c00508ae00c40068003006e002c2d982cf0ce200aa018c00d0006002c0188510807319c40074031807200dc180852901f6003a015c00d0006002c2814017889e003e0078573002e184c00086110056012c303402b802e184c23480170c260f9c00b84870c25005e02e80010c22115422b80010c220c1c2fa82cf00a217fc29a804d069a187402a82e4801f017401d800f0c2608940008611002e00c402885ff0976183c00a860700ae014c22c4017801e184c1a680510bfd003e021860f00a217fc0008611001e005c2ab804f042600742f4802b0c7617d4167861f04a20d2c1a282e905fe07840c3401780ba14d401d81c1002e08ba021c0010c2200ec0e08535081a00cc2f480430aae115400b861c808700043728610807700142d1803b0bfe010c02e4057869a14d40a081650c1e0eec2ab861f0886005a021c00f0b1a015c309834d00a6115a015c3850c6e14b40f580a10a05003e02c801d0bd2027c0008611001e14d4021802b08ad010e00e85e90c26115c2a2804280b3016402ec01d0bd101660008611037e14d402c80a10a0601741048121027a005c303845708aa0c1c30d85f501d21144077405d8002184402c80a10a06155c02f805d071619a202fc52d00bb0ff430340598002184402885ff00ba184c28c85f5060e016202ec0010c22016418385f5059e) (ReplayFast.packedGroup 4 0x1940164011802e15ac00285ef006e003c0288011002a179c22b8307004e00ba00bc5ef0022153c00b859b0066179c0948097041216140028457005a002c01840338bde00dc007801500a1008622a8004802f00142298215007e17bc01a85ef000a114c10a803f0d1a00442a780b5001e11d425783ff001601bc019807d027600ec00b4009811a094403c874f0d3600240108441007900be2a785e30b0a013c03b402b8076013c015402d861a027200bc5e301661612007c061002e023c0168079001e0d4c14e8422805b00b40308017011e0132016c061002e023c23e802d01ce003c20e84a2805b01cc07a401780c200bc0218061002e00b402e801d023e15aa016c061016200b404c4017803a005a021c0250085017600e85e6805b0184016403f807e17b2019c5850066163a006c559000300742f58001001a185202dc0170ad500c6027803b0062019409983ff0b3100be1f683f5005d015e1f780a080ab0cac03386e10c19012e1838172802701042ba401180460012004c0130012004411d4007800215dc22b80010aee0c3c183856d061a15ac02a80070076019c167804b0c7101560008577061a15ac183856d00ae104402a857080af15142bc4055800215dc186856b060e15b4187865b009215d2015c00b0055014e16782d30872))) (q (q (ReplayFast.packedGroup 3 0x1400786fb08a9003632d800c80170084002860d0022114c1da800b000a115c2358049060e17ea00bc43f00a5002e00087388007000c00240098686007a001c457002e0074005830f060e0024020802300320f84372800306561232001c00b0822000c2a84023811a019c30f844100ae1a2200cc30f003a002c00b8009060e094401585fa802f00740058017023e073c22b8037004e0c1c033858b008e17ca00bc11f0b7214bc00b860c80230074005c011043a002c00885ad0a46005e34983d907d211a436e801909120c4c054400b800a002c011854e801715ac008805b025212140028453097e002c02c841908ae) (ReplayFast.packedGroup 2 0x22c000c0010016000c2bc400b800200dc002800f0026000c00a85708003002c00680370022019c012800100f6006400b809e803300440128067008a17cc002858b0096021400c82250da2168200cc0670072132409081e880030014007865b000100360058005003200dc00783fd00190066002846b0aaa)) (q (ReplayFast.packedGroup 1 0x22c006800b0daa02141778001028e18242dc807908d200241e9809b015613fc00d86dd00fe037c1b0400d800215543728609011618ec056400b80aa) (ReplayFast.packedGroup 0 0x22000c0038029000219bc002805d001218ec2f940098002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2331718 : (runProg 5 (evenMask 217) (s2331718,get4 s2331718 0) p2331718).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h22 h28 h31 h32 h51 h58 h59 h63 h64 h100 h108 h116 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u78 := (R u14 Z652 14)
  have u16 := (R u32 (R u14 (R u12 Z770 12) 14) 32)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u96 := (R u32 Z1606 32)
  have u160 := (R (R u32 (R (R (R (R Z1629 u16 16) u28 28) u30 30) u31 31) 32) u64 64)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u212 := (R u160 Z3617 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u181 := (R Z3809 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3864 u216 216)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u5 := Z3893
  have u69 := Z3894
  have u136 := (R Z3395 u211 211)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3510 u209 209)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s2331718 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1390,(R u63 Z2808 63),Z4149⟩,⟨(R u65 Z431 65),(R u101 Z1901 101),(R u121 Z3149 121),(R u65 Z431 65)⟩,⟨(R u65 Z840 65),Z2226,Z3755,(R u65 Z840 65)⟩,⟨(R (R (R u22 Z1102 22) u30 30) u150 150),Z2488,Z4039,(R (R (R u22 Z1102 22) u30 30) u150 150)⟩⟩,⟨⟨(R u65 Z63 65),Z1498,(R Z2908 u116 116),(R u65 Z63 65)⟩,⟨Z486,(R u37 (R u7 Z1971 7) 37),Z3204,Z486⟩,⟨Z892,(R u101 Z2313 101),Z3920,Z892⟩,⟨(R u32 (R u22 Z1197 22) 32),(R (R Z2588 u116 116) u122 122),Z4059,(R u32 (R u22 Z1197 22) 32)⟩⟩,⟨⟨(R u12 Z155 12),Z1712,(R u121 Z2942 121),(R u12 Z155 12)⟩,⟨(R u12 Z550 12),(R u100 Z2054 100),(R (R Z3314 u96 96) u127 127),(R u12 Z550 12)⟩,⟨Z948,(R u14 Z2348 14),Z3981,Z948⟩,⟨(R u121 Z1268 121),(R u37 Z2710 37),Z4096,(R u121 Z1268 121)⟩⟩,⟨⟨(R u71 Z332 71),(R u100 Z1799 100),(R (R Z3101 u108 108) u122 122),(R u71 Z332 71)⟩,⟨(R u7 Z716 7),(R (R Z2141 u58 58) u170 170),Z3430,(R u7 Z716 7)⟩,⟨Z1013,Z2404,Z4018,Z1013⟩,⟨Z1331,(R u22 Z2768 22),Z4129,Z1331⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1422,Z2833,Z4154⟩,⟨(R u12 Z443 12),(R u37 Z1909 37),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u12 Z443 12)⟩,⟨(R u65 Z856 65),Z2235,Z3854,(R u65 Z856 65)⟩,⟨(R (R Z1151 u31 31) u151 151),(R u121 Z2519 121),Z4043,(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z70 65),Z1590,(R u57 Z2924 57),(R u65 Z70 65)⟩,⟨(R u12 Z494 12),(R u101 (R u71 Z1997 71) 101),(R Z3209 u122 122),(R u12 Z494 12)⟩,⟨Z905,Z2325,Z3924,Z905⟩,⟨Z1227,(R Z2641 u116 116),Z4063,Z1227⟩⟩,⟨⟨(R Z188 u76 76),(R Z1735 u36 36),(R u121 Z3028 121),(R Z188 u76 76)⟩,⟨(R (R (R (R u12 Z571 12) u16 16) u28 28) u140 140),(R u57 Z2067 57),Z3319,(R (R (R (R u12 Z571 12) u16 16) u28 28) u140 140)⟩,⟨Z964,Z2361,Z3986,Z964⟩,⟨(R u121 Z1276 121),(R u101 Z2736 101),Z4100,(R u121 Z1276 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u63 (R u57 Z3106 57) 63),(R u7 Z341 7)⟩,⟨(R u71 Z742 71),(R (R Z2167 u108 108) u122 122),Z3519,(R u71 Z742 71)⟩,⟨(R Z1021 u116 116),Z2435,Z4024,(R Z1021 u116 116)⟩,⟨(R Z1339 u122 122),(R u22 Z2773 22),(R Z4135 u51 51),(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1441 u76 76) u96 96),Z2865,(R Z4159 u51 51)⟩,⟨(R u14 (R u12 Z452 12) 14),(R u37 Z1915 37),Z3187,(R u14 (R u12 Z452 12) 14)⟩,⟨(R u22 Z869 22),Z2276,Z3900,(R u22 Z869 22)⟩,⟨(R u71 Z1169 71),(R u121 Z2532 121),Z4047,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u37 (R u1 Z1666 1) 37),(R u57 Z2928 57),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u12 Z500 12),Z2025,(R (R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64) u191 191),(R u12 Z500 12)⟩,⟨(R Z913 u86 86),(R u14 Z2333 14),Z3928,(R Z913 u86 86)⟩,⟨(R u57 Z1242 57),(R Z2645 u116 116),Z4087,(R u57 Z1242 57)⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R u100 Z1752 100),(R u121 Z3041 121),(R u22 (R u14 Z267 14) 22)⟩,⟨(R u14 Z605 14),(R u121 Z2096 121),Z3328,(R u14 Z605 14)⟩,⟨(R (R Z991 u28 28) u148 148),Z2372,Z3991,(R (R Z991 u28 28) u148 148)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2753,Z4119,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z367 71),(R u37 (R Z1888 u5 5) 37),(R u63 (R u57 Z3116 57) 63),(R u71 Z367 71)⟩,⟨(R u71 Z749 71),(R (R Z2191 u59 59) u171 171),Z3661,(R u71 Z749 71)⟩,⟨(R u22 Z1027 22),Z2464,Z4028,(R u22 Z1027 22)⟩,⟨(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),Z2790,Z4140,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1469 u30 30) u31 31) u157 157),Z2887,Z4165⟩,⟨(R u12 Z456 12),(R u101 Z1939 101),Z3194,(R u12 Z456 12)⟩,⟨Z879,(R Z2299 u173 173),Z3907,Z879⟩,⟨(R u71 Z1175 71),(R (R Z2562 u58 58) u178 178),Z4055,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u101 (R u65 Z1692 65) 101),(R u121 Z2937 121),(R u71 (R u65 Z126 65) 71)⟩,⟨Z535,(R Z2033 u36 36),Z3302,Z535⟩,⟨(R Z940 u51 51),(R u14 Z2342 14),Z3933,(R Z940 u51 51)⟩,⟨(R u57 Z1250 57),Z2662,Z4091,(R u57 Z1250 57)⟩⟩,⟨⟨(R u71 Z327 71),Z1758,(R (R (R (R Z3078 u28 28) u58 58) u64 64) u188 188),(R u71 Z327 71)⟩,⟨(R u14 Z661 14),Z2112,Z3385,(R u14 Z661 14)⟩,⟨Z999,(R u63 Z2388 63),Z3995,Z999⟩,⟨Z1320,(R u22 Z2762 22),Z4125,Z1320⟩⟩,⟨⟨(R u65 Z415 65),(R u101 Z1895 101),(R u57 Z3124 57),(R u65 Z415 65)⟩,⟨(R (R Z808 u78 78) u96 96),(R Z2218 u108 108),Z3689,(R (R Z808 u78 78) u96 96)⟩,⟨(R (R Z1072 u69 69) u86 86),(R Z2484 u108 108),Z4032,(R (R Z1072 u69 69) u86 86)⟩,⟨Z1375,(R Z2802 u86 86),Z4144,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1391,(R u63 Z2815 63),Z4150⟩,⟨Z436,(R u101 (R Z1904 u69 69) 101),(R u121 Z3150 121),Z436⟩,⟨(R u65 Z843 65),(R u12 Z2227 12),Z3756,(R u65 Z843 65)⟩,⟨(R u7 Z1141 7),(R u57 Z2493 57),Z4040,(R u7 Z1141 7)⟩⟩,⟨⟨(R u65 Z64 65),Z1499,(R Z2910 u116 116),(R u65 Z64 65)⟩,⟨(R (R Z487 u76 76) u78 78),(R u37 (R u7 Z1973 7) 37),(R Z3205 u122 122),(R (R Z487 u76 76) u78 78)⟩,⟨Z894,(R u101 Z2316 101),Z3921,Z894⟩,⟨(R u32 Z1200 32),(R (R Z2589 u116 116) u122 122),(R Z4060 u51 51),(R u32 Z1200 32)⟩⟩,⟨⟨(R u12 Z158 12),Z1729,(R u121 Z2944 121),(R u12 Z158 12)⟩,⟨(R u12 Z555 12),(R u100 Z2055 100),(R (R Z3315 u96 96) u127 127),(R u12 Z555 12)⟩,⟨Z952,(R u14 Z2349 14),Z3982,Z952⟩,⟨(R u121 Z1270 121),(R u37 Z2716 37),Z4097,(R u121 Z1270 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1817,(R (R (R Z3102 u108 108) u116 116) u122 122),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z720 7),(R (R Z2143 u58 58) u170 170),Z3500,(R u7 Z720 7)⟩,⟨Z1017,Z2409,Z4020,Z1017⟩,⟨(R Z1336 u122 122),(R u22 Z2769 22),Z4132,(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1424,(R Z2856 u127 127),Z4155⟩,⟨(R u12 Z444 12),(R u37 Z1910 37),(R (R (R Z3183 u30 30) u58 58) u190 190),(R u12 Z444 12)⟩,⟨Z859,(R u12 Z2236 12),Z3866,Z859⟩,⟨(R u71 Z1163 71),(R u121 Z2523 121),Z4044,(R u71 Z1163 71)⟩⟩,⟨⟨(R u65 Z71 65),Z1591,(R u57 Z2925 57),(R u65 Z71 65)⟩,⟨(R u12 Z496 12),(R u101 (R u71 Z1999 71) 101),(R Z3210 u122 122),(R u12 Z496 12)⟩,⟨Z906,Z2329,Z3925,Z906⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z2642 u116 116),Z4082,(R (R Z1229 u86 86) u96 96)⟩⟩,⟨⟨Z247,(R u100 Z1749 100),(R u121 Z3029 121),Z247⟩,⟨(R (R (R (R u12 Z572 12) u16 16) u28 28) u140 140),(R u57 Z2070 57),Z3321,(R (R (R (R u12 Z572 12) u16 16) u28 28) u140 140)⟩,⟨Z966,Z2366,Z3988,Z966⟩,⟨(R u121 Z1277 121),(R u101 Z2742 101),Z4115,(R u121 Z1277 121)⟩⟩,⟨⟨(R (R Z360 u16 16) u136 136),(R (R (R u100 Z1869 100) u108 108) u116 116),(R u57 Z3110 57),(R (R Z360 u16 16) u136 136)⟩,⟨(R u71 Z745 71),(R Z2168 u122 122),Z3613,(R u71 Z745 71)⟩,⟨(R Z1022 u116 116),(R (R (R Z2458 u16 16) u64 64) u176 176),Z4025,(R Z1022 u116 116)⟩,⟨(R Z1340 u122 122),Z2780,Z4136,(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1445 u76 76) u96 96),(R (R Z2880 u64 64) u184 184),(R Z4160 u51 51)⟩,⟨(R u14 (R u12 Z453 12) 14),(R u101 Z1933 101),Z3188,(R u14 (R u12 Z453 12) 14)⟩,⟨(R u22 Z875 22),(R u37 Z2278 37),Z3903,(R u22 Z875 22)⟩,⟨(R u71 Z1171 71),Z2537,Z4048,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u37 (R u1 Z1672 1) 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u12 Z503 12),Z2027,(R (R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64) u191 191),(R u12 Z503 12)⟩,⟨Z917,(R u14 Z2336 14),(R Z3929 u51 51),Z917⟩,⟨(R u57 Z1244 57),Z2646,Z4088,(R u57 Z1244 57)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u100 Z1753 100),Z3052,(R u7 (R Z317 u5 5) 7)⟩,⟨(R u14 Z609 14),(R u121 Z2100 121),Z3352,(R u14 Z609 14)⟩,⟨(R (R Z992 u28 28) u148 148),Z2382,Z3992,(R (R Z992 u28 28) u148 148)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2754,Z4121,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z368 71),(R u101 Z1889 101),(R u63 (R u57 Z3117 57) 63),(R u71 Z368 71)⟩,⟨(R u71 Z751 71),(R (R Z2193 u59 59) u171 171),Z3663,(R u71 Z751 71)⟩,⟨(R u22 Z1028 22),Z2475,(R Z4029 u51 51),(R u22 Z1028 22)⟩,⟨(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),Z2791,Z4141,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z1470 u30 30) u31 31) u157 157),Z2899,(R u1 Z42 1)⟩,⟨(R u14 Z457 14),Z1957,Z3198,(R u14 Z457 14)⟩,⟨Z880,(R u101 Z2304 101),Z3908,Z880⟩,⟨(R u32 (R u22 Z1193 22) 32),(R (R Z2563 u58 58) u178 178),Z4056,(R u32 (R u22 Z1193 22) 32)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u101 (R u65 Z1698 65) 101),(R u121 Z2938 121),(R u71 (R u65 Z127 65) 71)⟩,⟨Z538,(R Z2034 u36 36),Z3304,Z538⟩,⟨(R Z943 u51 51),(R u14 Z2344 14),Z3934,(R Z943 u51 51)⟩,⟨(R u57 Z1251 57),Z2665,Z4092,(R u57 Z1251 57)⟩⟩,⟨⟨(R u71 Z328 71),Z1763,Z3085,(R u71 Z328 71)⟩,⟨(R (R (R (R u14 Z675 14) u16 16) u30 30) u142 142),Z2117,Z3388,(R (R (R (R u14 Z675 14) u16 16) u30 30) u142 142)⟩,⟨Z1001,(R u63 Z2392 63),Z3996,Z1001⟩,⟨Z1325,Z2764,Z4126,Z1325⟩⟩,⟨⟨(R u65 Z418 65),(R u101 Z1896 101),(R u121 Z3136 121),(R u65 Z418 65)⟩,⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R Z2219 u108 108),Z3690,(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨(R u22 Z1082 22),Z2485,Z4034,(R u22 Z1082 22)⟩,⟨Z1384,(R Z2803 u86 86),Z4145,Z1384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1392,(R u63 Z2821 63),Z4151⟩,⟨Z440,(R u37 Z1906 37),Z3158,Z440⟩,⟨(R u65 Z847 65),(R u12 Z2230 12),Z3820,(R u65 Z847 65)⟩,⟨(R u7 Z1145 7),(R u57 Z2497 57),Z4041,(R u7 Z1145 7)⟩⟩,⟨⟨(R u65 Z65 65),Z1533,(R Z2911 u116 116),(R u65 Z65 65)⟩,⟨(R (R Z488 u76 76) u78 78),(R u37 (R u7 Z1974 7) 37),(R Z3206 u122 122),(R (R Z488 u76 76) u78 78)⟩,⟨Z899,(R u101 Z2317 101),Z3922,Z899⟩,⟨(R u32 Z1202 32),(R (R Z2591 u116 116) u122 122),Z4061,(R u32 Z1202 32)⟩⟩,⟨⟨(R Z164 u36 36),Z1732,(R (R u121 Z2945 121) u122 122),(R Z164 u36 36)⟩,⟨(R (R (R (R u12 Z569 12) u16 16) u28 28) u140 140),(R u100 Z2056 100),Z3317,(R (R (R (R u12 Z569 12) u16 16) u28 28) u140 140)⟩,⟨Z958,Z2356,Z3983,Z958⟩,⟨(R u121 Z1271 121),(R Z2722 u181 181),Z4098,(R u121 Z1271 121)⟩⟩,⟨⟨Z334,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R Z3104 u108 108) u116 116) u122 122),Z334⟩,⟨(R u7 Z723 7),(R (R Z2164 u108 108) u122 122),Z3505,(R u7 Z723 7)⟩,⟨(R Z1018 u116 116),(R Z2432 u127 127),Z4021,(R Z1018 u116 116)⟩,⟨(R Z1337 u122 122),Z2770,Z4133,(R Z1337 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1429,Z2859,Z4156⟩,⟨(R u14 Z446 14),(R u37 Z1912 37),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u14 Z446 14)⟩,⟨Z864,(R u12 Z2239 12),Z3868,Z864⟩,⟨(R u71 Z1165 71),(R u121 Z2525 121),(R Z4045 u51 51),(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1603 u96 96) u127 127),(R u57 Z2926 57),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u12 Z497 12),(R u101 (R u71 Z2000 71) 101),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R u12 Z497 12)⟩,⟨Z910,Z2330,Z3926,Z910⟩,⟨Z1235,(R Z2643 u116 116),Z4085,Z1235⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R u100 Z1750 100),(R u121 Z3039 121),(R u22 (R u14 Z261 14) 22)⟩,⟨Z599,(R u57 Z2074 57),Z3322,Z599⟩,⟨Z970,Z2367,Z3989,Z970⟩,⟨(R u121 Z1280 121),(R u101 Z2745 101),Z4117,(R u121 Z1280 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R u100 Z1870 100) u108 108) u116 116),(R u57 Z3111 57),(R u71 Z365 71)⟩,⟨(R u71 Z746 71),(R (R Z2169 u108 108) u122 122),Z3632,(R u71 Z746 71)⟩,⟨Z1023,(R (R (R Z2460 u16 16) u64 64) u176 176),Z4026,Z1023⟩,⟨Z1341,Z2781,Z4137,Z1341⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1447,(R (R Z2881 u64 64) u184 184),Z4162⟩,⟨(R u12 Z454 12),(R u101 Z1936 101),Z3192,(R u12 Z454 12)⟩,⟨(R u22 Z876 22),(R u37 Z2285 37),Z3904,(R u22 Z876 22)⟩,⟨(R u71 Z1172 71),Z2541,Z4051,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u37 (R u1 Z1677 1) 37),(R u121 Z2935 121),(R u71 (R u65 Z115 65) 71)⟩,⟨Z506,Z2031,(R (R u63 (R (R Z3237 u31 31) u59 59) 63) u191 191),Z506⟩,⟨Z919,(R u14 Z2339 14),(R Z3930 u51 51),Z919⟩,⟨(R u57 Z1245 57),Z2658,Z4089,(R u57 Z1245 57)⟩⟩,⟨⟨(R u71 Z320 71),(R u100 Z1754 100),(R (R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64) u188 188),(R u71 Z320 71)⟩,⟨Z644,(R u121 Z2102 121),Z3382,Z644⟩,⟨(R (R Z996 u28 28) u148 148),Z2383,Z3993,(R (R Z996 u28 28) u148 148)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2758,(R Z4122 u51 51),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z398 1),(R u101 Z1890 101),(R u63 (R u57 Z3118 57) 63),(R u1 Z398 1)⟩,⟨(R (R (R Z805 u76 76) u78 78) u96 96),(R (R Z2194 u59 59) u171 171),Z3665,(R (R (R Z805 u76 76) u78 78) u96 96)⟩,⟨(R u22 Z1032 22),(R Z2482 u108 108),Z4030,(R u22 Z1032 22)⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),Z2793,(R Z4142 u51 51),(R (R (R Z1367 u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1495,Z2901,(R u1 Z43 1)⟩,⟨(R u14 Z459 14),Z1958,Z3199,(R u14 Z459 14)⟩,⟨(R u22 Z881 22),(R u101 Z2307 101),Z3914,(R u22 Z881 22)⟩,⟨(R u22 Z1194 22),(R (R Z2565 u58 58) u178 178),Z4057,(R u22 Z1194 22)⟩⟩,⟨⟨Z141,(R u101 (R u65 Z1703 65) 101),(R u121 Z2939 121),Z141⟩,⟨(R Z540 u76 76),(R u100 Z2049 100),Z3307,(R Z540 u76 76)⟩,⟨Z945,(R u14 Z2345 14),Z3935,Z945⟩,⟨(R u57 Z1253 57),Z2700,(R Z4093 u51 51),(R u57 Z1253 57)⟩⟩,⟨⟨(R u71 Z330 71),Z1765,(R (R (R Z3099 u108 108) u116 116) u122 122),(R u71 Z330 71)⟩,⟨(R (R (R (R u14 Z678 14) u16 16) u30 30) u142 142),(R (R Z2138 u58 58) u170 170),Z3390,(R (R (R (R u14 Z678 14) u16 16) u30 30) u142 142)⟩,⟨Z1002,(R u63 Z2394 63),Z3997,Z1002⟩,⟨Z1326,Z2765,Z4127,Z1326⟩⟩,⟨⟨(R u65 Z422 65),(R u101 Z1898 101),(R u121 Z3137 121),(R u65 Z422 65)⟩,⟨(R u1 Z814 1),(R Z2220 u108 108),Z3696,(R u1 Z814 1)⟩,⟨(R (R (R u22 Z1098 22) u30 30) u150 150),(R Z2486 u108 108),Z4036,(R (R (R u22 Z1098 22) u30 30) u150 150)⟩,⟨Z1388,(R Z2804 u86 86),Z4147,Z1388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1393,(R Z2829 u51 51),(R Z4153 u51 51)⟩,⟨(R u14 (R u12 Z441 12) 14),(R u37 Z1907 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u14 (R u12 Z441 12) 14)⟩,⟨(R u65 Z849 65),(R u12 Z2233 12),Z3825,(R u65 Z849 65)⟩,⟨(R u7 Z1148 7),(R u121 Z2516 121),Z4042,(R u7 Z1148 7)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1552 u78 78) u86 86) u96 96),(R u57 Z2923 57),(R u65 Z69 65)⟩,⟨Z493,(R u101 (R u71 Z1988 71) 101),(R Z3207 u122 122),Z493⟩,⟨Z904,(R u101 Z2320 101),Z3923,Z904⟩,⟨Z1215,(R (R Z2593 u116 116) u122 122),Z4062,Z1215⟩⟩,⟨⟨(R u100 Z186 100),(R Z1734 u36 36),(R u121 Z3027 121),(R u100 Z186 100)⟩,⟨(R (R (R u12 Z570 12) u28 28) u140 140),Z2064,Z3318,(R (R (R u12 Z570 12) u28 28) u140 140)⟩,⟨Z961,Z2358,Z3985,Z961⟩,⟨(R u121 Z1274 121),(R u101 Z2729 101),Z4099,(R u121 Z1274 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R u100 Z1867 100) u116 116),Z3105,(R u7 Z338 7)⟩,⟨(R u71 Z740 71),(R (R Z2166 u108 108) u122 122),Z3506,(R u71 Z740 71)⟩,⟨(R Z1020 u116 116),(R Z2434 u127 127),Z4023,(R Z1020 u116 116)⟩,⟨(R Z1338 u122 122),(R u22 Z2771 22),Z4134,(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1435,Z2860,(R Z4158 u51 51)⟩,⟨(R u14 (R u12 Z451 12) 14),(R u37 Z1913 37),Z3186,(R u14 (R u12 Z451 12) 14)⟩,⟨Z868,(R u12 Z2242 12),Z3899,Z868⟩,⟨(R u71 Z1167 71),(R u121 Z2529 121),Z4046,(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1604 u96 96) u127 127),(R u57 Z2927 57),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u12 Z499 12),Z2011,(R (R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64) u191 191),(R u12 Z499 12)⟩,⟨(R Z911 u86 86),Z2332,Z3927,(R Z911 u86 86)⟩,⟨(R u57 Z1239 57),(R Z2644 u116 116),Z4086,(R u57 Z1239 57)⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),(R u100 Z1751 100),(R u121 Z3040 121),(R u22 (R u14 Z264 14) 22)⟩,⟨(R u14 Z602 14),(R u121 Z2093 121),Z3327,(R u14 Z602 14)⟩,⟨Z977,Z2369,Z3990,Z977⟩,⟨Z1288,Z2748,Z4118,Z1288⟩⟩,⟨⟨(R u71 Z366 71),(R u37 Z1876 37),(R u57 Z3112 57),(R u71 Z366 71)⟩,⟨(R u71 Z748 71),Z2170,Z3645,(R u71 Z748 71)⟩,⟨(R u22 Z1025 22),(R (R (R Z2461 u16 16) u64 64) u176 176),Z4027,(R u22 Z1025 22)⟩,⟨(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),Z2784,Z4138,(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1468 u30 30) u31 31) u157 157),(R (R Z2885 u64 64) u184 184),Z4163⟩,⟨(R u12 Z455 12),(R u101 Z1937 101),Z3193,(R u12 Z455 12)⟩,⟨(R u22 Z877 22),(R u37 Z2296 37),Z3906,(R u22 Z877 22)⟩,⟨(R u71 Z1174 71),Z2560,Z4054,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u37 (R u1 Z1678 1) 37),(R u121 Z2936 121),(R u71 (R u65 Z125 65) 71)⟩,⟨Z519,(R Z2032 u36 36),Z3301,Z519⟩,⟨Z922,Z2341,Z3932,Z922⟩,⟨(R u57 Z1248 57),Z2660,Z4090,(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 Z322 71),Z1755,(R (R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64) u188 188),(R u71 Z322 71)⟩,⟨(R (R Z647 u69 69) u78 78),(R u121 Z2106 121),Z3384,(R (R Z647 u69 69) u78 78)⟩,⟨Z998,(R u63 Z2385 63),(R Z3994 u51 51),Z998⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u22 Z2760 22),(R Z4123 u51 51),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R Z410 u137 137),(R u101 Z1891 101),(R u57 Z3123 57),(R Z410 u137 137)⟩,⟨(R (R (R Z807 u76 76) u78 78) u96 96),(R Z2217 u108 108),Z3670,(R (R (R Z807 u76 76) u78 78) u96 96)⟩,⟨(R Z1049 u5 5),(R Z2483 u108 108),Z4031,(R Z1049 u5 5)⟩,⟨Z1372,Z2796,Z4143,Z1372⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1496,(R Z2906 u116 116),(R u1 Z45 1)⟩,⟨Z476,(R u37 (R u7 Z1962 7) 37),Z3200,Z476⟩,⟨(R u22 Z882 22),(R u101 Z2311 101),Z3918,(R u22 Z882 22)⟩,⟨(R u22 Z1195 22),(R (R Z2567 u58 58) u178 178),Z4058,(R u22 Z1195 22)⟩⟩,⟨⟨(R u12 Z152 12),(R u101 (R u65 Z1704 65) 101),(R u121 Z2940 121),(R u12 Z152 12)⟩,⟨(R Z541 u76 76),Z2051,(R (R Z3312 u96 96) u127 127),(R Z541 u76 76)⟩,⟨Z947,(R u14 Z2347 14),Z3936,Z947⟩,⟨(R u121 Z1265 121),(R u37 Z2703 37),(R Z4094 u51 51),(R u121 Z1265 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1788 u36 36) u51 51),(R (R Z3100 u116 116) u122 122),(R u71 Z331 71)⟩,⟨Z705,(R (R Z2140 u58 58) u170 170),Z3424,Z705⟩,⟨Z1010,(R u63 Z2401 63),Z4017,Z1010⟩,⟨Z1328,(R u22 Z2766 22),Z4128,Z1328⟩⟩,⟨⟨(R u65 Z424 65),(R u101 Z1899 101),(R u121 Z3138 121),(R u65 Z424 65)⟩,⟨(R u1 Z823 1),(R Z2221 u108 108),Z3752,(R u1 Z823 1)⟩,⟨(R (R (R u22 Z1100 22) u30 30) u150 150),(R Z2487 u108 108),Z4037,(R (R (R u22 Z1100 22) u30 30) u150 150)⟩,⟨Z1389,Z2806,(R Z4148 u51 51),Z1389⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2331718 ok2331718)
