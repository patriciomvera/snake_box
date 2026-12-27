import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2478301 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16912449603) (lf 286725) (lf 286725)) (lf 62126769446957) (lf 977398781112287384) (lf 974947)) (node (lf 1269909) (lf 12953575611) (lf 140202833862871) (lf 141304358756543)) (node (lf 2080595991) (lf 114912455614661) (lf 1892455) (lf 3195205)) (node (lf 10846892702916925472774) (lf 132505178579145) (lf 132507057823949) (lf 138548666662936))) (node (node (node (lf 40133852209157) (lf 15033172047) (lf 40133852209157) (lf 40133852209157)) (lf 3959840803) (lf 14698569883) (lf 974935)) (node (lf 1252047977422446598) (lf 35738289045536) (lf 53332488618016) (lf 141304224686273)) (node (lf 1318945) (lf 876623) (lf 128108608659657) (lf 3342673)) (node (lf 58826892337187) (lf 14698602707) (lf 69826572574823) (lf 17046683688))) (node (node (node (lf 9887797121270329483268) (lf 131955623329876) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12953526425) (lf 68725718556749) (lf 16980599003)) (node (lf 119307280507017) (lf 46734143692805) (lf 1859683) (lf 3178761)) (node (lf 53330676293649) (lf 5167947789) (lf 16846266603) (lf 3252619)) (node (lf 11879686309) (lf 990910679573217428) (lf 140203773485231) (lf 12482797626))) (node (node (node (lf 1187857) (lf 138553766936676) (lf 1187857) (lf 1187857)) (lf 2072763) (lf 1826911) (lf 16980599005)) (node (lf 2214813717) (lf 56630687899719) (lf 59380406698052) (lf 3326231)) (node (lf 3615787041520735256611) (lf 1712335) (lf 68727060930605) (lf 16912449543)) (node (lf 11745452199) (lf 999917878962176198) (lf 132507192107185) (lf 116561118134336)))) (node (node (node (node (lf 2483101701) (lf 116561655005256) (lf 2483101701) (lf 2483101701)) (lf 62125695639569) (lf 6376104027) (lf 1007699)) (node (lf 1220629) (lf 17114341567) (lf 140202699579551) (lf 1153061709118554334)) (node (lf 6375596055) (lf 128106595131529) (lf 531481387455791142) (lf 3260743)) (node (lf 26940786663461) (lf 132506252353737) (lf 132507057627309) (lf 12885426216))) (node (node (node (lf 40134926016521) (lf 15435874383) (lf 40134926016521) (lf 40134926016521)) (lf 12349374612) (lf 53332555817045) (lf 2056315)) (node (lf 14429659287) (lf 17248559295) (lf 123710025179345) (lf 1157564759124345024)) (node (lf 35736342749209) (lf 1794253) (lf 128108541542600) (lf 3318163)) (node (lf 10994736881380318609451) (lf 51132995625029) (lf 69826438324271) (lf 109962706092076))) (node (node (node (lf 385041) (lf 125358687682646) (lf 385041) (lf 385041)) (lf 549473243359494186) (lf 123709890978005) (lf 17114816699)) (node (lf 119309428007061) (lf 97926090784102505085681668) (lf 7181492323) (lf 3178765)) (node (lf 106113677861009) (lf 14832771277) (lf 9224444023324234498218) (lf 327687)) (node (lf 3288719399) (lf 1761367) (lf 9372022478413690945710) (lf 116560715481146))) (node (node (node (lf 3288604689) (lf 139653412798566) (lf 3288604689) (lf 3288604689)) (lf 2072749) (lf 69825498701911) (lf 2089087)) (node (lf 6241345549) (lf 127008023060679) (lf 128108474425541) (lf 3227943)) (node (lf 55528357404707) (lf 1712209) (lf 59930162339885) (lf 102264782405656)) (node (lf 16040452263) (lf 999917328870719638) (lf 132507191877809) (lf 126456722931776)))) (node (node (node (node (lf 4630814725) (lf 126457259802696) (lf 4630814725) (lf 4630814725)) (lf 132503030849709) (lf 4501428942933745877018) (lf 679987)) (node (lf 5704425477) (lf 17114325167) (lf 1843297) (lf 1148555359906676926)) (node (lf 14966595743) (lf 7969930299079227113608) (lf 127008828350631) (lf 3244363)) (node (lf 216195324652584968) (lf 8855378520966094717072) (lf 139104127393965) (lf 1695784))) (node (node (node (lf 79791760605864921497911300) (lf 16912449615) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 104465954029718) (lf 6241869909) (lf 8389615675)) (node (lf 1253401) (lf 565315) (lf 123709890896033) (lf 3162371)) (node (lf 4362346521) (lf 1925339) (lf 7315742819) (lf 3309933)) (node (lf 1417261) (lf 50583239802900) (lf 110621361574202983892762670) (lf 117659287601196))) (node (node (node (lf 9961593105864873607174) (lf 139652339056726) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4501284809600976371738) (lf 139103322218709) (lf 68727732019293)) (node (lf 7969822186296669536392) (lf 125907840344261) (lf 15504023779) (lf 3211535)) (node (lf 864779649745617040) (lf 13758931085) (lf 62129722712109) (lf 13422362631)) (node (lf 7449468971) (lf 531476438915366934) (lf 62129789829200) (lf 126456320278586))) (node (node (lf 10805715081) (lf 35738356244511) (lf 52232909938719) (lf 572024230805094462)) (node (lf 17593931038732) (lf 1646665) (lf 130307766132901) (lf 3178801)) (node (lf 55528357404677) (lf 62128917192777) (lf 110016824868412175078228012) (lf 10201194520)) (node (lf 35737416622125) (lf 123709622509769) (lf 132506789224625) (lf 13422362691)))) (node (node (node (node (lf 319495) (lf 14227767375) (lf 319495) (lf 319495)) (lf 132504104607889) (lf 14832853147) (lf 1859795)) (node (lf 14295441557) (lf 35738356162593) (lf 53332622934096) (lf 141304358904033)) (node (lf 12819095703) (lf 8560262142083443753096) (lf 1044962122311188646) (lf 3178833)) (node (lf 26391030841352) (lf 6107619411) (lf 1957999) (lf 15301640232))) (node (node (node (lf 13423018121) (lf 117661971955796) (lf 13423018121) (lf 13423018121)) (lf 104465954029718) (lf 6510321749) (lf 8255266875)) (node (lf 13745371906056) (lf 1613893) (lf 9445746397716005191840) (lf 3252619)) (node (lf 6510092321) (lf 6241787981) (lf 7181459499) (lf 3260783)) (node (lf 216197523944275980) (lf 121510599237843) (lf 140203907735783) (lf 131952938975276))) (node (node (node (lf 1433759) (lf 138553498501216) (lf 1433759) (lf 1433759)) (lf 1126004372998013082) (lf 1135030266232520916) (lf 68727664902236)) (node (lf 3959676955) (lf 125358017413317) (lf 1876069) (lf 3326223)) (node (lf 2617548835) (lf 663631) (lf 68727060930661) (lf 15033171975)) (node (lf 4058562945784431853606) (lf 119311441649815) (lf 62129655382064) (lf 12885450816))) (node (node (lf 14027071633) (lf 69823216705583) (lf 105785658223678075989245982) (lf 4686022498755334094910)) (node (lf 1302559) (lf 43985364631620) (lf 1062977070778040484) (lf 3277119)) (node (lf 1368103) (lf 101553310987325458780586000) (lf 139104127639781) (lf 123155503644696)) (node (lf 35737416605737) (lf 123709622493337) (lf 9445818464107209818288) (lf 15033172035))))) (node (node (node (node (node (lf 548899) (lf 17046683715) (lf 548899) (lf 548899)) (lf 62125695672337) (lf 1008925627905540248) (lf 974931)) (node (lf 1728663) (lf 140200686117051) (lf 123710025162911) (lf 140204578824415)) (node (lf 4228112411) (lf 119310502125765) (lf 61029808365639) (lf 3227973)) (node (lf 10847144907794593103878) (lf 132506252353741) (lf 132507057823917) (lf 139648178307096))) (node (node (node (lf 40134925950981) (lf 15034081376) (lf 40134925950981) (lf 40134925950981)) (lf 168229171781666) (lf 16846119067) (lf 8523800679)) (node (lf 1253527) (lf 4362469408) (lf 123710025212121) (lf 141304224555201)) (node (lf 2214846489) (lf 876635) (lf 132506789404873) (lf 3211615)) (node (lf 58827831877675) (lf 1761491) (lf 62129856897071) (lf 102266124582956))) (node (node (node (lf 13691388045) (lf 138552693194836) (lf 13691388045) (lf 13691388045)) (lf 12953526425) (lf 6241820749) (lf 16980598971)) (node (lf 88520954912905) (lf 55530236715013) (lf 6913040483) (lf 3211529)) (node (lf 106113677910169) (lf 7315628109) (lf 16040943843) (lf 3187075)) (node (lf 15906218149) (lf 972894631594852500) (lf 140203773452463) (lf 109963645616186))) (node (node (node (lf 1140957193) (lf 139653278580836) (lf 1140957193) (lf 1140957193)) (lf 16980074669) (lf 53332690034775) (lf 17249050845)) (node (lf 2214813709) (lf 98530627489893313900199942) (lf 59380406698020) (lf 3277083)) (node (lf 1351717) (lf 1695943) (lf 62129722466349) (lf 17046683655)) (node (lf 12819226795) (lf 999917878962176150) (lf 141303419363561) (lf 117660629778496)))) (node (node (node (node (lf 4630585349) (lf 117661166649416) (lf 4630585349) (lf 4630585349)) (lf 62126769446929) (lf 6241869907) (lf 1007667)) (node (lf 1677893637) (lf 140200686117039) (lf 8265145767599913156766) (lf 1153061709118554302)) (node (lf 6375858207) (lf 119311039013001) (lf 531485236082032678) (lf 3342663)) (node (lf 22542605918217) (lf 123709085524113) (lf 139104127590605) (lf 548904))) (node (node (node (lf 40134926082057) (lf 15436734566) (lf 40134926082057) (lf 40134926082057)) (lf 12819308711) (lf 68725987057755) (lf 8523849851)) (node (lf 1302679) (lf 12953460897) (lf 123710025179297) (lf 1157564759124213952)) (node (lf 53328528793625) (lf 1925325) (lf 131957033582792) (lf 3342687)) (node (lf 102266259734699) (lf 46734814781461) (lf 69826438291503) (lf 11543371820))) (node (node (node (lf 647185) (lf 126458199326806) (lf 647185) (lf 647185)) (lf 549473243359494170) (lf 139103322218715) (lf 16846250171)) (node (lf 119309428072601) (lf 97926681079912863791333380) (lf 6913024035) (lf 3195149)) (node (lf 123705863905425) (lf 15906513101) (lf 1941613) (lf 11543085063)) (node (lf 4228259887) (lf 52232641470487) (lf 1974385) (lf 117660227125306))) (node (node (node (lf 5436088337) (lf 138554572243056) (lf 5436088337) (lf 5436088337)) (lf 138551351525548) (lf 53332690001951) (lf 69827243663423)) (node (lf 2214764557) (lf 117661570236615) (lf 128108474425509) (lf 3309863)) (node (lf 24741763391493) (lf 53331750395977) (lf 68726792233005) (lf 105563317338136)) (node (lf 16040583343) (lf 123709622509781) (lf 141303419347177) (lf 131954281152576)))) (node (node (node (node (lf 2508919334607006007301) (lf 131954818023496) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 132504104607919) (lf 14967087323) (lf 549504032302579762)) (node (lf 1253525) (lf 17114325151) (lf 53332690051153) (lf 141304359002353)) (node (lf 10671579287) (lf 8560226109437932765320) (lf 131407143297191) (lf 3260747)) (node (lf 26391030841380) (lf 1728595) (lf 8855504637150434525356) (lf 14227767336))) (node (node (node (lf 110511187435657) (lf 16913129596) (lf 110511187435657) (lf 110511187435657)) (lf 12752191654) (lf 8389369947) (lf 8523833451)) (node (lf 18143619768341) (lf 581699) (lf 123709622460577) (lf 3187075)) (node (lf 6509830169) (lf 128657491869900) (lf 7315742763) (lf 3342701)) (node (lf 59926672416805) (lf 46734747664404) (lf 132507192090855) (lf 123156845821996))) (node (node (node (lf 1302673) (lf 125359358771296) (lf 1302673) (lf 1302673)) (lf 12819325099) (lf 139103322218701) (lf 68727664902236)) (node (lf 7969822190145161576584) (lf 125908377215173) (lf 15772459235) (lf 3244303)) (node (lf 1008894837821472912) (lf 15906611405) (lf 68726792478821) (lf 1695751)) (node (lf 4228243495) (lf 531472590289027094) (lf 62129789829168) (lf 131953878499386))) (node (node (lf 11879456905) (lf 69823350956091) (lf 69825364418591) (lf 572024230804963390)) (node (lf 50579682574356) (lf 44535120453701) (lf 128108474179749) (lf 3211569)) (node (lf 10773348923200854310916) (lf 53331750363153) (lf 132507057873125) (lf 13892780056)) (node (lf 35737416622121) (lf 123709622509721) (lf 9445818464107210014928) (lf 1695811)))) (node (node (node (node (lf 581639) (lf 14228774996) (lf 581639) (lf 581639)) (lf 864788446912544912) (lf 14967070931) (lf 16779067602)) (node (lf 1237015) (lf 35738289045536) (lf 436900847076114464) (lf 141304358904001)) (node (lf 14966579351) (lf 647245) (lf 1071984270166769830) (lf 3211601)) (node (lf 26391030824968) (lf 14430150867) (lf 62129856929895) (lf 15435874344))) (node (node (node (lf 3020038157) (lf 123159530176596) (lf 3020038157) (lf 3020038157)) (lf 12752044182) (lf 68725987057741) (lf 8255135803)) (node (lf 17593863946248) (lf 46734412161093) (lf 9445746397716005126304) (lf 3285391)) (node (lf 35736342700049) (lf 7315529805) (lf 4501501009324950700074) (lf 3285391)) (node (lf 486415151055323172) (lf 119311307415701) (lf 132507192058031) (lf 138550008840236))) (node (node (node (lf 1695903) (lf 139653010145376) (lf 1695903) (lf 1695903)) (lf 1581243) (lf 1135030266232520908) (lf 8389492828)) (node (lf 6107389979) (lf 125358554284229) (lf 59930162520133) (lf 3211543)) (node (lf 6644080675) (lf 647239) (lf 62129722662989) (lf 15301640199)) (node (lf 11879702695) (lf 122609976631495) (lf 132507192107241) (lf 109964048269376))) (node (node (lf 14027202705) (lf 69823216705567) (lf 123710025195735) (lf 141304358985967)) (node (lf 2214846487) (lf 40136872591368) (lf 1044961022799544484) (lf 3309887)) (node (lf 25841275035683) (lf 101553901283135817486237712) (lf 130307900350637) (lf 125354526933016)) (node (lf 26941055115281) (lf 119311307448473) (lf 9445818464106941382832) (lf 15301640259))))) (node (node (node (node (node (lf 1161964990027055108) (lf 13422420040) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 35737416572945) (lf 1008925627771322520) (lf 974899)) (node (lf 1728667) (lf 12953575599) (lf 140202833862815) (lf 140204578693311)) (node (lf 6375596059) (lf 119311039013061) (lf 531485236082262086) (lf 3211591)) (node (lf 15503581351) (lf 123709085556881) (lf 139104396091597) (lf 11543085096))) (node (node (node (lf 22541666230281) (lf 15301640271) (lf 22541666230281) (lf 22541666230281)) (lf 1515685) (lf 9224371956933029675162) (lf 8523800663)) (node (lf 14429659287) (lf 12953575601) (lf 123710025212113) (lf 141303419248833)) (node (lf 4362346527) (lf 12175328519692063703106) (lf 132506789388489) (lf 3244383)) (node (lf 32438747488291) (lf 1794259) (lf 69826572574767) (lf 105564659515436))) (node (node (node (lf 13691617421) (lf 139652204838996) (lf 13691617421) (lf 13691617421)) (lf 1531963) (lf 8389369941) (lf 17114816747)) (node (lf 101715631349909) (lf 55531042086981) (lf 7181475939) (lf 3227913)) (node (lf 123705863954585) (lf 3984911095072614285324) (lf 16846282987) (lf 3219847)) (node (lf 8707655931444491223180) (lf 990909030104334484) (lf 8855513644349823500462) (lf 12482895930))) (node (node (node (lf 3288473609) (lf 131956831289446) (lf 3288473609) (lf 3288473609)) (lf 1581229) (lf 69825498701915) (lf 16980484317)) (node (lf 6241394715) (lf 98531217785703672605851654) (lf 55531914428452) (lf 3178789)) (node (lf 24741763391523) (lf 1827023) (lf 68726792429645) (lf 10200875032)) (node (lf 16040452267) (lf 972895731106496662) (lf 132507192074449) (lf 123158187999296)))) (node (node (node (node (lf 2483200005) (lf 123158724870216) (lf 2483200005) (lf 2483200005)) (lf 91882494582086001678942224) (lf 8255152219) (lf 811091)) (node (lf 5704458261) (lf 140200686117023) (lf 9371954918371161129118) (lf 1153061709118423230)) (node (lf 10805829783) (lf 128107668906121) (lf 131407277777063) (lf 3162443)) (node (lf 26940786663433) (lf 132505178546321) (lf 139104127590573) (lf 13422362664))) (node (node (node (lf 79790579942186610048679940) (lf 16107044943) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12416508055) (lf 6510321755) (lf 8389615723)) (node (lf 1761431) (lf 17248559281) (lf 123710025113761) (lf 1157564758318907584)) (node (lf 53330676293663) (lf 1794255) (lf 1925227) (lf 3228003)) (node (lf 128654538801323) (lf 51132995510293) (lf 110620845065368920025317422) (lf 13892943916))) (node (node (node (lf 647199) (lf 131955757547606) (lf 647199) (lf 647199)) (lf 549473243359428634) (lf 139103053766869) (lf 16846119099)) (node (lf 6789122479188201341064) (lf 97926681115943859833552900) (lf 7181459491) (lf 3326221)) (node (lf 123708011454617) (lf 14832738501) (lf 62129722712165) (lf 12482723847)) (node (lf 7449485359) (lf 52232641372183) (lf 62129856946225) (lf 123157785346106))) (node (node (node (lf 5436219409) (lf 139654083887216) (lf 5436219409) (lf 5436219409)) (lf 1564735) (lf 69825498701855) (lf 69826438225983)) (node (lf 6241394709) (lf 126457663258823) (lf 130307497681093) (lf 3326247)) (node (lf 55528357437477) (lf 62127843418185) (lf 110016382146554406048989228) (lf 10201096216)) (node (lf 1450033) (lf 119311441764553) (lf 132507057856689) (lf 138551351017536)))) (node (node (node (node (lf 73735) (lf 138551887888456) (lf 73735) (lf 73735)) (lf 132504104607917) (lf 14832853203) (lf 2056419)) (node (lf 14295441557) (lf 9371810785588751483038) (lf 53332690051105) (lf 141304359002337)) (node (lf 12819095707) (lf 8560262138234951729288) (lf 1071984270166999238) (lf 3293515)) (node (lf 216195324652584968) (lf 5839167571) (lf 9298240007368015970476) (lf 14362001448))) (node (node (node (lf 10201727113) (lf 17046683727) (lf 10201727113) (lf 10201727113)) (lf 12752191638) (lf 53332555767885) (lf 8523833435)) (node (lf 18143619768329) (lf 680003) (lf 9445746397716005191888) (lf 3195139)) (node (lf 4362346513) (lf 1679437) (lf 7449960547) (lf 3211631)) (node (lf 59926672416781) (lf 414377900465750036) (lf 140203907735787) (lf 125355869110316))) (node (node (node (lf 1433745) (lf 126458870415456) (lf 1433745) (lf 1433745)) (lf 12819325083) (lf 139103053717709) (lf 8389607532)) (node (lf 7969822190145161560200) (lf 125908377247941) (lf 15772475619) (lf 3260687)) (node (lf 1008911880453079192) (lf 8707854109071898083468) (lf 59930565189677) (lf 14227767303)) (node (lf 7449468967) (lf 531476438915268630) (lf 508967238280806448) (lf 138550948364346))) (node (node (lf 14026940553) (lf 69823350956079) (lf 105784551419033653416149022) (lf 572024230268092478)) (node (lf 50579682574348) (lf 40136939708425) (lf 130307497435301) (lf 3309873)) (node (lf 15369347237) (lf 62127843385361) (lf 139104396091627) (lf 116558433779736)) (node (lf 62125695688745) (lf 119311441666201) (lf 9445818464107210014896) (lf 14227767363)))) (node (node (node (node (lf 1122313) (lf 14362001487) (lf 1122313) (lf 1122313)) (lf 1080961229026328720) (lf 16846151899) (lf 1040503)) (node (lf 47830836387863) (lf 4362584112) (lf 53332622934048) (lf 141304358772929)) (node (lf 14966841503) (lf 876621) (lf 1071983720075411622) (lf 3244369)) (node (lf 32438747504683) (lf 14698586323) (lf 69826572574827) (lf 16107044904))) (node (node (node (lf 3020005381) (lf 125358553464916) (lf 3020005381) (lf 3020005381)) (lf 1581241) (lf 6510321741) (lf 17114833147)) (node (lf 17593863929864) (lf 55530505183301) (lf 9445746397715736690848) (lf 3326211)) (node (lf 53328528744465) (lf 6241755205) (lf 16040960235) (lf 3309935)) (node (lf 486413501586505740) (lf 121510330671253) (lf 140203907735727) (lf 139649520484396))) (node (node (node (lf 1695919) (lf 126459138850916) (lf 1695919) (lf 1695919)) (lf 12953542829) (lf 1135028616763703500) (lf 141304224768221)) (node (lf 1270064576834289691) (lf 125358554316997) (lf 55531981545509) (lf 3227927)) (node (lf 2886000675) (lf 778319) (lf 62129722662957) (lf 15435874311)) (node (lf 12819243183) (lf 118211661586583) (lf 141303419363565) (lf 12885549120))) (node (node (lf 7674638256168252833928) (lf 11732696719620923834398) (lf 140202833862875) (lf 141304358985919)) (node (lf 4228128799) (lf 43985364631560) (lf 1062975421309026468) (lf 3350935)) (node (lf 56627600613411) (lf 101553901350691461298487312) (lf 139104127639725) (lf 126454038577176)) (node (lf 62125695672361) (lf 123709622395033) (lf 9445818463007429755056) (lf 15435874371))))) (node (node (node (node (node (lf 1409359877) (lf 13893173320) (lf 1409359877) (lf 1409359877)) (lf 62126769446953) (lf 1794139) (lf 1007715)) (node (lf 115459056910484) (lf 12953575583) (lf 140202699612375) (lf 140203773386943)) (node (lf 4228112407) (lf 128107668906181) (lf 531485236082262054) (lf 3227975)) (node (lf 15436464295) (lf 132505178579089) (lf 139104396091565) (lf 12482723880))) (node (node (node (lf 40133852274697) (lf 15302516836) (lf 40133852274697) (lf 40133852274697)) (lf 1351829) (lf 1810525) (lf 7986798679)) (node (lf 10671562903) (lf 12953575585) (lf 123710025212065) (lf 1157564759124345056)) (node (lf 6509830175) (lf 1695949) (lf 131957033582820) (lf 3277151)) (node (lf 58827831861283) (lf 1744981) (lf 69826438324327) (lf 11543273516))) (node (node (node (lf 253969) (lf 123159664394326) (lf 253969) (lf 253969)) (lf 279255615845777434) (lf 8389369933) (lf 17114816731)) (node (lf 119307280490633) (lf 55531042021381) (lf 6778806307) (lf 3326217)) (node (lf 123708011454623) (lf 14027432133) (lf 16040943787) (lf 10200743943)) (node (lf 1433647) (lf 990910679573102740) (lf 9372026984762365821102) (lf 13893058618))) (node (node (node (lf 5435957257) (lf 138553901154406) (lf 5435957257) (lf 5435957257)) (lf 2072769) (lf 53332690034719) (lf 1153060609606910172)) (node (lf 6241345557) (lf 98531217821735768159698950) (lf 59380406452260) (lf 3211559)) (node (lf 55528088969251) (lf 1958095) (lf 68726792429613) (lf 94568200896536)) (node (lf 12819226791) (lf 999917878962077846) (lf 132507192074417) (lf 125357211287616)))) (node (node (node (node (lf 4630683653) (lf 125357748158536) (lf 4630683653) (lf 4630683653)) (lf 91882494649641645491191824) (lf 6107586587) (lf 811059)) (node (lf 46730922074117) (lf 17114325179) (lf 9371950412022486253726) (lf 1153061708313116862)) (node (lf 12819112095) (lf 8560262142083443769540) (lf 131407143526567) (lf 3195211)) (node (lf 26940786647049) (lf 132506252353681) (lf 130307497500845) (lf 647208))) (node (node (node (lf 79791760533807327459983364) (lf 16107823216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819161239) (lf 68725718605909) (lf 8389615707)) (node (lf 14429708439) (lf 9445602264933327044768) (lf 123709890961617) (lf 1157563658807279808)) (node (lf 2214797329) (lf 1925327) (lf 7449976939) (lf 3195245)) (node (lf 128655344124075) (lf 50583239802948) (lf 110621361578709332567638062) (lf 116559775957036))) (node (node (node (lf 647215) (lf 138552827412566) (lf 647215) (lf 647215)) (lf 549471593488007194) (lf 123709890928845) (lf 2072701)) (node (lf 7969822190145161576596) (lf 117111747322053) (lf 106993846205060452603936802) (lf 3162383)) (node (lf 123708011454609) (lf 15906480325) (lf 68727060930667) (lf 12885426183)) (node (lf 4228243499) (lf 531476438915366982) (lf 62129722499121) (lf 125356808634426))) (node (node (node (lf 10805715085) (lf 139654889193596) (lf 10805715085) (lf 10805715085)) (lf 35738356244527) (lf 69825364451415) (lf 572024230805094494)) (node (lf 6241394701) (lf 126458200178887) (lf 130307497681061) (lf 3309867)) (node (lf 55528088969221) (lf 62128917192781) (lf 110016824881924623630434348) (lf 109961363914776)) (node (lf 26941189365801) (lf 119311441764505) (lf 132507057660081) (lf 139650862661696)))) (node (node (node (node (lf 188423) (lf 139651399532616) (lf 188423) (lf 188423)) (lf 132503030833297) (lf 16846135515) (lf 2056403)) (node (lf 1745045) (lf 1581121) (lf 53332555735073) (lf 141304359002305)) (node (lf 14966579355) (lf 8560262142083443769480) (lf 1071984270166999206) (lf 3342667)) (node (lf 22542538801160) (lf 6107603027) (lf 9298226494919463764140) (lf 15033172008))) (node (node (node (lf 13422952585) (lf 17047347326) (lf 13422952585) (lf 13422952585)) (lf 12349390998) (lf 68725987057749) (lf 8523833403)) (node (lf 17593863946260) (lf 811075) (lf 8302034753247350751392) (lf 3227907)) (node (lf 6509830161) (lf 5436448837) (lf 7449960491) (lf 3244399)) (node (lf 59926403915789) (lf 50583239688212) (lf 132507192090799) (lf 126455380754476))) (node (node (node (lf 1695889) (lf 131956428636256) (lf 1695889) (lf 1695889)) (lf 16845856923) (lf 1008927827197329612) (lf 8389607516)) (node (lf 1269787) (lf 116561924391109) (lf 128658297356515) (lf 3293455)) (node (lf 1008911880453030032) (lf 1695823) (lf 68726792478765) (lf 14362001415)) (node (lf 7449600047) (lf 122610110881991) (lf 62129789599792) (lf 139650460008506))) (node (node (lf 11879587985) (lf 69823350956063) (lf 105785658228184424664121374) (lf 572022031244836926)) (node (lf 50579682525196) (lf 44535120437257) (lf 1062977070778040516) (lf 3195187)) (node (lf 15302230181) (lf 62128917192721) (lf 132507057873069) (lf 117657945423896)) (node (lf 62126769446959) (lf 123709622493385) (lf 8892402629997261095088) (lf 14362001475)))) (node (node (node (node (lf 22541666164741) (lf 14362992726) (lf 22541666164741) (lf 22541666164741)) (lf 1080969475564880016) (lf 14967070875) (lf 974951)) (node (lf 1252017190694215686) (lf 4362584096) (lf 53332622835744) (lf 141304224686305)) (node (lf 8191210140627843104918) (lf 745551) (lf 132506789404901) (lf 3260753)) (node (lf 32438613270563) (lf 1745107) (lf 62129856929839) (lf 16912449576))) (node (node (node (lf 5167751181) (lf 126458065109076) (lf 5167751181) (lf 5167751181)) (lf 1515673) (lf 8389402717) (lf 16980599019)) (node (lf 119307817394327) (lf 55531042054213) (lf 9445746396616225063072) (lf 3350935)) (node (lf 53330676293657) (lf 7315497029) (lf 15906726115) (lf 3342703)) (node (lf 486415151055273996) (lf 990910679573217476) (lf 140203773485287) (lf 105565599039546))) (node (node (node (lf 113261375897744) (lf 131956697071716) (lf 113261375897744) (lf 113261375897744)) (lf 1532077) (lf 1135030266232471756) (lf 17249050875)) (node (lf 119859250970779) (lf 1630279) (lf 59930162274341) (lf 3277079)) (node (lf 3422871587) (lf 909391) (lf 68727060930637) (lf 16107044871)) (node (lf 16040468655) (lf 122609976533143) (lf 132507192107217) (lf 13893107776))) (node (node (lf 1237141) (lf 11732696719070832476190) (lf 123710025195679) (lf 141304358887615)) (node (lf 6375612447) (lf 43985364615176) (lf 1062977070777794724) (lf 3178821)) (node (lf 56628003282983) (lf 123709085556937) (lf 139104396091621) (lf 131951596797976)) (node (lf 35737416605713) (lf 1008925627905638600) (lf 1007735) (lf 16107044931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2032438c2d3077d 0x118c24e487385a6 0x10f42504875885a 0xafc1d7487786de) (w 0x1b3c3a186f090f3 0x21ee31886548de3 0x1c4243ec33108b9 0x1419286b70e82)) (q (w 0x112c229833290ff 0x113422a83329103 0x1435c86b69107 0x1ad43a286d0910b) (w 0x8da443c00500a2 0x135c30d488980fe 0x223605182369117 0xe3c25d488f847e))) (q (q (w 0x224e09f829e9123 0x13e244ac1ed0bf9 0xeca44bc58302ea 0x10fc24e48998572) (w 0x14435f86d89137 0x1b0236cc70b0d7f 0x14401886cf0e86 0x22760a5805e8d83)) (q (w 0xf0244fc4450cad 0x228e04a88a1873e 0x186a452c39b07c1 0x4c415148a7873a) (w 0x186a455c1f91153 0x11a424e48ad873e 0x22c609c849c915f 0x28c11a48b38872)))) (q (q (q (w 0x8a245bc26d116b 0xe6c1f248b9812e 0x1b443a2870e9177 0x8a245ec051064a) (w 0x79c0c348bf8126 0x1f92460c237046a 0xe7c04348c38d2a 0x231e1c484be918b)) (q (w 0x2312464c619077d 0x10e41db48cb812e 0x233e1ca83b2919b 0x234630c80950785) (w 0x17a469c39d0781 0x235e0ee88d5821e 0x139246cc2890d15 0x18c432b48db8986))) (q (q (w 0x237e1cf83c291bb 0x238631585670ca9 0x1c22471c2e907c9 0x16e434547098e76) (w 0x239e31e866691cb 0x23a61a7834d0ccd 0x152c475c4270ccd 0x5d42c684f891db)) (q (w 0x23c626884f691df 0x23ce1c483fd097d 0x23d631f86410665 0x8d21bfc37f097d) (w 0x11a433948f7851e 0x23ee30b83e291f3 0x1a5447ec4810d19 0x1f9c2bf87ea91ff))))) (q (q (q (q (w 0x240e29c82509203 0xfa2482c70f0649 0xb4c27b490785d2 0x242e21383c49213) (w 0x20ea486c39307c5 0x19ca487c8410d3e 0x922488c6050c16 0x17fc33a49138c6e)) (q (w 0x19c17c46758cee 0xe541e8467785f6 0x5540298156922b 0x55e315865482ab) (w 0x1ad248bc3770bb1 0x130c27149198e8a 0x247605488e29237 0xea630983a909c1))) (q (q (w 0x1ace359870d0649 0xf8a386c5850665 0xe3402f491f814a 0x864109805e9243) (w 0x239631e88e49247 0x1454492c6150d15 0x134c27b49278512 0x29c02f49298ae6)) (q (w 0x16cc26a85149257 0x24be2ba85f2925b 0x16142f949318b6a 0x24d629084fa9267) (w 0xf1249bc4d105a6 0x25c1e24939873a 0x24f616a83be9277 0x24fe088807700bd)))) (q (q (q (w 0x1be24a0c5590ca9 0x14413f86d50e76 0x1be6226893884ff 0x24e627186070ca9) (w 0x134417485210a31 0x251605482369287 0x22724a3c37105f9 0x181c271489d828a)) (q (w 0x1e0a4a5c6591293 0x25361518131047e 0x185426988810ccd 0x154c21988bc9103) (w 0x254601580b8929f 0x1c4a4a9c1e1035d 0x66a35dc3250d76 0xff41bf471382d6))) (q (q (w 0x255601580bc86ff 0x2a411a49578266 0x256e15f83b692b3 0xa8a4aec2bf119d) (w 0x18341d9495f840e 0x4fc05b496189ca 0x25960bc819292c7 0x13824b3c2bf09cd)) (q (w 0x155443f49698986 0x25b6098829e92d7 0x1ae4388c7110649 0x141d786b70862) (w 0x24430684c5098e 0xea235bc96109ca 0x1834308839712d6 0xedc0b881690c06)))))) (q (q (q (q (q (w 0x8da1d4c6b70766 0x2343c146b9815a 0x18f40448229047e 0x9a41d487bc92d7) (w 0x200c3b188350c52 0x18f441b88f5066a 0x1ada1d4c2bf12d6 0x1d8c41a83a902c6)) (q (w 0x20dc47a83351006 0x66a1d4c63d057e 0x99c3f746b78056 0x25be046895692d7) (w 0x25363d081f91299 0x4c425f83f30f05 0x147c27c49718242 0x25d60fc82a292e7))) (q (q (w 0x1ef413387ef0f42 0x25e631e897784d2 0x2244b888cf10a1 0x13f411482b9068e) (w 0x25c609c885b0c2a 0x744bdc0a30199 0x25c40b182270336 0x1e840fc89790242)) (q (w 0x218c2c58661129a 0x1fbc41b88f50752 0x18f413487bd04ce 0x23409889548753) (w 0x1e841d48783129b 0x197c31e82670fde 0x25c61ca83b08753 0x1e0a4bcc1390545)))) (q (q (q (w 0xdfe090813106fe 0x1b3a052c0a5010d 0x25f602887190e86 0x64c13681790465) (w 0x260611f894492ff 0x9b44ac498382f2 0x216c1bf82a2930b 0x9a43de81f912f2)) (q (w 0x20dc47a865f0cc2 0x99c3f783a9102e 0xefa1bfc63d0f42 0x185c1fc84bf068e) (w 0xefc06483c48753 0x4c43f740c98c2e 0x262615c82fa930f 0x18f44c3c267130d))) (q (q (w 0x216c09c896a9317 0x4844c587830752 0xdfc422888311ea 0x25dc31e88370c7e) (w 0x130c28243a98c7a 0xdfc04b884492ef 0x1b44028498b8c7a 0x263610082a28da3)) (q (w 0x24ea4c7c0970781 0x220c47a861705aa 0x20dc31f837f108a 0x4cc25048838c7a) (w 0x1bc6378805091eb 0x6624c8c2e10a11 0x5f4284499382f2 0x265e23083e8932b))))) (q (q (q (q (w 0x266615c854b09f9 0x8da4b4c2bf12d1 0xafc40b499b82f2 0x267e30483b0933b) (w 0x268626484cb10fd 0x23524d1c3710941 0x235611b823503ce 0x26961cd83ed0781)) (q (w 0xda38bc7170649 0x10fc32b49a780e2 0x100a4d5c6311353 0x26b61e283c70736) (w 0x30e03880c30069 0x1a2a4d7c5b90a29 0x1d0436249b1851e 0x26ce04d83d28d8b))) (q (q (w 0x1c0a4dac5210a29 0x1ac400247038e82 0x18ac33946b18e86 0xe6423183ce936f) (w 0x151e2a381ac9373 0x26ee04d846107c5 0x195a4dec4d1135d 0xca422c49bf8c56)) (q (w 0x149427b445988be 0x159c2b0885e88bf 0x270e1ca83d29383 0x271632b8609075d) (w 0x271e1b383610bf5 0x34a4e4c32b10f9 0xe2c25e49cb8152 0xa44149805e939b)))) (q (q (q (w 0x274630b8688939f 0x274e143828500bd 0xc3a11cc09b0471 0xf824eac34d0692) (w 0xcca4ebc4150826 0x17ec2fe83530a7a 0x18341d584e493b3 0x276e1ca83ae8757)) (q (w 0x12041f888fb0d19 0x277600e831691f7 0x277e29185b90bf5 0x26ba4f0c5890bf1) (w 0x1b52492c5b9124a 0x16642eb46d58e76 0x16fc34549af86d2 0x1a6c2dc85f493c7))) (q (q (w 0x279e1d583ae93cb 0x27a6239846f1179 0x17e24f5c58309fd 0x194a4f6c34906a6) (w 0x16d434549ef8c56 0x27ce05483e693e3 0x12da4fac0af0469 0x1cd24fbc3fd0712)) (q (w 0xc942d6870f0e8a 0x27e61d280868e1f 0x84610b821100bd 0x27ee1c483f10969) (w 0x235a4fec0ad0469 0x166428348d780ee 0x1ad635a800493ff 0x1b6a500c6490d21))))))) (q (q (q (q (q (q (w 0x14248cc0051232 0xba428a46d58daa 0x28164cf86569407 0x281e144869b055d) (w 0x26be34789af0975 0x17222a3c1e50a8d 0xd9424545c986ce 0x123e1b2848e8917)) (q (w 0x12322e3c3670b8d 0xd9c2e2448d86ca 0xe461b083908b8b 0x280249fc365127d) (w 0x5c0504a01851e 0xdf61ac837c8143 0xb8a1bcc35906f1 0x6c17242e38036))) (q (q (w 0xb9e00d82e685cb 0xba016c0150059 0x54018402f802a 0xb2615882c88063) (w 0x11da166c2b10599 0xd7423a447786ba 0x11e61ae847888eb 0x16b22d8c35f0b61)) (q (w 0xac416545ad86be 0xdee1ac837a8597 0x133a2d7c35f0b5d 0x5c04f44cf856e) (w 0x60600c8180813f 0x24c20c1c0190305 0x5436049318d26 0x268615b89a08d83)))) (q (q (q (w 0x2762387c35f0e1d 0x1af400249c7938e 0x1af63698050800b 0x142367c6cf00a1) (w 0x1bdc11140518dae 0xc9638a83248447 0x1b3a267c72d099d 0x1d1436546cf8e86)) (q (w 0x1b4e3a287008d97 0x1ad236bc7450e5d 0x1d1448246b58e8a 0x88e3a282228def) (w 0x1b72380c7410e0d 0x1d0437446dd8e82 0x133e3a084ce8dd3 0x1ce2383c73b0e3d))) (q (q (w 0x1ca402847158e76 0xc96394832480a3 0x1b32363c6fd0d8d 0x1bf437046cd8dfa) (w 0x1bb637e86ec8dc3 0xb8a002c6fd0009 0xacc17242e38566 0xb9e15982e685cb)) (q (w 0xb92171c35b05c5 0xd6c17342e586b6 0xbb61b182ec85cf 0xbba175c36305d5) (w 0x18b438842ef86c6 0x196c32a8433088e 0x1c7e26386128dfb 0xf12394c4c50c25))))) (q (q (q (q (w 0x292396c353069e 0xe3403e40a5812a 0x134c30d472f8066 0x16fc26a85488e73) (w 0x1a435f872a8e77 0x195c07f840908ea 0x18ac4db829f053a 0x7dc2a788bc8e83)) (q (w 0x20843ac88868e87 0x185c1e047458ff2 0x1e3c3c58886920b 0x28262df851493b3) (w 0x872505c16d0335 0xd3c16b4a0d80a6 0x1762507c4fb09f2 0x1b641734a118402))) (q (q (w 0x7f42ec4a1386b6 0x285e0b6891a942b 0x1a3250cc19d110d 0x4a50dc26d08c2) (w 0xf4160802302d6 0xac4a340138122 0x251e0fc829c8047 0x16b250ec36d05fd)) (q (w 0x259a50fc0510e7a 0x1f7c1994a218aba 0x1eb438687b89447 0x7ec01d81be944b) (w 0x67c2658160944f 0x9409e80bc9453 0x119423688bc9457 0x28be15f8960945b)))) (q (q (q (w 0x1422518c179032d 0x1c041724a338986 0x16843384a358d7a 0x189447c4a378c46) (w 0x28e61d1861a91f3 0x61a51dc59d0ded 0x99c3b54a3d8a02 0x2906139829c947f)) (q (w 0x7f42ae83710bb1 0x29161d188e29487 0x23e2523c2690f51 0x9a43d24a498c6e) (w 0x23421c83b09497 0x293e05688c0949b 0x2946057848d07c1 0x294e044809b0171))) (q (q (w 0x58c0bc8229046e 0x138a52ac19b0332 0x9cc47c4a5782da 0x81c4544a598c6e) (w 0x2976417833294b7 0x28942c8c5870b22 0x2986002872094bf 0x298e1bd86b30e31)) (q (w 0x299613a82770d79 0x299e16f85990a29 0x2e2528ca5107c9 0x17f2534c017002a) (w 0x26c11d4a6b8706 0x99c3f04a6d82f2 0x29c6139896c94df 0x64c26081790a2d)))))) (q (q (q (q (q (w 0x11842124a7389c6 0x3cc24e839301ae 0x35e0468439149a 0x29d630d84c109c5) (w 0x29de168852109ed 0x19ca22fc2d108bd 0x10a41d84a7984f6 0x13142714a7b872e)) (q (w 0x188c3374a7d8a9a 0x9943dd4a7f8b42 0x1e12541c1fd1503 0x2a1e1008a8584d2) (w 0xcca544c2670f11 0x10d41654a8b8f22 0x2a3e16286f6951b 0x1ad2548ca7d09ce))) (q (q (w 0x2582549c16702de 0x2a3e5498a7d151e 0x2a561d982c70d69 0x18dc13c85a50ce1) (w 0x174c1b78a3a952f 0x158c37b4a3b8bb2 0xeac3094a998aa2 0x29e254dc167098e)) (q (w 0x28254ec63708da 0x28ac54fc6d50dbe 0x88454d4aa1816e 0xad415b86129537) (w 0xd7c1ae866e9547 0x3f407f8672954b 0x2a9e19e82ca81ff 0x29e631b810914f1)))) (q (q (q (w 0xe5448cc9190141 0x10a423284109553 0x29ec5474aab872e 0x23c54d86b4955b) (w 0x10241d84aaf955a 0x29e405b4ab1872e 0x21b2559c63701fe 0x1faa55ac6970d42)) (q (w 0x2ad655a87ef0d26 0x2ade0f9826f0539 0x7c55cc0a10171 0x1bfc36f82cb1577) (w 0x2af653486cf0daa 0x2afe410869f1059 0x2b060948271053d 0x2a844b88a8d119d))) (q (q (w 0x1b3c37f86d1155a 0x2f400f895514d2 0xad415883b2951b 0x124413386ac9543) (w 0x184a356c5cb0cd2 0x2a8454784c7072e 0x2b1655884749587 0x184c22184cd0ded)) (q (w 0x26d2563caa10762 0x16843f484d105d2 0x254433787db0b32 0xe543f180a108ea) (w 0x26d630e8aa5158e 0x36c2188ab10821 0x14e41274ac9872e 0x184c22180e50dee))))) (q (q (q (q (w 0x2e4050839512e2 0x2acc4da86b5003e 0x2a945648a8f0fce 0x187431b8a691542) (w 0x19bc1e685048a73 0x65c05c859d0306 0xb0400f86f7157a 0xecc35a84430022)) (q (w 0x183c30882210762 0x99c5648a8f0a72 0x14437586d11542 0x2a5c36a86df0e4e) (w 0x2acc31b8aa514d2 0x2b0c55345398c3a 0x28435a8971119e 0x1b3c37f86d11542))) (q (q (w 0x1ad24dac6d50dbe 0x7c4da8a8f8442 0x14e405b8955017a 0x2a9454b86d10d5a) (w 0x2a845598a690c6e 0x155437b45398c3a 0x19bc28182e48d5b 0xe5423483cf0c26)) (q (w 0x1c0436a86df0142 0x1b445478aa50d7a 0x140e5508637154a 0x23344dac3370941) (w 0x28436d86f7086a 0x16a4547ca7b1542 0x140c13c86711492 0x255405b80bd003e)))) (q (q (q (w 0x29a431b8aa50266 0x215a553c61d1566 0x1faa561c6a30d42 0x2b0e56187e50d3e) (w 0x60a29cc539154e 0xd0c2b84aa78dce 0x1ad4008816b076e 0x2a8455386d71526)) (q (w 0x66c29785a102b2 0x29a42ec81990bae 0x2f403580690092 0x28ac5618571804a) (w 0xcf41d945398a72 0x29c429c433d8762 0xdbc21a84988a73 0x2a4e16588cc8daf))) (q (q (w 0x11e436b8abb12de 0x2ab453d8a4d072a 0x1b3c37f8a691542 0x1b5436f87270da2) (w 0xcf437b4aa794d2 0x20d434b87dc955b 0x133c26e81929577 0x133e0fa85a303aa)) (q (w 0x174c1b884db0595 0x1c4437f84cf0bae 0x174a267c1f50d66 0x133e26785350a62) (w 0x56e0bd815b0325 0x136e00f80110335 0x56e0fa815b099d 0x174c1b8854d0595)))))))) (q (q (q (q (q (q (q (w 0x1c4437f859f0bae 0x184c11088850d62 0xecc19e84db02b6 0x7d45348a7b1542) (w 0xac0b38a9282b7 0x140bd81990326 0x1c5c35986ff1542 0x292a267ca7b1542)) (q (w 0x167c2e9855104ce 0x1b5c00f84ce89bb 0x56c1ca84791572 0x1b6c0fa8a6914f6) (w 0x2a3c05b415b8e46 0x124c24b83cf099f 0xb940c984df0bb2 0xb2c1d885a303aa))) (q (q (w 0x1bfc1d981f509b6 0x29ec550833d0d66 0x6640ea85d68927 0x14d60fa802b06e2) (w 0x137c0d2817b02c1 0xb2c24985d3000a 0x136c38b86b30dfe 0x181c30483b3067a)) (q (w 0x2a84382815b0c16 0x14d40fa8a6914f6 0x176419f83b682b7 0x1bdc0bdc36f086a) (w 0x2a9c0fa84dd02b6 0x29ec5508abb156a 0x124e1108884834b 0x1bdc16584c50c26)))) (q (q (q (w 0x29ec55083b3067a 0x1b6e1ca80a08daf 0xcf436b86390ded 0x1af437f86df0db6) (w 0x2a8436786d10daa 0xd7424f46d794f6 0x29a436b4a4b86b2 0x2f400f895512c6)) (q (w 0xa82547c13f1496 0x2ae60f98a9384de 0x6960d2813f151e 0x1bfc110871f0595) (w 0x2a3e38b86b3000a 0x174a481c9030c25 0x1534126818f0a6e 0x1ac437f82cb14fa))) (q (q (w 0xecc54789030442 0x1844125454d9542 0x574123454d8a9a 0x59c27185cf0326) (w 0x1acc00286ff0596 0x182431c83b30e2e 0x2ad42a6860b0c0e 0x69c128415d9542)) (q (w 0x221437b82210c72 0x81c1bd871d0e36 0x127421a815d0542 0x424080801f093e) (w 0x255405b80bd020e 0x29a40d2804d0256 0x64a0aeca7b1542 0x175c2ec81d509be))))) (q (q (q (q (w 0x125c26741a583ea 0x1bfc29a82cb034a 0x2a8437b86b30da2 0x1ad20d2ca6914f6) (w 0x29a453e81a782ce 0x125c01182ca892f 0x1b3c3688a130dfe 0x7d426e402394d2)) (q (w 0x8e55081a50046 0xb1c16081f51579 0x188455a802309b6 0xcf41d983b10c3e) (w 0x127a011c15d0c06 0x1c64393837b08f2 0x2ae40d2c6cf0daa 0xb0609f895503eb))) (q (q (w 0xb043b186930ebd 0x29ec011813f12be 0x574301833d0c42 0x125e09f8a4a8047) (w 0x40412544cf9576 0x8c09580b7020e 0x133c0ae86050bfe 0xce419b83b68047)) (q (w 0x175a267c5d902bb 0x215a26ec35906be 0x216a2a6c6950d26 0x173e2a6886d0d3e) (w 0x216a302c8c30fdd 0x1812461c6970d46 0x8c2e788c314b6 0x240e09d80bc8047)))) (q (q (q (w 0x9451588c30c0a 0x1282011c5390046 0x5405d453986f6 0xac0cb4ab9802e) (w 0x2af613989469577 0x2b0e3d9817510a5 0x1c42011c08d0045 0x1ad444286d10b3e)) (q (w 0x64c00481989597 0x2b3610389788013 0x1a4c3bc877f0ed6 0x2b3e3c186970d2a) (w 0x9cc568c2070539 0x4e414f4ad3959e 0x1dfc34f877915ab 0x2b3e567827315a6))) (q (q (w 0x176451d83770da1 0x2b4e09b84a09477 0x8e0118acf147d 0x240a567c13f0545) (w 0x22ac3d14903804a 0x2b663b4826915af 0x2b6e0958107016d 0x1efa56ec16709c5)) (q (w 0x8c56c8adf84ce 0x7f410387a48047 0x1274230868895b3 0x22a43f781330872) (w 0x6ea570c26706fe 0x1845658165033e 0x136c218868b139e 0x24544678971013a)))))) (q (q (q (q (q (w 0x118424087e30c42 0x1fbc3f287a50976 0x2b840ae8a5b0fbe 0x174c1ac83690b32) (w 0x9a42a58ad90bb2 0x29a41bf866704ce 0x9b43454acb9542 0x2b2e0468aca95c3)) (q (w 0x15c455081331519 0x2a5c5598637154a 0x2b2437b4a8d8c3a 0x17642e9815d0b3a) (w 0x29a43688aa10c6e 0x16741ca8aac95c7 0x19cc3388ab108ea 0x2b8a556caa1154a))) (q (q (w 0x1e945648a999532 0x9cc133826915b2 0x1b445508a8d155a 0x2a5c2b886bf0e56) (w 0x18dc5528ab314d2 0x2a36565808d0c3a 0x1614556c0d70665 0x7e43dc87ad0aea)) (q (w 0x2ac6134813f1152 0x15d42c281331559 0x99c55887eb0fbe 0x1a3423e8a24955b) (w 0x1ef43dc87b30aea 0x25b4151826d03f2 0x2896134837f0262 0x18342628ac9151d)))) (q (q (q (w 0xb1416386010c0e 0x5b44b084e3145e 0x1f743d2857f0fce 0x2a845568a250fd6) (w 0x152c134826714d2 0x2452512c37f0cce 0x2a345124aad8c42 0x209c3864a25811a)) (q (w 0x162c52e470d90be 0x13145474ab18afe 0xb141638acb8c1a 0x5b4517896109c6) (w 0x29a4552854b1202 0x29c431b8ac91542 0x2b2c27149018c3a 0x5b430e8637154a))) (q (q (w 0x19c40ea81929597 0x2b9631b827903de 0x2b9e012812f0179 0xb1c36886ad1595) (w 0x28bc4b08ae5058a 0x29a45598aa502da 0x2b9c31b8ac91542 0x2aa44a846ad8c3a)) (q (w 0xae429283b30fb6 0x5ac0b284fd09f2 0x2a845348ab302c6 0x26c4cd4a2f8c3a) (w 0xac4a88225032e 0x266e15c82cb09fa 0xedc30880e9049d 0x6f401e899b0766))))) (q (q (q (q (w 0x2b2455086f70346 0x1c0c3688a710fce 0x2acc5738ae50d7a 0x18745348637154a) (w 0x11841c184ba837b 0x14bc4b7866f0fca 0x117c37b81bd0fb6 0x2b943688a23066a)) (q (w 0x2b9c35687e7145e 0x199c30a863f0c82 0x29c43f587a51202 0x2a9413382691592) (w 0x2a845348ab30c6e 0x16143f541bd8c3a 0x7ec0cd46ad9446 0x6f604681bc9203))) (q (q (w 0x2892386cab10e19 0x1efa0deca8d037a 0x266e133826915ae 0x266a512c57f0ccd) (w 0x1dda0dec023037a 0x3ac07788fd12e2 0x251c15181bf04da 0x5b40fc89790ef2)) (q (w 0x199c3b587670a96 0x251a4cdc26704d2 0x1664133876b15c2 0x16343b381fd0ba6) (w 0x2894333877f0a96 0x1e0c1bf899b0ef6 0x1dac55e87669337 0x1da44cd826704d2)))) (q (q (q (w 0xcca011c023037a 0x2af43d741bd9036 0x28be098898c9337 0x1eba546c4610ce5) (w 0x9a43f08acb9156 0x8e011877504ce 0xde256bc8330665 0x17640ea897d92fa)) (q (w 0x5f44424ae98ba6 0x2986530837895d7 0x8f4576c2890469 0x8f4144823295df) (w 0x2a442ad86f695e3 0x26c577455b94fa 0x2a465158aa694fb 0x219c15c84d11269))) (q (q (w 0x24d6301861f0766 0x14120adc6f702b5 0x158c2674aa78c3e 0x1b445578ae8899f) (w 0x943008607058a 0x66c27184e703aa 0x5b42e986b70326 0x250a557c1fd0aba)) (q (w 0x213c433816312ca 0x24d6310861f126a 0x56c2a8859f0ba5 0x29ec29a8815126a) (w 0x19a434e88591522 0x20c455788610fda 0x7f426787611002 0x154456487168a6b))))))) (q (q (q (q (q (q (w 0x2a5c2b886bf15c6 0x14d4437861d0c6e 0x200441881fd099e 0x1a6c3f645358ec2) (w 0x188419e886f0582 0x20c43b086030c3a 0x1b5a160ca7b10d6 0x60c0cc46d7803e)) (q (w 0x2a4e09f8a92926b 0x7cc4aa86d70179 0x1b5e515813f12c6 0x1a643f68a7110dd) (w 0x2aca557c8590d4a 0xeb429c4ae38c3a 0x6621d6c2c5057e 0x14d229cc19b02b2))) (q (q (w 0x1fb413287bb011a 0x1a64437453594b6 0xa7409f827310b2 0xb0436b4ae98546) (w 0x20c43b08903155e 0x21ac574808d10d6 0x59457242c18a6a 0x7c281c5031552)) (q (w 0x29344b780b7017a 0x4cc30e808d15ce 0x99442c886f0f76 0xb043f686a50d36) (w 0x20043b0853510d6 0x2dc53e886e8583 0x14d6046812315c6 0xb0429a8ac10fd9)))) (q (q (q (w 0x8c3c088430faa 0x18ec19e87168583 0x21aa36bc6090c72 0x2abe3c08a7d94b6) (w 0x216409f8a7b03e9 0x145430a86890902 0x1d8440a852305d2 0x213c48185cb1062)) (q (w 0x1a3a0fac86f0b72 0x2ba62408891139e 0x7d44aa813f10b2 0x21bc42788670b72) (w 0x1874310861f067a 0x2f20fac8330c06 0x2b1a577c01f0262 0x2dc44386db0442))) (q (q (w 0x1b7c36881311592 0x240c35f86d70daa 0x2bbc40088310ec2 0x7d455b88430f02) (w 0x1e043ea82c1155e 0x20520fac0231086 0x142236dc4bb0712 0x2b040fa4aaf85c6)) (q (w 0x7d601187810faa 0x210c0fa808d0f01 0x180c52641f58046 0x216424089ae95df) (w 0xa24310884f15de 0x2bce11e82ae935f 0xa2457981ed135d 0x174c2a88a80935f))))) (q (q (q (q (w 0x2004548815b0b3e 0x29ec0bd87ed1062 0xbc4240840082b7 0xda41bc84bb097e) (w 0x2b2437b85510bb2 0x1b3c35f87190dae 0x213a0bdc4cf0da2 0x12ec2308481122a)) (q (w 0x8d410e807b0136 0x71c144823d15e6 0x9943dd8ae702f6 0x20c440087611086) (w 0x216443587ed0f02 0x21ac43789af02b6 0x56e42187810fda 0x21ac0ad8a830fd9))) (q (q (w 0x210c3c087ed0a6a 0x56e3c08843011a 0x1eec56481fd1531 0x1d842b886d104ca) (w 0x18dc3f688311002 0x5ca0bdc61d152e 0x2340bd41738dca 0x213c1f8881482f7)) (q (w 0x1184239802b0972 0x3fc33988590176 0x5ec13d8a79153a 0x21ac0ad861d0c6e) (w 0x1c9a0adc7811086 0x57423c837b0e0e 0x25bc1ca84a1093a 0x29ec52684390266)))) (q (q (q (w 0x254436d417b95ce 0x8d4491809b0236 0x20cc144823d15e6 0x15c600f8712899f) (w 0x1fb40bd84cf10b1 0x14d4046886f0b96 0x140a0bdc7ed0f02 0x25bc07b80b7007a)) (q (w 0x187452684390266 0x28405b44cf95ce 0x6e4127839501c6 0x22140b2819f158e) (w 0x1af436e86d11592 0x2b9c35e849315ce 0x184419e887e81c7 0x19c40b282490b52))) (q (q (w 0x18dc13c8ae5033a 0x19cc23088908a07 0x38a29ac26d13a6 0x213c46784db0a06) (w 0x2bcc0f6892313ea 0x2b2426788590a6a 0x1d8411e82650f76 0x187441988311002)) (q (w 0x1fb40468ae30c6e 0x1f540fa815b02f6 0xb0401187811086 0x38e144868e8047) (w 0x2820adc1f71525 0x1b0436e800b119e 0x82c151417b8d7a 0xb062cd850483eb)))))) (q (q (q (q (q (w 0x276411084cd0c25 0x10d423c86f7072a 0x841b889a3093e 0x1afc39386d702f6) (w 0x1d243c786d10daa 0x2f44b18a7b0f16 0x7d4560815b027e 0x1a543cb813f15de)) (q (w 0x1e743cf8a710f42 0x2f2010c765011a 0x99c3cf4027804e 0x86010878902b7) (w 0x1e8409f8273053d 0x1a7c34987890f2e 0x1d943cf80210d42 0x28bc3c240218f26))) (q (q (w 0x1d943cf8a8904d2 0x1e5c23e868c82f7 0x4c44b680d704da 0x199c2c285751516) (w 0x2a2453887a106fe 0x1d943cf817b0f3a 0x186a010c0210f26 0x8043c240d78742)) (q (w 0x8c010878682f7 0x1fec3ad88bc8043 0x22444c4023904a 0x29a455088bc83eb) (w 0x134429084f8899b 0x140e2638adc899f 0x14d61ac835f0ba1 0x94226dc4db0595)))) (q (q (q (w 0xeba128c1070202 0x12622cfc2b50562 0x227a2d4c35906ba 0xac17d46d78c62) (w 0x2b9c57186be8db7 0x158413287ae8dcb 0x1b5c3f086550e0f 0x1c4e010863114b6)) (q (w 0x224630e82730ce1 0x217c429869910c5 0x81409d82a29133 0x1d643fc88bc935f) (w 0x1d8c40188bc93b3 0x1264095847894d3 0x1c6c391837b0942 0x25c4515895b0dee))) (q (q (w 0xe5c1d7412b94f6 0x2a0e19287309503 0x1bd41074a898ada 0x8840cf824e8deb) (w 0x1a6421f883a9523 0x195c2978891108a 0x2a4e3f086310caa 0x211430e8273136d)) (q (w 0x10ac204883b0d32 0x1afc1a18a930e2e 0x2b044d786550cae 0x1d5431887e1156e) (w 0x20ea549c8190fea 0x210454986a51352 0x8431887130dae 0xb1c0b789608e27))))) (q (q (q (q (w 0x2a6605687769527 0x1c4c54ec6d70ee9 0x75c45e47138042 0x18b431784410252) (w 0x195432d82a3053a 0x1d3410385d3135e 0x1efc3b487c50f82 0x10dc34c87cc958f)) (q (w 0x1f4c0ab865b0fae 0x1c4c3e48021158e 0x7cc13a829c958f 0x4a413b829e95bb) (w 0x1a643eb8add117a 0x1d3421b842f0f9a 0x2b8e4d787c50f82 0x1c6c09f83ad0255))) (q (q (w 0x18bc34c86f70f9a 0x26fc32b89c50fae 0x154c2b287d315c6 0x26bc3e287c10ab2) (w 0xeb60fc8ace8257 0xcfc34c8a890f9a 0x27143eb862d0c5e 0x1f4c22289bf0cae)) (q (w 0x1efc563812b14b6 0x1f243e287c10042 0x1f32095c7130ed2 0x196c3eb84370d3a) (w 0x9943d14ac782ae 0x26fa563cac70ac2 0x1f343eb8ae3886e 0x2b1c3e986a50d36)))) (q (q (q (w 0x1c4c3e480210256 0x1c4e110824e8257 0x2212563c5b915d1 0x20a2572c711098e) (w 0xd6c26084d1154e 0x11140104aa786be 0x16d4322868895d3 0x18c4574865695df)) (q (w 0x1ac40b94ae98042 0x2bce306850882e7 0x1c3a57ac4c509c1 0x3ec05c4af7839a) (w 0x2bee0ba84fc95f3 0x2bf60ea81cd0325 0x211441c8ac7107d 0x206c30e86210c3e))) (q (q (w 0x1c7e110871e958f 0x20641a187f5129d 0x141c41f494f8eaa 0x20240d284cf0c42) (w 0xa8c05e818d0056 0x69640c8755027e 0x141c40484cf107d 0x22a405e818d0056)) (q (w 0x69441d8ac70262 0x21044d78ac1156e 0x39c3898884834b 0x14cc44881a50116) (w 0x5d4191852f0a62 0x1af43fa87af0ada 0x144398854b0686 0x1d5440c89af156e))))))))) (q (q (q (q (q (q (q (q (w 0x22ac41e87e11582 0x18c432a8657129e 0x1f8456089af156e 0x4ac01087e114b6) (w 0x1c1c43d412b95d2 0x22140b281b8834b 0x7bc127857101d2 0x248c50340e9833a)) (q (w 0x1b9435f884501f2 0x2b9c40c881b0eaa 0x3a42b884928adb 0x1c4411e856d03de) (w 0xd0c21985570e2e 0x18c413286570f5e 0x210440c87f50eaa 0x2a4400240e990f6))) (q (q (w 0x10cc07385570e2e 0x195c3d783430116 0x18c443d80e904ca 0x69440c87f50eaa) (w 0x3a60108ae90256 0x4ae07d81090939 0x3a601080e91539 0x295a0d2c5b70bf1)) (q (w 0x227c0104493898a 0x196a2b6c0e90f92 0x2341d845b7888a 0x18242db86510dcb) (w 0x1f24010856d0ca3 0x225a074c0e90ed2 0xfc425f456d89a2 0x216c40b88510712)))) (q (q (q (w 0x1c4e41089d88e0f 0x1a3a448c4370cad 0xc042f9489784da 0x276622289be929f) (w 0x186a548c0db1555 0x48c0794a9d874a 0x2b45224ac781b2 0x138430683ae948b)) (q (w 0x27ae0ba89ea95d3 0x19ba57fc56714ad 0x299e31283cf14ce 0x2c0631284690cdd) (w 0x17cc26085990a09 0xbf415c836909ee 0x2c0e170862705f6 0xf0a582c5c10d15))) (q (q (w 0xe1c4f04b078c32 0x27444349e1842e 0x1c4423886bc910f 0x9460cf825088e3) (w 0x8da584c39910fd 0x15542494b0b847e 0x8d40c2892a8927 0x24ae12089d30466)) (q (w 0x2c3600f808b0179 0x2c3e224847d0971 0xb8a588c2d9077d 0x26ec24e46d98db2) (w 0x5fc36c49bb816e 0x1c4236cc5070a0a 0x1b42589c2e30e02 0x3dc08180410d96))))) (q (q (q (q (w 0xae418846cb81e6 0x2c5e38282e2962b 0x180c1ca85090d6a 0x79c0f4868a9633) (w 0x2c76096829e9637 0xf0a58fc3f90781 0xea45124b2187f6 0x2c9647482d89647)) (q (w 0x2c9e1e0834d05b1 0x123a594c39b0c35 0x9a43d14b2b8222 0x2cbe2ae85d2965b) (w 0x1412598c3710bad 0x77c2e44b3385c2 0x19ba59ac5fd0be6 0x11341e04b378c6a))) (q (q (w 0x2cee26a861a9673 0x2c5259ec60d0a09 0x22f258ac4e5003a 0xe6c1df4b3f8c6a) (w 0x2d0e0a082a29683 0x2d1613a81f70541 0x2cfa5a3c395079d 0xb5c27b4b3f8c66)) (q (w 0x28dc30385049693 0x2d361a682dc9697 0x2c2a5a7c371093d 0x181c3294b5182f2) (w 0x2d56213865696a7 0x196a5abc6dd013d 0xb8417e4b59887e 0xa6014837516b7)))) (q (q (q (w 0xdd621380891375 0x226a4ddc1790a15 0x167445e4b5d8266 0x18b432a4b5f8b4a) (w 0x7dc3a188bd16c3 0x1d0e2a78b6083ef 0x2d8613a82771179 0x8d25b1c2cd05fd)) (q (w 0x118c45e4b65821a 0xafc17c4b6788d6 0x2d0e1028b4296d3 0x10ac5b5c62f0cad) (w 0x2dbe04786b496db 0x2dc62a9816710fd 0xf5223bc72308ed 0x155c32a4b7385c2))) (q (q (w 0x16f43454b758c5a 0x2de6046897096ef 0x16e4344811d0d15 0x26f628f89bc96f7) (w 0x17625bec00b0599 0x24825bfc06500ce 0x145a490c9df16f6 0x280a5c0c5b309aa)) (q (w 0x15b25c1c5b309aa 0x147c478456d8a3e 0x239634988e4970b 0x2e1e0e681c90a0d) (w 0x1af25c4c6e90d79 0x128424e806d0216 0x1bfc1644b8b8396 0x119424c4b8d8d62)))))) (q (q (q (q (q (w 0x10cc5b54b8f885a 0x2a41f788ba96d7 0x2e4e2d085069723 0x1272572c4c515c9) (w 0x138a5cac42d08ca 0x18342704b978c1e 0x154c32a4b998766 0x267c3294b9b8c5a)) (q (w 0x231e1fb88c6933f 0xd941b389d107d1 0x191c06b49d186c6 0x190c3268ad681af) (w 0xfac2288b10973b 0x18ac4d44b118736 0x2e862228970973f 0x14725d1c03701a5))) (q (q (w 0x1a325d2c4d50b66 0x8d25d3c47d0c8e 0xb741874ba98156 0xd9c1b286889757) (w 0x274c5d4805e975b 0x2dde1458b76975f 0x2ec63f082010f5d 0x2ece189834f05b9)) (q (w 0x188c13a85ab0ce1 0x2ede2b08156976b 0xf12579caf307a5 0x2eee1cf8bb980fe) (w 0xf0a5dec5430c35 0x8bc1f44b27964e 0x68c29d4bbf8d22 0x19244d8453b8b36)))) (q (q (q (w 0xaf4161887e9363 0x2f0e26189909783 0x12825e2c373093d 0xfa25e3c3730282) (w 0xf125e4c3a3015a 0x27d402f4bcb85b2 0x119458949f593a6 0x2cf41e94b1388d2)) (q (w 0xcca5e6c2e1167b 0xb4c1e14bcf906e 0x2f4e03a803497a3 0xb025eac413091d) (w 0x14385871705c6 0xd4402142c1872e 0x2e763258b9c97af 0xcca5ecc7c70665))) (q (q (w 0x13545044bdb8f5a 0x1cee322873a9413 0x2ac2302c8c30c09 0x15f42c848c38af2) (w 0x16462bf8b848afb 0x292558c5231705 0x6c50940a58746 0x117e2c0845e9427)) (q (w 0x2aaa53bc4d114ed 0x13444b94aab8c6a 0x2dde34d8b7692e7 0x2a42514c2211451) (w 0x8841284a918c76 0x2d961498b6484a3 0x29a248ec3f51239 0x5c5544a69906a))))) (q (q (q (q (w 0x2c2615a8b089553 0x2c4a5c1c2b11719 0x189c59e4b1386ba 0x28b61ae8a2c967b) (w 0x2b225c2c6250cdd 0xd744f4463b8c76 0x11c61ae847093d3 0x2d9a443c017110d)) (q (w 0xd7c5af4ac986ba 0x2d9e1588bc096bf 0x2c625c5ca4b1715 0x82c0fb4b198c1a) (w 0x2a3e1588a8e83ef 0x2e361b183670a35 0x2c4a554c2b51551 0xad458c4b138566))) (q (q (w 0xea422686669633 0xb4c1fd8b069783 0x186427b4bdd9212 0x16242bb8ad697bf) (w 0x2f8e120823497c3 0x2f962c0857315ad 0x247a5f3c39f131d 0x15cc27c4be98746)) (q (w 0x27c632289f097d7 0x1cf25f6c5670cb1 0x9405d4bef80a2 0x19ba5f9c13d17e3) (w 0x2e625fac67303ae 0x14945ef4b99857e 0xfa25fbc3c5135a 0xd2c2fa4bf985da)))) (q (q (q (w 0xd1c1e34bfb8bf6 0x2ffe1c983b097fb 0x23e2549c08f1525 0x1c6c1bc4c018c56) (w 0x301604d80b69807 0x6560ea81cd0329 0x174a05ac0b50331 0x10dc32d4c078b42)) (q (w 0x18f43498bac9813 0x9b434788369817 0xd941b3829d02ae 0x303e0ff88bc981b) (w 0x2f64608ca01106d 0xc9c1b386310c56 0x304e196832f06ca 0x38a60ac1870475))) (q (q (w 0x304c32a4c178d36 0x306e0ab88369833 0x230c60ecc191065 0x2e3260fc54b065a) (w 0x7e448d882b12ca 0x209c2a587ad02da 0x152c0ab4b8d8fbe 0x15f460c8be09843)) (q (w 0x152c417832d171a 0x165a5c6c791183e 0xd9c2fd821504ce 0x30661978361064e) (w 0x1a84611c2650b2d 0xc9c60f8b8d1832 0x38a5c6c82f065e 0x3072071c36506ce))))))) (q (q (q (q (q (q (w 0x2e4440f4c198a96 0xbd45168773079e 0x65c0f781fb0056 0xaf428e81790326) (w 0x295c27384c10c1a 0xd8c1b388230926 0x259c40d87f30ea6 0x30760b688070c3a)) (q (w 0x140c0f781fb110d 0xac50580bb161a 0x12ec1fc81210ee6 0x2c44228881f096a) (w 0x201c4b3881b183a 0x20dc50b882b0a46 0x306452f816d01c6 0xcbc1b08365064e))) (q (q (w 0x152c3f98357065a 0x20bc5c685eb0f22 0x130428e4b11904e 0x20ac0c98a5702f2) (w 0xd8c1b381f91236 0xf1260cc8270a96 0x8bc28e4c1d873e 0x1a3c5d689d10c2a)) (q (w 0x188441b882b103e 0xd941b3861d0c3e 0x18a432a49d186c6 0x15f45f08c1b175a) (w 0x2e342f5854b065a 0x5b460c4bad905e 0x2c443ef8bad0f5a 0x3032588c791104e)))) (q (q (q (w 0x38c60d4bad83f2 0x1eb44198bad0fbe 0x17ac58885831186 0xcb42a58791171a) (w 0x2e7c41945eb905e 0x208c34d86a1106e 0x20dc5cf88229623 0x2c44133883301c6)) (q (w 0x26fc4194b11905e 0x12ec41b842704ce 0x2c44352814d01c6 0x2c46417836106ca) (w 0x109c5c6c2ab0975 0x20dc1b08365137e 0x2e32071c6a501c6 0x207a5c6c36106ca))) (q (q (w 0x206c04689711792 0x20cc5c6842708a2 0x1dcc1b1836501c6 0xd9c35285f91622) (w 0x38e41783610bd6 0xd8e1b183651791 0x2d745c6c2671065 0xd941b38c16975b)) (q (w 0x20dc2348bac981b 0xd8c40f882f181a 0x2c443b980e31046 0x7b44bc40e38fbe) (w 0x19a435585f906c7 0x17ac417836106ce 0x1244071864f052e 0x2c460b18192903f))))) (q (q (q (q (w 0x1f1a5d6c2bf1389 0x207c41b8a011356 0xa7240fc36506ce 0x1a3c0f68c0d84da) (w 0xd941b386990bf2 0x305e2f5882f06c2 0x12dc1fc88a90ee5 0xd841b282a30242)) (q (w 0x1d0429789e89833 0x1d4c1ab86730ce2 0x1d0632b83430fe6 0x147c4038b331055) (w 0x14bc2a988270a4a 0x11d433748078a62 0x2dac45e852f100e 0x1d0413b86bf0e56))) (q (q (w 0x1d4c1ab8c19040a 0xd0c21388230fe6 0x2b7460986550cae 0xd5c222881a86af) (w 0x20bc32b8c17106e 0x20da1abcc131046 0x1d0630e89d10d32 0x208c3a083570f21)) (q (w 0xd5e40f80e3105e 0x1e443a0c1f912f1 0x1d4e07187ad1046 0xd5c3a982691065) (w 0x1fce1308bd88ea7 0xc9c60588371482 0x17e40f6832d065e 0x17ac1b3882f0d3e)))) (q (q (q (w 0xd5c419875306c2 0x98c10d40e381c6 0xcbc1938a4117b2 0x7b4196805d00ae) (w 0x1a8434988370fbe 0xd841b385f70be6 0xd5e07185eb105e 0x208c15683630fbd)) (q (w 0x20bc07185f30bee 0xd8e1b383610bd6 0x2643a9c23f0451 0x109c09084b6900f) (w 0xd841b289bf0546 0x20cc41b87df03da 0x1a644ec8836903f 0xd842f5882f0be6))) (q (q (w 0x207c1fc881b06ce 0x17dc1b186a50d32 0x17ac41780e30be6 0xd5c419836706c2) (w 0x1a9445487de86af 0x38c2f985f703da 0xd9c1b085eb105e 0x86a1b1c3570ee6)) (q (w 0x207e02e8057052e 0xab640f82ad0fbd 0x7b410a8acf0fbd 0xd8c15688230ee6) (w 0x20bc07185f30bee 0xd5c1b383610bd6 0xab6134821a81c7 0xf3a1abc09b07a9)))))) (q (q (q (q (q (w 0x18f4348436185c2 0x60a1b1c36506ce 0x2b4407145eb9712 0xc9c13987f2903f) (w 0x8d23f9c32f065a 0x1fcc41b482b847e 0x20cc40f826d06c6 0xd8c5c687de86c7)) (q (w 0x1fce222899e86c7 0x158432a481f811a 0x18ac3488836905f 0x20ce1b1836506ce) (w 0x1eb412e8a5b0fbd 0x95c41986550ac2 0xd8c071877304aa 0x956196805b01be))) (q (q (w 0xcb4122805b01bd 0x208c58f881a80b7 0x26fc213843f088a 0x2040428c1106c6) (w 0x2f6412a836506ce 0xcbc196832700b6 0x18a4606825880b7 0x6b43ef85610caa)) (q (w 0x97c12d87ad15b2 0x38c1b1805d065e 0x193c135405b80b6 0x5d441341ad86c6) (w 0x19542a58559038a 0xc9c10f81ad0086 0x6bc07185cb00ae 0x1f1c318832f00ba)))) (q (q (q (w 0x1eb202bc36300b6 0x18c402b8265105e 0x38c1b1805b0f8e 0x157c223865a80af) (w 0x15e02b879080b7 0x2b4a02ec0050e15 0xae418940e386ee 0x6be15d83ae835b)) (q (w 0x87e24e8339093d 0x186a12ac2d3078d 0xfb44384257883a 0x97659283be84b3) (w 0x227202fc05700bd 0x15c440432780ae 0xcbe02b8922865b 0x84219cc05711a9))) (q (q (w 0x15c4e7421180ae 0xd9602b88d686c7 0xcca1b3c05713a5 0x15c495433380ae) (w 0x1dce02b89208e17 0x2eba3c8c05713e9 0xe6c12c405780ae 0x1974482884484b3)) (q (w 0x11e232ec37f1316 0x146a3d6c4a10812 0x8ae49285b90456 0x1f1e05d809b1175) (w 0x288a3efc6471515 0x16e428b481b88aa 0x209e31388389047 0x20ce0f683690bf9))))) (q (q (q (q (w 0x5e441bc26d0461 0x227608380ba9103 0x17a46acb1b030d 0x1a2c24488d78b7a) (w 0x17ca490c3630d1a 0x2892491c5850702 0x15d4356492b8d26 0xba44de46ad8fd6)) (q (w 0x86a4c5c8391082 0x148c2f949cf80ee 0x1a6443549d18b72 0x262c41f49d38d2a) (w 0x8641c689c69317 0x16e4291892693eb 0xf0a493c69b05d2 0x13fa520c8bb14a6))) (q (q (w 0x239a529c2d50b1e 0x2362569c4550b16 0xcca58fc69b0b72 0xdec24c4b2585aa) (w 0x2e361b485f89713 0x12fa5d7c1ed1325 0x2c9427d4bd997fa 0x302e2c5833297fb)) (q (w 0x152c2704c0d8af2 0x304e22a83329823 0xc0e1e083030789 0x1ce260bc01d05f5) (w 0x16644d84c198c8a 0x187c310884a9837 0x307e2978af69097 0x2cc243cc60310f1)))) (q (q (q (w 0xcc02f4b31840e 0x614053805e984b 0x309e1b18233046a 0x2c92614c4610d1d) (w 0xc044e84c2b8e72 0x26f42bf859105d6 0x17cc03d85f4985b 0x30c63228b24985f)) (q (w 0x1a22619c5ff1121 0x35261ac647090e 0xda417f4c378066 0x5240a1805e9873) (w 0x191c24386908287 0x30f610c85fc9877 0x13f24f1c64513c5 0x1a4c6164c3f8af6))) (q (q (w 0x17ae00c85ea985b 0xb2620c3f51489 0x2312016c2fb0cee 0x45612f8295022a) (w 0x2b52621c63f1675 0x1c3c3374c4584e6 0x2b8c3f6470f97ea 0x43c01b80cc988f)) (q (w 0xb5c2c84c4980a6 0xafc4f3895a9897 0x1ec452c87a292b7 0x213c52c87d493cf) (w 0xee46218332989b 0x312a627c44d08aa 0xd6c51a4c4b869a 0x314613b8b1c946b)))))))) (q (q (q (q (q (q (q (w 0x314e09281350d79 0x2f1262ac20514c9 0x2af43e64137826e 0x30044488838978b) (w 0x26c5564c018c56 0xa540498c4898af 0x316611f823504c2 0x216262dc26d15a9)) (q (w 0x316c11a4c5d93b2 0x3186051823f18bf 0x1eca631c9750f79 0x2f161348261178a) (w 0x64c08a81f90f65 0x2c2c11a8179030a 0x45611f822902c6 0x1c5c09281350d7d))) (q (q (w 0x31965b58b7512ea 0x111441d80a30229 0x2f1442c862b0cae 0x31843cb885b0126) (w 0x2c2c0c28c58822b 0x1efa62cc0a907ea 0x8d413682611492 0x1f8c0518c67847e)) (q (w 0x4543f287ef18b2 0x31a65cf87ec98b3 0x4543f287ef18b2 0x15fc29284f8822b) (w 0x5c00d83d498b3 0x230605188c098d7 0x45608a8c6d847e 0x1422637c1790461)))) (q (q (q (w 0x182430686731102 0x1b9c0c04881879e 0x5642844c718d6a 0x31ce39a85ae82b3) (w 0x2f7263ac3690941 0x1c419c4bdd8a4a 0x2a463bc0d1019e 0x8fc28088c098f3)) (q (w 0x31ee5cf884e9183 0x31f61698525061d 0x1e8a63fc4c315fd 0x28c0674c8183f2) (w 0x237e16988de9907 0x314c14f8c550545 0x97c3dd4c5595ba 0x11a444d8975190b))) (q (q (w 0x31e4130813918f6 0x279a63dc115047e 0x279e134813912ea 0x228460082730f91) (w 0x313457189bf084e 0x45411f8c7913ce 0x31143c349e798f6 0x2e7c3cf4c0184c2)) (q (w 0x109c4504c019802 0x300263dc9bf189b 0x31e24f3c09313ce 0x321e11f8c018126) (w 0x319a644c10707a1 0xe5423483d10136 0x113440d4c47988e 0xe7c62183c11037))))) (q (q (q (q (w 0x31a462387e10132 0x279c3f48c870fc6 0x31724f3c8c1022a 0x1e5a623c83b178a) (w 0x26463d4bc5978a 0x1f946238bc510b2 0x45608a89e70f2e 0x2c9a440c3571101)) (q (w 0x2f1604c89e7873e 0x2022623c4d30a91 0x2202633c3d505c2 0x2454633488185c2) (w 0x141c3038a7e98cf 0x2d460518b5098d3 0x21bc63dc9ab0fad 0x7e43de826904be))) (q (q (w 0x1fbc3d0885b12f2 0xafc46d4115822a 0x323616384e49917 0x139250fc35f143d) (w 0x1741724c8f82c6 0xb9659283c480bb 0x23be29084d111dd 0xa8610281350541)) (q (w 0x15ba609c44d1825 0x246c46d82c51506 0x26004802e9507 0x297a646c16f1919) (w 0x15d40de4c918aea 0x31a62d08c689927 0x2a8e400862b1545 0x19d264ac5750665)))) (q (q (q (w 0x284264bc35f06ba 0x2d02508c55d06e2 0xe7459c4c9985b2 0x32562c28c949673) (w 0x29a25a5c5a11695 0x192c1724c9b83e6 0x326a172c6170c9a 0x134c27c4c9b840a)) (q (w 0x836378820c993b 0x1bc630d842717fd 0x2ffe5128c4b0b21 0x2f2625c7030591) (w 0x2dd4607401f803e 0xc43638720981f 0x19c0ae82f706f6 0xc61db84a1017a))) (q (q (w 0x2e22363c1d30a0d 0x2e2635f8a2d0e42 0x327e13982610ed1 0x9a414e81f90ecd) (w 0x45464f81151943 0xc2651c1150eca 0xc646680bd0016 0x2ec05b80070d81)) (q (w 0xddc53286dd0142 0x127425089a308d2 0x1e13b813f168a 0xdea360c1f91415) (w 0x1afc390820d0056 0x4fc4af8006968b 0x18443068160800f 0xc7419b81a9075e)))))) (q (q (q (q (q (w 0x1c1068b45031a 0x258c05d82a316de 0x1b4436e86ef0142 0x9dc1398a6500a2) (w 0x1284525859f04ea 0x1e09f849d08d2 0x1284003806d0545 0x2ae414f8007827e)) (q (w 0x7e43c341a9827e 0x6a456a82730546 0x328c1308439027e 0x98453887cc8353) (w 0x1e020d4c1a91946 0x31d42fc431d95c6 0x2d1619d84a08ddf 0x4540d488930639))) (q (q (w 0x4fc55c800698eb 0x2b8c3cf40078872 0x31d418e8007075a 0xf8a003c1150352) (w 0x7a0d4c3a3015a 0x5c54f401f811e 0x19a414b8006863b 0x4541308780800f)) (q (w 0x63c1514a9f852e 0x31d6046813f017a 0x19a40038ae3153e 0x2a7c130879e953f) (w 0x31d43c34a9f95c6 0x4541398a9f0ed2 0x2b540038669052e 0x1f341308c5c800f)))) (q (q (q (w 0x211a54fc00704e6 0x9a462e4c7593d2 0x328e09d86d098bb 0x2a7c62e89470f65) (w 0x1e0038797000e 0x2a7e3b4825f0ecd 0x1f5262ec2611909 0x372642cc5d165a)) (q (w 0x157448d440f881e 0x6bc4f44ca582da 0x10bc32b41af872a 0x32a61ca8360994f) (w 0x32ae15982b70a09 0x22fa656c3f313e5 0xff46004caf82ea 0x110c16283ae9963))) (q (q (w 0x8a45728c8e9967 0x22404884430862 0x323e1ca88cf075e 0x2cba4e6c3fd1399) (w 0xdb44f44b2f8402 0x32d647482dc86db 0x32de00a80190331 0x25f6012802b12f9)) (q (w 0x138265cc02b0331 0x24d265dc2b1056e 0x26ec11d49358a72 0x32a41e9866d0136) (w 0x32f613682e1072a 0x20741af835d1709 0x32fe3208332970b 0x328a660c5850665))))) (q (q (q (q (w 0x152c2f941298252 0x330e29f84d69947 0x22d24c2c23f1309 0x331613688b5847e) (w 0x2dba536ca6d0175 0x331414e4cc78a72 0x21ac10387811993 0x21ac52d89d90f3e)) (q (w 0x270a665c9d90f3e 0x23405b4ccd8136 0x4d41514ccf8262 0x17a105c20b19a3) (w 0x15442e94cd3815e 0xcf42188b5f117a 0xba66ac39512e2 0x276c4e1853905ea))) (q (q (w 0x244076809f110a 0x335e1308cca9387 0x270e36e86c51385 0x1f043e28cd51659) (w 0x270c1514cd58e9a 0x9dc13a8a6519aa 0x81c3a687c10f8a 0x1da411f89590f96)) (q (w 0x81c668827304da 0x9cc6658cd70f0e 0x175c19d837899ab 0x18341da4cd78ba6) (w 0x2f962bf8be4876b 0xea25f0c58717c1 0x189c5e1465d8cba 0x28d600d8a349787)))) (q (q (q (w 0x2732654c6271951 0x113c5ec49cd8296 0x14ee31c853a97b3 0x31225e6c6271799) (w 0xadc5724c498232 0x319e3138c6695cb 0x31a25a5c6231695 0x544be4c698c46)) (q (w 0xb0630182c0802b 0x19724bec5a91711 0x154429d465d8c7a 0x561ac80148a77) (w 0xb025c4c1f1181d 0x81c54342c1872a 0x335414e85cb1996 0xb144ed4a878b96))) (q (q (w 0x335604980ce981f 0x2a1a66ccc250621 0x172c6654a878c3a 0x296c5434cdb84c2) (w 0x3374538878699bb 0xa8a543ccdb150e 0x5ee0988a5b02f6 0x1e02080c1010639)) (q (w 0x138266dc84f0152 0x1bb439f4cdd8aca 0x16b429b89128ddb 0x27643c045ad8ce2) (w 0x66c09a802e8e7f 0x5b40fc89751916 0x205266fc4c3191a 0xe5c54149f793ee))))))) (q (q (q (q (q (q (w 0x22142d3871f02ce 0x31743ea82730ce2 0x130c3628c8d19be 0x20043b0886118aa) (w 0x18745438aa5113e 0x1b1466f8c5c9507 0x1d84418886118aa 0x2a0c31b862b0faa)) (q (w 0x6c00c85089507 0x118417089f68037 0x13242d3866f0a0a 0x25c42138431117a) (w 0x213c1ca89c3067a 0x9dc090813512b2 0x7e44a3897504da 0x20045528ccb000e))) (q (q (w 0x27de30e889f0ec2 0x31544fb8caf0f75 0x2b74552889f0ec2 0x25c24fbca830c3a) (w 0x2cfc42784431386 0x9b413b813512b2 0x1eec0fc894712ea 0x1f544188c5504be)) (q (w 0x18dc3158aa30036 0x2b744fb860b0c0e 0x27643cf49f78c3a 0x27de39f89f71507) (w 0x251a657c8b7128d 0x25fe0b681f912fe 0x32bc3dd4cdf98ba 0x32344424caf8ada)))) (q (q (q (w 0x1cf42d6860f0442 0xa7c62a812500a2 0x9cc31b8ab70542 0x32bc4308cdf0faa) (w 0x1d84400861d150e 0x332c4ec88671062 0x81466845ad8e7e 0x1cf634f8a248c1f)) (q (w 0xf3a5f5c4d317d5 0x2d821ccc4090732 0x16242fe4caf8aca 0x337e26485049997) (w 0x19345924ce18a5e 0x338e2c084f68c9b 0x3396367871906f9 0x1c5a673c64b0e71))) (q (q (w 0x10ac674c56b0aae 0xd0c2048c1e99d7 0x1eba60fc157137e 0xac3604ced84d2) (w 0x11b4488824a99df 0x9aa488c63701b2 0x15943894cf18362 0x33ce100879c8e27)) (q (w 0xc3a67ac619131d 0xc56169831517a6 0xefc167c2cf0665 0x2656171899497a7) (w 0x33de4df842717cd 0xf0a67cc09711bd 0x87c1bd4cfb812e 0x8fc4ac421f893e))))) (q (q (q (q (w 0x33fe3b487cb19fb 0x8fc4fb85ad0f3d 0x1dd2680c7811086 0x16b2681ccc50e7e) (w 0x1dd22d6c23f13ee 0x19a414b8115000e 0x327c68140078c3a 0x2a0a4fbc26d116a)) (q (w 0x322a2d6c73f0b5a 0x1d9239fc9690366 0x1da43b38a83957a 0x340e1308c9f84d2) (w 0x9a43dc4d058b5a 0x341c4a3879c9a0f 0x34264fb85ad150e 0x152c0c489ff0be9))) (q (q (w 0x7b426189691916 0x18742948a47053a 0x17e20c4c5010d3e 0x118433a85991922) (w 0x48447984bd0896 0x1a7c14e829f03da 0x6244ffc38907fa 0x1ec20c4c947150e)) (q (w 0xafc64b87a7191e 0x1d2c11f83f3191f 0x323e3a58c8e9923 0x1c041738c1701a5) (w 0x325c14f812118aa 0x324464783c90152 0x291c15f82690e96 0x27fc0c4823f128e)))) (q (q (q (w 0x276a0c4c947150e 0xb9e15f895d01da 0xb4672809102b9 0x314c50986c505f2) (w 0x4d415f873f03e2 0xb9c3a48a85024a 0xb664b8a870922 0x32c43ca8c0f167d)) (q (w 0x118433987490f16 0xe240f88427097a 0x1e344ff88f307fa 0x48409a8125005a) (w 0x2a1c11f829d053e 0x62434f8c970c3a 0x16b44fb80071a12 0x9a43da402d9a0a))) (q (q (w 0x16b40168799128e 0x10bc540402d93ee 0x159409288bc8313 0x2e6c14f8add16d6) (w 0xa86150862b0caa 0xa842d6c2691085 0x20644fb89470f5e 0xb441e87f50eaa)) (q (w 0x1cfe100829c8543 0xb601682a10f25 0x1cf2150c2d10665 0x1d924fbc6410896) (w 0x276468049ff9942 0x2a060fc8cc89427 0x89c10d8327186d 0x13e40ef81c1044a)))))) (q (q (q (q (q (w 0x149419685f30bfa 0xa5c2bf869f0712 0xb4003879d07fa 0xc9e5098d05150e) (w 0x109c65681af0f29 0xbb4296863f0e7a 0x17d41c1851f1516 0x7340f680690bf2)) (q (w 0xa7414f84610b32 0x9cc31b86730ce2 0x1d243c587870f1a 0x15fc34f89f704c2) (w 0x341430e802d000e 0x2a1c3ce83271426 0x19841ed861a864f 0x27344798317091e))) (q (q (w 0x86c029814b0066 0x17cc62c81c103be 0xe24292832d0bfa 0xff42bf869f13ee) (w 0x33144a38d0687b7 0x284c19383db0cc3 0x19a4003802d1a0a 0x284a1edca87052e)) (q (w 0x32f43e848f384c2 0x270c46782b90b22 0x7e44ba813518a6 0x1f0467f82690f46) (w 0x9d43e187c50e9a 0x23cc136827304ee 0xc9c1ed802d1426 0x29ac5a4474d8c3a)))) (q (q (q (w 0x6bc213873c9387 0x27dc5ed87b10c7e 0x1e9c3db85a7195a 0x11842fc83830e96) (w 0x18dc33886730b32 0x270c28f82ed165a 0xa744a381ed148e 0x341430e8add0c1e)) (q (w 0x23cc2bf832d064e 0xf6c34f82690e9a 0x1984003802d1426 0x34145438a13064e) (w 0x13945b884e0800f 0x32fa0c4c18915ca 0x32043c341af8c7e 0x9a40988a710546))) (q (q (w 0x67c489432784c2 0x374078419f8442 0x1b8c36580410862 0x37636786c90daa) (w 0x110c19e840f01e5 0x25d400f80dc81e3 0x19436a86e301e2 0x20c413a82a3017a)) (q (w 0x9dc55c832713b2 0x1e7c098808d053e 0x376122832713b2 0x20c2078cae509c9) (w 0x1f52196caa50c56 0x374139832713b2 0x18bc65340dd92da 0xf6e2b2865a864f))))) (q (q (q (q (w 0x2e6c45e840f8882 0x194444f4661864e 0x1b262b5865a8ca3 0x1b22365c1d70ba5) (w 0x1d5c45e44418882 0x18845a346c98fee 0x1a2c24288d68dc7 0x1e1a39ec6990d1a)) (q (w 0x2d1c40e474d92be 0x1e5246bc35b0eaf 0x23ec5fc48f392be 0x17e247dc4810c2e) (w 0x18a444f49c38422 0x27de2a58654939b 0x1f4a509c6831385 0x4840744a478dae))) (q (q (w 0x2a16090895e94d7 0x28d2364c81d0d91 0x85c6654a8780c2 0x19243ea4217870e) (w 0x9843e543878c7a 0xe1c4e988fd109e 0x2cb613088589517 0x2b6c13f81cb0545)) (q (w 0x20c43b0813f1206 0x98406e86510f3e 0x2b6e0468651165a 0x1a4c34684611165) (w 0x2b6c1c387cd0faa 0x1f4a56dc65104da 0x2a2c56d886b04c2 0x213a545c26d0ca2)))) (q (q (q (w 0x257c3cf4adb84c2 0x1a545b8c131165b 0xe1c1368adb11fa 0x4fc5964adb8ca2) (w 0x1e5a5fcc65110b2 0x9845fc4c0f92be 0x1d3256dca8b15b6 0x1f2c47f87cd027e)) (q (w 0xe1c1368adb0faa 0x25423a6ca8b0ca2 0x335c18e802b198e 0x4a436787190f3e) (w 0x1d84596813b0532 0x23f44e988011062 0x216424086910b32 0x4a61368651109e))) (q (q (w 0x4ee0aa84590041 0x19441d382970162 0x9bc13881290922 0x23ea094c74d048a) (w 0x1a3c2dc808d180a 0x4ec435848113a6 0x9b41d382970162 0x2dc412281310ca2)) (q (w 0x1d34328884f0252 0x5940be8a288253 0xa660b681928277 0x12743cb89750f65) (w 0x9a4331868d08c2 0x2c40aa8021084e 0x91432883a7052e 0x9b406e837f11fe)))))))))) (w 0x8fb8262 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1842008533760000004),(3,954832945695694872),(4,653654103178505948025053118473),(9,382846103521140741),(10,237708971094752496350132379657),(13,64878099054599),(15,382828510462550021),(16,8117522257818525302908),(17,564532698138107373520033136656),(19,328780366661976081),(20,4169428079253632917521),(22,1026937271796375576),(23,9740205143287027277828),(24,277327888645634573858154684436),(40,14942214005766452543494),(43,106115221536912),(45,8389533773),(46,30830265051111517839212548),(47,11678236816),(79,152834129723415),(80,152837887868951),(82,118211795435673),(90,1771072099553774870551),(97,10805747849),(100,9261256434031359631513),(107,140202900938967),(110,69824693149721),(113,62128917282833),(116,8117522257818525302825),(120,250091091644622531142235504644),(127,572024230804463647),(128,3173191286739557343248),(138,1144037463540572278),(148,77078318546802061062168601),(149,53332488216599),(155,53332622778385),(157,463903200232415267),(161,106114550341785),(170,123158188531864),(171,8523849836),(172,4353895526037841027107),(173,12953026600),(174,46734680629268),(185,30225580658762185879633924),(189,94565583822873),(192,1324083581899038754),(193,1324114368627269666),(196,20771236167982662869043316256166428676),(202,499925399913136136),(207,571991241496305699),(210,77380144848958513820860591),(211,118780688316700323622207492),(212,14899937495),(214,8560226109437932273733),(215,16980598988),(222,1053962173800874068),(250,108311895253074),(251,20771479569277307081933198623699615750),(261,7583834129),(262,2271823009066154195719340926566406),(264,132503030833310),(267,9445818460806594273425),(271,101553901355202207348424720),(273,216057927589922),(277,77380661380308928101400761),(284,104465954029591),(296,4501271291104506142743),(298,8449599696438547783828),(299,124259781009618),(300,1031445275377049801),(302,5192923331760982463072209833967816),(319,311984466277949301900057903110),(332,454889953663721510),(336,1053968221517455557),(342,1139516270720696464),(352,1260132316336918792846868206885571883733925892),(356,11953868503918762827780),(357,11953940561512800755716),(358,11953940565911115702276),(359,1053962173867958469),(369,179226167279687),(370,9261296970277437530260),(371,454911396825079841),(373,14362935495),(374,15436677319),(375,15436792007),(385,8117526774615044055188),(394,70126147119328882098487448),(398,3173191286739758669840),(402,14942340130748496445506),(403,8389353557),(406,138546988892239),(407,132504104607902),(409,15705260236),(412,101165875511440),(414,46734747738132),(427,680108421227929670),(432,4353895523839958990921),(433,17114325136),(434,12819243169),(435,12953575568),(438,172882219891447854267765631997889447329798),(442,547234787291443061017828130841),(444,12396644407632368042000),(445,12396716465226405969936),(446,12396716473473078755344),(447,139105066270805),(451,140204577882170),(456,1080978823225868432),(460,531475889428029510),(468,140754468954238),(469,454910297178931221),(470,436884901003075609),(474,445906946349367316),(493,68726255485005),(519,68726255427661),(544,68725181620269),(556,138553499295956),(559,1085493419445952713),(568,8032096675049588280127517135863814),(570,12913153249393756520478),(571,14462814860124271362078),(572,12913288357382577635358),(581,1008928926708973726),(582,1144037465621479582),(583,1144036915530088606),(585,58830650449961),(587,53331616079897),(614,17614096571487847502423012084151386128),(615,1062976521022021796),(621,802215371406646180177395392537),(622,7583948848),(641,59380406231075),(666,7584186447),(668,26391030816776),(669,4169446102449913290797),(675,16040427691),(678,1157565308946219104),(685,973055026759360682935169073188),(694,132506655170733),(696,216197523877076997),(702,1139541012483776624),(712,1139543212379906244),(719,6174711875),(724,6510313551),(726,116559843393620),(727,13503584177088541573166),(728,13503584176538450182190),(731,8389492821),(738,1080995317913796782),(739,1144046262788374702),(740,1144045712696983726),(743,1157564200911765600),(757,30830486299435568262791184),(770,1157564200911634496),(775,4362412049),(797,50033483800596),(806,9261319493223376789691),(808,8389304345),(814,139105067008126),(816,2535551290036946105958170873692166),(826,69826371108926),(827,40136872591377),(854,9335119974268373172288),(856,1751936541212590084),(857,14352044320389790793794),(858,1769950939722072068),(859,328789163828871193),(860,14429913254),(861,14794766178158820032578),(862,14610172612439680614406),(863,15089787958356128956422),(864,454899299512557576),(866,3252489),(867,4353927053985890951215),(868,529870376669163829950157144080),(869,508966135749017647),(870,3350797),(871,14351918195407746891782),(872,14462598659850004201478),(873,3219781),(874,14794640053176776130566),(875,8389304379),(876,160631556160955848766570368327061680029702),(877,328801260268757017),(878,3252503),(880,3350807),(881,51682885673030),(882,50583239802905),(884,3252519),(886,3006759),(887,633898146676459607517467213856),(888,1126024166488317972),(890,122105640140007374858846224),(891,14499618272979467206722),(892,1139531116543770772),(894,1783494179163848770),(896,3252551),(897,3252549),(899,5192925804920682521529201118068808),(900,3285319),(901,127006546272400),(902,9335119983066211024996),(903,21103969179244888091607775611196112962),(904,14610298737421724516418),(905,37220919453081069725216976630066692112),(906,3285359),(907,15053020595190753755202),(911,4501537034272000925731),(916,4501537037571811065906),(918,1067470223769706644),(919,72845197015620544632070284),(924,137454725931218),(925,1148547663124029610),(926,9408965510004966146192),(927,62126769553453),(928,53330676391977),(929,8389533803),(930,67703387880465662587568132),(934,77072194223254994613125145),(937,11007107220),(939,7895737939986469216326),(953,633902378359572664730294550702),(968,968380035106193552),(982,866596112242180292797012377630),(995,65289927318517244970082312),(1007,1148555909393907752),(1017,68726725189652),(1027,14295531673),(1037,9335106465120168443968),(1039,68726725189657),(1041,9408924972660920434854),(1043,963886876476629076),(1045,12751937686),(1047,68727664943149),(1049,9445818463007428714545),(1051,101166211055679),(1061,15436791927),(1080,8449599696438547857609),(1081,8449617709186715222088),(1082,53332421566496),(1083,62128917159968),(1084,535983887169003593),(1085,8389492795),(1086,1135036313546424524),(1087,262470492037476332791580901380),(1088,55615273706749051450089545),(1089,139105067114622),(1090,1787965338231554052),(1091,1764762774112797123438590556241924),(1092,12349390997),(1093,1126028565139980498),(1094,12349391001),(1095,1360025),(1096,68727664812117),(1097,53330676531225),(1098,9445818463007429754929),(1099,1153061708313116735),(1100,9482653343878499565664),(1101,68725987065888),(1102,283744370790965256),(1103,8389607509),(1104,120960776315028),(1105,120960776315033),(1106,999917878962200774),(1107,137454121869525),(1108,4362469401),(1109,35737148137497),(1110,16779067605),(1111,572010485164728352),(1112,53332622934081),(1113,53332622876737),(1114,1556633),(1115,12349284415),(1116,14295695524),(1117,972895731307823254),(1118,2150158270771006118235229424582662),(1119,12349374617),(1120,1253479),(1121,1139541013222342768),(1122,117108324352148),(1123,77380144799410671918325920),(1124,1022438076189417668),(1125,14295449750),(1126,53332018757652),(1127,47834460618772),(1128,1022435876964696217),(1129,990912329042010260),(1130,1153061709118488743),(1131,963835197752254543),(1132,1153061709118554305),(1133,56631627382820),(1134,8389361723),(1135,1031443076219478164),(1136,69827377799213),(1137,8523368657784919367830),(1138,1148557009375518910),(1139,1153061709319864540),(1140,1153060609606656197),(1141,1153060609606910045),(1142,1153060609605869661),(1143,1139537714687320237),(1144,1062977070912282820),(1145,963832448436150304),(1146,53332488618009),(1147,140200283406486),(1148,572024229395619902),(1149,631425892526117358895643451417),(1152,202684525636100104),(1153,292756517445337105),(1154,1130524467246309524),(1155,8523395679382683590806),(1156,8707908163813708046537),(1157,959382182505381981),(1158,999917878961684563),(1159,9482765981148183789652),(1160,572010483151233055),(1161,571991241496346666),(1162,531476438915391510),(1163,508966138030718993),(1164,25994340245071138465562628),(1165,59380540940324),(1166,1040449725517078681),(1167,999917878962176153),(1168,9445881521099398373520),(1169,77380587593335931865243849),(1170,77380661380308928101400766),(1171,9408924972110090674369),(1172,1085496718383685828),(1173,9408979025752724644060),(1174,1085496718383702214),(1175,77380587593335932066791632),(1176,9408979020804519690448),(1177,77380587593335931865268429),(1178,10847144908894574551048),(1179,1040457422299799716),(1180,68726725320740),(1181,120960574963908),(1182,8449599696438547857613),(1183,122607426191521),(1184,68727664943205),(1185,1040457422434017446),(1186,118209849376921),(1187,35738289020969),(1188,67627213692964),(1189,563009333827960868),(1190,382846104863318041),(1191,633898146676459638310772990149),(1192,328785314464317460),(1193,128655344099495),(1194,328785314934104084),(1195,436889298781020180),(1196,118210252177561),(1197,454914145604149284),(1198,454911396825079828),(1199,62126769381408),(1200,454910296172298260),(1201,436884899660742676),(1202,91812442480676),(1203,486444290798067748),(1204,486445391383535689),(1205,139654956302400),(1206,4362584089),(1207,436895897998401561),(1208,50583374045204),(1209,1085497268072390820),(1210,35737148137504),(1211,531485236082286662),(1212,6510092336),(1213,828750302635262088),(1214,1416249784221313715604778705854924835998793734),(1215,828717861135818793),(1216,14429765785),(1217,14429659175),(1218,14429659199),(1219,1144053402029006873),(1220,108306794856456),(1221,631418638861041650076253601876),(1222,62126769414176),(1223,120960776315090),(1224,4353895526038982172710),(1225,91812442480648),(1226,807172572726217250026364936227),(1227,968389381894357087),(1228,1031448570488528965),(1229,64079414691540038872162345),(1230,9371846778645937561669),(1231,563009333223923732),(1232,31133492715770148257054724),(1233,508960090381426720),(1234,990910129817329812),(1235,13423091849),(1236,8389607521),(1237,8389402683),(1238,67707963425188350933532820),(1239,35736879570961),(1240,140754603065531),(1241,680108420758126662),(1242,436899746557763616),(1243,572025880072405054),(1244,531478088451285062),(1245,752166016339730502),(1246,1148550411634647238),(1247,8523849820),(1248,1080989263283986477),(1249,77380144857966262831390878),(1250,68725651447876),(1251,77380144830936419401334960),(1252,138554237493460),(1253,7969961814928219381896),(1254,16845348949),(1255,864788446912544929),(1256,77380661380311127124738249),(1257,1157565307067269232),(1258,8560284664479895593158),(1259,995415928669397190),(1260,8523849813),(1261,50583374045252),(1262,8560262142083443769353),(1263,77380661380308376802107568),(1264,9445818464105129156753),(1265,1153061708111863998),(1266,77077913394053208803385520),(1267,1026939476592099476),(1268,2576128491667288936085706539925510),(1269,1085495068914647213),(1270,9445818464106203160752),(1271,69827377856604),(1272,1153061708514549950),(1273,999917878962077849),(1274,633898146455031147735266369681),(1275,15905824890),(1276,120406859235476),(1277,77380144799411771899830473),(1278,14429962424),(1279,1139494272971030552),(1280,140203706269883),(1281,8781695141208057897161),(1282,68725651447828),(1283,9408924951217289167008),(1284,1148547113166889158),(1285,454889953663721480),(1286,1080961229026328735),(1287,8560320698774942449828),(1288,4169419077551936512045),(1289,5192928283823850746904325165260958),(1290,508966136889843753),(1291,486445391383207977),(1292,12961311744027297408778765592730583044),(1293,1153061709117382719),(1294,508949093990039560),(1295,277332120402588623616199491590),(1296,4169419070954866581540),(1297,1053962173263904832),(1298,9445872513900143747292),(1299,486413501519396881),(1300,3800295016303744548899),(1301,436871705521192977),(1302,2576128492272046993798200480104454),(1303,62126769414169),(1304,91811972677640),(1305,531481387657117734),(1306,3763460089245669244944),(1307,572024230469492798),(1308,16779067607),(1309,172882219932017626141809767078320173989894),(1310,11678310503),(1311,139098421985304),(1312,534855084593347405261383606280),(1313,4169419077551936348201),(1314,127008090284233),(1315,1080966173539827797),(1316,572010484828979259),(1317,6510207008),(1318,53332018872345),(1319,15436800184),(1320,76775054668777454925660358),(1321,8560320691627646886052),(1322,828688722466906120),(1323,486444291670253609),(1324,572010484829003835),(1325,62126769381401),(1326,1080992568060772464),(1327,9335119983066211024940),(1328,1947311891209171793384306454347780),(1329,2271892346101135253292025345753104),(1330,119688341966159519812812806),(1331,574474002032999537933944545362),(1332,628911625031406149845175746576),(1333,8117522257817987522593),(1334,855705371824824328),(1335,139102448681024),(1336,69823350923289),(1337,589329584920260865686243713060),(1338,1126015362812125220),(1339,1062976521022054601),(1340,572022027821768727),(1341,53332421550100),(1342,9298239945234266267673),(1343,572024230469492830),(1344,84117001969705),(1345,5608382191298467438616),(1346,88518269870121),(1347,5350015188124945465374),(1348,2271899778577775274351287710793772),(1350,1004372544080232510),(1351,1360506088001651258648640794274103314287214596),(1352,572010485097603131),(1353,454910294360268805),(1354,973051399391569989443606708230),(1355,572022031445876783),(1356,83573017853976),(1357,302093036623936559932040830997),(1358,16779067611),(1359,83566776385560),(1360,5704802324),(1361,1134976933005123634),(1362,69827176611919),(1363,15369789519),(1364,3136320309993406652420),(1365,572010485097603098),(1366,51682885672982),(1367,98531808194118316653608998),(1368,1085496718316462281),(1369,4686004451915929427988),(1370,1157564200911765568),(1371,35738087710761),(1372,2147688455),(1373,328785315336847385),(1374,571992890763747369),(1375,1157564199972110415),(1376,35738087579673),(1377,1008897032951955500),(1378,105784551419031454325391380),(1379,414363603391684628),(1380,2150175607069896720337866078683142),(1381,7822194152572608389145),(1382,62128917061673),(1383,53330676416537),(1384,62126769553449),(1385,9445881522747860492493),(1386,6510092350),(1387,1135035763589218428),(1388,864785694038827049),(1390,69823350825001),(1391,139100703686714),(1392,1153061709118554175),(1393,69827377766485),(1394,30529029805962833669701636),(1395,22541666254865),(1396,486444291267928132),(1397,119989687923291247769337860),(1398,140200686059670),(1399,1153061708514549982),(1400,17114341542),(1401,4353895519990527082518),(1402,59380809375812),(1403,277332120402588647808542720049),(1404,148635831811342344),(1405,1062975421309026477),(1406,61026049794084),(1407,563005485335552041),(1408,572024230268117079),(1409,5192893616968946859717265602453512),(1410,9445881521098995515567),(1411,1022435876964696212),(1412,262469585527588075253608267780),(1413,11141324950),(1414,22542136057861),(1415,77380661308244186231382176),(1416,90712930852902),(1417,38387305919409498479984711),(1418,534852968530387125362879660041),(1419,215510050996295),(1420,255041340828938943801141018628),(1421,1153061709118038183),(1422,53330676531231),(1423,1148555360108077249),(1424,7859258841836089974932),(1425,9445872508951536042110),(1426,1053968221517553861),(1427,8412688192243150422164),(1428,137454121836757),(1429,1144036915530088609),(1430,1134975283402121248),(1431,508967237810921517),(1432,4169459609948582846505),(1433,4353927053985891147849),(1434,633902075796053851399440351440),(1435,572022031244836955),(1436,1139531116745236628),(1437,137454725947602),(1438,495452589698629654),(1439,2576170576490284032236265043787782),(1440,990910679707459780),(1441,53330676359185),(1442,490945691871977504),(1443,531476438915391558),(1444,71335183677961896250147016),(1445,572019281995808830),(1446,125359158362309),(1447,508960090515644448),(1448,1253415),(1449,68726725304412),(1450,14832083066),(1451,218255071576087),(1452,8389492833),(1453,463918595744276488),(1454,68725987065881),(1455,2576145827663652890332513010057222),(1456,21103644591356310488466182758950109190),(1457,802215371701830118003735330820),(1458,140200081891487),(1459,262473817026211141840735059974),(1460,454910296977907782),(1461,1024091),(1462,8389402715),(1463,118780098020886115820675078),(1465,4353895523839958917142),(1466,8389484589),(1467,1148555360107765935),(1468,50583374045209),(1469,9445881521099398504607),(1470,11953940565911115702281),(1471,62129654865929),(1472,1085496718383702182),(1473,25390246441303525124259844),(1474,117656267997263),(1475,531481387455619119),(1476,20771013044145257318815120054573842438),(1477,119687235224564391571881990),(1478,9445818464107209556049),(1479,69825498669136),(1480,118211795796121),(1481,4686004481607575814182),(1482,69825498669088),(1483,59380406312996),(1484,486444290798067732),(1485,8389484645),(1486,138002401026172),(1487,8523849825),(1488,68725315903508),(1489,65289373785569761890058384),(1490,1085496718316322982),(1491,1153061707440677054),(1492,12752191647),(1493,574473094970082798742581878982),(1494,563005484933226569),(1495,97317986574344),(1496,7822284272946888998961),(1497,586853704731478073889575714952),(1498,572024229798092847),(1499,69827377897517),(1500,990909030104334487),(1501,120960574849175),(1502,137454994415826),(1503,631424986680919950936589779111),(1504,9445872506202085826686),(1505,463926292795432998),(1506,1026939476592099481),(1507,436899746289295377),(1508,14899929286),(1509,68916889244808478203642004),(1510,495452589698654230),(1511,1144042962843959422),(1512,8449581680390569533588),(1513,70730277996751719241498825),(1514,1144036915731415198),(1515,13221625997),(1516,77379554463064067738435732),(1517,1053962173263740972),(1518,72846488526425624830746772),(1519,1062977070777917636),(1520,1085497816955330684),(1521,106115624018070),(1522,1085497817693896828),(1523,14765719765),(1524,122060287959193),(1525,1085496718383685796),(1526,563017030409355309),(1527,13540261456164526620678),(1528,184665178586136593),(1529,436871705521209361),(1530,572024230804963375),(1531,4888645091397863576852611242066068),(1533,9445818464106941358256),(1534,70730720768154582065520804),(1535,633901773896662857417586540744),(1536,118761685713049),(1537,14462679743887837822992),(1539,572019282331623472),(1540,68726725288021),(1541,1139541013557977306),(1542,139104127590618),(1543,1008868445380943904),(1544,130298906689604),(1545,139103926198485),(1546,126456589303958),(1548,140203505000658),(1549,140754602647663),(1550,120960574849172),(1551,314474553042920175137133707313),(1552,15905841277),(1553,9298226494919463764161),(1554,905319193217540233),(1555,1148544910921769104),(1556,1153061708312854623),(1557,9224403481030506987717),(1558,9408979020804251230422),(1559,9445818464107210014865),(1560,9408970007007054176453),(1561,68727463485525),(1562,1153061708313092311),(1564,114903864606728),(1565,1148548761561784510),(1566,77380144848956864553558161),(1567,8671001163216125796516),(1568,127008023060633),(1569,139103993389266),(1570,69825498456123),(1571,9224444023324234522794),(1572,7379557918178389729428),(1573,14647093138680357363716),(1574,118761551200349),(1575,1139537714150580437),(1576,69825498456095),(1577,14610172622886114959366),(1579,83019436843093),(1581,12818587713),(1582,12550373420),(1583,101165136879681),(1584,10268450881),(1585,9371720677853954908192),(1586,2535494342074613157971242221117446),(1587,7822320263809481760790),(1588,572019281996005414),(1589,64877494984711),(1590,1884313),(1591,104465953898535),(1592,19948973304261590514712580),(1593,14462814868921438257198),(1594,304928560186176601732599363992270003109894),(1595,972878684850667668),(1596,972895729361297556),(1597,1144016568390230113),(1598,72846230213461798211363014),(1599,563006585048506409),(1601,972878685320454292),(1602,8321974316),(1603,14497276057),(1604,4353854987594686259231),(1605,463926292661215268),(1606,454917444138770437),(1609,76473450488741795987030100),(1610,139104396091610),(1612,68916889258322026468835528),(1613,5152044032257279179542126351687710),(1614,1062978720246833316),(1615,9334890254399131099160),(1617,9445818464106941382765),(1618,508963389520060457),(1620,463922444504834121),(1621,64878568857667),(1623,1416267479403036666797807287573689943197876230),(1625,55531042127949),(1626,9445872513899271192773),(1627,3221561351),(1628,328789163828887577),(1629,7248584771),(1632,1139543212782600410),(1633,130307564798179),(1634,1253439),(1636,10268188720),(1638,680108420758151238),(1639,46733606461462),(1640,4362469393),(1641,118209178165392),(1642,972878685320454294),(1643,101553938307238249435103248),(1644,534852968530387177594783252633),(1645,1134990127547465752),(1646,563005485335814212),(1647,531485236350738502),(1648,531484686594924614),(1649,8892375604550803497156),(1650,2271867584580155762065474714730502),(1651,129207985914043),(1652,123315045777652445849600045),(1653,1010196855010560369844457848877),(1654,139102448681004),(1655,3726571101399275610137),(1656,138551351525421),(1657,1080899647985524776),(1658,124809335472341),(1659,118761551028349),(1660,125908578640073),(1661,118761551708356),(1662,14429962393),(1665,1139494277131804696),(1666,684616968053465112)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478301,get4 s2478301 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478301 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d3247ec3970761 0x239a3a6c12911f6 0x2e9c199858508a6 0x22cc42348fb8d26) (w 0x1a2c23085b511f6 0x3741bf86930d1a 0x213409888f291f7 0x9b4094874d11f6)) (q (w 0xf4404d8c148253 0x1a3434584610b72 0xf4639e89d300aa 0x9b41e88a4d10b1) (w 0x19444358621072a 0xb2c38f888687a3 0x1b4c4a68b0d119e 0x18841ca89030da2))) (q (q (w 0x1d843cf808d0262 0x9bc32888011062 0x2b5c667833504e2 0x18a43238645070e) (w 0x257a1c3c65107a2 0x1e7c0bc8207016a 0xe1c667809b0476 0x2d6094865104da)) (q (w 0xe1e3c281750f31 0xf460bc81650325 0x1b441e88b0d0d69 0x1f4c3dc879d04de) (w 0x4c40fc87ff105a 0x61c47287b90f3a 0x8ec0f4805f00c2 0x121400b809b020e)))) (q (q (q (w 0x1a2c134868d04c2 0x1184556869504da 0x3741bf86950d1a 0x29342a643d184da) (w 0x22cc42b454d872a 0x16f462b8c148e7b 0x1a2c230873d11ca 0x9b41e8854d0d1a)) (q (w 0x5ea1e8c0dd06fe 0x8ea1e8c3d104d2 0xf4405a454d91aa 0xe4c52640b58252) (w 0xf4621c89708253 0x162c478473d811a 0x18c080474d91d2 0x4c466780f301ee))) (q (q (w 0x2d406e8835011a 0x9bc3338427017a 0xdfc13087d70262 0x374328886f011a) (w 0x26344364063816a 0x27ec4ce41018b0a 0x2f3c0b6847b12c2 0x21b42bf857510c6)) (q (w 0x1ef408087a112be 0x2144031866504d2 0x1944437808d0262 0xc72080c0b501ba) (w 0xa8c4b180bd00ca 0x4fc05a80dd106a 0x318a443c27104de 0x1e844af886d0b0e))))) (q (q (q (q (w 0x21bc09f806311ab 0x2d4080885b0ca2 0x296c3d0406381ba 0x194443785cf0203) (w 0x18e03180b501ba 0x23413088870fad 0x374328886f00c6 0x21ba031cb79016a)) (q (w 0x37432880b511aa 0x740d648878262 0x173c4438666835b 0x263403184270872) (w 0xdfc09882690f7a 0x2d406e865110de 0x160429285f280c7 0x3765b78a94816b))) (q (q (w 0x17f2443c28f0465 0x14dc0b048d5860e 0xeda0b0c9a10a0e 0x14de15f8b9911da) (w 0x230c386857510bd 0x18e031829e8e1b 0x18a474c5750e75 0x170c34540638262)) (q (w 0x2e82476c05f06c6 0x9a442c48f3811a 0x23fe2ac865a91f7 0x1ee2481c41b091d) (w 0x15f62be8a5f0aea 0x6b61db81ad0179 0x2212495c63d1255 0x265c5a7494d8116)))) (q (q (q (w 0x26365928ce292c7 0x265e04d846107a9 0x20f24cec0630f25 0x15ec64e49d38ab2) (w 0xacc15a83d28af7 0xd7c5f785ae93f7 0x227607e889c94bf 0x2642545c23d0465)) (q (w 0x50c08a49918c42 0x191459d4a958296 0x2cee2b3887a95b7 0x1a325a7c1f919e5) (w 0x5b43c44b7186c6 0x24e25f7c7e70f4a 0x32bc32a4bf98ace 0x3016315860f16d6))) (q (q (w 0x292c085806d04fd 0x2ae44d58b5d0942 0x10fc4df8acf0396 0xd5c11d4c15827e) (w 0x19d40e58b3e86af 0x7f414c4c178cde 0xca41988596986f 0x9240e8867098ab)) (q (w 0x78c0d541d184f2 0x1cec4f181e384a6 0x31661cf8c1884a7 0xa7414f812503ed) (w 0x166c66f4c6396d6 0xd0c6708a888b37 0x1dd2640c6550cae 0x11a41ea4c8f9a0a)))))) (q (q (q (q (q (w 0x240e088890287ab 0xa740ab85cd183d 0x18ac30e89b70ce2 0x17ea648c2730b9b) (w 0x1c0c38e4c97871a 0x18b42a98652993b 0x329e2b0865a9943 0x1932656c25f17dd)) (q (w 0x1cc189464b8c96 0x1c6c1bd849a8c9b 0xf5e1eb82ea8937 0x1042657c5b91361) (w 0x5fc285441188de 0x26cc11b45a38b46 0xd0427349b38726 0xcca1a0c569037e))) (q (q (w 0x285c3f34cb19672 0x2c1265ec7890fd2 0x7dc6684b058c8a 0x1d0c5b5805b117a) (w 0x19145de868a83ef 0x244c06c8a188e87 0x2f8a06cc6370496 0x286614489138146)) (q (w 0x33f265fc43f194d 0xd4416e4cc78512 0x5940b5887e86a3 0xf1418288d49997) (w 0x1b40cd43058782 0x4f609e80250942 0x17d202ec05d079d 0x2c3c19985290b6a)))) (q (q (q (w 0x7b42138bd9118e 0xa7432b86990242 0x17342a58869053e 0x18c404c87fd0caa) (w 0x2b04138877d07f2 0x2adc32a8565117a 0x20a43fe875d0c62 0x1f42463c85d1736)) (q (w 0x2dac46388d584be 0x2352463c8650c1e 0x2352587c6570c62 0x257c46388551356) (w 0x22f408180f491ab 0xa7c64681cb0082 0x1c5c366860f0546 0x227c32d86070aca))) (q (q (w 0x1d7446a883f088a 0x2e6c0d888290ffa 0x3322020c85d16d6 0x1ff43ae866103e6) (w 0x156436541039052 0x2c3c22388c7117a 0x20a43fe875d053a 0x4e442a8b6b1736)) (q (w 0x4d40928103107e 0x104098877d10ba 0x198410388c68cc3 0x1df442a8103107e) (w 0x4c409c8135024a 0x24e2020c85d0082 0x1edc081c56702da 0x1952020c85d0082))))) (q (q (q (q (w 0x19c2330c65719d6 0x1b2e31589b7183e 0x2442366c28f1169 0x1043cd475d84f6) (w 0x2176636877c8083 0x2b52463c7e900c6 0x31b43be88d5982a 0x1eda488c7e910ce)) (q (w 0x24443cd82690e82 0x9843e849118fd2 0x21a413487b7157a 0x1eda587c7e90f36) (w 0x32443e8825f1156 0x219c3cd87e90ffa 0x2176434885d161e 0xf041e184491649))) (q (q (w 0x27b41e248699832 0x2c94199818703d2 0x1a6404d8ba70476 0x219405d81ed04da) (w 0x296c01582a3053e 0xfdc3be88110262 0x1e6c60c886907f2 0x244442a8097073e)) (q (w 0x222a0c3c7e910ba 0xf1a434c63d073a 0x28bc3be809907f2 0x11441a7858510ca) (w 0x21a6434833290cb 0x1a2c13689470f35 0x1edc43288690a7a 0x1a5431e866704d2)))) (q (q (q (w 0x244442a87e908a2 0x219a42ec18710ba 0x1fa40c3885d0082 0x104463883e8083) (w 0x61e05188f68083 0xc423f4c09312f5 0x26c4a8485d996a 0x21a611e89fc90cb)) (q (w 0x1adc17f81fb06f9 0xae43be88110056 0x263c1e283f907ee 0x1acc38c839f0f36) (w 0x111c2b0883f10aa 0x26ac5b58b75084e 0x1ff432b86550dae 0x89c0b186311052))) (q (q (w 0x1df602082650f6e 0x8f436b88b9107d 0x219a3bec77d0082 0x1df63be804104ce) (w 0x1043be825b0fa1 0x49e093849c8083 0x1df601d812f01ed 0x54a3cdc12f17e1)) (q (w 0x15c23dbc05500b2 0x158450a457183fa 0x1ff629289088fa3 0xf02408c69311cd) (w 0x2362414c39b07de 0xfd44e546978d2e 0x2d7c60b85d2907f 0x49e21c812690ab))))))) (q (q (q (q (q (q (w 0x20ba433c43711b9 0x1bb42d8488b8c62 0x1e03180068ddb 0x30fa463c5590ba1) (w 0x23f246cc17509a6 0x15cc2f94911885e 0xa0c324868a92f7 0x14ae280852a8507)) (q (w 0xbb228fc51f0081 0x140429342ed8a02 0x172628085c88a4f 0x102177c50105dd) (w 0x135402044d189a2 0x135e28084d689ab 0x102287c50f0081 0x16e402045118a22))) (q (q (w 0x145628a80408b73 0x10228cc5190081 0x146c02045178a2e 0x147628e80408a37) (w 0x1022e2c5010b89 0x148402045238a46 0x14a628085288a43 0x1022d9c5b30081)) (q (w 0x170c02045bf8b7e 0x143628680408b87 0x1022ddc5bb0081 0x144c02042e985d2) (w 0x6160c280408a27 0x102471c8e30081 0x24dc02049439286 0x272e4ef8040926f)))) (q (q (q (w 0x1024efca090081 0x29cc020473b8e76 0x27964f280409413 0x102267c4cf0081) (w 0x14045274a7394ee 0x29165228040949f 0x102385c70b0081 0x26f40204a6794ce)) (q (w 0x29de5bd8040937b 0x1022c8c5910081 0x25cc02048e591ca 0x2c3e5c0804092e7) (w 0x102558cab10081 0x249402048f191e2 0x280e5018040924b 0x2cd23b9c7730081))) (q (q (w 0x15b40204b358a02 0x2dee5d280408adb 0x10248ec91d0081 0x8ac0204907920e) (w 0x2c7e58f80408457 0x102493c9270081 0x27440204b81985a 0x278e4f1804093a3)) (q (w 0x102425c5011095 0x309c0204ba59882 0x2f666218040974f 0x102477c8ef0081) (w 0x2ffc0204bf1989e 0x30562808cc297ff 0x102496c92d0081 0x23a4020474d8e9a))))) (q (q (q (q (w 0x23b6476804091d3 0x1022a6c5010a99 0x2b6c02048239046 0x94e129804095b7) (w 0x102280c5011979 0x15cc2e44041995e 0x16f4145868e983f 0xd5e6148356984f)) (q (w 0x2f3404d88371695 0x174a41bc2e10b42 0xfb41f04b4b83fa 0x11b407f849c979b) (w 0x5e00b89189853 0x21fa48cc9d31081 0x1cb24e9ca931222 0x264414472d812e))) (q (q (w 0xb844dd88369053 0x29c11848378b42 0x30fe16f8988985b 0x281a620c57911cd) (w 0xd9c1574c438482 0x1a2c6178362989f 0x32be209833298db 0x32f61388125053d)) (q (w 0x362661c2eb0a31 0x16cc2a440d9833e 0x2f4a664c63f09aa 0xfb44714bd39826) (w 0x33462dc8688999f 0x216c55e82610f99 0x25d43cb4cdf90b2 0xfbc63c4ce18262)))) (q (q (q (w 0x5e462b8b0a99c7 0x25fc3cb4ceb8326 0x25fe6708779047e 0x1de467fca810f2d) (w 0x186a680c83b00c6 0x31646094d0589a2 0x28bc42c88571256 0x25fc4298cff0ef2)) (q (w 0x25fe3cb8cdf1a02 0x23ee4bf88fb0f65 0x216447d82670fc9 0x23ee0b68a2090b3) (w 0x176e40885db0d11 0x8a24bfc2d319f5 0x29c5d143bb8776 0x31662dc868a9827))) (q (q (w 0x208e28f84d11045 0x31d266fc1d70b5d 0x26dc5ba83ef032a 0x1114223883b0ce2) (w 0x1e5c0b1801d0cae 0x24c11480cf019a 0xa141b3814300c2 0x1fe43ac882b04da)) (q (w 0x216c30e862b0f66 0x28c42c823f15da 0x2164327826b032b 0x187408a46cd8d9a) (w 0x4560ca86cd10b6 0x1954318825b0f99 0x1dca366c859032b 0x191c5bb8a77065e)))))) (q (q (q (q (q (w 0x442228c4a8ee7 0x138c32d805b0dfa 0x16e32a860709c2 0x8a411e8a2f0fc9) (w 0x1ecc08a8779012e 0x207c41d482b90ae 0x158408a87791056 0x20ae42c88570f66)) (q (w 0x215c3d985610329 0x1de403187e510b2 0x32741bc4195822a 0x196a625c3370592) (w 0xe7c1e28c75884e 0x1584081885305a6 0x20340ca883b012e 0x58c3d981fd0d6e))) (q (q (w 0x216408a87791056 0x1a3a0cac79710ae 0x8f4576828907be 0x26f4423869b0b72) (w 0x187430f862110b6 0x28f4119482b832a 0x216c5bb8289193b 0xf1430a8427137e)) (q (w 0x152c0ca82d30ffa 0x214c1cf8097047a 0x21643d986cd0ace 0xb844c483c299ff) (w 0x5e435c88470806 0x33fc406802b032e 0x1de40b18097073e 0x22e411e8797022a)))) (q (q (q (w 0x227436548b9847a 0x7ec4118ce510b6 0x1adc17f81790392 0x203415c802b032e) (w 0x25cc3fe88f102c6 0x1e5c45c84d10a3e 0x159c2b588531056 0x1fe43ac86cd0a96)) (q (w 0x1de442c87b31042 0x1b360ca85cb022a 0x216428f8bed10a5 0x8a2415c1950f66) (w 0x1edc50348b9847a 0xf7c24547b783b6 0x249434786470236 0x28f42dc882b163e))) (q (q (w 0xa2457682330f6e 0x111442d869b047a 0x96c3e6863113b2 0x1b3441d819510b2) (w 0x242c4df4195822a 0x1b36323861a87bf 0x4543bc8ce10f65 0x99408ac1950fca)) (q (w 0x1ece13287e4832b 0x1b5c3dbc25f0f99 0x20ae41d8859022a 0x1bdc0be8705155d) (w 0xedc65082bf13a6 0x20ee1d8860d1222 0x174a42dc25f0229 0x2504561490b9836))))) (q (q (q (q (w 0x6c411f80990452 0x216c3e68631022a 0x303a42dc82b10b2 0x1ecc42d87790262) (w 0x1c4c32a47b3822a 0x183c3188713997a 0x21643cb8b9b16d6 0x4c415181f30f6e)) (q (w 0x1f943bc8797022a 0x45446087b784ca 0x4524c4c85310b7 0x23423dbc8530f6e) (w 0x27aa468c2d307f6 0x215c4e9c52505a6 0x2fb641581150f66 0x33942cc809d1679))) (q (q (w 0x7b40e4806d0bf2 0xac17086b7032e 0x4bc1be41c986d2 0x1b4c044871b017a) (w 0x4427e82cd160e 0xcdc15c81c902c6 0x100c01582fd05f6 0xe9c41087590ef2)) (q (w 0x1ecc42b858309b2 0x2034170882b022a 0x26241e4879717da 0x44403882a8023) (w 0x136408a81b11586 0x2e4442340119312 0x726176882b0022 0xbf42cc81ed1719)))) (q (q (q (w 0x26242c1850b1972 0xac08a87b310ae 0x1e5c17881c90ef2 0x2b0c4e9880c9587) (w 0x4543d988571056 0xc524e9c9890c3e 0xc5629287fd11a2 0x20aa3fec39b1481)) (q (w 0x30c452848d19176 0x2241e089d70c36 0x13a4468809b0172 0xae417f83690bfa) (w 0xac65c81ed0ffa 0xc5440681c90ef2 0x4543d988570b06 0xb7c41588470736))) (q (q (w 0x1e5c4c4801113a6 0x4405688468393 0x134c4f68cae862b 0xbfc15c84fd135a) (w 0x215c2c185f906d2 0xac41581150f66 0x13a640687970ef2 0x1f920b9c00d02e5)) (q (w 0x4543fec2650262 0x132c0b980bd0ef2 0x13640d887f90eb2 0xac4c48197022a) (w 0xfb440683ef0ef2 0x44423882b0392 0x25c27441738f2e 0xfa40b985070b32)))))))) (q (q (q (q (q (q (q (w 0x274c16f839b062a 0x65c0b18cb903da 0x1de401589890c3e 0x7241f6880d07de) (w 0x1e5c00888471056 0x72667d882a82e7 0x1de404d81310175 0xb4c1768b911176)) (q (w 0x44423839b0392 0x262408a82650fca 0x22743a241c99056 0x1de40988b0d053e) (w 0x1f9430781c907de 0x211c415811504ca 0x440b9817d02fe 0x2e443bc41738f2e))) (q (q (w 0x2fb440682ed0056 0x44423882b02e6 0x1eda008c7971312 0x260c284417397da) (w 0x2fb442984c30c3e 0xb7c5c841c982e6 0x5ce41581730392 0xa7c05d889d0639)) (q (w 0x1f94098860f03e6 0x4544108cb904ca 0x2e443bc802b0792 0x20343cb882b05da) (w 0x1a0435541c982e6 0x26c1f4823b04ca 0x216408a864f0176 0x1de401580110736)))) (q (q (q (w 0x1e5c41582ed1722 0x7240bc8173101a 0x2e443bc81150ffa 0x46415817305da) (w 0x203431882e11901 0x26412f8bdd0f9a 0x20ac0d888210ff2 0x4442388590c3e)) (q (w 0x1ecc42b88530b06 0x21cc5fb4173822a 0x195c640842705c2 0x1fe412f87cd0c62) (w 0x211c42c861f1042 0x6c40b9882b0022 0x1ecc42b88530b06 0x2dac42d8097022a))) (q (q (w 0x452008c8591056 0x443d988570ada 0x5ce1c089d08023 0x1f343188ab70e25) (w 0x4545b5860f04be 0x444298b9b0f2e 0x460ca87e510b2 0x128424e806d1591)) (q (w 0x6565d88840822b 0x7261ad835f0a09 0xd7c1ac82070bad 0xd741ad83ce862b) (w 0x1a06031881889d3 0x1aae1e7860d0391 0x1c4e1ad835916d1 0xbf23a2c32d1069))))) (q (q (q (q (w 0x10dc2d447598056 0x1a0634087708ef3 0x2f4a3cbc2e90a31 0x1ece30b863f0c82) (w 0x29ca3dbc0071031 0x15e448447cd8b16 0x1fe62d9892e8fcb 0x421fbc3f70021)) (q (w 0x1a7400846a38d46 0x1a5634a80108d3b 0x4234fc69f0021 0xfe4008445188a2) (w 0x1a96352801087f3 0x42251c4a30021 0x114c00846998d32 0x113e227801088a7))) (q (q (w 0x421c1c3830021 0x11f400844818902 0x11fe23f801088fb 0x42242c4850021) (w 0x129400844838906 0x129e2538010894b 0x421c4c3890021 0x12b4008438b8716)) (q (w 0xe3e1c78010895b 0x421c2c3850021 0x12bc00844b38966 0x12c62588010895f) (w 0x42254c4a90021 0xfc400843fd87fa 0xfce1f9801087e3 0x421f5c3eb0021)))) (q (q (q (w 0x53400844ab8956 0x11262248010829b 0x42225c44b0021 0x51c008447b88f6) (w 0x5160a28010828f 0x420a7c14f0021 0x12fc008414b8296 0x12d625a8010897f)) (q (w 0x4225cc4b90021 0x12dc00844bb8976 0x4625e8010896f 0x122a22cc49108b1) (w 0x1244246448b8922 0x5562488154891b 0x100a25ec4910d5d 0x124422b44038922))) (q (q (w 0x116e248845a88af 0x10120a9c49102a5 0x12441ff44058922 0x124624886a687ff) (w 0x309a353c0551529 0xfdc3d946af8d36 0x2d61c080b48f67 0xd821eac62507a9)) (q (w 0xfdc5e946258c4e 0x2036194898c8ffb 0x742410c01918e1 0x188c41b41d18c6e) (w 0x20de31188809057 0x215202dc55900b5 0x53425f48478a6a 0x16ec2fd485387fa)))))) (q (q (q (q (q (w 0x215e02f832f10ab 0x1dc242cc44b0665 0x125e1fd83f7092e 0x1b8a42dc4511145) (w 0x1b22439c35d06b6 0x18c4398771174a 0xc6c027804d0096 0x99c3ee8321063e)) (q (w 0x21cc04b881890e7 0xf0c5ec82ce9103 0x206424b8b39073e 0x220413387dd10e6) (w 0x21ce103878e892f 0x1f723e2c2610f89 0x18dc3e2488184ce 0x1dc23e2c61d154a))) (q (q (w 0x1d62468c7dd00c6 0x1e3c497c35b06b2 0x13724c1c497100a 0x1f7413487ab0402) (w 0x1884274498984ce 0x122c1fc44e9903a 0x11424c6c6f90786 0x152c3338bc10916)) (q (w 0x18344c682b909c2 0x206404c84e90726 0x1dc45c088250e26 0x16e43448a771306) (w 0x262441686930c7a 0x125c40287c5106a 0x120409c8a4a892f 0x1a2413387dd092e)))) (q (q (q (w 0x20b4349863d0b72 0x125e3e288351312 0x1aaa274c4810d91 0x1aae313835d06b6) (w 0x177c34447c5892e 0x1f163e2881c9307 0x125a4c6c4c30391 0x26b630385ff0392)) (q (w 0xc54011892b1059 0x12642618835084e 0xd7c1ac81c90cde 0x13c026804b06ba) (w 0x26b4190831f0636 0x1e3c44084970c3e 0xc5622988588393 0xfac34048598392))) (q (q (w 0x1f740e487c507e6 0x1edc591468184ce 0x12c40c87130046 0xc7c18d804f009a) (w 0x201413387dd0642 0x2afc34084b50712 0x22060e48989105a 0xe6c1e0809902a1)) (q (w 0xbb41f3810d1102 0x12e425a80790712 0x1a0413387c5092e 0x7244c48abf105a) (w 0xd6c1ac82f8892f 0x1ecc2ba86669103 0x220440247fd8ffa 0xe6c5a082b90ffa))))) (q (q (q (q (w 0x262455f882d0d02 0x7243e2849708f6 0x125c24088350f6e 0x72413387dd0f8a) (w 0x1a062408aee892f 0x114442c87b7106a 0x26244168abf092e 0x99c3ee81c90f8a)) (q (w 0x125e227898e8393 0x1e625c80790969 0x22023dbc2e91799 0x201467d87c58572) (w 0x21661f5839b05d2 0x22061af8359118d 0x8a463c1c91062 0x216417688c712fe))) (q (q (w 0x13c026804b114a 0xe6c190831f0636 0x242242cc82d07d6 0x33e2463c52109a2) (w 0x2204416490987ee 0x20944bfc1c91062 0xe4c15c8cfa9313 0x20144d6c3cf05f2)) (q (w 0xd741ad83591212 0x21644c4881d0c42 0x137643984dc90b3 0x201417e802b0f1d) (w 0x21ce1fc83f70ee2 0x21661ad835910b2 0x21ce1ad835910e5 0xd741ad83591359)))) (q (q (q (w 0xe0c22784b49313 0x274e4848804935b 0x263a520c4490665 0xcb2525c39d0892) (w 0x2a5641a8a518c3a 0x2a9642c81c915de 0x26b45528a4b0665 0x20d242cc85910e6)) (q (w 0x12c30e862109d2 0xc7c18d804f009a 0x72419644e98642 0xbac35589bc865b) (w 0xcb441a8481103a 0x1aae42c82f109d2 0x2a96209841b077d 0xccc22788c908bd))) (q (q (w 0xb4c2928929154a 0x1aac40248c987ee 0x1742355c8591192 0xd6455382f91332) (w 0x1eaa464c35f06b6 0x1e3c46481750fa2 0x72441883591193 0x1aae355882d13a6)) (q (w 0x20c435588811049 0xcbc4e348818392 0x33c25f811b0892 0xe2404c8243029a) (w 0x1eac0b68a089333 0x7b4108854b0f1e 0x148c4e589d10b72 0xcb441a8485131a))))))) (q (q (q (q (q (q (w 0x13a435588250712 0x1aae440882d10b2 0x2012440c14d019d 0x216427486ab1312) (w 0x20d2355c873103a 0x13a43558481065a 0xb3c187432d90b2 0xfdc23d82e91562)) (q (w 0x72452846ab8712 0x20b426e87dc90b3 0xcb442c88350d32 0x216642c883489bb) (w 0xcb619684dd0d3a 0xb3a26ec43f0931 0x21ce1748ab113ae 0x724418843f0b51))) (q (q (w 0x186a196c32d0b53 0x1a643a249898cf6 0x2324416498d8392 0xd643898023131a) (w 0xc6c027804d0096 0x7244188321063e 0x8e2d4832d1032 0x1dc4464c3f317d1)) (q (w 0x1b2434e87dd00c6 0x187431084e9106a 0x13402585a90046 0xc8418f831b009e) (w 0x2342011c32d1032 0xfc4274869d13e6 0x187441a832d1032 0xc7c31086c905d2)))) (q (q (q (w 0x12c027804d0636 0x20643bc861f0642 0x20140e48831065a 0x26ec58544e98046) (w 0xd7c1ad80a9174a 0x2344371881c91a3 0x18c3b8835d06b6 0x20143ee832d1032)) (q (w 0x1d12011c4e90046 0x13a42d480230d3a 0xe2c18b40238392 0xfd4241805f184a) (w 0xcb45a3881889d3 0x1b8e310835b06ba 0xa8240ecba5103a 0x152c1f08bdf0742))) (q (q (w 0x1de42e883f10902 0xd6449389df105a 0x14840e4883106be 0xcb440c80630fba) (w 0x1dc437186c905d2 0x13418d831f103a 0x2a54190804b009e 0x152c57d42a18392)) (q (w 0x1f4429a82b90f56 0x20c41ad835905f2 0x1f14402435f8392 0x191c42c45358542) (w 0x160419983a50c36 0x147c29a892909ee 0x20143c7835f105a 0xc3a150c4d10542))))) (q (q (q (q (w 0x235c1afc2e907e2 0x148c196881906ba 0x2fea29ac5a90712 0xccc1b183810c9a) (w 0xba45588c35124a 0x188441a86c90b72 0x13c026804b0c3a 0x8c190831f0636)) (q (w 0x24fc25a404b8a46 0x19ba027c4bf009b 0xfc4027431b8c3a 0x18ac5c28713100a) (w 0x17f42dc85bb106a 0x20c41a6834f0be6 0x8c19688190392 0xcb416e82a1104a))) (q (q (w 0x148c16d404f8542 0xa8419685a9009e 0xcb43898818809f 0xc7e5b4880485b7) (w 0x20641ad83590a46 0xc861508825065a 0x16e415f8ca309c1 0x18740258835100a)) (q (w 0x8c19688190c02 0xc8402782a1104a 0xa8416d88248047 0x12c29a88048097) (w 0xe22011c04f0046 0x20640e488310ef2 0xd6418f8023065a 0x2094196881906b6)))) (q (q (q (w 0xa84412897f0542 0xe2c0a780108047 0x13e1f881a88097 0x24bc3b883f313e5) (w 0x13c40282ed0f1e 0x12043a2404f8046 0x8c30f81c9009e 0xd7419688190eae)) (q (w 0x8e011861f06b6 0x8a027c14700bd 0xb8c2cd40238b52 0x1c9439187010dee) (w 0x18c3d241c98046 0x108c30d42a18ece 0x106c12b42db8842 0xc7e323892084af))) (q (q (w 0x26c0348993046d 0x1a601280b9017a 0x302a190c38b0621 0x24ea196c6410c7e) (w 0x18fc59281af08aa 0x1ada1acc6410c2e 0x2b2c3ba435b83fa 0x9e418e435d8fc2)) (q (w 0x2b9c05c80fb01b2 0x18441ca801312aa 0x1efc3b5802b0766 0x1c3ed874f0fb2) (w 0x9a4133835d0542 0x220c1ac86430126 0x162c27e82d10572 0x8c0448615035e)))))) (q (q (q (q (q (w 0x220c003878881b3 0x1e4c13380d906b2 0x255206cc0d906b2 0x1e243ed876b011a) (w 0x1e4a07dc267000e 0x8409080fb06ba 0x190c11f82670c9e 0x9a4168888306b2)) (q (w 0x18542c584fd069a 0x36606c8229035e 0x2a2a07dc0591419 0x28b400a42d182f2) (w 0x5fc01285630aa2 0x66c65b85d30bae 0x562d081fd0326 0x123a1aec383097d))) (q (q (w 0xe1425d84bf07e6 0x8c13f441b80a6 0x108601189a084ff 0x1af229ac0230df9) (w 0x8c38845a98046 0x1af601186ce8c9b 0x1b42028c02300a1 0x8c36a46c98046)) (q (w 0x1afe01186be8d9f 0x1bda368c0230e2d 0x8c35d46d58046 0x1ace01186b28d77) (w 0x1332192c0230649 0x8c2ad44cd8046 0x1b8e0118a888ab7 0x22f237bc023151d)))) (q (q (q (w 0x8c53246fd8046 0x1c4e0118a3a8e23 0x2c2236cc0230db1 0x8c5b347178046) (w 0xb0601182c08e8b 0x2b923abc02318a5 0x8c59f47718046 0x1e3e0118c648ef3)) (q (w 0x83218ec0230639 0x8c5c4420d8046 0x1f160118b608f57 0x3392078c02301e1) (w 0x8c43f47dd8046 0x20660118ce8900b 0x5820c4c0230311 0x8c66541618046))) (q (q (w 0x20960118c04903b 0x7da416c02318c5 0x8c53141f78046 0x20d60118c169063) (w 0x17aa42cc0231901 0x8c33045eb8046 0x16e011805a8cc3 0x1f22011c0231075)) (q (w 0x190c0ba80071336 0x20ee44180d906b2 0xd6441d80070f25 0x27a43f1487f9106) (w 0x19c423085a71792 0x22f63ec874f0ce6 0x1b2404d8b6f12a1 0x22f4136827b0476))))) (q (q (q (q (w 0x7ec0cb817902fa 0x1f6c35b802b03de 0x18743ec874f05da 0x29fc13d8014917b) (w 0x22f422f87eb146e 0x1f6419a88c10ed6 0x18a430a81750f4a 0x220c19980d902c6)) (q (w 0x190c3df863f0c82 0x21fc13383590fc2 0x56133887f0f12 0x147c2c88c3f0a31) (w 0xd6c0cb87eb02f2 0x3640b186150056 0x19041998a730fb6 0xbaa1acc32d0c7e))) (q (q (w 0x17f2441c5191302 0x5e40c981ed0cbe 0x147c2c883471106 0xccc53981630c2a) (w 0x1dac196863f0c82 0x3640ba87a506b2 0x16465a88192865b 0x1dac19687eb15b2)) (q (w 0x58c0ba87a506b2 0x99c00a878901b2 0x22142d4401590fe 0x1144620833281b3) (w 0x75c0fb432d95a6 0xa8c07e85610ba6 0x21fe67a8b2886b3 0x84414e8485112d)))) (q (q (q (w 0x1932441c69903da 0x22f616488978e06 0x1e223dbc39b0f6d 0x25ea468c7a506b6) (w 0xe9419948d78b66 0x18c4b549218c36 0x2f3429186aa924b 0x2f3a355c39b05d2)) (q (w 0x24a4493c44f0892 0x21c2497c2d304b2 0x2ff2438c39d0892 0xfc4522493f97d6) (w 0x53c0a3885692f7 0x275416e48578d4a 0xba442b835f097e 0xb761c4852307e2))) (q (q (w 0x1cba20fc41f0919 0x264593497f808a 0x26412180ce9303 0xcc1b38958931b) (w 0x2a4120814d01a6 0x26ee1f98c869343 0x2f8a4e3c0531825 0xce24e5c32f014e)) (q (w 0x13a24e8c23f0152 0x250c17483e7030a 0x1982274c3fd0152 0x9d413b8b430d7e) (w 0x6f2330c62b0b9a 0x1a7c51287f90896 0x15b45654943802a 0x1a7c3a6894293a7))))))))) (q (q (q (q (q (q (q (q (w 0x2ffa3a6c843002a 0x210a4a1c0150d3e 0x1fd44a189df8b9a 0x1d343fa85cc9287) (w 0x1eba3a6c9430712 0x250e3338587128e 0x19c419985991265 0xc544a186290c82)) (q (w 0x18741c485230ff2 0x33b2499c69f0fc2 0x24cc404802b0d82 0x277c3f089d3107a) (w 0x2092499c7e10fea 0x1d543fa88259736 0x98c42149438fc2 0x1f244e9883d1286))) (q (q (w 0x98e3f0893304e6 0x23844a1c2611085 0x9cc3e482630f5e 0x323c4e9883d1266) (w 0x33143a642638fc2 0x98c058802d0a3e 0x14bc37142638fc2 0x16040de474d8686)) (q (w 0x19fc2fb49338ae6 0x120434649d38bfa 0x278432381bc93bf 0x1a3c1b1868915de) (w 0x28ee57781bc941b 0x12ce1c784b3189d 0x324a528c5671235 0x545124a638b0a)))) (q (q (q (w 0x2a2623d84b494cb 0x2a3e53882610f91 0x210c5328a95805a 0x11f41368892954b) (w 0x224e3238cd118b2 0x17a553c5591295 0x26da55fc147029e 0x20944b649b78c3a)) (q (w 0x2b261f884b49587 0x25024ebc2e913ad 0x21ec4214acb8c62 0x2b4e12f87c904d2) (w 0x20b21f0c48107c1 0x157c65e81f704de 0x2b4c3aa87f5105b 0x2112572c25f0f92))) (q (q (w 0x20e423a866f063e 0x14bc0de885905c2 0x1bf4393852d1736 0x1e4c55b860f0d9e) (w 0x1d543fa8383071e 0x26ac57288410362 0x195c1a18b6b197a 0x1f24318861f1012)) (q (w 0x2d8a18fcad304be 0xa8c3ba818d161a 0x12ec25a812107e6 0x11d433788450902) (w 0x216428382e11072 0x1bfc5cd852f0a62 0x1af43ee86fd0e4e 0x1fd455b860f0d9e))))) (q (q (q (q (w 0x109c5b58cbd0eaa 0x1e4c31886570686 0x6c440489ab063e 0x187c569825f0f92) (w 0x1214346431f95ca 0x84430a84758526 0x14942fe8b3509f2 0x14b45cd883d02ea)) (q (w 0x195c35f83430da2 0x32f455b860f16d6 0x1d543fa87931356 0x1f243188ad30a96) (w 0xc7c572884104be 0x1af44d583888d7b 0x1f245728841063e 0x9c458e431f84be))) (q (q (w 0x16ec2dc82948d7b 0x1fd464888448d9f 0x6f41b189e295cb 0x12144e1838f0706) (w 0x16e450689a908fa 0x18c4569854b15ca 0xc7e18f825f0f92 0x7da4f1ca850975)) (q (w 0x257c56880fd04de 0xc7c4208793141b 0x97c3e487550fea 0x133e0ba84ce863f) (w 0x31b432386450379 0x5ce2dc852302e6 0x16b4132831f0fc1 0x2a161338842863f)))) (q (q (q (w 0x312a569c2730e7d 0x17645bf800b05ee 0x5b40fe819b09ce 0x36c40242f78aba) (w 0x2bee081884295cb 0xea43454b0984ce 0x174c13688430b32 0x2b4c42289471116)) (q (w 0x1e4c0fe8b090fc2 0x20f418f87af0aba 0x40c3c94ad39082 0x1ebc13088431613) (w 0x2b4c3e4883d063e 0x5c416184e495a7 0x99c4708842963b 0x1ebc01687e11647))) (q (q (w 0x20da59ec83d063e 0x2c8c3d74b3f88d2 0x1e4a591c83d063e 0x2cf459187e119de) (w 0x2c8e41e831f0f5e 0x8fc3c98cef0ee9 0x4140d18a5e967b 0x1844304824b0492)) (q (w 0x319c1e9806103aa 0x26c13683630a0a 0x221c11b82330f92 0x187c3aa8bc302f2) (w 0x211417082f10986 0x92e22986668493 0xc7c3d78b3d0491 0x2c8c41e8ad30b96)))))) (q (q (q (q (q (w 0x2a2c0bc89908493 0x211412487e10512 0x92641e84c31646 0xc7c3d78c7f0f25) (w 0x1f82443ca85107a 0x2a564218887152a 0x2c8e53184871791 0x2f2423088b10901)) (q (w 0xea45918667084e 0x2b4c4218a95108a 0x92441c82f105da 0x277a458c8870fc2) (w 0x18c43e4828f087e 0x195432d88450c52 0x1ebc458856711c2 0x92441c883d063e))) (q (q (w 0x12e41a480108493 0x22c658a819a8693 0x217254ac1dd1609 0x16d42fc8a95184a) (w 0x114c53183a9037a 0x121425f84131086 0xff4008848105de 0x2b4c12488090712)) (q (w 0x221c3f0802d108a 0x159c32d485d8162 0x12fc213885d162b 0xff441e831f0f5e) (w 0x2b4c12488090712 0x4844ba879290bb 0x1ebc44387e110ba 0x1d043f0485d863e)))) (q (q (q (w 0x217463f884304ce 0x1e4c18f87af107a 0x2384547884290bb 0x1dd441e831f0f5e) (w 0x13c0084a8f90ba 0xe24240804b0d5e 0x13e24180108097 0x114c0de4147828e)) (q (w 0x2c544218b238896 0x120425a8aef084e 0x28ea59ec38907e2 0x128c2258a3b88a6) (w 0x159c458884311ce 0x2cf41778a170a96 0x2b4c1c48a8f108a 0x5b412488090986))) (q (q (w 0x221c3f081f9107a 0x2b3c18f87af0f26 0x1e4c44387e103f2 0xc7c3d7885d0eea) (w 0x5cc67788088493 0xea4668847d14c6 0x7e45678263108a 0x2b4c18f87af052e)) (q (w 0x217641e88430492 0x29ba443c8310941 0x21763c9884310ba 0xea4537c02d14dd) (w 0x6f44b28b7a951f 0x239c0b9845305d6 0x1e4c531816d03f2 0x2114668848108fa))))) (q (q (q (q (w 0x2a3c13387e1005a 0x20f4569831f0f5e 0x298e42e88430492 0x9b41338ad50fc1) (w 0x210c1248ad311ca 0x29bc422424994c6 0x92642e88430492 0xc7c41e8b090f5d)) (q (w 0x224c0de42498492 0x13440b9845f0ae6 0x32e4404485d8492 0x924411817910ba) (w 0x217618f87af03f2 0x2114449c66104c5 0x1d543fa829710ba 0x211242ec31f0f5e))) (q (q (w 0xe0c44a4a63973e 0x58c4048b490d6e 0x92428f84d109f2 0x215c12d80e8912b) (w 0x109c53188950712 0x147c32a89bf0a96 0x21743f080b10492 0x22563c988450c56)) (q (w 0x26f428f894f11e1 0x1dcc0de494f8b72 0x134422f894f0ae6 0x8f43c847738492) (w 0x24cc4f28c2f0426 0x16e43b982eb186a 0x21743f08895137a 0x1dce3c982490a3e)))) (q (q (q (w 0x23c42f983471691 0x924268851f02e6 0x2b3c13141738b72 0x2ffc0fc894f108a) (w 0x15fc13380150fc2 0x1ebc3c987731086 0x25fa3b9c249063e 0x147c4b98a0f0b02)) (q (w 0x30842fe479189a2 0x89c05180cd00ea 0x5246218791108a 0x210c28f870b0432) (w 0x1dd4121824904ce 0x33423b9c31f0ee6 0x30d4499479188fa 0x26f42dc817305d6))) (q (q (w 0x55c421485d8492 0x2a9244ac54b0afe 0x2d241a687931126 0x1d543fa889511e2) (w 0x134428f831f0f5e 0x21143b987e10492 0x1fd4330485d90ba 0x198613187e10eaa)) (q (w 0x2a9400a8a9d08ad 0x1e4c13186611086 0x1dcc3f0831f0f5e 0x217412484d108be) (w 0x24cc1d286cc84c7 0x5ce12484d102e6 0x5ce0b982631089 0x1e4c3aa87f50f1d))))))) (q (q (q (q (q (q (w 0x5cc0ab856b176a 0x18ac3f0831f0f5e 0x266a131c2611086 0x1f8413187c9063e) (w 0x2ac11842638f26 0xcbc51e83670157 0x2aa330c2130432 0x307c2fd40ab850e)) (q (w 0x17c4d4838f0bfa 0x2ae3308a3d0156 0x152c2fa81e91515 0x18ac055828502ae) (w 0x198433482671086 0x98c11e81730492 0xa9c63781968157 0x22404d88b902c6))) (q (q (w 0x3a409089550176 0x1dd40158657084e 0x532366c23d1012 0x109c25d47739352) (w 0x2cfc41b865708c2 0xabc67e85f11072 0x96c36687731012 0x1e4c11e80ab0a4a)) (q (w 0x92413388430c56 0x12ea2f8c17304c6 0x26a4213838f151a 0x9b41b3862b0cae) (w 0x96c36687730be2 0x18ac3c980ab0a4a 0x188c13182671086 0x28f2055c1730492)))) (q (q (q (w 0x2a2c0b982638426 0x17c605588450512 0x1dcc2fc81530705 0x2ddc3238933037a) (w 0x18c402f85bd160a 0x99c421825b0f92 0xa241578b650492 0x2ac422823d0be2)) (q (w 0x1b344d4814e8d9b 0x1f2431885f1055e 0x211411e828904b6 0x17c613388430156) (w 0x28ea025c3f10095 0x12ea366c44b0902 0x1a342f2862916aa 0x4844a3826d0d1e))) (q (q (w 0x24aa3b9c1f90546 0x1ebc3b988430d9a 0x21142f887e1063e 0x217612487930156) (w 0xeb44a389850ee9 0x1ebc2f887e10f26 0x120442e4893863e 0x217605588451126)) (q (w 0x192432b842701d1 0x9b43468cfd0c52 0x7e41518121128e 0xc7c3d788430f26) (w 0x17c43f080ab108a 0x1b3462d868c9127 0x1f8444980151256 0x92405588450be2))))) (q (q (q (q (w 0x7e456787748d9b 0x31b4343879319fa 0x1b3424389330902 0x92442e80ab108a) (w 0x17c43f0831f0f5e 0x13dc1a385f29127 0x224c30a8683112b 0x1b342438933037a)) (q (w 0x92442e83a31832 0x2642366c0ab108a 0xd5c31281790c1a 0x209c23086850d06) (w 0x6f422f880905c2 0x2ac42286450c8e 0x20e40b982490c2a 0x251c3c943578d9a))) (q (q (w 0xc7c3d7868f04da 0x2ac42285f10fc2 0x9bc37e468586ae 0x155c4dc8b43025a) (w 0x7e43b982a3128e 0x1d543fa87930caa 0x18a441387e10f5e 0x17c432487c91086)) (q (w 0xb8419a831f0c7a 0x191c0de845f1012 0x185405588450c8a 0x1b3441c81730492) (w 0x273c074435786ae 0xd343c988c10bfa 0x16f41ab84f7068e 0x192449981bd0d0a)))) (q (q (q (w 0xc7c30a86470c8a 0x2ac42281730492 0x22a43ba434d8be2 0x9b4119823f06af) (w 0x5cc0fc8a3d128e 0x17c43f0831f0f5e 0xd3463685bd0f26 0x153222fc0ab108a)) (q (w 0x251c136868d132e 0x14943c9880905c2 0x92418f87af08be 0x17c43f080ab108a) (w 0x5cc36688271072 0x10fc23e4173869a 0x1f24147865b0d1a 0x2ac42286550c62))) (q (q (w 0x210c499854b069a 0x2ae12481730afe 0x1f820b9c26d15a1 0x1ebc0fe826712f2) (w 0x2ac4208793063e 0xd3465f8842869b 0x2ac420831f0f5e 0x117e2bc8252869b)) (q (w 0x1f241338abd0fc1 0x1e4c18f87af04c2 0x15345db88428a9b 0x2ac420831f0f5e) (w 0x1a242cc85d28a9b 0x152c2c581bd08fa 0x99c0ca8b2311ce 0x92418f801508be)))))) (q (q (q (q (q (w 0x21140558841069a 0x242c3e442498a9a 0x15843c9888b03fa 0xc7c3d782491086) (w 0x153442280ab1082 0x168414188448493 0x222c3e485d30b32 0x21040fe85610492)) (q (w 0xa0e18f87af0156 0xd3623083690969 0xa0e54282830f25 0x1f844208a2f0f5d) (w 0x2ae055831f0506 0x1dd2124c8c10491 0xa72055c2490156 0xe24188424986b2))) (q (q (w 0x2bbc24289c28507 0xe3c1b1431f8b6a 0x10ac37e43598d16 0x1536228866688bf) (w 0x20122f8c6d518e5 0x2441d5868582d2 0x1b361d783b7072e 0x1421884430da1)) (q (w 0x1834263800d075e 0x13845cc84e715ea 0x1554342400d857e 0x1a9c19c46858ad2) (w 0x1dca413c0cd0ee7 0x12ca3b9c83f0152 0xfdc16c44b38d4a 0x20fe04b898f078a)))) (q (q (q (w 0x217632b862d0229 0x224e298852f1665 0x2012485c14301a9 0x181c2708c8d058a) (w 0x24ce65085030ca6 0x24416383b51919 0x16c62d885d4876b 0xaba4a7c6bb0e4d)) (q (w 0x12624bfc6a5029a 0x98456f449980d6 0x266e28f879c932f 0x127227cc4d109f1) (w 0xe242f944998932 0x216e1fc885a9373 0x228a4e7c8570975 0x47424749e587f2))) (q (q (w 0x28ee19483830976 0xfdc531c389097d 0x2a1624784ba94df 0xe2e0a5838b0021) (w 0x2a36229844b14b9 0xfcc4ef807906c5 0xdfc00a802c951f 0x17a1bfc063074e)) (q (w 0xf82552c14b028a 0x226a569c3eb0736 0x11145024adf8216 0x2c16209848a95eb) (w 0x2bce170861f15e5 0x16ba584c6070a0d 0xa1c6164b2383aa 0x2d461c784be967b))))) (q (q (q (q (w 0x34a5b0c38f00f9 0x182c1264b638296 0x1b5423b4247848e 0xce60298338849b) (w 0x33c01b8c5f07f9 0x14c0498339019a 0x31da01bc23f014e 0x182e0518339847e)) (q (w 0x21ba5b2c23f117d 0x256c14a843704c2 0xffc67e894503ce 0xbc41d3823f052e) (w 0x740a580cc92b7 0x5e40c2819700be 0x8fc4ad80a3046e 0x58c4b080891916))) (q (q (w 0x2584044860b057e 0xce24adc163057e 0xa0a5b3c0a30126 0x136446d85270572) (w 0x8fc05188268507 0x61411b45278c42 0x24c2938c250182 0x205c1fa8851047e)) (q (w 0x8c40f585f68a4f 0x7b4103817910da 0xc34060819b032e 0x30600e8c250616) (w 0x28c11f8093104d 0x149c48d854b0182 0x2d9c1fa88510c42 0x8fc0b1895b102e)))) (q (q (q (w 0x2d8a060c7a1006e 0x8bc0f3805f184a 0x34c16f8ccc845f 0x17c612814b0642) (w 0x3060608b6481a7 0x741368c6f0321 0xa8c09080cd053a 0x1ef404981f90146)) (q (w 0x8fc5b2816302ea 0x30606088630f42 0x33611f83f318f1 0x64c0bc80a30461) (w 0x7e44a3826d047e 0xc2e2b286fc8323 0x2dac3078ab7197a 0x218c3eb8b9b1272))) (q (q (w 0x6443de817504be 0x6460b188030ec6 0x1ef40fc897910b5 0x8a40c8886f04d2) (w 0x1e8406088450132 0x26430540c1847e 0xc360c3826a8323 0xfec19484191795)) (q (w 0x232c1cf833901be 0x2a0462e80990146 0x20ec6824321806e 0x5d43dd88c1073e) (w 0x2641148a810642 0x2b443dc4321847e 0x8d451c826d1702 0x8fc46080a309a2)))))))) (q (q (q (q (q (q (q (w 0x1eec3d7837f02ee 0x112c25d43f58642 0xffc229452788fa 0x239c12983330f9a) (w 0x1f341ff4827981a 0x209c39d86950666 0x78c1cf83a5181a 0x8d419c861b1472)) (q (w 0x8fc46080a309a2 0x10920f1c63d04d2 0x44c212473b85b6 0x209e1f588ba8227) (w 0x20ee3528abf055d 0x22ee18c83ed05dd 0x25fa440c3f91101 0x199412949399396))) (q (q (w 0x1b5404e847684a7 0xb841cc83d30c4a 0xe6608d848c813b 0x22921e9c2b911b5) (w 0xe6617488e30732 0x11542268bd917b5 0x2d941504477931e 0x193c11f830c92b7)) (q (w 0x1c3de82a107ea 0x1e143d2895b074e 0xfd634c8c588543 0xc82117c3fd045d) (w 0x5da190c7850c9e 0x2641fd822911be 0xa0c18b495b847e 0x10400e818f05de)))) (q (q (q (w 0x1ef413f8699113a 0x25b448487b51586 0x7cc10287b90712 0x1d2c1e488a912be) (w 0xfdc09887850f4e 0x277a0c7c24511aa 0x2b0c3de86490d32 0x16c14f87b904da)) (q (w 0x4c446a87a70e96 0x2f6a02dc2f10f6a 0x21c412c8ce7089e 0x63c3d8839b00b6) (w 0x1d9c46a826b07ee 0x1e9415087af12b6 0x1f9202dc7850f76 0x2f6c3dc84d30a4a))) (q (q (w 0x1be41e2845512be 0x25c114817705a6 0x1d9c0988785073e 0xe6c4c7418f8f5e) (w 0x150c331868884b3 0x1ec2141c63f0c36 0xa0c3de88af0352 0x11345ed849d08c2)) (q (w 0x263c213845108aa 0x1ef2141c131073e 0x25b4622826d0e86 0x2f6c13086630f46) (w 0x8aa226c455089a 0xf1418184d7060e 0x204449585750c36 0x1a4c14183f7089a))))) (q (q (q (q (w 0x2042115c63d012e 0x8ac1ce83b90afa 0x31144af87bd0f72 0xa0c1fb82610f46) (w 0x63c3c287670262 0xa843d7895b00b6 0xfdc5f3405b8f4a 0x20440bd87b8831f)) (q (w 0xf1415c84e10a96 0xfbc5f887b50ece 0x130423b8d05012e 0x7cc18e417b8c36) (w 0x25e414f80bb113a 0x4c43c2802b0c1e 0xfac1f0422b8792 0xbb45c887670456))) (q (q (w 0xf120bdc7a902f6 0x153404b8c1509da 0x8ae30d84510d2a 0xf0c59c8c2b164d) (w 0x2c41158403012e 0xc843b3428382f6 0x1532141c2830607 0xc8420186951822)) (q (w 0x2fc43da83c50572 0xa0c23b8d05012e 0x5ee30d84c102f6 0x1ef41308a710f45) (w 0x1ebc3d2805b02f6 0xa843d783030542 0xa843d7839f0f4a 0xc844b6876682f7)))) (q (q (q (w 0x190c3de87a304e6 0x1ebc3d2817b0c7a 0x2e7c1fc417b8542 0x1ebc4df84271146) (w 0xa0c18687bc8507 0x5ec3dd82a1047e 0xa860b18a308507 0xac102889d04fd)) (q (w 0x1e14151896d0396 0x1d2c098826b048a 0xa0c3b387a502f6 0x1d62135c05b0f52) (w 0x1f7441a831d079a 0xa8c05d84470e9a 0x296c4df8157135e 0x1d2c09888d516d6))) (q (q (w 0x9dc015861d0f4e 0x1d2c412896d04ea 0x1e94135896d0f4e 0xa0c3b3817b0f76) (w 0x16e3c2805b0f52 0x141428481d50301 0x9ae32483f482f7 0x12ea141c3eb1681)) (q (w 0xfb41cc4303957e 0x2a5c4f443078736 0xe3c1f587b90f62 0x109c1a184bb00f2) (w 0x55c32b89ab0a5e 0x99c15382a90f76 0x19c403087a70e96 0x187431b867308c2)))))) (q (q (q (q (q (w 0x1e8c1b387af04da 0x16c14487bd0502 0x26c4c98230861b 0x2643b389510056) (w 0x16c11e88b90112 0xc863c2830d0f5e 0xe6605189a91101 0x1e8c31886b70ece)) (q (w 0x25c133825b0f76 0x1ebc11e832102c6 0x1e8a190c78500b6 0x96c21387bb11ba) (w 0xe7c04b83c504ce 0x16c19087a905a6 0x25c45c43218f5e 0x5dc3d7805b0773))) (q (q (w 0xcba190c1ed0642 0x109c32c43cd9752 0x1e8c2a5898f0c62 0x7a412d85f9073e) (w 0x20ec35283f70712 0xc343d7805b047a 0x26ac3d143218642 0xc8602d832104b6)) (q (w 0x195c3da843f1211 0x1ebc19087b91282 0x1eec12d87a30c62 0x2202190c05b04ce) (w 0x2641cc43e18146 0x1ebc11e8398889b 0x1eec12d87a30c62 0xe66113805b04ce)))) (q (q (q (w 0x58c1cc8abb0ecd 0x1e1419087a902f2 0x2a2c02d87af0772 0x1ec2186c05b061a) (w 0x43402f432192e2 0xe664ec87ba821b 0xcc06981f501a9 0x34e1ca83fd00aa)) (q (w 0x16a0fac0151a09 0x27f419043b99432 0x99c3dd8445011a 0xc8602d8289061a) (w 0xc8619083b90ecd 0xc3402d82670731 0x16c11e83210f7a 0xe241fe801080b7))) (q (q (w 0x183466e8188861b 0x18b4317864c8313 0xe6644b82ca8643 0xc2a08bc117083d) (w 0x183c32d8b9b16d6 0xee6031802c8617 0x2f220fc099078d 0x11de164800f0016)) (q (w 0x21c2004c0090331 0x1a6434044ed87ee 0xe6c1f583c08a87 0x264019890a8afb) (w 0x10fc47a46818486 0xff40a680d48e87 0x1d9e53d88048e97 0x17423c2c4610975))))) (q (q (q (q (w 0xb3c1e247a38ac6 0x1e9630b863f0c82 0x22b2101c203122d 0x307415c84e50982) (w 0x198c04b84d917de 0x287440247a78cbe 0xac0b581650a76 0x2304203876b11a2)) (q (w 0x22b426084d11856 0xf1415c82d30fb6 0x1d3c02d8789073e 0x45c46241658fb2) (w 0x230420180ad1792 0xb4c30d84d105da 0x1a4c1cf83c1078a 0x25c0b287eb0d3e))) (q (q (w 0x1f9c32f8663132e 0x269c06841178f4e 0x10c41d740cf819e 0x16e463640d1872e) (w 0xafc2cf86cc82cb 0x1e2a0b5c5690aaa 0x130c15884e502da 0x13940d982a28807)) (q (w 0x1b1a32fc4c309c2 0xe5c40246c783ae 0x1b1c14e46cd875e 0x4b430f801b0d92) (w 0x100c32f86b50282 0x13840b881690366 0x130c30f801b09ca 0x197e0b488208807)))) (q (q (q (w 0xb8428281d51041 0x50436447a78c3e 0xbcc0bd412d825a 0x127a0a0c10b093e) (w 0x2f1c1b987a98812 0x1cdc38885ae86e7 0x184c0af8a328e23 0x127c206840b05e6)) (q (w 0x130c2338141093a 0x57c0bd41418c3e 0x102c17986131466 0x19b4335849d093e) (w 0x1c44374814114be 0xdcc19184c30036 0x284414f81418c3e 0x119459b415f8806))) (q (q (w 0xdce3d484a08647 0x155448d81690301 0x103617985048817 0x57c24f866d08f1) (w 0x28cc5e1850705e6 0x1cac09c89750806 0x25e40ff81f10d7e 0x57e261861f0036)) (q (w 0x57c15e840b0df9 0x16a4374813912ea 0xac44bc81f103fe 0x130c30f801b0806) (w 0xdcc0a0840c82bf 0x337a0a0c61f0986 0x246c2aa86d50e6a 0xbcc51985050cbe))))))) (q (q (q (w 0x57c628810b093e 0xac450884c30282 0x25d420182c3057a 0x25e40f881390c3e) (w 0x57e5c887948283 0x1dda0a0c14115a9 0x9721b9c77507d6 0x1e1c228869f0c86)) (q (w 0xe6c47082730f3e 0x1e4c5a787a107d6 0x9760a082f109b2 0x1e4c201c3eb1149) (w 0xbc4176825d0902 0xa8c14f87950282 0x173c475425d92ea 0x1e2c3cf86cd06fe))) (q (w 0x159c2aa85690aba 0x322c4b481690a96 0x1c00d8975163a 0x187c12e83a7057e) (w 0x12ec1410986 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1842008533760000004),(3,116556756066369),(4,79791760641907464358526992),(6,3984951630217771237382),(8,9445732883617782431840),(9,382846103521140741),(10,16980599013),(11,3173137236947160457220),(13,64878099054599),(15,382828510462550021),(16,8117522257818525302908),(17,11419297425827510896299704787968429751036023046150),(19,328780366661976081),(20,4169428079253632917521),(22,1026937271796375576),(23,9740205143287027277828),(24,277327888645634573858154684436),(27,10671562817),(32,1153061708514156646),(37,77380661380299580239257696),(38,633891799004123791236437123168),(39,77379222417164389540159584),(40,1823983139865886726),(43,106115221536912),(45,1409068),(46,19608181976366106143532830172054077444),(47,11678236816),(49,5704785945),(52,828684873102426129),(60,9445732885817342435424),(78,1405107578398976210923414680222523375261073433),(79,152834129723415),(80,152837887868951),(82,118211795435673),(85,17181605972),(90,9445818464106740031689),(96,139648245416001),(97,10805747849),(100,9261256434031359631513),(102,118207768854624),(103,7969894260933339037844),(104,6107603012),(105,33400585753651654000619397882621648981),(107,140202900938967),(108,19948973277235043740205060),(110,973051399391569989443606749190),(113,62128917282833),(116,8117522257818525302825),(120,30528697701513611872092164),(125,131953275011231),(127,572024230804463647),(128,1143983582168490009),(129,68726255099945),(134,95668317380752),(137,75566055071195379098968215),(138,17614238565688953697295518918458474502),(139,9482765981703308935232),(147,53332622876703),(148,116004986986521),(149,53332488216599),(150,14462684238689358585862),(155,53332622778385),(157,463903200232415267),(158,3579082704007775592465),(160,3800484196077745479725),(161,106114550341785),(162,88521357598816),(163,77379222417164391754752096),(165,88520954880096),(166,106113677860960),(167,106113677795424),(169,725166411626971233),(170,105563922038881),(171,8523849836),(172,4353895526037841027107),(173,12953026600),(174,46734680629268),(175,959375582549426216),(176,160631057700437619359141743485179243053060),(178,77380661420846272885882982),(181,32946955241179434201751558),(185,105010944286761),(189,88860401637201282181955618),(192,1324083581899038754),(193,1324114368627269666),(194,11745419366),(195,140200283406489),(196,2535551290037130582417103078342660),(199,120960574890080),(200,14497259673),(202,8855392024066247000113),(207,571991241496305699),(210,77380144848958513820860591),(211,118780688316700323622207492),(212,14899937495),(214,4706034071859358017216322455412756),(215,16980598988),(222,1053962173800874068),(228,7119417958886962507314070311993410),(232,572022027821924399),(241,1148557008569573524),(250,139103590563942),(251,37783101124391132689842182),(257,508966138030694417),(261,7583834129),(262,277313379838514095941922979846),(264,132503030833310),(267,9445818460806594273425),(271,101553901355202207348424720),(273,216057927589922),(277,77078356178950925845323872),(279,60755569920625424339247200),(284,104465954029591),(291,34088820228122),(292,37783101124391132824182790),(293,9445872513899808006240),(294,311992929976338370547667189790),(296,4501271291104506142743),(297,77380661434353772225986662),(298,8449599696438547783828),(299,15168430299),(300,120960776331477),(302,31133566484729295068831776),(305,1085473624948007015),(309,9408924949568222445664),(319,38083487868848175575072774),(321,990910129817288800),(332,454889953663721510),(336,91820294217736),(342,1139516270720696464),(352,153824745646596532329866161666842381303812),(356,11953868503918762827780),(357,11953940561512800755716),(358,11953940565911115702276),(359,1053962173867958469),(360,12953567271),(365,15168397467),(366,5192893614550467954682190646526048),(369,179226167279687),(370,9261296970277437530260),(371,454911396825079841),(372,118210990497894),(373,14362935495),(374,13423403111),(375,14362927207),(379,4169419077002918731817),(385,77379443800611274406346848),(386,5192893616968504065860734058627220),(387,76774833294336121321078881),(389,2535551292152123563922404011130886),(390,77380144785889424118587488),(394,139103926198368),(397,69827176546398),(398,387334858734755856),(399,633902378027508755604878762080),(400,1783494180170465346),(401,572022031244861531),(402,1824016129241743426),(403,8389353557),(406,77380661434350473490112608),(407,132504104607902),(409,15705260236),(412,118757524684948),(414,46734747738132),(416,454905896783683620),(420,9445732883617581105248),(422,9445723876411010965585),(424,125358554259597),(427,954846689523933232),(428,77380661420846273019912288),(429,4169292948172920094745),(430,77380144776890474221011040),(431,70125630574459423805980768),(432,4353895523839958990921),(433,17114325136),(434,12819243169),(435,12953575568),(438,172882219891447854267765631997889447329798),(441,8006571527915635900440),(442,547234787291443061017828130841),(444,12396644407632368042000),(445,12396716465226405969936),(446,12396716473473078755344),(447,139105065934913),(449,132505178579040),(450,114912723607648),(451,90716420538408),(452,132505178546272),(453,77379443782593024921575520),(455,132505178087520),(456,1080978823225868432),(460,262473514794747230434431090692),(468,140754468954238),(469,454910297178931221),(470,436884901003075609),(474,454914145603887109),(476,1026937271796539457),(477,977398230349709476),(486,1085473625820561585),(488,53332153114644),(489,108308808376356),(490,572010484829044758),(491,122610110759111),(493,68726255485005),(495,7859258839084089467005),(496,7859182271293690118240),(501,119311441764448),(504,119311441666144),(505,119311441272928),(506,9408965510002616615008),(507,119311307448416),(508,119311307055200),(510,119310501748832),(511,977398781112287329),(513,999917329072046176),(514,977397680794959969),(519,68726255427661),(520,38387896192699660763807770),(525,5192925798573748384256781867688032),(527,990910679573102745),(528,3800475185030400884740),(544,68725181620269),(548,121510733455456),(549,139103053766752),(550,7859182271293689929850),(551,121510330736736),(552,139103053717600),(553,139103053652064),(555,995415378645057633),(556,138553297895521),(557,1135028616763637857),(559,20771337609745775542059099254297853958),(568,8032096675049588280127517135863814),(570,1153061709117907040),(571,97926090784102505085403161),(572,12913288357382577635358),(573,122610245099616),(574,140202699612256),(575,122610244640864),(576,140202699579488),(577,122609976205408),(578,140202699120736),(581,1004422578033639521),(582,1144036915529629793),(583,1144036915530088606),(584,1157564759124344929),(585,58830650449961),(587,972894631594926176),(588,53332622934033),(589,7950981892520174259282466782314512),(593,122610379333728),(594,122610379268192),(595,122610378874976),(596,122610110832736),(597,122610110439520),(598,122609573568608),(599,121510599204960),(600,121510061940832),(601,72845787460067835063435360),(602,9445732885817342951520),(603,8191345279406278180960),(604,9445732885817342558304),(605,9445732885816805687392),(606,1157563658807017569),(607,9445723876418527690848),(614,2150158272886626212480041504374800),(615,1062975419631116390),(616,15369789542),(618,15772442726),(619,128658163130471),(621,802215371406646180177395392537),(622,68725987065936),(628,70126147114818682179338336),(630,1031444725486919776),(636,1062977070777532518),(640,8412580048120551309357),(641,59380406231075),(646,131407277252710),(647,131406874599526),(648,124807925784678),(649,131404995551334),(650,1071984269831225446),(651,1071984269830963302),(652,1044959371652808806),(653,1071984267951915110),(654,1071980969417031782),(655,132506789388390),(656,128108474212454),(657,132506789159014),(659,77380661434344975260450912),(660,128108407095399),(661,131957033336935),(666,217711691792450),(667,77380587633793002098991124),(668,26391030816776),(669,4169446102449913290797),(673,1148550411902967904),(675,16040427691),(678,9445872513899808071776),(685,118781131196211020866011172),(694,132506520494182),(696,508931499656159237),(701,1058473471150235812),(702,990910129816895584),(712,84115861086244),(717,531486885618180166),(719,6174711875),(721,4353940564782893883433),(724,1783450743219552262),(726,116559843393620),(727,13503584177088541573166),(728,7423673909982550669264804961976366),(729,132507192090726),(731,8389492821),(732,140203907735654),(733,132507191599206),(735,140203773485158),(737,140203772993638),(738,1080995317913337959),(739,1144046262788374702),(740,1144045712696524903),(742,4686036000755170156606),(749,633902378470293667068904194268),(757,3763342978062366261264),(760,311994743918519654298616873006),(770,1157564200911634496),(773,14496768148),(775,4362412049),(786,463922444504809545),(797,50033483800596),(805,1130529414847176891),(806,1783483732595408962),(808,8389304345),(814,139105067008126),(816,1085473625417850983),(826,69826371108926),(827,40136872591377),(832,65289853477495015354867857),(834,269901457261869364899290857476),(842,141304359002208),(843,1148557009979556033),(844,141304358903904),(846,141304358510688),(847,141304224686176),(849,141304224292960),(850,141303418986592),(851,1144002826306986102),(853,8892299034559366611040),(854,9335119974268373172288),(855,1148550411030372527),(856,1751936541212590084),(857,1751958535203815490),(858,1769950939722072068),(859,328789163828871193),(860,14429913254),(861,1806001730732261442),(862,53330676506655),(863,1841997538375368710),(864,454899299512557576),(866,3252489),(867,531481387455733807),(868,1765436344710070278),(869,314474553264285607619329507377),(871,72846599040244785240850534),(872,1837526928123854914),(873,3219781),(874,1769972933713297474),(875,8389304379),(876,19608344257929180757610945773991755782),(877,328801260268757017),(878,3252503),(880,3350807),(881,277331515939669833294700625964),(882,50583239802905),(886,10884146518071693852718),(887,633898146676459607517467213856),(888,1126024166488317972),(890,122105640140007374858846224),(891,166077403320514069659184104464944715579396),(892,1139531116543770772),(894,262470491963644309505084358662),(896,3252551),(897,3252549),(899,5192925804920682521529201118068808),(900,3285319),(901,106113140916326),(902,1139541012483276900),(903,21103969179244888091607775611196112962),(905,21103786612795120378584834491535310854),(906,3285359),(907,32039744327097051387052036),(911,4501537034272000925731),(916,4501537037571811065906),(918,130306423800013),(919,72845197015620544632070284),(924,137454725931218),(925,9224389972431117967570),(926,53332153114649),(927,62126769553453),(928,53330676391977),(929,68725986951193),(930,32040260867454665727688710),(933,60755643707594021924831328),(934,277332120513260106701752254508),(937,11007107220),(939,1783461189653897222),(940,360328107062009881),(942,69825498406943),(947,2150175604047176297878081327120388),(952,3726688208735562678276),(953,76774722550805338141032566),(956,314473947251642101741538902022),(958,414355906407596049),(962,9445723872017259429983),(967,309507981847180723676328042502),(968,77380661420846271743967328),(971,8560307181928007909478),(973,22541666271249),(977,508967236401733677),(978,9335183025764078002324),(979,2089330851720652086712961511735300),(981,2535524052635556007099489067450374),(982,866596112242180292797012377630),(985,1139548708729856096),(987,999917329072070758),(994,2576128490155725788161253572739078),(995,65289927318517244970082312),(998,1139536613565079654),(1000,563012081197359145),(1006,277327586008310771481005129734),(1007,1148555909393907752),(1012,101165808427144),(1017,68726725189652),(1020,77380587593334282597826662),(1022,5192923329040604212025266114469984),(1026,32039854976030798694629380),(1027,14295531673),(1030,72846414752968926645887181),(1032,1148557009375559900),(1036,15053106174029839482925),(1037,9335106465120168443968),(1038,262470491963644308956066914310),(1039,68726725189657),(1041,1148550411499913318),(1043,968391031161798752),(1044,120960709206169),(1045,6788973838407110942793),(1046,37783101318046467697893382),(1047,68727664943149),(1048,277330608654923735874344075280),(1049,9445818463007428714545),(1051,6788973832908948824137),(1053,72844901930778955745706080),(1055,8412706206641659936864),(1059,172883050800954275622721548961805894811654),(1061,14362271847),(1065,77379369959587935748825184),(1066,77380144830929269756911718),(1067,72846340857886445178503264),(1068,20771662180298659012692350004248461356),(1069,139102516355168),(1070,20771155055678128895442060686624292870),(1074,680083678659026964),(1075,68725986992187),(1076,14429987006),(1081,596753900057048831637170200678),(1082,53332421566496),(1083,62128917159968),(1084,535983887169003593),(1085,8389492795),(1086,1135036313546424524),(1087,1126020867618955477),(1089,77077913403030167595253825),(1090,1787965338231554052),(1091,18611342116594985533689393480256978960),(1092,12349390997),(1093,68727060521005),(1094,12349391001),(1095,1360025),(1096,68727664812117),(1097,4353922552585622577225),(1098,633898146676459638312652259533),(1099,1463728159052103746),(1100,9482653343878499565664),(1101,68725987065888),(1102,34636696854536),(1103,8389607509),(1104,120960776315028),(1105,120960776315033),(1106,999917878962200774),(1107,137454121869525),(1108,4362469401),(1109,35737148137497),(1110,16779067605),(1111,572010485164728352),(1112,4381515518200931330972710980624420),(1113,53332622876737),(1114,1556633),(1115,12349284415),(1116,12953354388),(1117,574468561203061794159583101031),(1118,262470492258837264976979705860),(1119,12349374617),(1120,1253479),(1121,1139541013222342768),(1122,117108324352148),(1123,1062975420436652134),(1124,122060220342368),(1125,14295449750),(1126,53332018757652),(1127,47834460618772),(1129,990912329042010260),(1130,68725986828313),(1131,77380144844453266335596646),(1132,129207985799341),(1133,56631627382820),(1134,8389361723),(1135,1031443076219478164),(1136,69827377799213),(1137,7969961829224621981798),(1138,1148557009375182950),(1139,1153061709319864540),(1140,9408979020804519182438),(1142,9445881521093827756134),(1143,1139536613296414822),(1144,1062977070777794662),(1145,68725315903513),(1147,140200283406486),(1148,572024229395619902),(1149,4169419070954866581545),(1150,50583642480660),(1151,68727060865116),(1152,202684525636100104),(1153,1144036915261628577),(1154,1130524467246309524),(1155,8191322758109136601190),(1156,125908377215072),(1158,999917878961684563),(1159,9482765981148183789652),(1160,68725584338964),(1161,12953567385),(1162,531476438915391510),(1164,8855464092652247294036),(1165,59380540940324),(1166,968389382095708262),(1167,999917878962176153),(1168,137454658797772),(1169,77380587593335931865243849),(1170,1144053402029432857),(1171,9371999953267587006560),(1172,1085496718383685828),(1173,1148557009375502556),(1174,1085496718383431782),(1175,5152328796552606955800385675051104),(1176,9408979020804519690448),(1177,2535568626033715996682433977458694),(1178,10847144908894574551048),(1179,1031441426146426982),(1180,8892199942722040307808),(1181,120960574963908),(1182,8449599696438547857613),(1183,72846340952480183121256612),(1185,116560782917716),(1186,118209849376921),(1187,35738289020969),(1188,67627213692964),(1189,563009333827960868),(1190,14647012050794166001670),(1191,1580821749363736642),(1192,328785314464317460),(1193,128655344099495),(1194,328785314934104084),(1195,436889298781020180),(1196,118210252177561),(1198,454911396825079828),(1199,62126769381408),(1200,454910296172298260),(1201,532377692803829541500300632096),(1202,91812442480676),(1203,486444290798067748),(1204,486445391383535689),(1205,139654956302400),(1206,4362584089),(1207,436895897998401561),(1208,50583374045204),(1209,1085497267937640550),(1210,35737148137504),(1211,531485236082286662),(1212,6510092336),(1213,118210989703264),(1214,1416249784221313715604778705854924835998793734),(1215,72844901930778955745534048),(1216,8412688192243150422169),(1217,77380661420846272952910033),(1218,14429659199),(1219,1144053402029006873),(1220,1157565308007629010),(1221,631418638861041650076253601876),(1222,7969952812676766965910),(1223,120960776315090),(1224,463924643527991334),(1226,807172572726217250026364936227),(1227,16979066938),(1228,42540184500303371798306777423242535008),(1229,1049464614775734312),(1230,116552594948121),(1231,563009333223923732),(1232,7969961824276282810464),(1233,508960090381426720),(1234,990910129817329812),(1236,8389607521),(1237,8389402683),(1238,77380144785897674012991584),(1239,35736879570961),(1240,140754603065531),(1241,7785354752704251617350),(1242,436899746557763616),(1243,69827377741886),(1244,77380144857966264442232928),(1245,14429659232),(1246,1148550411500175462),(1247,8523849820),(1248,1080989263283986477),(1249,77380144857966262831390878),(1250,68725651447876),(1251,7969894260933808873625),(1252,138554237493460),(1253,1085473625820504217),(1254,16845348949),(1255,5192893615759652064746497064616032),(1256,118208305766544),(1257,77077913394053207259865264),(1258,8560284664479895593158),(1259,8154447287659701805158),(1260,8523849813),(1261,50583374045252),(1262,8560262142083443769353),(1263,9445881521097653338208),(1264,9445818464105129156753),(1265,633892403614607515951093522473),(1266,120960574496864),(1267,1026939476592099476),(1268,2576128491667288936085706539925510),(1269,1085495068914647213),(1270,9445818464106203160752),(1271,69827377856604),(1272,1153061708514549950),(1273,999917878962077849),(1274,633898146455031147735266369681),(1275,15905824890),(1276,120406859235476),(1277,64877025058838),(1278,14429962424),(1279,1139494272971030552),(1280,140203706269883),(1281,8781695138458540515430),(1282,68725651447828),(1283,9408924951217289167008),(1284,589329580382334801955929792548),(1285,454889953663721480),(1286,37783101124391133562347526),(1287,8560320698774942449828),(1289,5192928283823850746904325165260958),(1290,508966136889843753),(1291,486445391383207977),(1293,1153061709117382719),(1295,277332120402588623616199491590),(1296,4169419070954866581540),(1297,1053962173263904832),(1298,9445872513900143747292),(1299,486413501519396881),(1300,3800295016303744548899),(1301,436871705521192977),(1302,2576128492272046993798200480104454),(1303,62126769414169),(1306,3763460089245669244944),(1307,572024230469492798),(1308,16779067607),(1309,5192925804920682764767018081321056),(1310,11678310503),(1311,139098421985304),(1312,1053963823135424608),(1313,4169419077551936348201),(1314,118761685852262),(1315,1080966173539827797),(1316,572010484828979259),(1317,120411020501088),(1318,53332018872345),(1319,14429913191),(1320,563006585048506404),(1321,8560320691627646886052),(1322,828688722466906120),(1323,486444291670253609),(1324,572010484829003835),(1325,62126769381401),(1326,1080992568060772464),(1327,311994743918519630106273644550),(1328,1947311891209171793384306454347780),(1329,77380144776890473952575584),(1330,1153060609002873052),(1331,574472487223247164059731812434),(1332,628911625031406149845175746576),(1333,8117522257817987522593),(1334,855705371824824328),(1335,77380144776888824685133920),(1336,69823350923289),(1337,1062975419899781222),(1338,1126015362812125220),(1339,9445881521099397914726),(1340,572022027821768727),(1341,53332421550100),(1342,9298239945234266267673),(1343,572024230469492830),(1345,5608382191298467438616),(1346,5192925798573748424815567262957664),(1347,5350015188124945465374),(1348,77379370009135779463954528),(1349,12953567398),(1350,9335133493865294463072),(1351,633902378359487090290999894112),(1352,572010485097603131),(1353,454910294360268805),(1354,1153061708111421615),(1355,572022031445876783),(1356,83573017853976),(1357,302093036623936559932040830997),(1358,16779067611),(1359,83566776385560),(1360,5704802324),(1361,1134976933005123634),(1362,95668317397088),(1363,563012082607030308),(1364,3136320309993406652420),(1365,572010485097603098),(1366,51682885672982),(1367,98531808194118316653608998),(1368,1085496717242605670),(1369,4686004451915929427988),(1370,1157564200911765568),(1371,35738087710761),(1372,2147688455),(1373,328785315336847385),(1374,571992890763747369),(1375,106114550341728),(1376,35738087579673),(1378,105784551419031454325391380),(1379,414363603391684628),(1380,77379443800615123703898208),(1381,68727060865083),(1382,62128917061673),(1383,53330676416537),(1384,62126769553449),(1385,1148536116775272544),(1386,6510092350),(1387,1135035763589218428),(1388,864785694038827049),(1389,140203504844902),(1390,69823350825001),(1391,563003283963379743),(1392,1153061709118554175),(1393,69827377766485),(1394,262466260354309245034119086084),(1395,22541666254865),(1396,486444291267928132),(1397,119989687923291247769337860),(1398,140200686059670),(1399,1153061708514549982),(1400,17114341542),(1401,463918595274227734),(1402,8389304340),(1403,277332120402588647808542720049),(1404,148635831811342344),(1405,9298113831801591275561),(1406,61026049794084),(1407,563005485335552041),(1408,572024230268117079),(1409,5192893616968946859717265602453512),(1410,1004424227301081185),(1411,1022435876964696212),(1412,554007632735428646),(1413,11141324950),(1414,22542136057861),(1415,1085496718383169638),(1416,90712930852902),(1417,38387305919409498479984711),(1418,68726255484973),(1419,215510050996295),(1420,255041340828938943801141018628),(1421,1153061709118038183),(1422,454917443333496837),(1423,1148555360107765862),(1424,7859258841836089974932),(1425,13503584177088541573159),(1426,1053968221517553861),(1427,8412688192243150422164),(1428,137454121836757),(1429,1144036915530088609),(1430,1134975283402121248),(1431,508967237810921517),(1432,4169459609948582846505),(1433,4353927053985891147849),(1434,633902075796053851399440171111),(1436,1139531116745236628),(1437,68726255214637),(1438,869295894293635225),(1439,6788973832909150150729),(1441,53330676359185),(1442,490945691871977504),(1443,531476438915391558),(1444,71335183677961896250147016),(1445,508967238280519721),(1446,125359158362309),(1447,131945757810733),(1448,77380144776890471200989280),(1449,68726725304412),(1450,14832083066),(1451,218255071576087),(1452,8389492833),(1453,463918595744276488),(1454,68725987065881),(1455,2576145827663652890332513010057222),(1456,72844274606351017906864224),(1458,1343641),(1459,1769625),(1461,1024091),(1462,8389402715),(1464,1153061709118423184),(1465,4353895523839958917142),(1466,8389484589),(1468,50583374045209),(1469,1085496716101468262),(1470,11953940565911115702281),(1472,9408979020804116889702),(1473,25390246441303525124259844),(1475,531481387455619119),(1477,119687235224564391571881990),(1479,69825498669136),(1481,4686004481607575814182),(1482,69825498669088),(1483,59380406312996),(1485,8389484645),(1486,138002401026172),(1487,8523849825),(1488,68725315903508),(1489,65289373785569761890058384),(1491,1148519070318067814),(1493,574473094970082798742581878982),(1494,563005484933226569),(1495,97317986574344),(1497,586853704731478073889575714952),(1498,572024229798092847),(1499,69827377897517),(1500,990909030104334487),(1501,120960574849175),(1502,137454994415826),(1503,631424986680919950936589779111),(1504,9445872506202085826686),(1505,463926292795432998),(1506,1026939476592099481),(1508,14899929286),(1511,1144042962843959422),(1512,8449581680390569533588),(1514,1144036915731415198),(1515,13221625997),(1520,1085497816955330684),(1521,106115624018070),(1522,1085497817693896828),(1523,14765719765),(1527,1026926279699988517),(1529,436871705521209361),(1530,572024230804963375),(1532,68726255099940),(1533,9445818464106941358256),(1535,633901773896662856316933963878),(1536,118761685713049),(1537,14462679743887837822992),(1539,572019282331623472),(1540,68726725288021),(1542,139104127590618),(1550,120960574849172),(1553,9298226494919463764161),(1554,905319193217540233),(1556,4686022498754461663263),(1561,68727463485525),(1562,1153061708313092311),(1563,508962286250303526),(1564,114903864606728),(1565,1148548761561784510),(1566,77380144848956864553558161),(1570,69825498456123),(1571,9224444023324234522794),(1572,7379557918178389729428),(1574,118761551200349),(1575,9445602261634255159440),(1578,1135037413527871660),(1579,83019436843093),(1580,9445881521099398168678),(1581,12818587713),(1584,10268450881),(1588,572019281996005414),(1589,64877494984711),(1594,14832083052),(1596,972895729361297556),(1597,1144016568390230113),(1598,72846230213461798211363014),(1599,563006585048506409),(1601,972878685320454292),(1602,8321974316),(1604,4353854987594686259231),(1605,463926292661215268),(1606,454917444138770437),(1607,954846692409614360),(1608,4686036000755170156603),(1610,139104396091610),(1611,77380144857964063338397841),(1612,68916889258322026468835528),(1613,5152044032257279179542126351687710),(1614,104465954095207),(1615,9334890254399131099160),(1618,508963389520060457),(1619,68727060791341),(1620,463922444504834121),(1621,64878568857667),(1622,1026926280706621477),(1623,128657827537100),(1624,9335106462371389472916),(1625,55531042127949),(1626,9445872513899271192773),(1628,328789163828887577),(1629,7248584771),(1630,4362559519),(1631,68727060832301),(1632,1139543212782600410),(1633,8560307181378184986726),(1634,1253439),(1635,140202162528409),(1636,9335137998565373460582),(1639,7933059333877948137574),(1640,9445881521099398430822),(1641,118209178165392),(1642,972878685320454294),(1643,101553938307238249435103248),(1644,534852968530387177594783252633),(1645,1134990127547465752),(1649,968391030222299284),(1653,46244880980005323375190052),(1654,139102448681004),(1656,138551351525421),(1657,1080899647985524776),(1659,118761551028349),(1662,14429962393),(1665,1139494277131804696),(1666,137454323122278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478301 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x246c65d81690f4d 0x130c58e8bc30aba 0x102e12e89750f3a 0x17d20d7c1af0a99) (w 0x10362cc82f10a52 0x102c206869f0f3d 0x136448d8a510a96 0x130c17085050282)) (q (w 0xa8c0f6825d12ea 0x32ec3d3440b8c3e 0xa8c20581690366 0x97458e89751786) (w 0x424312440b8986 0x1bac15a89fb00a2 0x75400d817b0f4e 0x5b4170861f0a0a))) (q (q (w 0x19dc5e184c302d2 0x2c7426184e505c2 0x225c166417b8986 0x78428b42b58562) (w 0xd7a0f0c5470356 0x20c2166c3890a46 0x18bc499413d827a 0x2fd44be435f8ca6)) (q (w 0xd8c119440d8932 0xd642bb831e88cf 0x1214509431f8b6a 0x126610a805a86b3) (w 0x117a2a3cb9b0df9 0x6241d745cf9686 0x2ffa0c4c2bf1526 0x5f45c9465f802a)))) (q (q (q (w 0x1c24557466b8996 0x5c36f84cb02fa 0x11cc33940178142 0xc0425a466d8c3a) (w 0xe2454487fc8603 0x24444a78ac48d9b 0x1dcc01983668dbf 0x2a41208be315da)) (q (w 0x1ba655280108067 0x2c22375c46b1911 0x132429d47098c3e 0x1ddc03188388a77) (w 0x133e267805a8e23 0x17f425d847f065d 0x214a23fc6a510ae 0x113c199472b8712))) (q (q (w 0xbf45be82f88e6f 0xfcc1cd898085f3 0x28b458985a28f4f 0x11a423686d90992) (w 0x16841b8837706de 0x1b543758b1688db 0x182431987790a0a 0x19d4337817f0c0e)) (q (w 0xdbc191846d18d2 0xc8e2d0837106ee 0x2b821b7c4551021 0x484552829f0b7a) (w 0x11562408a8e86ef 0x25da236c3890dd1 0x3c1cc44c98c3e 0x2714502862d067e))))) (q (q (q (q (w 0xe6619386570cb6 0x7362ec81cd0ba1 0x20604280810789 0xc2a042c58300b5) (w 0x2b5415181f315be 0x10fc09c87470eda 0x19c41398a9e8b07 0x1d922ecc1b10c3a)) (q (w 0x2b443b246338e82 0x153434f877f0cdf 0x1b6600a8c8f0c66 0x1bba374c26900b5) (w 0x16a331c4270cc6 0x236402d46ef84be 0xe9c17b87648ef3 0x1d923d4c6e9191e))) (q (q (w 0x2a0c3b447af928e 0x15342c3805b04c2 0x323c3d4877f0d3e 0x1ec634f8a248f53) (w 0x1da402d82730db1 0x1ea43bd826104d2 0xe746038d048db3 0x162c02d83330402)) (q (w 0x1b642a585790b1a 0x1ea43bd87b10efe 0x327a36ccc8f08a2 0x1e3a36cc6d90c86) (w 0x55c2b5876d0e8e 0x1d9436c878115ba 0x1bf429785d88f53 0x1d1c3b68125026a)))) (q (q (q (w 0x55c1a187a900b6 0x1e0431586570866 0x1ea437745d98db2 0x176414f82730ed2) (w 0x2ed413a85cc8bb3 0x1db42ec82758c56 0x26a42ecc6d90f02 0x340c3c046d98c56)) (q (w 0x18f43c046d98db2 0x2b40b9823a8f53 0x1ddc3b28af10ed6 0x5ce30e87830c42) (w 0x187c3108a450eed 0x1ee631e8a388f6b 0x194e21b85590ca5 0x1e0c2ff87b90f02))) (q (q (w 0xfc41f687750c3a 0x1eee31087770f6a 0x1e0434b88b30ed5 0x2f2428784610ca6) (w 0x17fc3dd861502e6 0x187c30e878305d2 0x1ed41f883ed0eea 0x28e2329c6210eee)) (q (w 0x14845018bc90d06 0x1e0c329877b09a2 0x18843bb82e90c3a 0x98425e46538c3e) (w 0x37c4d888f7047a 0xf942028097118a 0x172c288850f015a 0x122424086190ca6)))))) (q (q (q (q (q (w 0x1e0c3108777090e 0x19ba1f2c61f0c3a 0xf940b9440584da 0x14442878bbe87cb) (w 0x1daa244c6190c2a 0x12240b94405880a 0x18743c1861f07ca 0x1e020b9c6210eee)) (q (w 0x278a1f2c695113e 0x20bc02d448996aa 0xe14244876b04ca 0xfa43c0833319a6) (w 0x1a3430b863d0c8e 0x17fc569877507ca 0x170c3b286210eee 0x18743c1861f0b7e))) (q (q (w 0x1ea45aa8078870b 0x334c1ec89890d1a 0xe14289823b07ba 0x5cc31087770bfe) (w 0x18743c1861f0b86 0x18844348776870b 0x16641c28b310ed6 0xe163b286530ede)) (q (w 0x18843bb88690979 0x109c53543d98b96 0xe9c1eec65712be 0x1dd41b9849687cb) (w 0xf6434e876b07ca 0x18f432283330f02 0x1a443478c3b0c2e 0x17fc3b283851402)))) (q (q (q (w 0x18843bb861d0f06 0xe141448404870b 0x1ee21c2c61d0f06 0x1e0c310877702e6) (w 0x5d402d41738c3a 0x5cc26e878082eb 0xe14230848106e2 0x18743c186530ede)) (q (w 0x12020b9c6210eee 0x18843bb85ff1352 0x26b21c2c61d0f06 0xe144d4869906e6) (w 0x5cc3bf83a70bfe 0x187c56d80d70666 0x1e0c31087770736 0x148c50140d78c3a))) (q (q (w 0x1dec2c18764870b 0x185458f876b09a2 0x1dfc30e878301ae 0x33421ecc61f02e6) (w 0xf641f2c6990902 0x1e0c30f80d70c2a 0x1dfc31087770c3a 0x120434740d782e6)) (q (w 0x278402d43d98d32 0xd8c1998947080b 0x1a641ec8c3504da 0x16e43b28c330a86) (w 0x5cc3bf861d0f06 0x1dd430f86210eee 0x22441ec448981ae 0x1dd4244876b0512))))) (q (q (q (q (w 0x18843bb85ff01ae 0x1e0c0b9877f0b72 0x1dea06bc61f0c3a 0xe9c178865f10f2) (w 0x18843bb83e50872 0x1e0c31e86930c3e 0x33040b243d98c3a 0x30d431e85231562)) (q (w 0xdba244c5b90d26 0xe6c56d83330b0a 0x12243b783d90eea 0x35c3c08693186a) (w 0x1ddc0b9877f0b72 0x187430f86210f06 0x239413689fe81af 0x16e431e86970ed6))) (q (q (w 0x4b421586d482e7 0x270c55b8657071e 0x15942a9856700b6 0x147c32a829f0ef6) (w 0x1d1c3b681650eca 0x9b453b86310b72 0x23b44fb876b18b2 0x1e043188b1f14ee)) (q (w 0x4b6020876902e6 0x147c0b2c5811129 0x220c07c85ce87b3 0x117a07cc5f91386) (w 0x3e41c18b430d7a 0x159c02d8ab70cae 0x1d1c3b686550aa6 0x3e619a87650c62)))) (q (q (q (w 0x8542fc89ab0705 0xcd6081805a842b 0xccc07c876b042a 0x3e63b286450c8e) (w 0x1dec07c85890669 0x191c199876507b2 0x1e0409686150c8a 0x16e4020876902e6)) (q (w 0xccc2a187768083 0x16c225845302f6 0x132207cc2691022 0x48412e812d85c2) (w 0x1a242cc85df0976 0x16c199847d0896 0x1042c385750b0a 0x5ce133876b0c7a))) (q (q (w 0x15343ba82bf01f1 0x3e6020863d02e6 0x277c2cc812d0eed 0x14a44e941738d16) (w 0x19542b3805b0422 0xd8c1c7829309b2 0x1da431886550a96 0x1e0402082f1051e)) (q (w 0x11141b9421581f2 0x1a3c2cc84c905c2 0x16c1ac8427096a 0x1e0432b86550ace) (w 0xccc1c1862901f2 0x8540b986450c8e 0x152c43d425d8082 0x5cc324876904ba))))))) (q (q (q (q (q (q (w 0x10407c8781042a 0x132417984dc81f3 0x26c4346859908c2 0x13844d587690c92) (w 0x14a410b41738986 0x1ddc66984870666 0x13240bc82e10476 0x16642de85b50a0e)) (q (w 0x136432489b10d1a 0x35c02082f10986 0x8564d5876881af 0x5cc2b3805b01ae) (w 0x85206bc0f90082 0x35e07c80d7051e 0x3e41338c5b0ed5 0x1dd20b9c0d70f02))) (q (q (w 0x121c199836f1166 0x16d426482e10eee 0x1a3434584610b32 0x50402d85870c7a) (w 0x3e402082670ed6 0x1060b980d70f02 0xa243b5826d0f5d 0x7b433140d780b6)) (q (w 0x35c34540f98546 0x16d431e869f063e 0x161447340d7862a 0x1a7c06b847d0666) (w 0x1a7c31e80d70bb6 0x5cc2ba88e682e7 0x239a06bc69f01ae 0x1a7c4c141738d3e)))) (q (q (q (w 0x15d4199847d0c7a 0xbbc5d942158b0a 0xd8c1fb83f100e2 0x35c020868d0ede) (w 0x18f46688a250ef6 0x85434f84b50a4e 0x16142ba833308fa 0x1294577404182e6)) (q (w 0x35c02083151262 0x176451f40418d3e 0x106020878301af 0x5ce1c4852310ad) (w 0x1daa10ac07916e1 0x1a5435187830bb2 0x99c39f876a842f 0x1043bf826900b6))) (q (q (w 0x1d5a179c26d04bb 0x1dd455682a316ae 0x1dea18fc7770e8e 0xe9c196876505ee) (w 0x974138826f063e 0x1a3423e84610402 0x9843b482f313be 0x9a402d82670ed6)) (q (w 0xea43c180410efe 0x1d04020c21701ae 0x85e51f87650dd2 0x1daa12ec55d1429) (w 0x7f402d42f38db2 0x11441cd86cc863f 0xcf421884cc865b 0xcd60468ae70762))))) (q (q (q (q (w 0x20021acc0510de9 0x174a1b9c7d904ce 0xc7e2a5858d063e 0x1532215c7ad093d) (w 0x514247445f8afe 0x26453784b51672 0xe241fe869f08a2 0x125e552835c8913)) (q (w 0x13361c485250bf9 0x15f2132c26500b5 0x111c2f844dd8132 0x2dac32a86570a5e) (w 0xadc284450f8c62 0x26446f42b78566 0x29ec070849c8a23 0x142a070c4651556))) (q (q (w 0x16bc26441818302 0x1c9c380871505c6 0x12402384790e4a 0xb8e1a388f0808f) (w 0x1952232c1eb0b89 0xac55d81990366 0x142e32888408367 0x18c289c2670fd5)) (q (w 0x14be01289008a4f 0x142c43585271081 0x149e133886a8a17 0x1dfa277c4ef1539) (w 0x33aa2c3c50b1182 0x1c34344816d08c2 0x1e741bf83310a7a 0x2a7446145c3969e)))) (q (q (q (w 0x1e1467545cf89a2 0x217c2c9816d0696 0x8fc5d3814b0b9e 0x199422a884d0b86) (w 0x2d3c34a879d06fe 0x99c3f5826900b6 0x239c1298a8c8697 0x94e34a82690696)) (q (w 0x1fac129800710d9 0x142c3bf884104ce 0x2d3c4bc42538b0e 0x9a43f5805b0697) (w 0x291a134c25304ce 0x1f4a22ac86b04b6 0x6e212fc6d704be 0x2bd407581cf103a))) (q (q (w 0x25d422089470f1e 0x16c5a7832716ea 0x1d7c22a87eb04be 0x9a4435879d0ffe) (w 0x70402d41b99082 0x70e0e1805a8383 0x16a0e7c58d00b5 0x15dc02d425f8b12)) (q (w 0x11562c7805a84d3 0x6aa0e2c1c500b5 0x6c410e41ab8362 0x86e0d8821a843b) (w 0x165a0bbc1b102ed 0x6c42ca450b8362 0x1160d880448aef 0x2b62108c21100b5)))))) (q (q (q (q (q (w 0x27ac02d45878362 0x16365f0805a8b13 0x16a2c7ca5300b5 0x6c45f7457b8af6) (w 0x16560d88c548b27 0x16a2cbc8ef00b5 0x6c40ca456d8ada 0x3ee0d880fa832b)) (q (w 0x16a2d6c5ad00b5 0x6c408b405b9386 0x6c60d881e0822f 0xefa0f0c177117d) (w 0x299a2e1c34f06a6 0x113c51145cf88de 0x176e13287ee8bb3 0x23e163808f12c1))) (q (q (w 0x13f22efc2170f01 0x1efa0e7c175039e 0x5a2f8c6ef04ca 0x112c51140178256) (w 0x162c22988e68257 0x15345258c948bff 0x31606284be8ca7 0x197e3b780631011)) (q (w 0x198e3c080631085 0x19a45e0836f0665 0x5de0bb88b886df 0x12fa332c4b30bf9) (w 0xca41c189ad1656 0xeec27d466f85b2 0xefe33783be8777 0x2f3c177858114e5)))) (q (q (q (w 0x31f4276892f1252 0xfdc1c4852505a6 0x218c16280228cdf 0xe2416683190a4a) (w 0x7430182b907e2 0xec41db8851102e 0x11145d08955017a 0x21bc4018763011a)) (q (w 0x8e42287a1124a 0x1d8c185844714d1 0x1bbc3eb430b9006 0x2ccc40b46839582) (w 0x14c443189090ada 0x195422386d10aa6 0x1afc318850f0cae 0x172c310868304fe))) (q (q (w 0x2dac4b688030ec6 0x1a463d081f3135e 0x205c176802b0f8d 0xfac3d0866f0ada) (w 0x1a0c18546978046 0x214434b88631736 0x26bc5b580230d22 0x1fbc3d082a303e6)) (q (w 0x1ba4437430b84ca 0x1b52185c30b0d07 0x9bc364803f0346 0x289c0df81bb04e2) (w 0x2f3c20381f90536 0x16142ba87ef02da 0x1f5c13388630a96 0xea4130845f0a9a))))) (q (q (q (q (w 0x1e8440187630d3e 0x1dc214dc30b0046 0xea63b18a57161a 0x2241e284f51171) (w 0x205c5e78955073a 0x218c33785810ae6 0x109c22384330752 0x1fbc011854b0cb2)) (q (w 0xa6c437830b12ea 0x13cc332445f8f42 0x263c35b83c503da 0x8f445c8163073e) (w 0x19bc40b86a50f42 0x9440f78a688ccb 0x2074402852f0d6e 0x1ada128c8030ec6))) (q (q (w 0x36c07a81b5036e 0x1964296856b04a2 0x2243328427124e 0xac4aa8b0d0176) (w 0x1fbc011866f102e 0x117c3d0830b12ea 0x8e14d886f0c62 0x196422384330751)) (q (w 0x18c401188630ace 0x1e8414d886f0616 0x36e12d87d68047 0xc2c4ba87ef0046) (w 0x40c3d040238f42 0xac360896a836f 0x10f44da42518f42 0x214402e8463117a)))) (q (q (q (w 0x8c4018763060e 0xa6e40b8925108a 0xa6c1ce864114e9 0x18043068b0d04a2) (w 0x124c52b84e70a06 0x24944228a1702da 0x6de3d081b710de 0x214415c86f9060d)) (q (w 0x180430f862109ca 0xf0c1e983068537 0xc1e1cd83ed1672 0x1b4c21684630935) (w 0x172185c477117a 0x3c430684c708c6 0x14bc18588db09ca 0x1d8c14d830710a2))) (q (q (w 0x2494422816d1006 0x25c40b87a1161a 0x249442285550ad2 0x159c43780230b96) (w 0x159c4378251036e 0x1d044b541b7836e 0x1ada128c0230f42 0x58c27f429b903a)) (q (w 0xdec29282d30a5e 0x1d8c2e5829b102e 0x1c642a581b710c6 0x2dd44018b6b0d66) (w 0x211432d87430676 0x10fc32b8609149a 0x8c128886f0f42 0x29a408280f4836f)))))))) (q (q (q (q (q (q (q (w 0x6dc0fd81ef036a 0x2dac5ba865b0676 0x8c21f874316ba 0x4163d0825110de) (w 0x2db443741b78dd2 0x1a0a0dbc023036e 0x42424f41fb820a 0x255405b88310856)) (q (w 0x94635d87271456 0x128424e80471061 0x26941e1842710e6 0x200c2e5881707da) (w 0x11e2023c8510736 0x2ec44d81098212 0x94404480470056 0x8c0db86bb0e4e))) (q (q (w 0x21140fd88030b96 0x326c56740478f42 0x226c23585db0f42 0x4140db81fb008e) (w 0x1b8c5ac40478046 0x6dc40181fb008e 0x11e2e58023020a 0x10dc0c481670279)) (q (w 0x4f4371865a827b 0x21bc21b84a1100a 0x6dc0238925003e 0x4143d088030ec6) (w 0x8a00fc5cb0046 0x1ba4437862d1352 0xcec32d4047820a 0x7c011843b0942)))) (q (q (q (w 0x7e0828683008e 0x20cc17f4023930e 0x24a40b182b90d6e 0xac2698573127e) (w 0x41603e8366808f 0x8f41e182af095e 0x11401c839f012e 0x113c058817509e6)) (q (w 0x13f41de88b8827b 0x15cc090813d036f 0x19bc40b804709a6 0x1a943d08449124e) (w 0x11e00f81310fde 0x7b40cd8163036d 0x15cc269802b008e 0x1e843378927102e))) (q (q (w 0x11e00f81310fde 0x295209ec06b06f9 0xac0dbc7a1047a 0x4c43f781ed0f42) (w 0xfc40a341fb803e 0x205c1c488f310a2 0x1fbc352832f03f6 0x8c437801f0262)) (q (w 0x207a0fdc047108a 0x1a9440b84cd0a96 0x21bc00f81310fde 0x7ec02388450046) (w 0x2e40f7831c83f7 0x2e1c1ac42518056 0x180c30682510ada 0x23cc04681b70762))))) (q (q (q (q (w 0x1d8c2e58123025e 0x8c43787ef003e 0x7ec128c7a10056 0x109c0988047108a) (w 0x23cc3834047803e 0x8c437801f0242 0x18c3f786a5008e 0x21bc031844504a2)) (q (w 0xae461c41fb8046 0x9461f58283097e 0x29a214dc131003d 0x39422382470346) (w 0x123c20388190cb2 0xd9c318838f0976 0x96c15787d7050e 0x1afc37d827d047a))) (q (q (w 0x1d8c0f681ef00a2 0x1fbc35281211006 0x48c13281b700a3 0x1fbc3528251025e) (w 0x7c09080470536 0x205c015802310de 0x1e840fd88450cde 0x23cc0c48706808f)) (q (w 0x4844018763088a 0x4c43f786a510c6 0x8c43780470f42 0x14450540e5803e) (w 0xac12887ef04ca 0x3944228a6f102e 0x218c0908123025e 0x1e8409887ef0d4a)))) (q (q (q (w 0x7c011886f008e 0x5b42b3894a80a3 0x144213826501cb 0x1e8409887ef10c6) (w 0x7c011886f008e 0x1cc200fc01f0266 0x28a40b0856f064a 0x59c1cb8961067e)) (q (w 0x2a6c281822102fa 0x8e2618c8d0e3e 0x1caa023c147065d 0x14c06940518d4a) (w 0x68e069805e82c3 0x1a34118846118ad 0x34c0d183631636 0x8fc3f440d388ea))) (q (q (w 0x7ee31c8728836f 0x2012123c09303c5 0x33f4175427d8ad2 0xc1e1cd8cce8537) (w 0x1532185c61d152d 0x25c2be43258d2a 0x9261008248867f 0x19c44db84090e99)) (q (w 0x6a21acc1570c56 0x154340437b87d6 0x2641cf8b208753 0x2c8c59943bd85a6) (w 0xf4e2e589bd1322 0x12e569804b05d9 0xd7e2ac844506bd 0x124c28186ed0305)))))) (q (q (q (q (q (w 0x15740b68c3715fa 0x5b448d85d30307 0x36a215c1fd0aba 0x222c06d442d8dae) (w 0x10b6216886e81b7 0x1e0c00f810110d9 0x298a080c96b0182 0x32c221dc3f702e6)) (q (w 0x23543c1445f8aea 0x118e080886f0182 0x404437825b18f5 0xf82231c4630fde) (w 0x10b442283e18132 0x10b623181010486 0x7c43680db04c9 0x404437842d0f06))) (q (q (w 0x7c52d886c81b7 0x36c3f780c10f06 0x2f54008401f8f42 0xd1c06240c1897e) (w 0x15340d789050192 0x1e4400f40c588a2 0x16e42f180c08193 0x18640f5851c8183)) (q (w 0x17c0c28b270466 0xbac00f86a7005a 0x33c41c340db98f2 0x24c0f18229030e) (w 0x1a14374410189b2 0x110c22280f10f3e 0x341d780d10122 0x1d243c582bf12ba)))) (q (q (q (w 0x4043cc4387872a 0x23dc00f4101870e 0x110e0b18752885b 0xfe409c88b7053d) (w 0xb2c11081fa88c7 0x1c0c442811504fe 0x2e2c048833700da 0x25c425081cb0dd6)) (q (w 0xbc415189db053e 0xf241ff81390872 0x1e32036c3950c42 0x1e2c03683fd0202) (w 0x118c3c982970e92 0x316c4ac406d803e 0x1c036879507e6 0xf42036c4630f26))) (q (q (w 0x5ac00641018112 0x1e1c2b386ee801b 0x45621b88670cb6 0x1a4c56a8a1b0939) (w 0xd2c09c843906fe 0x1ba43c483b9003e 0x1e6408a879f04ce 0xcbc4bf41158f26)) (q (w 0x7ee36b878682d7 0x1e24133879f04b6 0xd2e51e8af08597 0xe6417882eb07a5) (w 0x2c543ce86070f32 0x7c2228ca7113e 0x1cd41e483a7000e 0x11043c583270daa))))) (q (q (q (q (w 0xb2c193c62116ea 0xe1e1c3878c8733 0x1d941c382470f31 0xb2c003801f00c6) (w 0x91e1cc879f074e 0x2a940a58b1b08cd 0x91c310823f01a6 0x1a541bf80630eca)) (q (w 0xe9c1658007003e 0xc3a069c3990f3e 0x78c3cf4247996a 0x454003801f064e) (w 0x1d940698101074e 0x1e7a069c2cb00c6 0x34c37486ef03f6 0x8fc0368c0081a7))) (q (q (w 0x34c3ca80630eca 0x21fc3ca406d8596 0x34e30e86210cba 0x4061cd83ed17a1) (w 0x15fc07c85b506dd 0x25e45a786931256 0x7c09c806d0f26 0x87a07cc6e9188a)) (q (w 0x9b4390868d08c2 0x1a4c65e8ad50d7e 0x7fc0f88b4f0402 0x4e43a482f112f2) (w 0x316c47241158c7a 0x1e340a08979169e 0x1ba407c8799022a 0x1e7a07ccc45003e)))) (q (q (q (w 0xdea07cc0f91356 0x3e403687930902 0x1e6208ac273003e 0x13f41fa878d1786) (w 0xf1c30c861707ee 0x254c0e28bd7078a 0x8d411d822502f2 0x2ec05e809b0112)) (q (w 0x7b4106806100ca 0x1b43c981311152 0x109c122829719e2 0x21ec2a586310cae) (w 0x1e7434c826d13e2 0x9bc08a879503ee 0x1d243c5879f04e2 0x196139801f01f2))) (q (q (w 0x109c03289e50ec9 0x3e403687930cae 0x320a032c79f0c62 0x48404c83f9047e) (w 0x1944b6829f0eca 0x19607c806d0f26 0x1a7c1ae845f0a99 0x7a08ac451120a)) (q (w 0xa7c538826d11ca 0xfe40a0c7650262 0x1a7c53287990816 0x1e3403284510dd2) (w 0xfe43b2813107ee 0x78e07c806d0f26 0x1d940f18a2f0f39 0x3e4036879307f2))))))) (q (q (q (q (q (q (w 0x1d920f1c0650dd2 0x1ba43ce8a2f10b6 0x1b43c980f900ca 0x1a7c3d9865283f7) (w 0x1d94098840a8403 0x1e6437482010f1a 0x7ec228869f14ca 0x1e4c07c806503c6)) (q (w 0xae40bd420d80da 0x83404c815f078e 0x1ba4100878d05da 0x114434f8a650f32) (w 0x3e403281e303f6 0x36a0afc06d0f26 0xdc482811506ee 0x11440588099047e))) (q (q (w 0x8040af81410d3e 0x34c0fd869f14ca 0x3e4032845103c6 0x55a032c06d0f26) (w 0x1e52069c7c50ad6 0x2b4c085810716e6 0x2dac069801f04fe 0xa7c0ff81f116ea)) (q (w 0x1e2c30f82ed0546 0x4c43c688d50e92 0x36e5a788a881a7 0x1eaa07cc28f04d6) (w 0x10cc223810784ee 0x7c4df85cd0546 0x235409880d301f2 0x34e3c387490f16)))) (q (q (q (w 0x8fc067c0a3019d 0x1e4c06987650132 0x9843cf86ef00da 0x221207cc0650f0e) (w 0x2fe429a817102d2 0x235448487990ace 0x1e4c3a4878b0eca 0x9843cf86ef00da)) (q (w 0x45607c80650f0e 0x5c430388bd09c1 0x2c545fc8655088e 0x5065b58b750ace) (w 0x4540a085110f31 0x1e4c3c580f905e2 0x9843cf86ef00da 0x1d9207cc0650f0e))) (q (q (w 0x34c1fb83fb11aa 0x7c42b5885c81a7 0x10fc3ca897916b2 0x1d941fc83ef0272) (w 0x1bbc3cf80f901a6 0x1e2c032878704c2 0x19603687930e92 0x1e7c12d89ab0f0d)) (q (w 0x34e032878904ce 0x1e7c12d88dd0f0d 0x3e6032878904ce 0xccc27a838f08fd) (w 0x16ec40683c500ae 0xeec496839f012e 0xbac268899b0a2a 0x172c11e83eb07ee))))) (q (q (q (q (w 0x50659d8798822b 0x34c07c8427022a 0x99c3cf825b0f0e 0x1e4c032878904ca) (w 0x12ac50340f980da 0x8f41a582130d5e 0x42cc8180822b 0x19dc15582b50bf2)) (q (w 0xda41be84bb0092 0x1b9c38d86ff05f2 0x21ec36a86b30a96 0x1024213844716ea) (w 0x238441b865708c2 0x3e41708115003e 0x18c43c585cb0d4a 0x99c3cf825b0f0e))) (q (q (w 0x18841fb878d04ca 0x1e4c06983eb0f2a 0x1943c4823d00da 0x1e1c132888b0f3a) (w 0x1e24133879f04b6 0x26b43ef400180ca 0x12042a1804b19a2 0x26ac48481408097)) (q (w 0x1e7c132806d0f26 0x1e2412d878704ce 0x26c57940f980ca 0x8f45788aed02f2) (w 0xbb44d48ad30f2a 0x1e7c318806d0f26 0x1e2412d878704ce 0xf0208ac78d00ca)))) (q (q (q (w 0x12c49f845b044e 0xbac61a83d90736 0x1e4c4de84d11336 0x172c000826700da) (w 0x3e403287890d36 0x99408a81410b72 0x96c3c382670f3e 0x12e07c80650f12)) (q (w 0x1e644b982271141 0x109c43d88e10a96 0x99403687930cae 0x1e1c133879f0c62) (w 0x4032878904b6 0x1e2208ac04b003e 0xbe20a0c065047a 0x1e541708837069a))) (q (q (w 0x2dd435986ff04b2 0x195c2138433088e 0x1a940a0811511c2 0x1e4c3c5878d01a6) (w 0x1e7c318826500da 0x1e2412d878704ce 0x12c00f800100ca 0xea4385400181f2)) (q (w 0x4445879c8097 0x99412d879f0f0e 0x6032878904ce 0x1960fc85870fd5) (w 0x2042036c7110fc5 0x2042069c575094a 0x26c40d540f98aea 0x34c2fc8a9500b6)))))) (q (q (q (q (q (w 0x121434f85b50aea 0x14a45a68310822b 0x23a42a482ef09a6 0x1cc07c84a3022a) (w 0x24c42fc8a9500be 0x150c34f848501a6 0x18f42ba83250b6a 0x3e632f87da81a7)) (q (w 0x1a7c2da80d30d11 0x17fc09540d38c7a 0x34c31e869f0f62 0x112c2298a22822b) (w 0x2ac1ce822a8257 0x34c2c283330c7a 0x50631e869f19a2 0x1a7c0a0836f0155))) (q (q (w 0xc5425d414181a6 0x50403180410296 0x5061b1869f01a6 0x1ba4473854b0a01) (w 0x334408a80d30256 0x1a340a0863d0d3e 0x2dc208ac63d0d3e 0x18f434f8115071e)) (q (w 0x4542518810822b 0x34c08a847d1982 0x11f42258214822b 0x34c31e869f0666) (w 0x4562c280d3822a 0x20420a0c99d0f11 0x99c08a80d308a6 0x456046863a81a7)))) (q (q (q (w 0x57e262855509c5 0x5ee1c485230ff1 0xafc16282c70ded 0x2afc25881a48303) (w 0x5ee34f817a834b 0x9f20f1c16d1915 0x23e50b808f0046 0x7c63f383b91079)) (q (w 0x1f6c3c481e30dd1 0xcac0d781f10772 0x34c00f869f0aea 0xcac2ba81af0156) (w 0x14a459a41fb8d3e 0x7ec19985850706 0x7ee06982670d3e 0x1afa0ffc7b30a99))) (q (q (w 0x184436881d10efa 0x18ec1db86e5058a 0x74630e808d158e 0x8ba0b8c1710d09) (w 0x1dcc4a280c3009e 0x1a7c11f80cd12b2 0xe24069801f0c3a 0x2b94208404f87fa)) (q (w 0xebc65983b50302 0x1f8c1ca80010046 0x172c0e88041009e 0x1f64374861d0c9e) (w 0x199c213852d0e9e 0x1a7c31f89970c6e 0x782027c0d3003e 0x13c0f840c3847e))))) (q (q (q (q (w 0x7c34f80ab0772 0x454047404f81a6 0x123a047c91b0aaa 0x12d40a2814b13a2) (w 0x23c02083fd06ba 0x265c31480010b26 0x13c19983150cce 0xee43ec874f0d5a)) (q (w 0x193c2e581f10156 0x34c00f82670c3a 0x1a7c37481fb0712 0x12d41968902809f) (w 0x114453783f70ffa 0x1a7c0fd8389009e 0x2de406b404f81a6 0x1b92047c8c1084e))) (q (q (w 0x26ec06b861b0726 0x2ac003808f0fc6 0xc542698451084e 0x99c069801f14ca) (w 0x13e027869f002a 0x114418a817b1691 0x15fc268851f08a6 0x23e027869f14ca)) (q (w 0x1d3c3ec800d0dd1 0x109c027817b0fb6 0x2ac1dc81f104ce 0x7c133869f011e) (w 0x1a7c31f866701a6 0xe0c026835c819b 0x14c03b8a84809b 0x16ec02683f10436)))) (q (q (q (w 0x34c29185f30bfa 0x99c3748383009e 0x164c4b0404d8d3e 0x23402687db057e) (w 0x13613386e9011e 0x516552841b0435 0x17cc28e85230535 0x5142dd81dd03b6)) (q (w 0x18543748383009e 0xee402680410cce 0xccc18a869f0156 0x99c04781f1019a) (w 0x2c2a0a2c0d3003e 0x12ec20d805f0236 0x17e428685bb154a 0x13402081450bfa))) (q (q (w 0xc541c180ab0772 0x13c34f80cd0666 0x7c133808f03e2 0xfe424b404d81a6) (w 0x123c08d823a811f 0x12fc25d83eb1476 0xe0c2fe85f90a1a 0x134228804f035e)) (q (w 0x33634f80d3192a 0x2ea087c10f0d9d 0x22ac3ed81458056 0x484087823b0136) (w 0x7fc3748001019a 0x35c286854d0c86 0x11442fc85bb011e 0x1340d783830bfa))))))))) (q (q (q (q (q (q (q (q (w 0x34c00f8267192a 0xab2047c04f0d3e 0xfac247805900a6 0x6bc1c184bf0976) (w 0x325434f804d08a2 0x33604780d304ce 0x1ba410d805902a1 0x61408640d780ee)) (q (w 0x312086c233046a 0x13c08680d70196 0x99c64a804d0d3e 0x23c066807706ca) (w 0x2fc0658230809b 0x1f6c1b0851a809f 0x1de3f1839505d6 0x1dc12382df168d))) (q (q (w 0x187401680ab0fc6 0x1dc04c88d280ef 0x13c25a846108f6 0x29940588aa503b6) (w 0x17841b280d3003e 0x112c33385ed0bde 0x35c02686410d3e 0x860588020809f)) (q (w 0x14042c989650a35 0x8453783d71156 0x1ba40f68a650c9e 0x17b42f0854b04c2) (w 0x17bc25d8001097e 0x112c320804f0cce 0x1f6a010c69f009a 0xb4055816d12ce)))) (q (q (q (w 0x1041fc83fd03e2 0x17bc25f80010042 0x13c37486670a96 0x1342258a650c82) (w 0x86069801f0d3e 0x2a9450b852310a9 0x1f6c1c483fd097e 0x2994000859312ce)) (q (w 0x199c2a586e90042 0x134320869f0896 0x29940f8802d0156 0x1a7c22580d3003e) (w 0xefa010c041009a 0xe741fc84dd0912 0x299406980410042 0x8634f804d0896))) (q (q (w 0x2994194839d107d 0x13e34f804d0896 0xb1c3b88b970c25 0x101c2c98961058a) (w 0x199c2a586e90c3a 0x18dc3a7808d03e2 0x19044cb87e3072a 0x34c00f80ab0772)) (q (w 0x1a7c026844b14ca 0x1f6a027c021009e 0xee404683f10a6e 0x20fc0f880ab0352) (w 0x84027847b0742 0x112c53286410652 0x34c00f869f009a 0x11ec564402184ce))))) (q (q (q (q (w 0x13e2dd85f4809b 0x56203bc6630fd9 0x113c49e408f8996 0x31621389be817f) (w 0x25c2065c62b1601 0x105c1e240cd884e 0x34e1cf80970c36 0x2a72025c3fb0095)) (q (w 0x275c4fa40d7882e 0x13a418b84bf006a 0x5cc35282e907e2 0x15cc199410d8712) (w 0x21c0518a98821f 0x2f8a0a5c3a505b6 0x21aa0acc0a30552 0x232a0bdc70d17ca))) (q (q (w 0x1a9421d40ad815a 0x6a645d83128303 0x420d7c38d1879 0x27e20e8c3f108f6) (w 0xe3c2fe41dd85b6 0xb720f0c367054a 0x11241e041f18d4a 0x20f20fdc39d07f2)) (q (w 0x84430862b113e 0x38621480e083ff 0x188400f8cc71091 0x195c43042018c3a) (w 0x99c4308631087e 0x856240801e841b 0x127c05d836913b9 0xba447184610136)))) (q (q (q (w 0xfb41cd85230f6e 0x203430c80be8437 0xb4c29289290666 0x7a05fc4ed07ee) (w 0x13641ac421f8d32 0x9cc30e87f5005a 0x19a432786a90b96 0x2ac3e486370cae)) (q (w 0x48414f402d852e 0xb4058879301d2 0x9cc31b8657084e 0x2b443c9402d8f92) (w 0x2ac1398843121e 0x8ac3a085ac8457 0x250c3e4422b8f26 0xcec273422b8456))) (q (q (w 0x1bbc016422f866e 0x195c1a1878f0456 0x1d543c982750caa 0xb6115862b0fea) (w 0xb400f88d50d31 0xa3c00f422b8156 0x1bbc56587c88477 0x8ae41e822b0372)) (q (w 0x16b2123c6930155 0x23743e4422b8456 0x1a64421843f0dde 0xb400f80ab0d26) (w 0x21ec0c387c884b3 0x7c4218919047e 0x9641158775005a 0x246c0c1418799da)))))) (q (q (q (q (q (w 0x15740168b2f02da 0x8ae3c98187107a 0x2bec0168247003d 0x20f411581b90f26) (w 0x22d41ee4187830e 0x5442186290f26 0x1a640dc867d030e 0xb400f86490156)) (q (w 0x7b40c987928457 0x23c40b183470bee 0x147c2c0817909f2 0x19ec11584bd1046) (w 0x191432380ab037a 0xb400f8297002a 0xb8c2fb41bd830e 0x7e40dc80850a3e))) (q (q (w 0x25e40c381ed040e 0x16e459881b88457 0x91e016801f0b32 0x21212ccacd0371) (w 0x96428f8b490e82 0x61c26882470456 0xbaa115c7931012 0x2b42123c9bd07ca)) (q (w 0x6e43c98259998a 0x61c0de822b048e 0x9ae3ba802d003e 0x66429c81d30bd5) (w 0x3f4103802b135e 0x1e4c135895f15a2 0x61c0de82470372 0x2024115802d003e)))) (q (q (q (w 0xf3c24a89748333 0x195c30d87930726 0xb7c42186210c62 0x15b45c086991316) (w 0x172c4de85b9070a 0x61c268802d003e 0x1f240558199037a 0x222c2a584ce837b)) (q (w 0x61c0cc86310caa 0x74e0de81b90f92 0x7c05589790d29 0x210c2cb8195005a) (w 0x61c14b81bd03a6 0x22d41ab41878332 0x1bbc3c981f9051e 0x61e016801f030e))) (q (q (w 0x1fd43aa882d0ca9 0x210c3e486310372 0x7c05586990d2a 0x9243774195805a) (w 0x1a6434a81b91086 0x7c3fa87550156 0x1dd2016c195005a 0xb40fc8acf1182)) (q (w 0x16b40c3c1870f26 0x26ac42141958c9e 0x1bbc01687c9032a 0xcac406402d830e) (w 0x3dc01e8ae4830f 0x9e4338403d81e6 0x3ce31b861d15fa 0xf8a0cac695003d))))) (q (q (q (q (w 0x7a057c0af0906 0xcdc3ee419988fa 0x25604a80ce837b 0x107a067c02104a5) (w 0x15e462341d387f2 0x91e01687e08457 0xb2003c0070059 0x15d466442538772)) (q (w 0x9be1208b3c84d7 0x8aa0bdc4d902f5 0x147c46b422b8c7e 0x9f61fe838a84eb) (w 0x19c2147c3fd1341 0x188c335429b8c56 0xb2e1fe846c855b 0x2cca16ec2b11179))) (q (q (w 0x1aac0f842e38c4e 0xbe6310889283e3 0x782187c6a5139d 0x179406041e18552) (w 0xc561fd89988183 0xb02191c6230645 0x31ac02e42c18c1a 0x276313809c80bb)) (q (w 0x173a192caa10dbd 0x2a940d143278c6a 0xca631e801e8347 0x7a196c649003d) (w 0x191c00f433b8c8a 0xd2e34d801e868f 0x7a1a6c687003d 0x16e400f43578cfe)))) (q (q (q (w 0xd862da801e86b3 0x7a1b1c5bd003d 0x121c00f42898512 0xa4e149801e86cb) (w 0x7a148c291003d 0xa3400f428b8516 0xdbe2e0801e851b 0x7a1bbc5bf003d)) (q (w 0x121400f437b8d3a 0xe16347801e86ff 0x7a1c3c68b003d 0x1a2400f438b8d1a) (w 0xe36334848e803f 0x17221ccc6690b8d 0x19a424643a58cd2 0xa5633482948753))) (q (q (w 0xd621dcc6690921 0x4b41ac43bb8a52 0xeec2fe412d8b32 0xeee1fb84a90bf2) (w 0x2721dfc26900b5 0xe2a04ec2e10b36 0x25521e3c01f08ca 0xea21e8c02b15f2)) (q (w 0x170c64c43a98236 0x2ca43f143d38736 0xf6611d838687af 0x234a1eec199078d) (w 0xb8417d43e58892 0xfbe29189b885f7 0x974281822f14c1 0x14bc549855d1442))))))) (q (q (q (q (q (q (w 0x10bc3b8422f82da 0x2bfc2b389ef081e 0x8bc3f580210fda 0x9763ec874f1526) (w 0xe6c1f5821507c5 0x1fac01087ec87c7 0xfee2918c9687eb 0xc6c5fa8137143d)) (q (w 0xaf41a241378c3a 0xfe2b4843d007e 0xc1e18383a90f6d 0x44a027c213009d) (w 0x6c413541138236 0x5b44b0411b89aa 0xa241c3426b857e 0xd1c19d8332868b))) (q (q (w 0x101e4b8884e8753 0x148c18c440993de 0x150445643198712 0xa241c5440b8a7e) (w 0xe3c1d285fa881f 0xa161b38285054a 0x104620b88c10191 0x47e0a6811f02d5)) (q (w 0x13c400880c71171 0xa94142838f00fa 0x1f6352814d06ce 0x1f40b580a7023d) (w 0x165420880451a0a 0x117419884170832 0x1a941a9802104ca 0x31e209845c80fb)))) (q (q (q (w 0x47e1a9802100fa 0x37c00880a50719 0xd9c1438281071e 0xfe40a686a50512) (w 0x5ac053898c814b 0x47c22483f9014a 0xe34008411f829a 0xe3c22e83f90736)) (q (w 0x24e41448367050e 0xd4c010811f082a 0x117208fc6a5029a 0xe3c0088413014a) (w 0x1a940a6802106ce 0x129c1b18384814b 0x1a9414482af1076 0x106e10f801e8833))) (q (q (w 0x87c1d480c90665 0xa34145805e883f 0xa364f787ec8517 0x1962214c65b0cc5) (w 0x8ec217c7bf0c62 0x10a43f689ef0716 0xccc20984170892 0x17741a9854b084e)) (q (w 0x1fb2214c0210a7a 0x152c21380210cb6 0xb2c4b48814886f 0x31d4430858d0826) (w 0x2ac129836306b2 0x10a401085dd0a96 0x1d4a042c437010a 0x10a404280990386))))) (q (q (q (q (w 0x1c3f6408584ca 0x10441d389ef0387 0x17742a5842708ba 0x47c1d383530042) (w 0x47c52080aa823f 0x47e29e83530bba 0x14f4208c3531481 0x10ee2f08418886f)) (q (w 0xe940f581e90461 0x8a403f843b1a0a 0x105420b80850a16 0x841a9853d0666) (w 0x105c042850b09de 0x841a9853d0666 0xbcc031828c810b 0x11062a5865a8877))) (q (q (w 0x21403b844b884e 0x216010811f086e 0x8f4042823f0851 0xd4c1994085810a) (w 0x10a6121897e823f 0x4418b83150069 0x1a941c483f713ea 0x102c20840358892)) (q (w 0x12c41c78c4e862b 0x117218bc6a50bde 0xd4c01084d101ae 0x165422e40d7862a) (w 0x17ec24c80d70817 0x2141a98021062e 0x35e11e86a5062a 0x147c1a980211845)))) (q (q (q (w 0x8418a887d01ae 0x2e1c52a40d786a6 0x2b9c05c831d047a 0x18343cf802b07a2) (w 0x205404689710762 0x152c21389ef0f02 0xc5e06b80210c46 0x163218ec54b13dd)) (q (w 0xc740bd8861142e 0x11243cf854b0b96 0x35c35283170156 0x109c4f78021084e) (w 0x285c43043178a96 0x172c18e817b0823 0x35c2a584270042 0x1f218ec00104ca))) (q (q (w 0xc7420984150892 0x41203ec3170486 0xcbc15783c30612 0x1a941fb8389028e) (w 0x51c19785fb012e 0x4161fb83890d4a 0x16408e85ed1075 0x414177838d006a)) (q (w 0x35c2538265008a 0x1f42248353010a 0x40ab8410820b 0xd9c3528021070a) (w 0x9a419943098a96 0xd4c253814f0612 0x2fc224808501ae 0x4141cd838c829f)))))) (q (q (q (q (q (w 0xabc08e84190892 0x1a942f6814f0022 0xd2082c3f70712 0xcbc55f814705de) (w 0xe2435285fb0426 0x8f4082403587ee 0xd604280d7006a 0xd4c010840b04c9)) (q (w 0x17ea0a7c035020b 0x2140a78525054a 0x213a0a7c6a50712 0x314184c78116f2) (w 0x104c0e882cb070a 0x17ec1098abf08ba 0xe2401a85250156 0x1a941a984270042))) (q (q (w 0x32bc1c24317810a 0xd4c042831700fa 0x53c08285730d4a 0x21420d4035806a) (w 0x7a082c4170826 0x854201414f842a 0xc76010879e862f 0x218442182bf15d1)) (q (w 0x2ba4055440b902a 0x2aa21bc54b084e 0xc5410f8437057e 0xccc209801e886f) (w 0x87c1a983a9010a 0x2014317865888a7 0x3c3a887f102d2 0x152c205894b058a)))) (q (q (q (w 0x109c40489db12e2 0xea4042814f1016 0x9a42968437043e 0x8418a835308a6) (w 0x251c06b87e6801f 0x1e64199826d04d2 0x87c1a980c9070e 0x32a4230841a8193)) (q (w 0x87c0a788490192 0xea418a883d101e 0x3e0428353001e 0x3c2b981050665) (w 0x105c00f400f86a6 0xd4c08740c98826 0x416148838681af 0x1e7a087c65b0821))) (q (q (w 0x148c08781698cb6 0x35c007854b084e 0x43e08f82690042 0x152c213802102d1) (w 0x112c14c886082d3 0x145c0bc82690042 0x87c2fd81ed0a7e 0x104214cc00f0712)) (q (w 0x152c0b482990896 0x47c08782690042 0x21410f80c901ae 0x35e031802c8193) (w 0x62c58c410f8db2 0x59c09080bd0762 0x102448d81d11526 0xbc4291852510c2))))) (q (q (q (q (w 0x843cf87610712 0x744203411f93de 0x47c2fd8213157e 0x8404689ef010a) (w 0xe24064854b084e 0x2144f78780810b 0x152c21380210876 0x21622480ab0192)) (q (w 0x10ea08fc9ef1085 0x84042811f00fa 0x1124064854b084e 0x1c03e87ec810b) (w 0x27bc22480c90042 0x47e064854b084e 0x3242a5842713dd 0x47c0a6830c82d3))) (q (q (w 0x1c20980210fda 0x5a404280c90892 0x214352828c810b 0x109c0108449000e) (w 0x17aa042c0c90a96 0x25d4307819301fe 0x1f43f681f915ba 0x285c2818a570c0e)) (q (w 0x32430e879f02da 0x5a40bd88610b1a 0x842a580850b96 0x140c2f54035806a) (w 0x4d40928add0326 0x5b40fc891b0546 0x218401a87ed0f3e 0x2140b4817b0b1a)))) (q (q (q (w 0x842e5854b0192 0x7411f80d4806b 0x1e040cd83f90132 0x7e415181210262) (w 0x216010879f02da 0x1e045bd87a705d5 0x13640c981790d6e 0x3fe0b68021102a)) (q (w 0x1d641cd89810f01 0x205426c82df05d6 0x9041b3897e823f 0x2dec0bc8abb0f02) (w 0xda41c784af023e 0x5b407f81ed0bf2 0x1fb435283ef102a 0x112456b85b3010a))) (q (q (w 0x1e7c0108035089e 0x11c2fc40858042 0xfbc0068814808f 0x1d8401a8427043e) (w 0x8404288431002 0xe5c0b883aa81ff 0x102c15f83af076e 0x1fb435283ef102a)) (q (w 0xd421380ff04a6 0x210c26c88010ec2 0x1d2a07fc021010a 0x1e04121819b003a) (w 0x5b44b88089011a 0x17f4427879f03da 0x20541c4852303e2 0x94c3f686a5001a)))))))) (q (q (q (q (q (q (w 0x21442180ff06b2 0x20043b08035084e 0x2a2a042c02109b2 0x1fb41d281e903d6) (w 0x3fe26c83a704a6 0x20143c081150fa9 0x5e40be826f04b6 0x17e40f6832f0326)) (q (w 0x15542b482c701fe 0x20043b08a1711b6 0x13641d382530fda 0x1fb4352879f02da) (w 0x1364010803504a6 0x3fe1d38389010a 0x13241fe82df1161 0x1cd404685af0f02))) (q (q (w 0x5fc40286b511fa 0x124c0c9856902fa 0x1e7c0b68a17076a 0x1d842e585f903da) (w 0x87c1c484c31002 0xd407f8021010a 0x27545d5411f884e 0xff41f88308826b)) (q (w 0x1fb411e841882d3 0x1e7c0b688b103f2 0xb7c0b481350bce 0x3fc08f85990992) (w 0x130c01084d9084e 0x27241d38389010a 0xaba07fc021074e 0x441c6823d050e)))) (q (q (q (w 0x7b42fc81a506c2 0xe2426180351162 0x113c2248ad707ee 0x1e7c0b680ff1086) (w 0x21417780210d4a 0x4d60108815023f 0xe2408f83f7008d 0xaba023c6a5006a)) (q (w 0x7b411e81a503c2 0x113c2248ad70336 0x14a40f1802b1086 0x1a9426c8035102a) (w 0x1e04042879f02da 0x15145de41698042 0x113c224804715ae 0x3fc08f88430736))) (q (q (w 0x4d2023c02102d2 0x3fe02382f1051e 0x9040f089c702d5 0x14a40f1884307f2) (w 0xd404280ff102a 0x534010879f09b2 0x25140604047808e 0x7844f685290a1a)) (q (w 0x271c197816b014a 0x3060a686a5006a 0x17e4209838d0699 0x147a07fc0350022) (w 0x7842fc832b074a 0xcbc1c780a50512 0x2e8c060895903ce 0xd40548945138e))))) (q (q (q (q (w 0x252052c14d0d4a 0x17da04ac00707f2 0x148c2d980850382 0xd41c4816311b6) (w 0xf0c2278a410572 0xe7c45f89e71146 0x1c1fc809909b2 0x218405f8094810b)) (q (w 0x2160108007010a 0x213c52c87411909 0x15ba04ac09919c6 0x11dc27384e50a62) (w 0x130c17788b08183 0x29c44ba8c84823f 0x4d63cf87810262 0x216435823f0109))) (q (q (w 0x3214139829d040e 0x5a417b808482d3 0x8fc04a4085874e 0x21843cf8135010a) (w 0xbdc3e9408584a6 0x275c18340958f9e 0x2aea09ac3ed10fe 0x2520b4c02b14da)) (q (w 0x1ba44ba81390042 0x9cc12983a70f0e 0x33ca04ac08504c2 0x1ba456a829d0042) (w 0x5c44a386e882e3 0x213a042c095010a 0x1874310828919fa 0x5c61448912812b)))) (q (q (q (w 0x67c35a84730d91 0x2f8c030826d0ce6 0x20043b0882b0e16 0x62e31b830b0482) (w 0xe8c0a580df010d 0xa1c51b84d10126 0x62c4278cfd04da 0x96c3ea80130c6e)) (q (w 0x21840b880a30162 0x21e3cf809511f6 0x256144837b055d 0x52e1ac834b070d) (w 0x213c524826d1225 0x62e120809919c6 0x74610c834b055d 0xbaa0f1c02b1415))) (q (q (w 0xe2a0f3c515029e 0xdac01f41eb842a 0x14941698588807f 0x5f40478196851b) (w 0x23e050888505c2 0x52a050c3ed17cd 0x22ba14cc28b0752 0x154436a42c78266)) (q (w 0x38c38986c90ac6 0x1272071c75d0616 0x7bc0ec43098266 0x6740bf82790b56) (w 0xc2e614840c83b3 0xc360a686a50021 0x1f3a18ac6e910c1 0xb4377844511ba)))))) (q (q (q (w 0x26a40fd402d862a 0x18c405188c501be 0x26401b86ef0f9e 0x203a0fdc02d062a) (w 0xe4c073830512aa 0x88404b8613049e 0x14c4299854b110a 0x16a437e8655161a)) (q (w 0x226421384470866 0x814139827110be 0x257c32b81ed03e6 0x1d6c31088a912da) (w 0x4c43cc802d0ff6 0x39e18a863111aa 0x25c1f280df0159 0xc5446a802d07d6))) (w 0x1dec0738849048a 0xe6c1f580af03f6 0x235401680e71092 0xb60fd877b062a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,40),(2,1842008533760000004),(3,14228119617),(4,79791760641907464358526992),(6,30528771529025054149287942),(7,8892398118149148360800),(8,9445732883617782431840),(9,382846103521140741),(10,16980599013),(11,19608202266204861335764006645314805764),(13,64878099054599),(15,1153058959534047358),(16,16980516960),(17,1382812279712340875494679378108629907793010694),(19,328780366661976081),(20,4169428079253632917521),(22,1026875694984421420),(23,9740205143287027277828),(24,277327888645634573858154684436),(25,968384433756512374),(26,132507057758304),(27,10671562817),(30,17614137114020506693974371236686495750),(31,454916893846347821),(32,139098422247448),(34,13691363373),(35,72845934961924891980070957),(37,959377234501771366),(38,77379370009135229238321248),(39,77380144848956863546777702),(40,8892321545959897243744),(43,106115221536912),(45,77380144857966262831267884),(46,2393576901411878191349222433112068),(47,11678236816),(49,5704785945),(50,1080969466973888553),(52,828684873102426129),(54,963886881375977558),(59,1135023667216056444),(60,9445732885817342435424),(62,72846525383877827868221536),(64,120960574849179),(66,125352849408065),(67,623980116115890259443866738733),(71,4427076335508546983942091121526280785785569284),(74,7121271971551084789856),(78,1405107579562050707235216069013354553006374937),(79,152834129723415),(80,120960709206217),(82,4888607949267343970220504209629280),(85,17181605972),(90,9445818464106740031689),(95,1085493418573504608),(96,4059176652685408762639232458297830203166294041),(97,15302074413),(98,14832099453),(99,1135029716476657868),(100,1085497817156272224),(101,572025879535558743),(102,121501874036756),(103,139102448910432),(104,6107603012),(105,124259512524996),(107,14227611673),(108,19948973277235043740205060),(109,131945757777945),(110,973051399391569989443606749190),(112,69825498669141),(113,21103786585558928357031956204734488582),(114,563005484932898857),(116,8117522257818525302825),(120,30528697701513611872092164),(121,571989591423524900),(124,954873085051469896),(125,131953274904621),(127,348489191203361384366363328370541159759968),(128,1031442526463664276),(129,68726255099945),(130,1153058959533662334),(131,21104029957138175038355044267867873286),(132,12913288357382577635351),(134,596757225082668111186241568864),(135,116558434132033),(137,9224362949183414722711),(138,50033483800601),(139,9482765981703308050477),(141,76473450479742291568017453),(143,4381530375597133629334901605343268),(147,53332622876703),(148,116004986986521),(149,9335106465118758371392),(150,8892407073114956685385),(154,75565796785243248598499425),(155,21103969164387794083857319779690070022),(157,463903200232415267),(158,12396716473473078755361),(160,116561117773849),(161,106114550341785),(162,328785314934104086),(163,77379222417164391754752096),(165,9224457510480595894374),(166,106113677860960),(167,9445858996502446194784),(169,725166411626971233),(170,105563922038881),(171,8523849836),(172,17248559257),(173,12953026600),(174,46734680629268),(175,58830650449956),(176,4077219940631120916513106095169621),(178,77380144857964065217855693),(180,7010091533324832210969),(181,72844901930778954537574496),(184,12953264254),(185,8892235973166782791776),(186,15369281580),(187,125357278789677),(189,1067479020398936176),(192,72845898158551074480111712),(193,38085332781977117871415337),(194,11745419366),(195,8892375604550803562701),(196,2535551292152824576236997109293062),(197,623986162220858470574896980027),(199,120960574890080),(200,14497259673),(202,141304223744096),(204,122610244370528),(207,571991241496305699),(209,4077219944862545788633842321121365),(210,5192893616969057504202394837459040),(211,118780688316700323622207492),(212,70125556787483128968052839),(213,102266259726381),(214,4706034071859358017216322455412756),(215,77380144848956864083796113),(216,8560307165983075516461),(217,37783433197298661401608217),(219,10738671752),(220,16107864176),(222,277327586008279246283613536262),(224,11879620652),(225,1135023667215851644),(226,8707655929794820931628),(228,7119417958886962507314070311993410),(230,62129655382063),(231,1139536614974324780),(232,72844901930778954671726718),(233,990909029164458080),(236,4685936897922592776233),(238,124259512008852),(240,8892393620596365713504),(241,3726571092053426774041),(243,5192915900494116892912058423361632),(245,9445858983856384753760),(248,72846193315463453087678560),(250,139103590563942),(251,37783101124391132689842182),(255,8892357580799800541280),(256,1026926828181184612),(257,508966138030694417),(261,7583834129),(262,1026926824624234555),(264,132503030710316),(266,122609975935072),(267,16979787800),(269,596752086557575833826491629593),(270,1080961229026099245),(271,141303418437728),(273,216057927589922),(277,1139541563380900010),(279,2292162378117930319227517004881926),(284,104465954029591),(285,12819325054),(291,14228652116),(292,4612194961473526931462),(293,9445872513899808006240),(294,311992929976338370547667189790),(296,633891798967252811736070823944),(297,125358553686081),(298,8449599696438547783828),(299,15168430299),(300,84120223359017),(302,3894537111200018310960391238524953),(303,132507057627180),(305,1085473624948007015),(306,1581100),(308,132507057872940),(309,3726625148992850567188),(311,106114013454489),(314,9445818462457472614502),(318,9445732875367754113120),(319,38083487868848175575072774),(321,990910129817288800),(322,5192893616364483787828745625985120),(324,12953575550),(325,106115691053182),(326,1085493418573504556),(327,968384433756512352),(328,12819226750),(329,12819095678),(330,7084410014099555205247),(332,8892249483964524249190),(333,572025880072536126),(336,91820294217736),(342,572019281995571235),(346,32040223973972566092587012),(347,64878098800678),(352,18777434739126007520320986244756586500),(355,572010485164728345),(356,11953868503918762827780),(357,77380144785889425058111584),(358,8892299027961961300064),(359,1053962173867958469),(360,12953567271),(365,15168397467),(366,32039855012065095822385156),(369,495452590436966473),(370,9261296970277437530260),(371,454911396825079841),(372,118210990497894),(373,14362935495),(374,13423403111),(375,14362927207),(377,105563317854232),(379,4169419077002918731817),(380,490951190168395849),(381,463918595274473480),(384,633892403614643593133537402976),(385,77379443800611274406346848),(387,65894390228326215200850017),(388,53332622934041),(389,1416263397510136817633414597568765735285047302),(390,72845971959042016491544672),(391,596757224824436216000735395936),(395,968391031161602144),(396,72845750530552536670978144),(397,69827176546398),(398,132499473432616),(399,9335119980310385508393),(400,1783494180170465346),(401,314470925933356875981236019206),(402,2535563672762512243093092331405332),(403,70126036037983042726977618),(404,16980598910),(406,16845856894),(407,132504104607902),(409,15705260236),(410,32039670535600664717017113),(412,118757524684948),(413,16846250110),(414,46734747738132),(415,120960709206112),(416,454905896783683620),(418,1153058959533809790),(419,16846119038),(420,9445732883617581105248),(421,141303418986622),(424,125358554259597),(427,141303284752510),(428,132507191197798),(429,4169292948172920094745),(430,77380144776890474221011040),(431,37783101282028116106354694),(432,132507192090750),(433,132507191599230),(434,122610245099646),(435,12953575568),(438,172882219891447854267765631997889447329798),(439,131407411535998),(441,8322048064),(442,547234787291443061017828130841),(443,131407411134566),(444,12396644407632368042000),(445,141300197212256),(446,12396716473473078755344),(447,122606217838688),(449,132505178579040),(450,1153052361390276734),(451,1153058959533785214),(452,132505178546272),(453,1153058958460043390),(454,1004422578033639551),(455,132505178087520),(456,1080978823225868432),(460,1080995317913337983),(468,16845996158),(469,454910297178931221),(470,436884901003075609),(474,454914145603887109),(476,1157563658806485089),(477,42540184510208403528136775935275810912),(478,125908377215129),(479,77380144857965713075453996),(483,77380476908365690285572199),(486,1085473625820561585),(488,328785314866995220),(489,71637267518375069864337608),(490,572010484829044758),(491,9224389967481435504704),(492,1153058959533760638),(493,68726255485005),(494,633900866833331733170140012640),(495,7859258839084089467005),(496,959372835851280480),(497,968391027940376672),(501,119311441764448),(503,77380144857966262361047136),(504,119311441666144),(505,119311441272928),(506,864759305693036608),(507,119311307448416),(508,119311307055200),(509,77380144857947019230191718),(510,119310501748832),(511,977398781112287329),(513,999917329072046176),(514,9445818464105128927276),(519,1153058958460067966),(525,9224457535221755002976),(527,8892384597999451160672),(528,3800475185030400884740),(532,8892199942721503436896),(533,567515682234015785),(534,102816686456958),(535,7084387462561883979840),(544,15905824860),(545,10268868645),(548,121510733455456),(550,7859182271293689929850),(551,121510330736736),(552,139103053717600),(554,130307497500716),(555,995415378645057633),(556,138553297895521),(568,8032096675049588280127517135863814),(581,1004422578033639521),(585,58830650449961),(593,122610379333728),(594,122610379268192),(595,122610378874976),(597,122610110439520),(598,122609573568608),(601,72845787460067835063435360),(602,9445732885817342951520),(603,8191345279406278180960),(604,9445732885817342558304),(605,9445732885816805687392),(606,1157563658807017569),(607,9445723876418527690848),(614,77380144848955214816215136),(616,15369789542),(618,15772442726),(619,128658163130471),(621,802215371406646180177395392537),(630,1031444725486919776),(640,8412580048120551309357),(641,59380406231075),(645,9298226494919463764013),(646,131407277252710),(647,38085775508343431981654062),(649,139104327958592),(650,1071984269831225446),(652,1044959371652808806),(654,1071980969417031782),(655,132506789388390),(656,128108474212454),(657,132506789159014),(659,131954348359792),(660,128108407095399),(661,131957033336935),(663,202684525636165649),(668,26391030816776),(669,508965588677648429),(675,2535551291548029593500162503868422),(678,9445872513899808071776),(685,118781131196211020866011172),(694,132506519912492),(696,508931499656159237),(699,9298240007368015970349),(701,1058473471150161964),(702,990910129816895584),(705,45943793286291229067517976),(710,1085497816954929196),(711,8560320691627646812204),(712,84115861086244),(713,1026926272452075557),(714,1135037413527871533),(715,1139536613295833132),(717,531486885618180166),(719,6174711875),(721,4353940564782893883433),(724,1783450743219552262),(728,7423673909982550669264804961976366),(731,8389492821),(738,1080995317913337959),(748,70730314890238215982940224),(751,10201563160),(760,4295442476),(770,1157564200911634496),(773,14496768148),(775,4362412049),(786,463922444504809545),(793,684600474036707352),(797,50033483800596),(805,1130529414847176891),(806,1783483732595408962),(808,8389304345),(815,954873082366459969),(816,1085473625417850983),(822,572024228724326431),(826,69826371108926),(827,40136872591377),(850,141303418986592),(854,9335119974268373172288),(856,1751936541212590084),(857,1751958535203815490),(858,1769950939722072068),(860,14429913254),(863,1841997538375368710),(866,3252489),(867,531481387455733807),(868,1765436344710070278),(869,314474553264285607619329507377),(874,1769972933713297474),(875,8389304379),(877,328801260268757017),(878,3252503),(880,3350807),(881,277331515939669833294700625964),(884,2072620),(885,4353868498393568370719),(887,1531948),(888,1126024166488317972),(891,166077403320514069659184104464944715579396),(894,262470491963644309505084358662),(897,3252549),(900,67627347927078),(901,106113140916326),(903,21103969179244888091607775611196112962),(904,963886878691082305),(907,32039744327097051387052036),(911,4501537034272000925731),(918,130306423800013),(919,72845197015620544632070284),(923,1053963823471042656),(924,137454725931218),(925,9224389972431117967570),(926,53332153114649),(928,53330676391977),(929,68725986951193),(930,32040260867454665727688710),(937,11007107220),(939,1783461189653897222),(940,360328107062009881),(942,69825498406943),(947,2150175604047176297878081327120388),(952,3726688208735562678276),(956,129207985799212),(967,309507981847180723676328042502),(971,8560307181928007909478),(973,22541666271249),(977,508967236401733677),(978,9335183025764078002324),(994,2576128490155725788161253572739078),(998,1139536613565079654),(1000,563012081197359145),(1017,68726725189652),(1026,32039854976030798694629380),(1027,14295531673),(1036,15053106174029839482925),(1037,9335106465120168443968),(1038,262470491963644308956066914310),(1043,968391031161798752),(1044,120960709206169),(1048,277330608654923735874344075280),(1051,6788973832908948824137),(1053,72844901930778955745706080),(1059,172883050800954275622721548961805894811654),(1061,14362271847),(1068,20771662180298659012692350004248461356),(1069,139102516355168),(1074,680083678659026964),(1082,53332421566496),(1083,62128917159968),(1085,8389492795),(1090,1787965338231554052),(1091,18611342116594985533689393480256978960),(1092,12349390997),(1093,68727060521005),(1094,12349391001),(1095,1360025),(1099,1463728159052103746),(1102,34636696854536),(1103,8389607509),(1105,120960776315033),(1106,999917878962200774),(1107,137454121869525),(1108,4362469401),(1109,35737148137497),(1110,16779067605),(1116,12953354388),(1120,1253479),(1123,1062975420436652134),(1124,122060220342368),(1125,14295449750),(1126,53332018757652),(1127,47834460618772),(1130,68725986828313),(1133,56631627382820),(1134,8389361723),(1136,69827377799213),(1145,68725315903513),(1148,572024229395619902),(1150,50583642480660),(1151,68727060865116),(1155,8191322758109136601190),(1156,125908377215072),(1158,999917878961684563),(1160,68725584338964),(1161,12953567385),(1162,531476438915391510),(1165,59380540940324),(1166,968389382095708262),(1167,999917878962176153),(1168,137454658797772),(1169,77380587593335931865243849),(1172,1085496718383685828),(1174,1085496718383431782),(1178,10847144908894574551048),(1179,1031441426146426982),(1180,8892199942722040307808),(1181,120960574963908),(1187,35738289020969),(1188,67627213692964),(1190,14647012050794166001670),(1192,328785314464317460),(1194,328785314934104084),(1195,436889298781020180),(1198,454911396825079828),(1199,62126769381408),(1200,454910296172298260),(1201,532377692803829541500300632096),(1203,486444290798067748),(1206,4362584089),(1207,436895897998401561),(1208,50583374045204),(1209,1085497267937640550),(1210,35737148137504),(1212,6510092336),(1213,118210989703264),(1218,14429659199),(1223,120960776315090),(1224,463924643527991334),(1226,807172572726217250026364936227),(1227,16979066938),(1231,563009333223923732),(1233,508960090381426720),(1236,8389607521),(1237,8389402683),(1238,77380144785897674012991584),(1239,35736879570961),(1241,7785354752704251617350),(1245,14429659232),(1247,8523849820),(1248,1080989263283986477),(1250,68725651447876),(1253,1085473625820504217),(1254,16845348949),(1256,118208305766544),(1258,8560284664479895593158),(1260,8523849813),(1261,50583374045252),(1268,2576128491667288936085706539925510),(1271,69827377856604),(1273,999917878962077849),(1278,14429962424),(1281,8781695138458540515430),(1284,589329580382334801955929792548),(1286,37783101124391133562347526),(1287,8560320698774942449828),(1291,486445391383207977),(1296,4169419070954866581540),(1297,1053962173263904832),(1299,486413501519396881),(1302,2576128492272046993798200480104454),(1303,62126769414169),(1306,3763460089245669244944),(1307,572024230469492798),(1308,16779067607),(1310,11678310503),(1312,1053963823135424608),(1313,4169419077551936348201),(1316,572010484828979259),(1318,53332018872345),(1319,14429913191),(1320,563006585048506404),(1322,828688722466906120),(1323,486444291670253609),(1325,62126769381401),(1326,1080992568060772464),(1327,311994743918519630106273644550),(1329,77380144776890473952575584),(1330,1153060609002873052),(1335,77380144776888824685133920),(1336,69823350923289),(1338,1126015362812125220),(1340,572022027821768727),(1341,53332421550100),(1342,9298239945234266267673),(1343,572024230469492830),(1347,5350015188124945465374),(1349,12953567398),(1352,572010485097603131),(1353,454910294360268805),(1355,572022031445876783),(1358,16779067611),(1359,83566776385560),(1361,1134976933005123634),(1362,95668317397088),(1363,563012082607030308),(1364,3136320309993406652420),(1366,51682885672982),(1368,1085496717242605670),(1369,4686004451915929427988),(1370,1157564200911765568),(1371,35738087710761),(1372,2147688455),(1373,328785315336847385),(1374,571992890763747369),(1375,106114550341728),(1376,35738087579673),(1381,68727060865083),(1384,62126769553449),(1387,1135035763589218428),(1390,69823350825001),(1393,69827377766485),(1394,262466260354309245034119086084),(1395,22541666254865),(1396,486444291267928132),(1397,119989687923291247769337860),(1401,463918595274227734),(1402,8389304340),(1403,277332120402588647808542720049),(1407,563005485335552041),(1409,5192893616968946859717265602453512),(1410,1004424227301081185),(1411,1022435876964696212),(1414,22542136057861),(1415,1085496718383169638),(1416,90712930852902),(1420,255041340828938943801141018628),(1426,1053968221517553861),(1428,137454121836757),(1430,1134975283402121248),(1431,508967237810921517),(1439,6788973832909150150729),(1442,490945691871977504),(1445,508967238280519721),(1448,77380144776890471200989280),(1449,68726725304412),(1452,8389492833),(1453,463918595744276488),(1454,68725987065881),(1455,2576145827663652890332513010057222),(1456,72844274606351017906864224),(1458,1343641),(1459,1769625),(1461,1024091),(1462,8389402715),(1466,8389484589),(1473,25390246441303525124259844),(1479,69825498669136),(1482,69825498669088),(1485,8389484645),(1486,138002401026172),(1487,8523849825),(1488,68725315903508),(1489,65289373785569761890058384),(1494,563005484933226569),(1495,97317986574344),(1499,69827377897517),(1500,990909030104334487),(1501,120960574849175),(1505,463926292795432998),(1506,1026939476592099481),(1521,106115624018070),(1522,1085497817693896828),(1523,14765719765),(1529,436871705521209361),(1533,9445818464106941358256),(1537,14462679743887837822992),(1540,68726725288021),(1542,139104127590618),(1550,120960574849172),(1554,905319193217540233),(1572,7379557918178389729428),(1574,118761551200349),(1584,10268450881),(1599,563006585048506409),(1602,8321974316),(1605,463926292661215268),(1606,454917444138770437),(1608,4686036000755170156603),(1614,104465954095207),(1618,508963389520060457),(1619,68727060791341),(1621,64878568857667),(1622,1026926280706621477),(1625,55531042127949),(1628,328789163828887577),(1629,7248584771),(1630,4362559519),(1631,68727060832301),(1633,8560307181378184986726),(1642,972878685320454294),(1643,101553938307238249435103248),(1644,534852968530387177594783252633),(1645,1134990127547465752),(1649,968391030222299284),(1656,138551351525421),(1659,118761551028349),(1662,14429962393),(1666,137454323122278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478301 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb601686ef0f9d 0x22340db81851849 0xff430540ad847e 0x39e1fc8190815f) (w 0x1e620c8c0c30059 0x1dec098802d12ea 0xd8426b402d8322 0x1f3a0c8c61b070e)) (q (w 0x26ac3e741fb8502 0x88601687e704b6 0xcbc122c9c10ca9 0x93e01687e706fe) (w 0x93c1c283590489 0x2a2c0c28abf012a 0x91601687e70512 0x2a2c1c281e91939))) (q (q (w 0xa0601687e70512 0x12ac253898f1079 0x212404a8aad0106 0xa042308215049e) (w 0x1f3c3188265048a 0x8d404d822104b6 0x20e01687e70512 0x11842fc85990635)) (q (w 0xfdc53784b50556 0x8e405d42458712 0x19b211cc121054e 0x3cc29786fd04f6) (w 0x8e41288849103a 0x203c01581b302f2 0x152c2ab89c1048a 0x109c2238433107a)))) (q (q (q (w 0x1e644df89d910f6 0x9943fd875b0106 0x1f9c12d87cf0c62 0x217a041c221005a) (w 0x10fc5cf8ca70696 0x1f9c132802d0fce 0x55a110c083005a 0xdec35282651382)) (q (w 0xb43f380830442 0x886196838a8107 0xb43f3823d0105 0xe141bf816a8107) (w 0xa243f342398696 0x90c49c4245805a 0x916122802d0fce 0x1f9c12d820d0f9d))) (q (q (w 0x20c3bd8245005a 0xb44e587e6841b 0x10a2122c0830ef6 0xb43f38245173e) (w 0x91610680830ef6 0x109c22288291079 0x1dec52486571092 0x9b4106862b0106)) (q (w 0xb43f381fb048a 0x3fc25f41fb848a 0x7fe1fc81fe81ff 0x3fc25f80330149) (w 0xa1c152838f03fe 0x834121820106ce 0x7ec0a686a5048a 0xb43f380830ef6))))) (q (q (q (q (w 0x96c44587ce8107 0x1f9c132808310be 0x99c4304083805a 0xb601687e70106) (w 0xe2a041c199081d 0x16641a240a58516 0x14fc29e8a0283f7 0x2a605483e283ff)) (q (w 0xa62100c37f0595 0xd2c29183fb17f6 0x2be05787da841b 0x288a122c32d07b1) (w 0xd8c1df805b04be 0x140c02e424f8332 0x1e02128c6211236 0xff453142818082))) (q (q (w 0x4161b78104850f 0x3362100c0590401 0x16c1b1835905de 0x1fac01a83890402) (w 0x3943ed83fd06be 0x1f8c4ed82b9057e 0xb43ec874f1376 0x2742155c247088a)) (q (w 0x8541f984b900f2 0x12d41278aa4860b 0x1fac1c482870402 0x3943ed835f07fa) (w 0xc143f189db057e 0xb43ec874f0556 0x1faa127c247088a 0x91c127821f06be)))) (q (q (q (w 0x93e01687d90e9e 0x2a9c2ac8cad085d 0x129c07f4287805a 0x33c405381c1094a) (w 0x1d4c20d8245070e 0xa1c3f583610672 0x109c2278a410676 0x2a404c83f90c9e)) (q (w 0x93c1fc88a3049e 0xb42218aa68153 0x2a410f87eb189a 0x2a612783f90132) (w 0x243207fc559133d 0x48405b83b10136 0x1f6c1c481c18022 0x1f8c3ec874f0312))) (q (q (w 0xfc407f87eb12e2 0x1f643a781890fb6 0x87c4b887e3042a 0x111404680ff0fd6) (w 0xbdc43d85f0849f 0x1fac2ac876b049e 0xaae01680a9050f 0xd841bf84a5077d)) (q (w 0xccc19d8361003e 0xcca182c44f0892 0xcae02d831584be 0x8441dd82690629) (w 0xcaa134c37f0332 0xe141a3833b0526 0xe0c19943158836 0x106c18a83470676)))))) (q (q (q (q (q (w 0x1f6c5f38269025a 0x91c15587e3060a 0xb4054876b049e 0xefc20283328657) (w 0xb3c17783108673 0x1c419c836106b2 0x12d4088819902a2 0xcac1fb838914de)) (q (w 0x93c12380e5060a 0xaac01680a90ed6 0xcec1b0814e80e3 0x12e403c8150860b) (w 0xd1c2248113069b 0xfac4d683050666 0x44e10a83e30736 0x124c27385030e89))) (q (q (w 0x1f6c195816d0ace 0x44c03884330e9e 0x1dac12782470556 0xd52182c02d0152) (w 0xd8419982cf04be 0x5440cc806f0672 0x1be53783890222 0x2bfc03783f70969)) (q (w 0x29bc0908b0d0ee2 0x111c21983050712 0xaac0898071084e 0x1dac12782470e9e) (w 0xa1a038c02d0152 0xb40548071043e 0x12403385b080e3 0x1ad43618735005e)))) (q (q (q (w 0x124c27385030016 0x5b44b38a170336 0x1f643a780b10aba 0x843f586e900ca) (w 0x156c60185d48017 0x25c4218818315ce 0xb142ae8a1712ce 0x1260b6808d12c2)) (q (w 0xf9c09581190699 0xba41f8838b06ee 0x1243f18215029e 0x1044b38a170fb6) (w 0x5b419487d90016 0x654374855d00ca 0x139a005c0210fd6 0x15740b681d30572))) (q (q (w 0x114401087eb0dd2 0x11c2024c00b048e 0x1834164805d0e06 0x139c1a08503033a) (w 0x6ec2b88a570926 0x140431081e3144e 0x5b43ec874f0fc6 0xf4a02ec02d0aba)) (q (w 0xc5c1f582830602 0x124020805d042a 0x91c2a68451132e 0x1fac37480650016) (w 0x1fb419481950042 0x142a005c02d00e2 0xc6458783ef069e 0x23fa020c3590a46))))) (q (q (q (q (w 0x1bbc3e14049888a 0x2eb408186570c62 0x854464405d888a 0xd6422083ee80cf) (w 0xc441a8872e80e3 0x1414612805f05be 0x16c2cc8363154a 0x196c2a585670422)) (q (w 0x804038861f0986 0x6e402e83fd0712 0xb412384450092 0x1c6374881480bb) (w 0x257c17386e9109d 0xe12054c02d00e2 0x26c0f48aad08c2 0xdc11a82330346))) (q (q (w 0x188414e826d047e 0x2a43748207109e 0x25c4194884e8153 0x9b407780eb070e) (w 0x16644a3895f037e 0x2a40b6855d165e 0x882054c207005a 0x261456840b18476)) (q (w 0x110c07840a98152 0x257406880890122 0xe546598761057e 0x16340cc84b481a3) (w 0x8fc0d140c98192 0x16a075c62106c6 0x47c020405b8192 0x64c0cd8179003a)))) (q (q (q (w 0x3ac02d816d03f2 0x20541fe83890402 0x106016884f01a2 0xbb202dc2150161) (w 0xd8c1ac89f30596 0x247a058c3f3042a 0xfcc058814f0c2e 0x33c0dc8041042a)) (q (w 0x91c005805d0152 0x8fc01b81a28083 0x1d5c3628008806f 0xdc11981c702f2) (w 0x9b43108063047e 0xb9c40a8207053a 0x1d84427895f0416 0xb403381b90092))) (q (q (w 0x2c0208195043e 0x1241404009848e 0x5f41ac403780c6 0x183c0178197048a) (w 0xc8440287690d8a 0x137c31786310c5a 0x195c32d8091058a 0x1db4388897113b6)) (q (w 0x11145d680630e8e 0x9b44e6838a805f 0xfc40088121053e 0x197c1c4821f042a) (w 0x1dfc1408445175a 0x18c004802d006e 0x87c017800b048e 0x2414080370efe))))))) (q (q (q (q (q (q (w 0x2c016824700c6 0xf6a017c0e70013 0x16641224037888e 0xe7c0c883588083) (w 0x126196823b048a 0x1760cc873700dd 0xe3c19c81990629 0x19e148829300be)) (q (w 0x1744d68a410969 0x1da202ec3f70712 0xbdc377406f9596 0xb41d38a5b00de) (w 0x2adc5b5854680df 0xdc3b4860f197a 0x1db43a3877f0092 0x2dac37e4049805a))) (q (q (w 0xa7c32a82710aa6 0x814054c631006e 0x1bbc3e988a903e6 0x4c401687ff0ebe) (w 0xd7420281508163 0xea41bf8269089e 0xbc0048387070a 0x1bf40c6889c8193)) (q (w 0x130c00d8cab0a0e 0x2e6c064859906b2 0xdc14f826d16d6 0x2c4151820503e6) (w 0xb403780490262 0x3460058009005e 0xd64033c0670191 0x12405880d10c3e)))) (q (q (q (w 0x2c004802f00de 0x1f4a024c02d0206 0x81405480b18dde 0x1d7c3ff82a303e6) (w 0x87c3bf813112ea 0xbc016806f0092 0x21aa024c00b0012 0x1ba41408a5b00ce)) (q (w 0x19e024800b005e 0xd84096805d00e1 0x21ac089884f00ce 0x2c00486e914b6) (w 0xb401780490502 0x65410f8a7c8013 0x124140800b0012 0x22ac1404009805e))) (q (q (w 0x2c01780490012 0x2e13280098002 0xd72017c32d1159 0xddc1c34049889e) (w 0x28f4137405d8676 0x2c081802c80cf 0xdfc2f484ba80df 0x2038c16b0472)) (q (w 0x2ab4421406f80de 0x2052054c0d50132 0xfe41fe8843010e 0x4423080a88193) (w 0x17c03d80730192 0x2f8c0ed884f0136 0x172c07d8a8b19fa 0xa24120814d055e))))) (q (q (q (q (w 0x11c038401186f6 0x904157801110d6 0x1bc140814d0512 0x241bd802d0016) (w 0x111404680fe8023 0x138c306825080e3 0x7f42ae857103c6 0x2f9c421407382da)) (q (w 0xabc04d84ab122a 0x11c197823d046a 0x1884144807310d6 0x11841bf8215109e) (w 0xb4400800906f6 0x2c008806f0f3e 0x1ce16881928023 0xa243cf816d03fa))) (q (q (w 0x24037802d0016 0xd8c1c1830280f7 0x2b5c03d886b008e 0x103c1c283470676) (w 0x1bc00580110512 0x2e004837b005a 0x2600582670011 0x17c2005c56716b1)) (q (w 0x10fc08186570c62 0xb43c487ed0023 0x3184004406f8012 0x24016858300de) (w 0x31843c0407b80de 0x4037800900f6 0x1ee4d585f080df 0x4601680110011)))) (q (q (q (w 0x1bc00888d50011 0x1b2428186b48023 0x2d12054cab7197a 0x2a40b480c1087a) (w 0x69c09f8b0d00c6 0x1afc36487030e66 0x2b0455b826d0b52 0x32144af829f135e)) (q (w 0x20043b0802d161a 0x1bc3f68009027e 0x443f687410022 0x1ba4008c0010012) (w 0x1be3b580c300c7 0x7c08e8b291609 0x2a6194805d09aa 0x3061ac85231245))) (q (q (w 0x24037874100c5 0x29ec0af888680df 0x10e44b7813315ce 0x5b40468961058a) (w 0x4cc09d803c8193 0x7c1b28332807b 0xf41ac8ab10182 0x1f8c162899702be)) (q (w 0x1cf421c89610fb6 0x5b4194808d12de 0x2ad43f587d90e9e 0x1ab41ce8a748183) (w 0x91c0b683290a96 0x6d40f140d18182 0x22c5728b8301ea 0x236c2b4803d0276)))))) (q (q (q (q (q (w 0x14b41b080a9142e 0x34433384271036 0x3041238133132e 0x1d3c3ec87eb156a) (w 0x10ac1d6816d0652 0x24016806f00c6 0x2ba2008c0010022 0x104678403d858a)) (q (w 0x26c09489068083 0xc2405b87e308c2 0x23421c81330e7a 0x744033805e80c7) (w 0x19e12082890286 0xd1c245406f86c6 0x42054c38500b2 0x33f405440c184ce))) (q (q (w 0xa24033806f070e 0x3294528886b0696 0x24060800102da 0x1d9a033c02d0022) (w 0x2c3cf406f811a 0x2e01680c10012 0x1bc14481691705 0x15a40b688db0276)) (q (w 0x4cc5868a170aaa 0x2a612d87d480df 0x1d843c0880100de 0x19c060800b18fe) (w 0x2e0088009005a 0xa62033c28913f9 0x148c0d785f30702 0x42037c3590696)))) (q (q (q (w 0x7b450440c182e2 0x3461ac8523041a 0xa2454581791575 0x5b406880d5902a) (w 0x99c0608781005a 0x346000800b0022 0x3442a5806f01a9 0x4413380c10f02)) (q (w 0xb4000816d0016 0x2bfa005c0110a4e 0x2c2b3843f16a6 0x2601680010012) (w 0x5b4008828900e5 0x2400081fd005a 0x26c05989628013 0x1be31887688017))) (q (q (w 0x26008800904c9 0x4621a85690079 0xb45488c8d1009 0x2384004403d8012) (w 0x3621c800c80e7 0xe4c09d891d0fc5 0xc2c37b803d08d2 0xed424980f10ee2)) (q (w 0x42c98a910022 0x1f6c21c89970c6e 0x18743ec874f001a 0x241d38253005a) (w 0xc2059c00905e6 0xc604681330872 0xb405980c90f11 0x241d382530fb2))))) (q (q (q (q (w 0x1fb407287888167 0x94c21c802d0166 0x213a059c009074e 0x4ec2348393123a) (w 0x1dc401e830b0dee 0x441da849301e2 0x18dc00688151522 0x1f543b0880102da)) (q (w 0xb412d82670002 0x2cc21c80090c3a 0x2b8c004400d8bbe 0x324018400d801a) (w 0x3421c802d0b3e 0x109c3d28666801b 0x169c2a585690616 0x2cfc18d891b0fb6))) (q (q (w 0x45c3f1863708d2 0x187411f8ce3132e 0x2643a787d90012 0x4dc5434031805a) (w 0x61424983d500be 0x8d4119809b014e 0x2924136827b04f2 0x265c3f1863708d2)) (q (w 0x264018823f19c6 0x1fb417985930f12 0x21401682470e9e 0x2a2018c00d0012) (w 0x177c13388430316 0xc600680090062 0x193416e8aeb1575 0x124c50b88db0ad2)))) (q (q (q (w 0x10f416e80f0807b 0x86c3f1805f858e 0x2c343a7824705e2 0x24099802d172a) (w 0x9b45168674814f 0xfc0b481ef15ee 0x29c3ed80a983c6 0x14bc2498b95007a)) (q (w 0x1d3c2c98789161a 0x214006802d0fb2 0x29e01881330012 0x2ce05586a11085) (w 0x2c3446d82b10079 0x1874261801b172a 0xb40b681330012 0x86c02f884e8037))) (q (q (w 0x2e543b08b0d05e2 0xf60048133005a 0x2e5401e80a91029 0x1d84400852f0926) (w 0x56c0b6801b04ce 0xc409980a70166 0x23840068009005a 0x21aa006c009005a)) (q (w 0x3400480850a26 0x24470802c801b 0x2e8a006c00d0037 0x213c66d83f316a2) (w 0xb2018c2810042 0xf601088151916 0x16542fc85990cf1 0x12ec1368461071a)))))))) (q (q (q (q (q (q (q (w 0xe3c10c83c91076 0x1c2c018805500a6 0x1e7c028816d007a 0x53430e802d008e) (w 0x96c3ea86370486 0x2141fa86a50502 0xc6004800d0042 0x11c02882d903a5)) (q (w 0xc405983f90092 0x1a940168281029a 0x34004808507ea 0x8c08a88048063) (w 0x15a412d87d50c6e 0x1d8404283f51236 0x124c549816d1002 0xb401880090c3a))) (q (q (w 0x8e00680210f3e 0x152c11e81e10469 0xe5455682510136 0x148c187884f08c2) (w 0x2004178838903e2 0x5b404283f5008e 0x843cf80091526 0x8c018802d001a)) (q (w 0x131c06e871a8047 0x13941d5856906fa 0xafc135896705fe 0x14bc01188150056) (w 0x5b401888010ec2 0xb400680210f3e 0xb4023818e8047 0x2141fa80230166)))) (q (q (q (w 0x213a01ec00d0012 0x17d4141859905c6 0x78c2a582b903da 0x2054294891b11b6) (w 0x11c35284c3007a 0x843cf816d0062 0xfd401180b3005a 0xf60068009010a)) (q (w 0x5e411e888902ed 0x60440a802b032e 0x5b401180b3007a 0x8401880470f3e) (w 0xb4006808507ea 0x2141fa85270012 0xb4039800d0012 0x8e1fc8bc4801b))) (q (q (w 0x7fc3cb81e90731 0x99c40a40319406 0xf3c3758a34807b 0x49a023c2030c1a) (w 0x80c2d28b5f145a 0x38400884931696 0x3401680090aba 0x23e402384e28023)) (q (w 0x11a44a4831b0b4a 0x32940b6861d0aba 0x11e016800d0012 0x99c00480850f11) (w 0x190409a40498f3e 0x1f8c0088247060e 0x1fb43ec874f0fb6 0x340048ca5010a))))) (q (q (q (q (w 0x17e0248047005a 0x2294183841d0269 0x4417480ab07da 0x200440a83b9109e) (w 0x11c02f82670ec2 0xb42e58049194a 0xbda008c00d0012 0xb4061828104ba)) (q (w 0x440048085001a 0x12c42140478092 0x213c02a80530346 0x99c40a80330e16) (w 0x3294008861d0486 0xb400680090092 0x641174033808e 0xa0417b81931976))) (q (q (w 0x1240b681fd0066 0x34016855d0022 0x1d7451688468023 0x1fb44cb803f171e) (w 0x80c042874f0fb2 0x18742e8859d039a 0x441b8802d0aba 0x91c42d800d0012)) (q (w 0xd6c04287ed05e6 0x24024816d1442 0xce008802d001a 0xa0413380231085) (w 0xd6c51080331486 0x44178804902da 0x3600d800d005a 0x1e72008c25b0ed1)))) (q (q (q (w 0x29c43e5401b863a 0x3413240238fc6 0xfe2ac81568067 0x11e3f6800d0dd1) (w 0x1260198009010a 0x124016803f0011 0x12e09e8b0c807f 0x187413c85ab0535)) (q (w 0x2b9c55986fc80bf 0x2467b804880e7 0x1c5c2378624814f 0x5f41618745057a) (w 0xb8c5e182fb0b4e 0xac01680090986 0x22c07980728153 0x2430e802d02de))) (q (q (w 0x83c1e5879a8183 0x59c29c871f01e6 0x1c3c37980c1100a 0xdc5cd8b6b0daa) (w 0x1f6c01580a90be2 0x343ec874f0fc6 0xfdc1f5803f0c56 0xfe4179861d005a)) (q (w 0xcc0248009014e 0x88c551403f8002 0x9dc3e286c90006 0xdc5cd8b6b1572) (w 0x4c44b689af15ba 0x1874016864f14e2 0xfe4179803f0012 0x1240008033014e)))))) (q (q (q (q (q (w 0x265416640038012 0x1b5440282b90e0a 0x23f41db87db0ee2 0x154c2b28a930312) (w 0x25c44f781b90fc6 0x1f6430e802d00e2 0x2404682530e9e 0x1e240018247088a)) (q (w 0xc00482f304a6 0xfe37487ec806f 0xc1298037008d 0xafc05740378012) (w 0xe545d083af0112 0x111401689bb0fc6 0xdc00686e90fda 0xc123800904a6))) (q (q (w 0x82449a40038066 0x9637386c9004a 0xfc0018b9f0011 0x212006c00d0066) (w 0x340018009173e 0x1f6a004c4d90007 0x2354099843f1346 0xb646a87eb001b)) (q (w 0x664224839d0e75 0xea44564033868e 0xc268851f030e 0x11e1de8002806f) (w 0x2ea024c42711b9 0x1b54076802514f2 0x2dac223854f00e6 0x9654b88dd10f6)))) (q (q (q (w 0x1c61bd83470105 0x13c0f083cd1075 0x1a9428f81570a96 0x13e11e8b9f0006) (w 0xa041c2d30005 0x134c00140858afe 0x2a62758002814f 0xa057c4ff0005)) (q (w 0x13dc00140c189fa 0x32627980028187 0xa068c4f50005 0x162c00140d585aa) (w 0x39622a800281bb 0xa073c5810005 0x13c400140eb8a4a 0x3be27d800281db))) (q (q (w 0xa078c5790005 0x1ce400140f38ae6 0x3ee00486e281eb 0xa07fc00909b5) (w 0x2c0c001410394ca 0x4565f280028223 0xa08ccb250005 0x15ec001411d941e)) (q (w 0x2d605a8002823f 0xa093c00910b1 0xb9400141298c96 0x4d64b98002825b) (w 0xa09bc51f0005 0x24dc001413d84aa 0x50e2908002827f 0xa0a8c56d0005))))) (q (q (q (q (w 0x1f34001415b89a2 0x59e484800282bf 0xa0b5c9290005 0x13b4001416d84ea) (w 0x5960b2800282df 0xad200ac0150005 0x231c00140098012 0x6060fa800282ef)) (q (w 0xa0c1cc0d0005 0x163c00141898ef2 0x63e2668002831b 0xa0bac1750005) (w 0xc7c00141918b2e 0x66e0e78002832f 0xa080c1010005 0x5ec001419d8456))) (q (q (w 0x436086800282f7 0xa05fc0bf0005 0x34140014187830e 0xe14680028347) (w 0x2954545826d0d95 0x204c0d9802b02f2 0x8f413281570ac2 0x69e000861d0c56)) (q (w 0x59c0d38bb70efd 0xe620d3c265173e 0x146428a81850a8a 0x13c0d341af82b6) (w 0x69e05188ca809f 0x37c0d341b58846 0x14c1cf81a3036a 0x13e027870b04b6)))) (q (q (q (w 0x68c396833b0aed 0x37e01b8177073e 0x5a465f856b1061 0x196c250816317e6) (w 0x224317862d1172 0x99409980b70cae 0x10fc11e82350136 0x5a4653877e82d3)) (q (w 0x2eea0d3c265087e 0x6fe08c8a5d089e 0x2954015888b0f85 0x71c4458768838f) (w 0xabc02e81ed037e 0xdec038802f157e 0x4132815b034e 0x61411e8235006e))) (q (q (w 0x37c05182891516 0x9940278289046a 0x34c08a404f847a 0x1760ad808302ee) (w 0x22411b82a11171 0x4cc05d89570136 0x330a069c02b047a 0x2d820dfc15b0d72)) (q (w 0x61455f80570432 0x4dc01c8045037e 0x8f4132878101a6 0x62c1f04057902a) (w 0x15c0c5c25b0faa 0x56c09b818700ba 0xb1a02bc001047a 0x213c04b83c5084e))))))) (q (q (q (q (q (q (w 0x59c3c08031073e 0x11c04181770286 0xac52a403182b6 0x1740c5878080bb) (w 0x21ac0fe8031102a 0x411e826500ae 0x7f402e87808063 0x2054000803710d6)) (q (w 0x8f4132803101be 0xc414482350146 0x232a018c23d009e 0x68c16d84171776) (w 0x20c0b5839f0666 0x13e0ad8137030e 0x25c3c380c50259 0x1f0a02bc7891922))) (q (q (w 0x2aec33887db04e6 0x146428a81790b32 0xfac0b1812905d6 0x152c4c781350186) (w 0x15c4df8157084e 0x1874315839f0346 0x2e7c179815b026e 0x24b4199404f809e)) (q (w 0x8fc67181b505d6 0x13c0d18099008e 0x56c09b8187073e 0x1cb42a08576809f) (w 0x4fc0ba839f0346 0x4a601680df82ee 0x15e0ad80571159 0x1540ef80430389)))) (q (q (q (w 0x8b428e839903ca 0x35419982db1196 0x10e0ba815b0182 0x1efc3ed802b0049) (w 0x14b407d8a5b0e9e 0x111c2be82eb0086 0x26fc5b5854b084e 0x187431586ef0caa)) (q (w 0x25c11482f300ae 0x13c06f812902ea 0x2edc3f5402585e6 0xbcc027802501b6) (w 0x6bc06483de804b 0x1d4c175839f0346 0x9404c823f19c6 0x302012c04f01be))) (q (q (w 0x10e08c833301ca 0x10c19d839f01e9 0xf1419d8118809f 0xbc67840578346) (w 0xcec39b402f82b6 0xe7c0d1805701ab 0xdc0ad81290066 0x28343b44057812e)) (q (w 0x1dfc3b582490dde 0xdc02b80010e8e 0xd1c4534057804a 0xbc0ba40e582b6) (w 0x9402b80990ea6 0x2e7455e87d4804b 0x61c1cf879f0346 0xbe0ad813702a2))))) (q (q (q (q (w 0x1e7c3f68a5b0f01 0xbca02bc175100e 0x1e7c02b8a2f04b2 0xbe3f6802f10d6) (w 0x1e02027c175009d 0x394027886b145e 0x56c3f6802f006e 0xdc435879f04b2)) (q (w 0xc401287ed005e 0x1fc436d878a804b 0xac41598167005f 0x541cf81a28063) (w 0xc202bc025009f 0x15c400876d173e 0xacc36d87f08063 0x13c01840578562))) (q (q (w 0x3961a380428063 0xacc01b80df005d 0xc4012876d0562 0x18ac226402f809e) (w 0xbc12080251002 0x2640ba87528063 0x58c2c84037805e 0x26400081f90ea6)) (q (w 0x9601780250fb2 0xba018c031006e 0x9401882891226 0xa62012c04f006e) (w 0xd2c10680b50432 0x4dc061402f86b2 0x152c2b082b90372 0x940ad8c09138a)))) (q (q (q (w 0xe840c040318872 0x13e20a8456806f 0x56c1ac821f03cd 0x87c0b283a88133) (w 0x26604c815b06b2 0xe2405a816d083d 0xd6409b821f0132 0x2d60468a9e8133)) (q (w 0x37600a80dd0495 0x37e00a8a9d0305 0xd1c0cc827d0149 0x5043b240a586f6) (w 0x1a945db81b881eb 0x945cf89d90156 0xba40d6411984ca 0x205442783690286))) (q (q (w 0x4cc4b789710942 0x94421808d0872 0x3a4066884e8253 0x210c12d8173021a) (w 0x3360a1879f004a 0x1ac435981a10375 0x3bc37f854b02c6 0xcf415c80ff0186)) (q (w 0x7f42b88327119e 0x1d840ad80cd0372 0xbc43c0879f1002 0x9442183950286) (w 0x234132897b109e 0x1e7c09480251086 0x2212066c1190f02 0x8d43ea826d033e)))))) (q (q (q (q (q (w 0x2e42d4809b04b6 0x1a400981ef07a2 0x33440a802b14aa 0x20043c0879f011a) (w 0x99408c88430ec2 0x1da034c025047a 0x94034824713b2 0x2ac1a581a680d3)) (q (w 0x195a066c2890fea 0x1db40d3814b0c52 0x9421f80cd0ca2 0x16da066c2890002) (w 0xdec0dc80ab0ac2 0x9413280cd0132 0xc412340cd80d2 0x3a437780cd004a))) (q (q (w 0x33407a845902aa 0x2d457a4031804a 0x2640dc86d7194e 0x33412384450062) (w 0x22e2018c069004a 0x6e403f81fd1622 0x8d41328025005e 0xa2411e823302f2)) (q (w 0xbc4a88814805f 0xa2404682350136 0x1dc3c0879f047a 0x9403480311086) (w 0x52402980ac805f 0x56405540318e16 0x1a64ec8053804a 0xaa42fe81dd02f5)))) (q (q (q (w 0x28c0db8be300ea 0x4dc10c811d044e 0xc440a80870372 0x524132802502b6) (w 0x5c2018c0530e16 0x91a018c03100d2 0x70c012803113b2 0x33c2029c031004a)) (q (w 0x1a611f80a3085a 0x14c034817516c9 0x38a017c02f0062 0x18a018c43901c2) (w 0x99c123821701ae 0x46c4904053804a 0x50c00a815b04c2 0x265a031c15f0322))) (q (q (w 0x1c3ec874f0062 0x672003c1b9048e 0x2a7411a833306ae 0x540ad81b10146) (w 0x8fc0af81910286 0x37c333403184c2 0x18c03280070062 0x56c02780530002)) (q (w 0x540d18267004a 0x1e017815f0322 0xeca018c0df0185 0x941238217011a) (w 0x13c1fe8b66809f 0x50c00380310572 0x68c1c9826702b6 0x85a003c02f002a))))) (q (q (q (q (w 0xffa027c247149a 0x13c0ad860b1472 0x540d18393000e 0x24c012802f04ce) (w 0x540d18393009e 0x13e017802504ce 0x58c5af81970181 0x2b9c1d8835b0862)) (q (w 0xae415d819b07a2 0xe42029c08d0766 0x95c20084b500f2 0x3743338183006e) (w 0x1f643a78053032a 0x85c07a80f901ae 0xe4c00380cf0042 0x99c12380150346))) (q (q (w 0x13c017815b004a 0xddc0a7806c806f 0xdc213812b12e2 0x1f643a78053032a) (w 0x3d407c80d7011a 0x99c123815b042e 0x33c00a81a30726 0x1c017804f004a)) (q (w 0x8d46248294806f 0x89c44780a3030a 0x7a029c23f16ca 0x182c333850d0946) (w 0x5411380ed111e 0xb5c0188b65032a 0x984029819501ba 0x99c003804f006e)))) (q (q (q (w 0x1e012815b005e 0x40200fc0a70665 0x2e7c0334025812e 0x2c3400b402f847a) (w 0x10e40468017816e 0x4cc3cf80251086 0xbc40087810c3e 0xbe00382f10792)) (q (w 0xc8c0d480eb10d5 0x1d84234849f06d2 0xc600380831002 0x8cc0b48179056d) (w 0x8f40008b9f0512 0x23740084037800e 0xaba008c43f006e 0x15402c81db02a6))) (q (q (w 0xde003834b147a 0x1c017884b0021 0x2f40448c1c8023 0xb1c2138031003a) (w 0x1cf442180830266 0x21d443b881c8063 0x1f540fe853b0326 0x5e401b825b10d6)) (q (w 0x99401882890466 0x213c099879f047a 0x443b088010f02 0x1c4608007005e) (w 0x2aa017c1670023 0xc600886a513b2 0xde04688f30649 0xda027cbb704c9))))))))) (q (q (q (q (q (q (q (w 0x27bc085854f0abe 0x11143158a3714fe 0x13c0dc4037800e 0x63a018c02f0062) (w 0xcca029c00704c6 0x2a2c02980e701e6 0xdec0dc828900e2 0x329c13240558022)) (q (w 0x2ac02a844500b3 0xbc018801106f6 0x2754063830c8063 0xff4028838901d6) (w 0x29422e40518022 0xff410a84b90692 0x156008837b029a 0x17f401a804d0229))) (q (q (w 0xe241f88147065e 0xaba01ac0eb0d4a 0x26c0908231175e 0xa1400e80b9017a) (w 0x233c15c816b0626 0x3ac01a82ef109e 0x23400883890d4a 0xeca00ec007047a)) (q (w 0x1c74160870301fe 0x15c42e98cd70ac6 0x6e42d081fd055a 0x1e7c1328ae7003a) (w 0xbc40178843011a 0x1e0440087610022 0x14a00ec0070062 0xa240388a8b022a)))) (q (q (q (w 0x4400e837b0372 0x3fa026c031005e 0x2c641d9833d112e 0x15c431d813b0a76) (w 0x2a2c0fe87d502f2 0x1e7c144826504b6 0xbc421808d009a 0x1d841788781003a)) (q (w 0x7600380311002 0x44028803505dd 0xbe003801d0062 0x109c07b80911109) (w 0x193425b806b0076 0x175c2b1836913d2 0x11bc09d853b0ba6 0x28dc18d827908c2))) (q (q (w 0x1e7c0fe828f109e 0x6e43ea85a10c6e 0x994421802f04b6 0xc44008761008e) (w 0x4400e814d07fa 0x26c66a4035800e 0x77c1c28461155a 0x58414582af043a)) (q (w 0x210c02a802f109e 0xdec023824304ca 0x741fe814d006a 0x1c00880310c3e) (w 0x4041f683748023 0x175a00ec39b0142 0x4cc6558ab90646 0xbe00385a10c3e))))) (q (q (q (q (w 0x1e8a008c2670021 0x224432403182ba 0x189430682e2806b 0x4bc013403b800e) (w 0x11e02b876c804f 0xa42cd85a306d9 0x32ac1708b5b0076 0xa6003802b0b42)) (q (w 0x1afa026c0e70bf1 0x1464aa8ae70246 0x12a01ec0110079 0x2dac35980090e32) (w 0xf72025c33716ea 0x1092029c0070662 0x34c3cf40558892 0x99c3c0803d04ce))) (q (q (w 0x15e00388c1173e 0xadc0d38cbf0f39 0xa24545817904ca 0x18e003861f00ae) (w 0x26a431481fb0e11 0x2a2c0bc80630696 0x18e00380570512 0x8f413281fd00b9)) (q (w 0x4cc0a2800080bb 0x441338781102a 0x8f414482350136 0x1c460805700c6) (w 0x18e4a6807280af 0x155c326813b00be 0x26fc43d84330686 0x1dbc12d87c30f1a)))) (q (q (q (w 0x99400887f10ea2 0x1202fc0070c46 0x5fc0be80510116 0x55c21988190366) (w 0x1ffc3af879d137e 0x15c352862b0efe 0x13c003805f04ca 0x14602b833e800b)) (q (w 0x2bcc3708a79013d 0xadc3b487771032 0x412d862b0366 0x188c0ab80510866) (w 0x276405589bf084e 0x1c002805f04ca 0x1fdc031864c80cf 0x1c31187cb0eee))) (q (q (w 0xbec023804a80c7 0x994008802b0eb2 0x1a600382e100ae 0xd9c15c8bb90461) (w 0x1db44f480610cee 0xb8441b89b300d2 0x5e40bf817d00c6 0x2dd402880670032)) (q (w 0x26fc2138433088e 0x2ac000825b0c46 0x17c11e826513b2 0x160278007000a) (w 0xd9c15282a716c1 0x17f200cc04500ae 0xf1425980c901a2 0x22e402b823d0782)))))) (q (q (q (q (q (w 0x12b40268332808b 0x2541a283850676 0x1c41bd821306c6 0x28f411e828900ae) (w 0x1c144823d0466 0x129c25583c0809b 0x76c0f48095070a 0x15c1bd8a3d073e)) (q (w 0x1c11e82890466 0x1712027c005012e 0x7ac1c2833b03d2 0x6e2028c007042a) (w 0x13c055844500b2 0x15c002837b009a 0x13e4608006800b 0x69456b4005800a))) (q (q (w 0xabc03e844f0892 0x1411e8011008a 0x16602b86a504ce 0x17e003823d0cc1) (w 0x11402c844f0031 0x1a94132839f00be 0x4401c809700ae 0x1402e88148033)) (q (w 0x21ac008c79f0022 0x15c14082670032 0x76406c4019800a 0x4ec00983d115ce) (w 0x1d843ea879f011a 0x96c059803d06e6 0xa04132829704ce 0x1c00c800500ae)))) (q (q (q (w 0x99c00280108027 0xa0400c80130372 0x213a008c00500ae 0x26c0bc805115e6) (w 0x8d41198267007a 0x44144837b009a 0x1c0028057047a 0x15f2002c0071182)) (q (w 0xf5a008c827006a 0x109c40d82c7014e 0x40a009c005002a 0x1fb43748013022e) (w 0x4e0028b9f05e6 0x4c00cca711909 0xd600282f3173e 0xd401cc7410001))) (q (q (w 0xbe43f140138026 0x12422380fb0022 0x17c44df815716d6 0x1f6c3ec82ed0b96) (w 0x843f682f3017e 0x1c00287890026 0xbec0258758806b 0x109c00887e305c2)) (q (w 0x1e240158035137e 0x172c3ec87ed0fb6 0x2fc1768021074e 0x1400382f30026) (w 0x183c17c87c48023 0x401187c30f82 0x29c406286ef0afa 0x55c0988ab912da))))) (q (q (q (q (w 0x1c4df844716d6 0x4c05f8097000a 0x86002801105e6 0xa8c55c878b020d) (w 0x4c44ba896d16d6 0xbcc01081570ad6 0xbca010c0050022 0x6c45580050032)) (q (w 0xbcc00980110042 0x5a008c0050b96 0x25bc04684390e7a 0x188c07a80138266) (w 0x43c3ec824705e6 0x5e00280070022 0x43c00b865107e9 0xbcc2e58011048e))) (q (q (w 0x943f14011800a 0x1fac2d080cb005a 0x1f8a00bc007000a 0xbb43ed84030052) (w 0x1c002874f0c46 0x6242ec8be68033 0x64041816f07ee 0x18ac00b8a7f08c2)) (q (w 0x143f586e90fda 0xc8c3a14017800e 0x1da00cc007006e 0x5c12380190dd2) (w 0x1f643a787eb0f12 0x5e002801105e6 0x6614f82730161 0x6415182070001)))) (q (q (q (w 0x4400b82f30262 0x45c2a64017800a 0x65c00cc005002a 0x1b5200dc0070b42) (w 0xb0438d83b10862 0xcd2010c00706f2 0xf4465c8aa902fe 0xc42a8802112a2)) (q (w 0x2b9c2b885d70ba6 0x6c123808d055a 0x2edc03287ed005e 0x1d3c3f585a10f12) (w 0x5c00882f30fb2 0x5c06d8005000e 0x4600282f30022 0x5e002807b007d))) (q (q (w 0x1bbc60e80490f7d 0xb8436d82b9012e 0x2fc08987db0fc6 0x4400b83f5043e) (w 0x143c487eb0ed6 0x187c0094017800e 0x16c3df4013800e 0x87c47986d700da)) (q (w 0x5c123801307ea 0x1dac3ec80110f12 0x14ba009c0050fd6 0x20c41880af02c6) (w 0x2ea00bc2f101d6 0x1f6c01582fb0212 0x1b540048723002e 0x18b42a5856b16ba))))))) (q (q (q (q (q (q (w 0x2db42508b0d0cb6 0x1fac3ec843f1352 0x1c3c48133074e 0x6ac0ce4009800a) (w 0x206c1b08105048a 0x1fac00a8ab50206 0x243b54017800a 0x4400980170fda)) (q (w 0x1041714009800a 0x1400880c10982 0x3541e2401b800e 0x2a4019839f0c36) (w 0x87c088801b012e 0xc5c3c4802b0fc6 0x2fc3ed801105da 0x6e00380050ed6))) (q (q (w 0x3cc199839d1275 0xae400d800f01ce 0x1f8c17087890db6 0x2fc17687db062e) (w 0x1dac00880170012 0x1c00280130fd6 0x2bc1128a4e8013 0x1f6c03682b901d6)) (q (w 0x1e244b7873d119a 0x23432887ed010a 0x2412387eb0ed6 0x702007c005000e) (w 0x25c4036821507e2 0x234008821f0712 0x1412384450ed6 0x14240ea86c8802f)))) (q (q (q (w 0x2dc17a81230a0a 0x1b541f4809b0172 0x15ac2ab83930c1a 0x9c1db89110762) (w 0x25c403687f3042a 0x111400b80f905da 0x91c00783f5011a 0x1f6400880130012)) (q (w 0x1fac30f876b0e9e 0x392004c005000e 0x1c00883c70c2a 0x2d7404184610312) (w 0x5d425e87ed001a 0x1dac00485cb0dd2 0x4ec402400d800a 0x21d44cb80070a76))) (q (q (w 0x21dc3a787d90fc6 0x32fc3f68133161a 0x2c05d400f800a 0xbb43ed89570056) (w 0x34007839b003a 0x1dac00481330f12 0xc22005c007000a 0x29ec05b81c90212)) (q (w 0x1cf443b84391346 0x2c1238133011a 0x187c3b587d90022 0x2e00280070012) (w 0x6407880530665 0x37400a80090b96 0x10a006c0110c0a 0xfdc0c48097160e))))) (q (q (q (q (w 0x3e0ba808302de 0x664224808100a9 0x288c15c8347073a 0x47c0c687e305f6) (w 0x1f6c29583170056 0x443c4800f05da 0x2c00485cb0ed6 0x4e002800702ea)) (q (w 0x1dac0098651048d 0x4e002803f000a 0x1f6c18b809d0fc5 0x1430f87d905da) (w 0x2b9c1bc4017800e 0x4f43c480890fa2 0x1c6c00b82f107ee 0x18bc21384470daa))) (q (q (w 0x195432d86090c5a 0x4400687ed0ac2 0x2c004876b0fb2 0x199a006c0050026) (w 0x288c00f80f10de2 0x5430280dd00a6 0x91c0468af50fda 0x1dac008800b001a)) (q (w 0x2600280090b96 0x9fa000c9750001 0x1c30386310d8e 0x21ac59680088017) (w 0x2446a81390006 0x1b7404740038dd2 0x3644e80bb0b52 0x1e7c01589af161a)))) (q (q (q (w 0x235440087610c3e 0x4e414f89790396 0xc40a80070012 0xe400486e911aa) (w 0x26ac54f40038012 0x18cc00186e90f02 0x3ea001c0030012 0x5f4283401385f2)) (q (w 0x16a422388850842 0x81465e88dd0a1e 0x1e343e18a5b161a 0x2dac55c80110fe2) (w 0x187c151896d0396 0x5600380090262 0x21ec0fb84470025 0x1e1c3ca8cbd11ba))) (q (q (w 0x4e0038b6b0f16 0x2c3401582050019 0x1bbc00a8013008e 0xa8c4b68ab90396) (w 0xc5c00481310c3e 0x44001800f05da 0x6f417e400d800e 0x2adc1028ac105f6)) (q (w 0x257c01582e10546 0x1e7c37787d5000e 0x1d841768317109e 0x3c374800d102a) (w 0x2400181310022 0x4c4000400d800e 0x1ba000c009001a 0x1db44af81270dde)))))) (q (q (q (w 0xc5c3bb82e116d6 0x1dbc3b2801105da 0xa04004861f001e 0x3600380010006) (w 0xb8c4c8817f14bd 0x187c09386070c5a 0x7da009c00705c2 0x3409280130b46)) (q (w 0x1ddc17087650c1e 0xbb43b78b6b062e 0x1d1c3b68011001e 0x187c00180010502) (w 0xea006c0070012 0x111c3c7824d03ae 0x183c092800b0cae 0x2dac3b28975128e))) (q (q (w 0xbb43b783170eee 0x9245ba877f017e 0x1db430f8011001a 0x400182810e8e) (w 0x2a7a000c0070012 0x2406b82470dae 0x2a001c001000a 0x251c07e889f0c1e)) (q (w 0x44001876512ea 0x35c3a382470c3e 0x1400380090002 0xc10b80768007) (w 0x14000800901ae 0x9e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h44 h52 h58 h60 h64 h73 h84 h90 h91 h94 h122 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) 60) u64 64)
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
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478301 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4099,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1197,(R Z2273 u124 124),(R u57 Z2920 57)⟩,⟨(R u73 (R u65 Z418 65) 73),(R u91 Z1580 91),Z2414,Z3247⟩,⟨(R u7 Z716 7),Z1845,Z2594,Z3633⟩,⟨(R Z938 u27 27),Z2049,Z2791,Z3958⟩⟩,⟨⟨⟨Z156,Z4118,Z156,Z156⟩,(R u57 Z1253 57),(R u101 Z2320 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R (R Z519 u9 9) u27 27),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3305⟩,⟨Z758,(R u37 Z1880 37),Z2676,Z3696⟩,⟨Z1030,(R u121 Z2102 121),Z2811,(R Z3998 u84 84)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4136,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u91 Z1426 91),Z2346,(R u121 Z3137 121)⟩,⟨Z581,Z1727,Z2488,Z3351⟩,⟨Z778,(R u37 Z1912 37),(R u101 Z2734 101),Z3854⟩,⟨(R u94 Z1113 94),(R Z2166 u122 122),Z2847,Z4051⟩⟩,⟨⟨⟨Z334,Z4156,Z334,Z334⟩,(R u94 (R u90 Z1533 90) 94),Z2382,(R u94 Z3194 94)⟩,⟨(R u14 Z653 14),Z1773,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3430⟩,⟨(R Z833 u145 145),(R u101 (R u71 Z1988 71) 101),Z2768,Z3935⟩,⟨(R u71 Z1167 71),(R Z2217 u123 123),Z2889,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4105,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1201,(R u37 Z2278 37),(R u57 Z2924 57)⟩,⟨Z440,(R u91 Z1586 91),Z2427,(R Z3258 u123 123)⟩,⟨(R u7 Z723 7),Z1860,(R (R Z2618 u52 52) u179 179),Z3647⟩,⟨Z971,Z2054,Z2795,(R Z3984 u84 84)⟩⟩,⟨⟨⟨Z160,Z4122,Z160,Z160⟩,(R (R u90 (R Z1338 u89 89) 90) u122 122),Z2330,Z3105⟩,⟨(R u91 Z529 91),(R u94 Z1636 94),Z2466,(R Z3312 u124 124)⟩,⟨Z764,(R u101 Z1891 101),(R (R Z2697 u84 84) u124 124),Z3756⟩,⟨(R Z1047 u5 5),Z2122,Z2821,Z4005⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4141,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1469 u30 30) u157 157),Z2356,(R u121 Z3144 121)⟩,⟨Z588,Z1734,(R u57 Z2499 57),Z3372⟩,⟨Z801,(R u101 Z1933 101),Z2748,(R Z3899 u84 84)⟩,⟨(R u7 Z1135 7),Z2170,Z2858,Z4056⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4161,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u94 (R u90 Z1544 90) 94),Z2388,Z3211⟩,⟨(R u14 Z661 14),Z1799,Z2570,Z3501⟩,⟨Z871,Z2011,Z2772,Z3944⟩,⟨(R u71 Z1174 71),(R Z2222 u123 123),Z2895,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4109,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1212,(R Z2299 u173 173),(R u57 Z2928 57)⟩,⟨(R u14 Z458 14),(R u91 Z1597 91),Z2435,(R Z3263 u123 123)⟩,⟨(R u71 Z740 71),Z1866,Z2636,Z3665⟩,⟨(R (R Z991 u28 28) u148 148),Z2060,Z2799,(R Z3989 u84 84)⟩⟩,⟨⟨⟨Z164,Z4128,Z164,Z164⟩,(R u91 (R Z1388 u89 89) 91),(R u14 Z2336 14),(R u57 Z3112 57)⟩,⟨Z546,(R u37 (R u1 Z1666 1) 37),Z2476,Z3317⟩,⟨(R u14 Z770 14),(R u101 Z1901 101),(R u37 Z2706 37),Z3816⟩,⟨Z1076,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2832,Z4009⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4146,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1473 u157 157),Z2367,Z3166⟩,⟨Z596,Z1750,(R u121 Z2516 121),Z3384⟩,⟨(R Z805 u78 78),(R u101 Z1938 101),Z2757,Z3915⟩,⟨(R u7 Z1145 7),(R (R Z2193 u44 44) u171 171),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4060⟩⟩,⟨⟨(R u71 Z365 71),Z1556,Z2395,(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),Z1818,Z2580,Z3545⟩,⟨Z883,Z2028,Z2778,Z3949⟩,⟨Z1184,Z2254,Z2904,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4114,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1228,(R u101 Z2311 101),(R u121 Z2942 121)⟩,⟨(R u90 Z482 90),Z1614,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3298⟩,⟨(R u71 Z748 71),Z1870,(R Z2644 u123 123),Z3689⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R u57 Z2076 57),Z2806,(R Z3993 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u84 84),Z4132,(R (R (R Z191 u66 66) u67 67) u84 84),(R (R (R Z191 u66 66) u67 67) u84 84)⟩,(R (R u91 Z1392 91) u123 123),(R u14 Z2342 14),(R u57 Z3123 57)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1712,Z2484,Z3322⟩,⟨(R u14 Z774 14),(R u37 Z1907 37),(R u37 Z2719 37),Z3822⟩,⟨(R (R Z1097 u30 30) u150 150),Z2144,Z2837,Z4013⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4151,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1499 u89 89),(R Z2378 u78 78),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u14 Z602 14),(R (R Z1761 u66 66) u97 97),Z2541,Z3390⟩,⟨(R u1 Z814 1),(R u37 (R u7 Z1962 7) 37),Z2764,Z3925⟩,⟨(R Z1151 u151 151),Z2205,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4065⟩⟩,⟨⟨(R u71 Z369 71),Z1568,Z2408,(R Z3237 u191 191)⟩,⟨Z705,(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2589 u122 122),Z3610⟩,⟨Z917,Z2033,Z2784,Z3953⟩,⟨Z1193,Z2262,Z2909,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4101,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1198,(R Z2274 u124 124),(R u57 Z2921 57)⟩,⟨(R u73 (R u65 Z428 65) 73),Z1583,Z2415,Z3251⟩,⟨(R u7 Z719 7),Z1846,Z2606,Z3635⟩,⟨(R Z943 u27 27),Z2051,Z2792,Z3959⟩⟩,⟨⟨⟨Z157,Z4119,Z157,Z157⟩,(R (R (R Z1256 u9 9) u26 26) u27 27),(R u101 Z2322 101),(R u57 Z3010 57)⟩,⟨(R u91 (R u73 Z522 73) 91),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2462,Z3306⟩,⟨(R u14 Z759 14),(R u37 Z1885 37),Z2679,Z3752⟩,⟨Z1032,(R u121 (R u73 Z2106 73) 121),Z2813,Z4001⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z4138,(R (R (R Z295 u66 66) u69 69) u78 78),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,(R u90 Z1432 90),(R u14 Z2347 14),(R u121 Z3138 121)⟩,⟨Z583,Z1728,(R u57 Z2490 57),Z3352⟩,⟨Z790,(R u37 Z1913 37),(R u101 Z2738 101),Z3866⟩,⟨(R u94 Z1120 94),(R Z2167 u122 122),Z2850,Z4053⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4157,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u94 Z1535 94),Z2383,(R u94 Z3200 94)⟩,⟨(R u14 Z654 14),Z1787,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3446⟩,⟨Z864,(R u101 (R u71 Z1997 71) 101),Z2769,Z3937⟩,⟨(R u71 Z1169 71),(R Z2219 u123 123),Z2890,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4106,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1202,(R u37 Z2281 37),(R u57 Z2925 57)⟩,⟨(R u14 Z451 14),Z1588,Z2430,(R Z3259 u123 123)⟩,⟨(R u7 Z725 7),Z1862,(R (R Z2619 u52 52) u179 179),Z3651⟩,⟨Z973,Z2055,Z2796,(R Z3985 u84 84)⟩⟩,⟨⟨⟨Z161,Z4123,Z161,Z161⟩,(R u91 Z1372 91),Z2332,(R u57 Z3106 57)⟩,⟨(R u91 (R u73 Z531 73) 91),(R u94 Z1646 94),Z2468,(R Z3313 u124 124)⟩,⟨Z765,(R u101 Z1892 101),(R (R Z2698 u84 84) u124 124),Z3757⟩,⟨(R (R Z1070 u69 69) u81 81),Z2126,Z2824,Z4006⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4142,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1470 u30 30) u157 157),Z2358,(R u121 Z3149 121)⟩,⟨Z591,Z1735,(R u57 Z2503 57),Z3373⟩,⟨Z802,(R u101 Z1934 101),Z2753,Z3901⟩,⟨(R u7 Z1137 7),Z2183,Z2859,Z4057⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4163,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u94 (R Z1550 u78 78) 94),Z2389,Z3226⟩,⟨(R u14 Z663 14),(R (R Z1813 u67 67) u97 97),Z2571,Z3505⟩,⟨Z876,Z2022,Z2773,Z3945⟩,⟨(R u71 Z1175 71),Z2250,Z2896,Z4075⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z4110,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1217,(R u101 Z2304 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u90 (R u73 Z469 73) 90),(R u91 Z1598 91),Z2437,Z3292⟩,⟨(R u71 Z742 71),Z1867,Z2639,Z3666⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2064,Z2802,(R Z3990 u84 84)⟩⟩,⟨⟨⟨Z185,Z4129,Z185,Z185⟩,(R (R u91 (R Z1389 u89 89) 91) u123 123),(R u14 Z2339 14),(R u57 Z3116 57)⟩,⟨Z547,(R u37 (R u1 Z1672 1) 37),Z2479,Z3318⟩,⟨(R u14 Z771 14),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u37 Z2710 37),Z3817⟩,⟨Z1089,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2833,Z4010⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4147,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u94 Z1475 94),Z2369,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z597,Z1752,(R u121 Z2519 121),Z3385⟩,⟨(R Z806 u78 78),(R u101 Z1939 101),Z2758,Z3918⟩,⟨(R u7 Z1146 7),(R (R Z2194 u44 44) u171 171),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4061⟩⟩,⟨⟨(R u71 Z366 71),Z1557,Z2401,(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),Z1819,Z2583,Z3546⟩,⟨(R Z889 u26 26),Z2029,Z2780,Z3950⟩,⟨Z1187,Z2256,Z2906,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4115,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1229 u84 84),(R u101 Z2313 101),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨Z493,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R Z2457 u44 44) u176 176),Z3299⟩,⟨(R u71 Z749 71),(R u37 Z1873 37),(R Z2645 u123 123),Z3690⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u121 Z2093 121),Z2807,(R Z3994 u84 84)⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4133,(R u14 Z261 14),(R u14 Z261 14)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2343,(R u57 Z3124 57)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1723,Z2485,Z3324⟩,⟨Z775,(R u37 Z1908 37),(R Z2722 u181 181),Z3823⟩,⟨(R (R Z1098 u30 30) u150 150),Z2158,Z2839,Z4015⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4152,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u94 (R u90 Z1527 90) 94),(R Z2379 u78 78),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u14 Z609 14),(R (R Z1762 u66 66) u97 97),Z2547,Z3424⟩,⟨(R u1 Z821 1),(R u37 (R u7 Z1971 7) 37),Z2765,Z3927⟩,⟨(R u71 Z1161 71),Z2207,Z2886,Z4067⟩⟩,⟨⟨(R u71 Z370 71),Z1569,Z2409,Z3239⟩,⟨(R u7 Z710 7),(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2591 u122 122),Z3611⟩,⟨Z918,Z2034,Z2786,Z3954⟩,⟨Z1194,Z2264,Z2910,Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z4103,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,Z1199,(R Z2275 u124 124),(R u57 Z2922 57)⟩,⟨(R u73 (R u65 Z431 65) 73),(R u91 Z1584 91),Z2418,Z3253⟩,⟨(R u7 Z720 7),Z1855,(R (R Z2615 u52 52) u179 179),Z3644⟩,⟨(R u91 Z961 91),Z2052,Z2793,(R Z3980 u84 84)⟩⟩,⟨⟨⟨Z158,Z4120,Z158,Z158⟩,(R u94 (R u90 Z1325 90) 94),Z2325,(R u57 Z3011 57)⟩,⟨(R u73 Z523 73),(R u94 Z1634 94),Z2463,Z3310⟩,⟨(R u14 Z761 14),(R u37 (R Z1888 u5 5) 37),Z2685,Z3753⟩,⟨Z1034,(R u121 (R u73 Z2109 73) 121),Z2815,Z4002⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z4139,(R (R (R Z298 u66 66) u69 69) u78 78),(R (R (R Z298 u66 66) u69 69) u78 78)⟩,Z1447,(R u14 Z2348 14),(R u121 Z3142 121)⟩,⟨Z584,Z1729,(R u57 Z2493 57),Z3353⟩,⟨Z791,(R Z1931 u166 166),(R u101 Z2740 101),Z3868⟩,⟨Z1125,(R Z2168 u122 122),Z2855,Z4054⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4158,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u94 (R u90 Z1537 90) 94),Z2385,(R u94 Z3204 94)⟩,⟨(R u14 Z656 14),Z1788,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3488⟩,⟨Z865,(R u101 (R u71 Z1999 71) 101),Z2770,(R Z3940 u84 84)⟩,⟨(R u71 Z1171 71),(R Z2220 u123 123),Z2891,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4107,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1205,(R u37 Z2284 37),(R u57 Z2926 57)⟩,⟨(R u14 Z453 14),Z1589,Z2432,(R Z3260 u123 123)⟩,⟨(R u71 Z736 71),Z1864,Z2627,Z3661⟩,⟨Z976,Z2056,Z2797,(R Z3987 u84 84)⟩⟩,⟨⟨⟨Z162,Z4124,Z162,Z162⟩,(R u91 Z1375 91),(R u14 Z2333 14),(R u57 Z3110 57)⟩,⟨(R u91 (R u73 Z535 73) 91),(R u94 Z1647 94),Z2470,(R Z3315 u124 124)⟩,⟨Z768,(R u101 Z1895 101),Z2700,Z3769⟩,⟨(R (R Z1072 u69 69) u81 81),Z2135,Z2829,Z4007⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4143,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1471 u30 30) u157 157),Z2361,(R u121 Z3150 121)⟩,⟨Z593,Z1737,(R u57 Z2506 57),Z3380⟩,⟨Z803,(R u101 Z1936 101),Z2754,Z3907⟩,⟨(R u7 Z1139 7),Z2188,Z2863,Z4058⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4164,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1553,Z2392,Z3231⟩,⟨(R u14 Z665 14),(R (R Z1814 u67 67) u97 97),Z2573,Z3506⟩,⟨Z877,Z2023,Z2776,Z3946⟩,⟨Z1182,Z2251,Z2898,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4112,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1223,(R u101 Z2307 101),(R u121 Z2939 121)⟩,⟨(R u73 Z470 73),Z1603,Z2439,Z3293⟩,⟨(R u71 Z745 71),Z1868,(R Z2641 u123 123),Z3668⟩,⟨(R (R Z993 u52 52) u148 148),(R u57 Z2067 57),Z2803,(R Z3991 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),Z4130,(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2340,(R u57 Z3117 57)⟩,⟨Z551,(R u37 (R u1 Z1677 1) 37),Z2482,Z3319⟩,⟨(R u14 Z772 14),Z1905,(R u37 Z2712 37),Z3820⟩,⟨Z1092,(R (R Z2142 u58 58) u170 170),Z2834,Z4011⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4148,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u94 Z1476 94),Z2372,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z598,Z1755,(R u121 Z2525 121),Z3386⟩,⟨(R Z807 u78 78),Z1957,Z2760,Z3921⟩,⟨(R u7 Z1148 7),(R (R Z2195 u44 44) u171 171),(R (R Z2882 u52 52) u184 184),Z4063⟩⟩,⟨⟨(R u71 Z367 71),Z1562,Z2404,(R (R Z3235 u64 64) u191 191)⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z1822,Z2586,Z3550⟩,⟨(R u90 Z908 90),Z2030,Z2781,Z3951⟩,⟨Z1189,Z2258,Z2907,Z4085⟩⟩⟩,⟨⟨⟨⟨Z141,Z4116,Z141,Z141⟩,(R Z1231 u84 84),(R u101 Z2316 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z500,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3300⟩,⟨(R u71 Z751 71),(R u37 Z1876 37),(R Z2646 u123 123),Z3691⟩,⟨Z1025,(R u121 Z2096 121),Z2808,(R Z3995 u84 84)⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4134,(R u14 Z264 14),(R u14 Z264 14)⟩,(R u91 (R u90 Z1421 90) 91),(R u14 Z2344 14),(R u121 Z3132 121)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1724,Z2486,Z3327⟩,⟨Z776,(R u37 Z1910 37),(R u101 Z2729 101),Z3824⟩,⟨(R (R Z1101 u30 30) u150 150),Z2161,Z2841,Z4016⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4153,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u94 Z1528 94),(R Z2380 u78 78),Z3187⟩,⟨(R (R Z625 u5 5) u9 9),(R (R Z1763 u66 66) u97 97),Z2551,Z3425⟩,⟨(R u1 Z823 1),(R u37 (R u7 Z1973 7) 37),Z2766,Z3929⟩,⟨(R u71 Z1163 71),Z2211,Z2887,Z4068⟩⟩,⟨⟨Z386,(R Z1578 u27 27),Z2411,Z3241⟩,⟨(R u7 Z713 7),(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2592 u122 122),Z3613⟩,⟨Z921,Z2035,Z2788,Z3955⟩,⟨Z1195,Z2267,Z2911,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z4104,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1200,Z2276,(R u57 Z2923 57)⟩,⟨(R (R u73 Z436 73) u89 89),(R u91 Z1585 91),Z2420,Z3257⟩,⟨(R u7 Z722 7),Z1858,(R (R Z2616 u52 52) u179 179),Z3645⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),Z2053,Z2794,(R Z3983 u84 84)⟩⟩,⟨⟨⟨Z159,Z4121,Z159,Z159⟩,(R u94 (R u90 Z1331 90) 94),Z2329,(R u57 Z3013 57)⟩,⟨(R u91 Z525 91),(R u94 Z1635 94),Z2465,(R Z3311 u124 124)⟩,⟨(R u14 Z762 14),(R u101 Z1889 101),(R (R Z2695 u84 84) u124 124),Z3754⟩,⟨Z1041,Z2117,Z2817,Z4003⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4140,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1468 u30 30) u157 157),(R u14 Z2349 14),(R u121 Z3143 121)⟩,⟨Z587,Z1732,(R u57 Z2497 57),Z3359⟩,⟨Z794,(R u101 Z1932 101),(R u101 Z2742 101),Z3895⟩,⟨Z1129,(R Z2169 u122 122),Z2856,Z4055⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4160,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u94 (R u90 Z1539 90) 94),Z2386,(R Z3205 u122 122)⟩,⟨(R u14 Z659 14),Z1791,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3500⟩,⟨Z868,(R u101 (R u71 Z2000 71) 101),Z2771,Z3941⟩,⟨(R u71 Z1172 71),(R Z2221 u123 123),Z2892,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4108,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1206,(R u37 Z2294 37),(R u57 Z2927 57)⟩,⟨Z455,(R u91 Z1592 91),Z2434,(R Z3262 u123 123)⟩,⟨(R u71 Z739 71),Z1865,Z2633,Z3663⟩,⟨Z982,Z2057,Z2798,(R Z3988 u84 84)⟩⟩,⟨⟨⟨Z163,Z4125,Z163,Z163⟩,(R u91 Z1384 91),Z2335,(R u57 Z3111 57)⟩,⟨(R u91 Z538 91),Z1657,Z2472,(R Z3316 u124 124)⟩,⟨(R u14 Z769 14),(R u101 Z1896 101),(R u37 Z2703 37),Z3811⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2830,Z4008⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4145,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1472 u30 30) u157 157),Z2366,Z3158⟩,⟨Z595,Z1749,Z2511,Z3382⟩,⟨Z804,(R u101 Z1937 101),Z2755,Z3909⟩,⟨(R u7 Z1143 7),(R (R Z2191 u44 44) u171 171),Z2875,Z4059⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4167,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1555,Z2394,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u14 Z667 14),(R (R Z1817 u67 67) u97 97),Z2574,Z3524⟩,⟨Z880,Z2025,Z2777,Z3948⟩,⟨Z1183,Z2253,Z2901,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4113,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1224,(R u101 Z2310 101),(R u121 Z2940 121)⟩,⟨(R u90 (R u73 Z476 73) 90),Z1606,Z2450,Z3294⟩,⟨(R u71 Z746 71),Z1869,(R Z2642 u123 123),Z3670⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R u57 Z2070 57),Z2804,(R Z3992 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),Z4131,(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2341,(R u57 Z3118 57)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u37 (R u1 Z1678 1) 37),Z2483,Z3321⟩,⟨(R u14 Z773 14),(R u37 Z1906 37),(R u37 Z2716 37),Z3821⟩,⟨Z1095,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2836,Z4012⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4149,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u94 Z1483 94),(R Z2377 u78 78),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z599,(R (R Z1760 u66 66) u97 97),(R (R Z2537 u81 81) u97 97),Z3388⟩,⟨(R Z810 u78 78),Z1958,Z2762,Z3923⟩,⟨(R u7 Z1149 7),Z2201,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4064⟩⟩,⟨⟨(R u71 Z368 71),Z1563,Z2406,(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),Z1831,(R Z2588 u122 122),Z3555⟩,⟨(R (R (R Z913 u66 66) u81 81) u84 84),Z2031,Z2783,Z3952⟩,⟨Z1191,Z2260,Z2908,Z4087⟩⟩⟩,⟨⟨⟨⟨Z155,Z4117,Z155,Z155⟩,(R Z1233 u84 84),(R u101 Z2317 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R (R Z514 u9 9) u27 27),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3304⟩,⟨Z754,(R u37 Z1879 37),Z2674,Z3692⟩,⟨Z1028,(R u121 (R u73 Z2100 73) 121),Z2810,(R Z3997 u84 84)⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4135,(R u14 Z267 14),(R u14 Z267 14)⟩,(R u91 (R u90 Z1423 90) 91),(R u14 Z2345 14),(R u121 Z3136 121)⟩,⟨Z579,Z1726,Z2487,Z3328⟩,⟨Z777,(R u37 Z1911 37),(R u101 Z2732 101),Z3825⟩,⟨(R (R Z1102 u30 30) u150 150),(R Z2164 u122 122),Z2843,Z4050⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4154,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u94 (R u90 Z1531 90) 94),(R Z2381 u78 78),(R u94 Z3188 94)⟩,⟨(R (R Z649 u69 69) u78 78),Z1765,Z2560,Z3427⟩,⟨(R u1 Z825 1),(R u37 (R u7 Z1974 7) 37),Z2767,Z3931⟩,⟨(R u71 Z1165 71),Z2214,Z2888,Z4069⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),(R Z1579 u27 27),Z2412,Z3246⟩,⟨(R u7 Z714 7),(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z2593 u122 122),Z3632⟩,⟨Z924,Z2048,Z2790,Z3956⟩,⟨Z1196,(R Z2270 u124 124),(R u57 Z2919 57),Z4095⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
