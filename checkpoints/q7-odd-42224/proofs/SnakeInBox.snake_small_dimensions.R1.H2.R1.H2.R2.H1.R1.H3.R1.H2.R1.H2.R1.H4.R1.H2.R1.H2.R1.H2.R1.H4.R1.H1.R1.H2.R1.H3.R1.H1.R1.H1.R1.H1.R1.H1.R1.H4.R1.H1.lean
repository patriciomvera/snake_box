import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1862843 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15302295652) (lf 286725) (lf 286725)) (lf 59926672416811) (lf 5839151123) (lf 140204243271870)) (node (node (lf 3288473609) (lf 17046683720) (lf 3288473609) (lf 3288473609)) (lf 12550824099) (lf 1827035) (lf 3522871)) (node (lf 10404368998033204142098) (lf 12685107357) (lf 13208364209916567371814) (lf 3539315)) (node (lf 24741763391523) (lf 46734143692805) (lf 17114718443) (lf 126454038577176))) (node (node (node (lf 2483200005) (lf 139650191573046) (lf 2483200005) (lf 2483200005)) (lf 7449485359) (lf 14564368581) (lf 3522821)) (node (node (lf 15944596496389) (lf 125358553464916) (lf 15944596496389) (lf 15944596496389)) (lf 9076653868811560468630) (lf 1008926177527169180) (lf 3547567)) (node (lf 6936696433977169445004) (lf 69823350956079) (lf 66527500754985) (lf 3539327)) (node (lf 125905424130181) (lf 8486466157489704943750) (lf 1007715) (lf 15033663516))) (node (node (node (lf 40133852209157) (lf 12885549120) (lf 40133852209157) (lf 40133852209157)) (lf 35737416622125) (lf 8191327264458147414166) (lf 3424537)) (node (node (lf 1237015) (lf 136354877866086) (lf 1237015) (lf 1237015)) (lf 12953395353) (lf 15101321425) (lf 3539285)) (node (lf 14966579351) (lf 105015911309471) (lf 1925227) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 1794243) (lf 16712130775) (lf 117659019165736))) (node (node (node (lf 647185) (lf 1835203) (lf 647185) (lf 647185)) (lf 11879653521) (lf 12691900403601495359512) (lf 3408169)) (node (lf 6715326495144419672198) (lf 105016045559979) (lf 1876069) (lf 3424613)) (node (lf 8265006124671624773784) (lf 11806492703664571285536) (lf 15906726117) (lf 85772107743256)) (node (lf 15637749927) (lf 778319) (lf 136905708339416) (lf 15033794604)))) (node (node (node (node (lf 1335429) (lf 102266795671606) (lf 1335429) (lf 1335429)) (lf 59926403915789) (lf 14430134419) (lf 70927023808577)) (node (node (lf 14027202705) (lf 14362992726) (lf 14027202705) (lf 14027202705)) (lf 12148170901) (lf 14967070875) (lf 3506491)) (node (lf 120409073868947) (lf 12685058221) (lf 128108608643271) (lf 3424633)) (node (lf 55528357437477) (lf 55531042021381) (lf 140203773485287) (lf 94568469331996))) (node (node (node (lf 73735) (lf 12482895930) (lf 73735) (lf 73735)) (lf 11879702699) (lf 48934106488855) (lf 3227913)) (node (node (lf 86321931657363) (lf 15034138710) (lf 86321931657363) (lf 86321931657363)) (lf 16711606453) (lf 69825364418591) (lf 3375433)) (node (lf 6375612447) (lf 69823216705591) (lf 57731139051561) (lf 10470088732)) (node (lf 6641602578041397330052) (lf 99135754527523827993837576) (lf 811059) (lf 139648446742556))) (node (node (node (lf 40134926016521) (lf 15033958464) (lf 40134926016521) (lf 40134926016521)) (lf 35737416605713) (lf 9076798001593970114710) (lf 3391773)) (node (lf 47830836387863) (lf 864791196094234776) (lf 6913040483) (lf 3490135)) (node (lf 18144022470681) (lf 140200551833775) (lf 7449960491) (lf 14228185172)) (node (lf 6715398561535624495238) (lf 5436448837) (lf 17114783927) (lf 136350717116456))) (node (node (node (lf 1187975) (lf 16643981379) (lf 1187975) (lf 1187975)) (lf 3959873587) (lf 136904298930391) (lf 3195179)) (node (lf 10330573015638421454868) (lf 855786745484361882) (lf 13134568224772871192612) (lf 3408231)) (node (lf 2617548835) (lf 565315) (lf 15906676909) (lf 100065759117336)) (node (lf 32438747504683) (lf 1827023) (lf 8255135803) (lf 139649520484396)))) (node (node (node (node (lf 1335443) (lf 12214460470) (lf 1335443) (lf 1335443)) (lf 130303739076749) (lf 46734814781461) (lf 3252619)) (node (node (lf 1812127763) (lf 15302516836) (lf 1812127763) (lf 1812127763)) (lf 846776247694688404) (lf 1794205) (lf 3244349)) (node (lf 18143888236565) (lf 1564735) (lf 9076843046387410583718) (lf 3539321)) (node (lf 95119098552483) (lf 1026932878448541828) (lf 16040960233) (lf 105563585773596))) (node (node (node (lf 1237127) (lf 15033909306) (lf 1237127) (lf 1237127)) (lf 12819226795) (lf 12617969311018801217558) (lf 3260687)) (node (node (lf 99516339658901) (lf 139652339056726) (lf 99516339658901) (lf 99516339658901)) (lf 16711606441) (lf 140202833862871) (lf 3539273)) (node (lf 6375858207) (lf 106115691405495) (lf 16712016103) (lf 11543830572)) (node (lf 8412526040113757855876) (lf 745551) (lf 2023635) (lf 102265856147496))) (node (node (node (lf 79791760605864921497911300) (lf 139650862661696) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 106114751783081) (lf 48934106603545) (lf 3178785)) (node (lf 84022336846697872777953286) (lf 34638576115739) (lf 6913024035) (lf 3162463)) (node (lf 35736342732825) (lf 1581121) (lf 15772442795) (lf 1835143)) (node (lf 22542605918217) (lf 1712333) (lf 2039929) (lf 102266124582956))) (node (node (node (lf 1302663) (lf 647240) (lf 1302663) (lf 1302663)) (lf 3959840787) (lf 136903762026649) (lf 3457325)) (node (lf 10805780631) (lf 33539064438813) (lf 1044961022799544484) (lf 3244399)) (node (lf 11476967587) (lf 1614019) (lf 15906676941) (lf 13087473688)) (node (lf 102816082665643) (lf 15101206733) (lf 69826438225983) (lf 1474627)))) (node (node (node (node (lf 1089541) (lf 15033876534) (lf 1089541) (lf 1089541)) (lf 8707709974640019669132) (lf 1531270608053633044) (lf 3416479)) (node (node (lf 7748434236364146507923) (lf 17046683727) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396146124410372118) (lf 1843357) (lf 3375425)) (node (lf 10478020867438799962132) (lf 69823350956091) (lf 66527500755045) (lf 3359103)) (node (lf 99517413531813) (lf 98531217785703672605851654) (lf 130857723297968) (lf 10469629980))) (node (node (node (lf 13745036271621) (lf 139650460008506) (lf 13745036271621) (lf 13745036271621)) (lf 16040583343) (lf 122610110881991) (lf 3227927)) (node (node (lf 99516339626117) (lf 17047486590) (lf 99516339626117) (lf 99516339626117)) (lf 16711688373) (lf 140202699579551) (lf 3375445)) (node (lf 10671579287) (lf 140200686117047) (lf 15638241449) (lf 12214919222)) (node (lf 30239724216359) (lf 1695949) (lf 1728691) (lf 11274879016))) (node (node (node (lf 95118293082253) (lf 14228676692) (lf 95118293082253) (lf 95118293082253)) (lf 12953460909) (lf 66526426865737) (lf 3227943)) (node (lf 118208171548823) (lf 94905178124558541550665770) (lf 15369789603) (lf 3342687)) (node (lf 123705863954585) (lf 11806492703664705601584) (lf 59930162339885) (lf 16643981319)) (node (lf 10920940888539839889416) (lf 1941709) (lf 206716307046488) (lf 11543314476))) (node (node (node (lf 927837191354318982) (lf 1835080) (lf 927837191354318982) (lf 927837191354318982)) (lf 12148170899) (lf 1117012018962530456) (lf 3408183)) (node (lf 1269787) (lf 103916399665325) (lf 57731273252903) (lf 3482023)) (node (lf 12013887651) (lf 1613893) (lf 69826438291503) (lf 116558433779736)) (node (lf 1053937981860438178) (lf 5839167571) (lf 14093889002892771967038) (lf 1695924))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15436513382) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 59926403964965) (lf 14430150867) (lf 140204243140798)) (node (node (lf 5435957257) (lf 14227767375) (lf 5435957257) (lf 5435957257)) (lf 12550824083) (lf 1794259) (lf 3359035)) (node (lf 102815008792731) (lf 12953559221) (lf 13208337187768711561254) (lf 3252619)) (node (lf 55528088969251) (lf 55530236715013) (lf 16040943791) (lf 136349643374616))) (node (node (node (lf 78582687194285503361908741) (lf 105565599039546) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7449468971) (lf 972894631594852500) (lf 3547567)) (node (node (lf 46731190542357) (lf 126458065109076) (lf 46731190542357) (lf 46731190542357)) (lf 12953510069) (lf 1826911) (lf 3211591)) (node (lf 2214846491) (lf 69823350956063) (lf 57731273269289) (lf 10200743943)) (node (lf 99517413499013) (lf 40136939708425) (lf 1007699) (lf 125354795368476))) (node (node (node (lf 40134925950981) (lf 13893107776) (lf 40134925950981) (lf 40134925950981)) (lf 35737416622121) (lf 9076798002144061571222) (lf 3490073)) (node (node (lf 30238247673875) (lf 139653412798566) (lf 30238247673875) (lf 30238247673875)) (lf 16711688361) (lf 15101272273) (lf 3359063)) (node (lf 14966841503) (lf 140200551866551) (lf 7449976939) (lf 1105992)) (node (lf 88859811120685952352403462) (lf 1925315) (lf 16712130743) (lf 15033761832))) (node (node (node (lf 647199) (lf 15301640259) (lf 647199) (lf 647199)) (lf 12953460881) (lf 123709622509781) (lf 3424553)) (node (lf 1253401) (lf 855787295844221098) (lf 13134568226422340206660) (lf 3457381)) (node (lf 8265006124671624773776) (lf 12953575613) (lf 15906726061) (lf 92369177608216)) (node (lf 11879653541) (lf 909391) (lf 8523833451) (lf 125355869110316)))) (node (node (node (node (lf 1597573) (lf 105565330604086) (lf 1597573) (lf 1597573)) (lf 90673421238059478307602444) (lf 14698569875) (lf 3162371)) (node (node (lf 7674638256168252833928) (lf 1835087) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103915996995749) (lf 15101288661) (lf 3522875)) (node (lf 981871590655615122) (lf 12685058205) (lf 9076870068535266394310) (lf 3449251)) (node (lf 55528088969221) (lf 125908377247941) (lf 140203773485231) (lf 12080873500))) (node (node (node (lf 188423) (lf 13893058618) (lf 188423) (lf 188423)) (lf 12819243183) (lf 52232641372183) (lf 3162383)) (node (node (lf 99516071190675) (lf 125358687682646) (lf 99516071190675) (lf 99516071190675)) (lf 12953510041) (lf 12913148743045081579550) (lf 3408201)) (node (lf 2080595991) (lf 69823216705583) (lf 66527500509225) (lf 11274616839)) (node (lf 8412526040113757855906) (lf 99135754527527676485877768) (lf 679987) (lf 94569274638376))) (node (node (node (lf 40134926082057) (lf 125357211287616) (lf 40134926082057) (lf 40134926082057)) (lf 35737416572945) (lf 1777753) (lf 3490077)) (node (lf 47832447000599) (lf 1116998272919437480) (lf 7181475939) (lf 3539287)) (node (lf 35736342749213) (lf 140200551833759) (lf 16040960235) (lf 14362001415)) (node (lf 8486285992611741450374) (lf 7315529805) (lf 16577781975) (lf 139649252048936))) (node (node (node (lf 1302673) (lf 16644595832) (lf 1302673) (lf 1302673)) (lf 3691405347) (lf 123709622509721) (lf 3309867)) (node (lf 10330573011789929414664) (lf 1548349) (lf 13134568226422339960868) (lf 3457383)) (node (lf 2886000675) (lf 581699) (lf 1941709) (lf 102264782405656)) (node (lf 32438613270563) (lf 1958095) (lf 1941693) (lf 12215287862)))) (node (node (node (node (lf 1597587) (lf 13893025846) (lf 1597587) (lf 1597587)) (lf 6936768500368374268044) (lf 1531272257522516036) (lf 3293443)) (node (node (lf 10134659219) (lf 15436734566) (lf 10134659219) (lf 10134659219)) (lf 1499191) (lf 15101239501) (lf 3309885)) (node (lf 18143888236557) (lf 35738356244535) (lf 9076870068535266164902) (lf 3187075)) (node (lf 99517145063587) (lf 1630279) (lf 16040927441) (lf 10469531676))) (node (node (node (lf 1368199) (lf 125356808634426) (lf 1368199) (lf 1368199)) (lf 16040452267) (lf 12617996333166656798742) (lf 3293455)) (node (node (lf 99516071190661) (lf 15302656100) (lf 99516071190661) (lf 99516071190661)) (lf 16711606425) (lf 123710025162911) (lf 3195211)) (node (lf 86441664369572614550798358) (lf 106115691405487) (lf 15638257833) (lf 1474567)) (node (lf 1368103) (lf 876623) (lf 2023603) (lf 105564391079976))) (node (node (node (lf 24740957921293) (lf 1597512) (lf 24740957921293) (lf 24740957921293)) (lf 11879702697) (lf 66526426882121) (lf 3522851)) (node (lf 84023517438318590189256710) (lf 34638576050203) (lf 7181459491) (lf 3244383)) (node (lf 35736342732817) (lf 70922862583869) (lf 1071986469458690218) (lf 15301640199)) (node (lf 26940786663433) (lf 15906513101) (lf 1693423836756508760) (lf 105564659515436))) (node (node (node (lf 1433735) (lf 1695816) (lf 1433735) (lf 1433735)) (lf 12282405043) (lf 136904298930329) (lf 3522861)) (node (lf 14563877015) (lf 35738221912093) (lf 1062975421309026468) (lf 3285391)) (node (lf 15235063971) (lf 1630403) (lf 15906676909) (lf 10201137176)) (node (lf 102815948431523) (lf 15101206673) (lf 14093889002893577404510) (lf 1597620)))) (node (node (node (node (lf 872488965) (lf 125356540198966) (lf 872488965) (lf 872488965)) (lf 1433647) (lf 1531272257522401300) (lf 3424517)) (node (node (lf 1220629) (lf 17047347326) (lf 1220629) (lf 1220629)) (lf 1396149973036613654) (lf 1745101) (lf 3408193)) (node (lf 10478020865789331144716) (lf 35738356211759) (lf 57731273498697) (lf 3383707)) (node (lf 125905692598437) (lf 98531217821735768159698950) (lf 130857723101360) (lf 13892812828))) (node (node (node (lf 22541129293829) (lf 12885450816) (lf 22541129293829) (lf 22541129293829)) (lf 8781505959783715651750) (lf 122609976631495) (lf 3277079)) (node (node (lf 117110136348821) (lf 126459138850916) (lf 117110136348821) (lf 117110136348821)) (lf 12148088985) (lf 8265145767599913156766) (lf 3391829)) (node (lf 12819095707) (lf 140200686117039) (lf 136904835899561) (lf 12483354682)) (node (lf 56628540153895) (lf 1925325) (lf 135255098540210) (lf 11274936360))) (node (node (node (lf 95118293049477) (lf 14362001475) (lf 95118293049477) (lf 95118293049477)) (lf 11879686289) (lf 48933972287513) (lf 3309863)) (node (lf 118209782161559) (lf 94905178124558541550665754) (lf 15772475619) (lf 3514795)) (node (lf 123705863905425) (lf 11806492703664705601568) (lf 15906726117) (lf 16644104312)) (node (lf 10920940892388331929608) (lf 1679501) (lf 1693423836756508760) (lf 13892943916))) (node (node (node (lf 1187857) (lf 15301640264) (lf 1187857) (lf 1187857)) (lf 12550856883) (lf 1117015867454554264) (lf 3424567)) (node (lf 32437673631771) (lf 12685107381) (lf 61029808365607) (lf 3359091)) (node (lf 15235113123) (lf 46734412161093) (lf 13503516619794991923246) (lf 117657945423896)) (node (lf 1053944579064430763) (lf 6107603027) (lf 14093884496544365527102) (lf 14228553812))))) (node (node (node (node (node (lf 1106053) (lf 16644472952) (lf 1106053) (lf 1106053)) (lf 26941055082509) (lf 14295916691) (lf 140203706269886)) (node (node (lf 3288604689) (lf 14228774996) (lf 3288604689) (lf 3288604689)) (lf 6863008549520194945170) (lf 1794203) (lf 3391803)) (node (lf 102814874558611) (lf 12953559213) (lf 13208364209916567142438) (lf 3375481)) (node (lf 55528357404707) (lf 55531042086981) (lf 17114718439) (lf 139648178307096))) (node (node (node (lf 13221666949) (lf 13087752250) (lf 13221666949) (lf 13221666949)) (lf 7449468967) (lf 1761367) (lf 3383707)) (node (node (lf 46730922074117) (lf 136353669906516) (lf 46730922074117) (lf 46730922074117)) (lf 12282405033) (lf 69825364451415) (lf 3227975)) (node (lf 2214846487) (lf 34638576148527) (lf 66527500738633) (lf 10201653272)) (node (lf 125906229502117) (lf 57729259970569) (lf 1007667) (lf 126454307012636))) (node (node (node (lf 22541666230281) (lf 116561118134336) (lf 22541666230281) (lf 22541666230281)) (lf 35737416605737) (lf 9076770979996205891734) (lf 3522841)) (node (node (lf 47830433718291) (lf 139654620758136) (lf 47830433718291) (lf 47830433718291)) (lf 16711688345) (lf 1013431976446263456) (lf 3408215)) (node (lf 8191210140627843104918) (lf 140200551866543) (lf 7315742763) (lf 1105999)) (node (lf 127005338443943) (lf 1925339) (lf 17114783975) (lf 125355600674856))) (node (node (node (lf 647215) (lf 15302418532) (lf 647215) (lf 647215)) (lf 7084346957107568115856) (lf 136903762043093) (lf 3457321)) (node (lf 18143619768341) (lf 855787295844221082) (lf 13134568226422340206628) (lf 3539301)) (node (lf 8265006124671490523280) (lf 106115691421873) (lf 1941733) (lf 94568200896536)) (node (lf 15637749925) (lf 1712335) (lf 8523833435) (lf 126455380754476)))) (node (node (node (node (lf 1204359) (lf 13087719478) (lf 1204359) (lf 1204359)) (lf 103915728511147) (lf 8043744303020015894674) (lf 3195139)) (node (node (lf 1204243) (lf 1835215) (lf 1204243) (lf 1204243)) (lf 12685058213) (lf 1843419) (lf 3178813)) (node (lf 981886983818403986) (lf 12684992669) (lf 9076870068535266394278) (lf 3473785)) (node (lf 55528357404677) (lf 125908377182341) (lf 140203773452463) (lf 100066027552796))) (node (node (node (lf 319495) (lf 116560715481146) (lf 319495) (lf 319495)) (lf 16040468655) (lf 12617996333166656897094) (lf 3211535)) (node (node (lf 99516339626131) (lf 126458199326806) (lf 99516339626131) (lf 99516339626131)) (lf 16711688375) (lf 12913288357382577569822) (lf 3457353)) (node (lf 4228112407) (lf 69823216705567) (lf 15638257893) (lf 11275395112)) (node (lf 8412490009117514285188) (lf 99135754527527676485861384) (lf 1666398938913718322) (lf 12080971816))) (node (node (node (lf 79790579942186610048679940) (lf 126456722931776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11215841098488869093392) (lf 48934106603593) (lf 3522845)) (node (lf 47832446984211) (lf 1116998272919339160) (lf 6778806307) (lf 3227993)) (node (lf 35736342749209) (lf 7084410014100092207262) (lf 15906726059) (lf 14362402902)) (node (lf 1384489) (lf 5167947789) (lf 16577781943) (lf 12081004588))) (node (node (node (lf 1433745) (lf 17046683715) (lf 1433745) (lf 1433745)) (lf 3691405331) (lf 136903762043033) (lf 3391789)) (node (lf 10330573015638421454856) (lf 35738222026797) (lf 1062977070778040516) (lf 3539303)) (node (lf 87650737709102135901454371) (lf 680003) (lf 1941677) (lf 105563317338136)) (node (lf 58827831877675) (lf 1712209) (lf 1933500) (lf 12483723322)))) (node (node (node (node (lf 1597603) (lf 116560447045686) (lf 1597603) (lf 1597603)) (lf 8707709976289488486564) (lf 1531272257522515988) (lf 3350935)) (node (node (lf 10403094675) (lf 16643981391) (lf 10403094675) (lf 10403094675)) (lf 1396149973036711974) (lf 1843413) (lf 3211583)) (node (lf 33537319477269) (lf 35738356244527) (lf 9076870067985174806694) (lf 3219847)) (node (lf 99517413499043) (lf 56630687899719) (lf 15638077617) (lf 13087506460))) (node (node (node (lf 1630343) (lf 126456320278586) (lf 1630343) (lf 1630343)) (lf 12819226791) (lf 12617996332616565440534) (lf 3326223)) (node (node (lf 117108257235077) (lf 15436873830) (lf 117108257235077) (lf 117108257235077)) (lf 12953493673) (lf 140202833862815) (lf 3244363)) (node (lf 10805829783) (lf 106115691405471) (lf 136904835915945) (lf 1474695)) (node (lf 25841275035683) (lf 876635) (lf 1859795) (lf 11274838056))) (node (node (node (lf 24740957888517) (lf 1597519) (lf 24740957888517) (lf 24740957888517)) (lf 12953460911) (lf 48934106505241) (lf 3309861)) (node (lf 84023517546408279781031942) (lf 67624193450011) (lf 15504023779) (lf 3277151)) (node (lf 35736342700049) (lf 70922862583841) (lf 1941613) (lf 15301927012)) (node (lf 26940786647049) (lf 1679557) (lf 206716776947816) (lf 11543273516))) (node (node (node (lf 1695903) (lf 14227767368) (lf 1695903) (lf 1695903)) (lf 12550840499) (lf 1117015867454570708) (lf 3178801)) (node (lf 14563877013) (lf 1423171021246398492) (lf 1062977070777794724) (lf 3309935)) (node (lf 11476983971) (lf 1728707) (lf 1957999) (lf 10201194520)) (node (lf 129205167038635) (lf 1008921229322190992) (lf 14093889002893577404478) (lf 1474632)))) (node (node (node (node (lf 2483101701) (lf 126456051843126) (lf 2483101701) (lf 2483101701)) (lf 3288719403) (lf 14564368595) (lf 3482023)) (node (node (lf 46730922074131) (lf 117661971955796) (lf 46730922074131) (lf 46730922074131)) (lf 12819292327) (lf 1745053) (lf 3440961)) (node (lf 10478020867438799912972) (lf 35738356211743) (lf 57731273498665) (lf 3408255)) (node (lf 99517145063557) (lf 963883583311200390) (lf 130857454665904) (lf 116558702215196))) (node (node (node (lf 40133315338245) (lf 13087801408) (lf 40133315338245) (lf 40133315338245)) (lf 1450033) (lf 118211661586583) (lf 3375385)) (node (node (lf 117110136283269) (lf 136354743648356) (lf 117110136283269) (lf 117110136283269)) (lf 16711590057) (lf 9371954918371161129118) (lf 3424597)) (node (lf 14966579355) (lf 140200686117023) (lf 16712016041) (lf 12885426183)) (node (lf 56628540137507) (lf 1794255) (lf 17114800375) (lf 13892911144))) (node (node (node (lf 112711552966797) (lf 14362894422) (lf 112711552966797) (lf 112711552966797)) (lf 106114751733905) (lf 66526426865689) (lf 3326247)) (node (lf 118209782145171) (lf 94905178124558541550600218) (lf 15504007331) (lf 3375461)) (node (lf 123708011454617) (lf 96718788228421268288176160) (lf 1941739) (lf 17046683655)) (node (lf 10920940892388331913224) (lf 663631) (lf 16712130793) (lf 116559775957036))) (node (node (node (lf 1140957193) (lf 15435874376) (lf 1140957193) (lf 1140957193)) (lf 12282388643) (lf 6376087635) (lf 3473719)) (node (lf 32437539397651) (lf 103916399599773) (lf 61029808136231) (lf 3391859)) (node (lf 8338730055520019054755) (lf 55530505183301) (lf 13503584176538449985582) (lf 15033630744)) (node (lf 1417261) (lf 5704933395) (lf 140203773386943) (lf 14362771542))))) (node (node (node (node (node (lf 1204357) (lf 17047126142) (lf 1204357) (lf 1204357)) (lf 59926672416805) (lf 14698602707) (lf 1148553160883421374)) (node (node (lf 11879587985) (lf 14362001487) (lf 11879587985) (lf 11879587985)) (lf 12685058227) (lf 14967070931) (lf 3440955)) (node (lf 120409073885339) (lf 103915996946589) (lf 13208364209366475784230) (lf 3408249)) (node (lf 24741763391493) (lf 46734412128261) (lf 17114718383) (lf 92369446043676))) (node (node (node (lf 13221798021) (lf 12482838586) (lf 13221798021) (lf 13221798021)) (lf 7449600047) (lf 52232775720983) (lf 3178761)) (node (node (lf 46731190509573) (lf 139652204838996) (lf 46731190509573) (lf 46731190509573)) (lf 12282405017) (lf 69825364451359) (lf 3342663)) (node (lf 4228128799) (lf 34638576148511) (lf 66527500738601) (lf 10469212167)) (node (lf 125906229436549) (lf 99135754527527676485877828) (lf 811091) (lf 136349911810076))) (node (node (node (lf 40133852274697) (lf 117660629778496) (lf 40133852274697) (lf 40133852274697)) (lf 26941055115281) (lf 9076798002144061472918) (lf 3244315)) (node (lf 30238650343447) (lf 16711491737) (lf 1859683) (lf 3473751)) (node (lf 1318945) (lf 140200551866527) (lf 7449960547) (lf 1695879)) (node (lf 127005875314855) (lf 1053962173398220994) (lf 17114783959) (lf 126455112319016))) (node (node (node (lf 9961593105864873607174) (lf 15436636262) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1466419) (lf 119311441764505) (lf 3522857)) (node (lf 18143619751945) (lf 846779546229620890) (lf 13134550210374361710628) (lf 3359079)) (node (lf 1335331) (lf 12953559217) (lf 15906676941) (lf 12080840728)) (node (lf 1400875) (lf 1695943) (lf 8523833403) (lf 136350985551916)))) (node (node (node (node (lf 1335431) (lf 12214403126) (lf 1335431) (lf 1335431)) (lf 103915460059301) (lf 1744981) (lf 3227907)) (node (node (lf 1543675923) (lf 15301640271) (lf 1543675923) (lf 1543675923)) (lf 12685058197) (lf 1794261) (lf 3195197)) (node (lf 1286173) (lf 7084401006900703232156) (lf 8781695141208057757862) (lf 3506553)) (node (lf 10773096719422698307588) (lf 954875284410613892) (lf 9372022478413690945710) (lf 102265050841116))) (node (node (node (lf 581639) (lf 117660227125306) (lf 581639) (lf 581639)) (lf 11745452199) (lf 12617996333166656897046) (lf 3244303)) (node (node (lf 117110136283283) (lf 136353804124246) (lf 117110136283283) (lf 117110136283283)) (lf 12282306713) (lf 140202833862875) (lf 3490121)) (node (lf 6375596055) (lf 96114251527134608856825886) (lf 136904835916005) (lf 11543085063)) (node (lf 8412526037914533249156) (lf 647245) (lf 2023651) (lf 100066832859176))) (node (node (node (lf 79791760533807327459983364) (lf 136352327729216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879702701) (lf 66526426882133) (lf 3490079)) (node (lf 47832447049751) (lf 1531963) (lf 7181492323) (lf 3490139)) (node (lf 18143888220177) (lf 9371810785588483047582) (lf 16040943787) (lf 1835015)) (node (lf 26940786663461) (lf 14027432133) (lf 16577650871) (lf 100067101294636))) (node (node (node (lf 1695889) (lf 17047249022) (lf 1695889) (lf 1695889)) (lf 3959840803) (lf 136904298930389) (lf 3440941)) (node (lf 10330573015638421438472) (lf 35738222026781) (lf 1062977070778040484) (lf 3211631)) (node (lf 11208532131) (lf 811075) (lf 15906480301) (lf 10201096216)) (node (lf 10994736874783114616866) (lf 1513254010252525584) (lf 2089087) (lf 12886376512)))) (node (node (node (node (lf 873787397950718084) (lf 117659958689846) (lf 873787397950718084) (lf 873787397950718084)) (lf 8707709976289488486540) (lf 12544182333624451366932) (lf 3391749)) (node (node (lf 10403111059) (lf 16644694136) (lf 10403111059) (lf 10403111059)) (lf 1396149973036711958) (lf 1843405) (lf 3350935)) (node (lf 85835946946058649289785356) (lf 35738356244511) (lf 1908841) (lf 3416479)) (node (lf 125906229436579) (lf 98530627489893313900199942) (lf 130857723298000) (lf 10469572636))) (node (node (node (lf 1122313) (lf 136351925076026) (lf 1122313) (lf 1122313)) (lf 16040452263) (lf 119311441748167) (lf 3211543)) (node (node (lf 117110136316053) (lf 16644833400) (lf 117110136316053) (lf 117110136316053)) (lf 12953493657) (lf 140202699612375) (lf 3178833)) (node (lf 12819112095) (lf 140200686117051) (lf 16712016101) (lf 12214255623)) (node (lf 30239321546787) (lf 12175328519692063703106) (lf 1859763) (lf 13087604776))) (node (node (node (lf 42334217805837) (lf 14227767363) (lf 42334217805837) (lf 42334217805837)) (lf 11879686313) (lf 66526426882073) (lf 3211559)) (node (lf 118207768879251) (lf 94902964506261946789871642) (lf 15772459235) (lf 3318163)) (node (lf 10625473221738958618640) (lf 11806208975238779502624) (lf 59930565189677) (lf 15436144742)) (node (lf 10920940892388331929636) (lf 15906480325) (lf 206716776947800) (lf 13087637548))) (node (node (node (lf 1695919) (lf 14362001480) (lf 1695919) (lf 1695919)) (lf 12148170915) (lf 1008925627905638552) (lf 3359031)) (node (lf 7969714099905612644488) (lf 12953559227) (lf 1892455) (lf 3342703)) (node (lf 15235080355) (lf 1859779) (lf 69826438324327) (lf 13892780056)) (node (lf 837765199746654370) (lf 1728595) (lf 14093889002893577273406) (lf 1474639)))) (node (node (node (node (lf 4630585349) (lf 136351656640566) (lf 4630585349) (lf 4630585349)) (lf 3288719399) (lf 14295916741) (lf 3514795)) (node (node (lf 46731190509587) (lf 15034122324) (lf 46731190509587) (lf 46731190509587)) (lf 12819292311) (lf 1679517) (lf 3522881)) (node (lf 10537361557) (lf 69823350956087) (lf 66527500755017) (lf 3441023)) (node (lf 125906229469349) (lf 1035941177349128326) (lf 129757943038128) (lf 117658213859356))) (node (node (node (lf 22541666164741) (lf 12885491776) (lf 22541666164741) (lf 22541666164741)) (lf 26941189365801) (lf 9076798002144061571270) (lf 3408153)) (node (node (lf 7822122132367603810436) (lf 139653278580836) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16711590041) (lf 15101321433) (lf 3473749)) (node (lf 12819095703) (lf 105015911309487) (lf 1117020816129425576) (lf 12886007872)) (node (lf 56628540203047) (lf 1925327) (lf 16712130791) (lf 116559507521576))) (node (node (node (lf 918828891648401540) (lf 1835075) (lf 918828891648401540) (lf 918828891648401540)) (lf 12953460905) (lf 66526426767385) (lf 3375401)) (node (lf 118209782210711) (lf 94905178124557991190806554) (lf 15772442787) (lf 3391845)) (node (lf 123708011454609) (lf 11806492703664705503264) (lf 15906726061) (lf 17046757502)) (node (lf 11879653543) (lf 647239) (lf 16712016089) (lf 117659287601196))) (node (node (node (lf 2214731785) (lf 16643981384) (lf 2214731785) (lf 2214731785)) (lf 12282388627) (lf 12765696389844703002650) (lf 3506487)) (node (lf 50031738724379) (lf 12685107373) (lf 13208364209916567371846) (lf 3424627)) (node (lf 1351717) (lf 55531042054213) (lf 16040943847) (lf 125354526933016)) (node (lf 26941055131685) (lf 6107619411) (lf 140204243271902) (lf 1835188))))))
set_option maxRecDepth 524288 in
private def p1862843 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26a61f583e50b39269e1fc8430934b030422149a389aa266a4d0c54f03f1267e0d084ee933b06440f982128c171c4c30580028c531c0c314490f921e104a4cdc5c50b0a142a4ccc5c509ba16ea4cbc3a7085a0cc4354426386ea17b42418262932b1b9c32f499384ea0be4148499191d610524c7c4c90a3a1b0c4bd84e491c30c4c134835711c226124c6c5a30829262e06380c311ad26261bf888092f30dfc4bc49878b5610524c2c0cb052d24be1ca85028c831c2c32046458e2203bc311c6230c8918b631680668ccb24bc332461d8c3a1992473c8e70bb1260e38285d893030fe42ec890f0829198e385866292ff0694148497d8a5a13ba35dc269062606ec4ac88fb03b5186635d861912291b7e177815106b51aee35d86df12e923ae47586ba92f7248c33049798992138a4bbc0db088925d627385a7082d25ce1bf891c92e30dfc20d496f86f2106a4b6c45b12d7012c077496988b2259e28f85d892cb061c0ee496385da0d62321c6db0c85232626b88c891b70d5c46d864092c3117c2ed495983760a52361c51d0376075a245c1bb0a460762198c71b0d8506c613d833105c906ae0d580090361098e1ec854d078d025604a84850215094e13187970a3e1e9429287a309aa14ac3c387a10a2e1e6c3ca872904a60fcc4ac844b08b2114c22f879d0f3e1d8420185cb091614340e2896092b31ca43ca879b04c6145c3d087970a3e1e9429287a309aa258c3d4852b0f0e257c3c8825f0aca16642bf88c884a7098c3cb851f0f4a14943d184d50a561e1c3d085170f361e5439489590f22094c4af87a912c716142e2850b073a12c42ff495f8c12175a129c79b0f2a1ca4225845908a6117c3ce879f0ec2100c2e5895f04c2094c4b0c07909660364221495f8b3a122e2bf848a92b3098c3cb85250f4614ac3c3851712b125562c0895492bb15fc2cb495b8aca1e8a4acc25f0aca167a4abc57f09b6142a4aac55d0b2d254e26b84ec816b02d421142638bb21e8413184950f39098e22c879684ab098c12a807885d3042c17449518b8e253e258879b0f2a17fc2c088c8929b132427241658e2a18320b0c16100d605924a5c08100fe0d7a4a4c5430a8e138a09ec13d091212f24a3c3f9085d020e1d48083074d25162f382d88d7b16942fb433f8e161af219ac329052d07c60f8833500f107c60f8833e8c9715542f6433f867e0b8a30fc61f0c95250e30c86bb082d0d161a2834700f1250625885c70c0524fe1948850927b07cc173493b86220b921a0c60511350cd6081834105c90cce19983348cdf12643be433d841619bc35e403d86760cf403c403b83e6085201cc03b007a00e43dc49398ada0c142f6493789aa13b249ac3091237065414846498e2e192248bc5bd0bc100e601e803912361dca12bc257122d24ce2e289318b0a1802497c61d0e1924b6189835692570c4c41843a18b7e17041d04929899214642734339867217243004335866a01e2371c6e30df21afa493c22b026e01e2492c25300f11936311864c8ce31be433848cd919a1b7a128c25100f1248e38b86de92431594277491f8ada17b248ec3f9082d246e01e89069233171c22149178ada167a336c7170cd91b8605786e08cdf1c2c33749158e0e1762489c5730bd919a638a86689223105c487c8cb0e0d216642c8016904b1d2444280788dc3101404c44e9841613a4337870b0dc11cee412873b002d24361fc841885831fbc16087ac92170adc15d87b292130afc15d87c8920f0aec3fa49058962240e2e385fe9203097c2ce48ff8b7e14bc2f048e38626238a47ec5650bd923ee46f865e91f3137c2dd46b3865217da33bc6770e3618f21dbc067076e18b438a86b291ef16fc29885e091eb14dc2f048f38806111234fc69f11e617da340c6230d011c6638d87188e131c2c38441398dce1c1204bc139012e0382479c6230e4119ee385867a91e306ec28048ef88ae21da476c403087d23ae38b863e8df71bec2d6405180ce014431587130c4d02ee05d82908d4f14042d482988c6b1a9c30ac0670c2a18d2474c569034a13ba249c56909dd122e2458493078d239e46f870491cb13240c481bb09ca140436e86e78e361b9a471c24503760d5c14a88e18d32237e38d867691bb1c2446dc70b0d39236608e811900aa03f407d88d78006019c30687150c591846001860f8c22183a46ac6f90dc52346311869e8c4b214c43986250b02232443c48cb8e2e1aea464c48d092e0f1a312c87310a617fc2d785bd0b8a21fc43e86250a2e1464290887b0f72159427784ed0b32165c0d083cf04c20e3c24a83f48c4b189443c48c780d601b41a646b581360a42312c87310a618942ae856b119519d600183b70c1e1c0c35a46258bfe16f443f85c9101e231c33a85c510fa171c43b8605062221cc42985ed09321254246849710ea0f1c22788c90bb20b843828827061e18941348677052a0a5c0dd80cb0f720aec3b948c78bfe171443e85c9101e171c43b85bd10fe1814188874310e60cf419d833700f2209c463826911a1234e18185ec91a3176438286250cee0a5414b81bb01961ee41608772918f112c46383f302be1312467c3f304c2167233ac56d0ce9233638b8706919712341e346758bda0c243fa424d80ce093431587130ce923262c085530b5e17fa1e1c3c3002d231e454845310f1) (ReplayFast.packedGroup 6 0xc9c14b4a1f894617da2b4c8850ad12876507876492c715944b14a1b848e077250cc56b11b1285e022814f01dd258e448856b002a002c4b14a158aca2002509c04502aa03ba00ec1d7003a076a508c7e1034a22ca507c31910b9283611085f4941713442814a0986060c2c3c84a07852209cc16643c98792106a502c30906161e22501c37506ee16ea349c0030d2528064fe86310daa120c25549ff829a04bc07449fd87f610520b2c3f907fa059406a432d8bce04bc19649fb824e04a42fb45f387c60f842f949f98f7a27e21c0c44b082e0fe41c049f98016005400986ce93ef07fc4a249f5839e139a0e1c659038527ce28b859e865b0cb42fb4569801615a236fc3190dbd27c60d980c10541236642188d893df21242348846939b116c4e646138016184a4f6c5bd0b8620824f5c3f10b3d037e06f844493d30c84191861a93cf248c35549e58dca139a4d9c56d1365278e2b8856111c527862aa89de91c71fe447149df831213924eec7ff1282201a4edc1510f41276640980150016004c38049d7866218f225ec8cb0835037e06f84bd087d27561bf84e68733186c352839893a306ec28e89d093a706ec4e8c4c90a052736294837f12e9216600588588e07002c38149b38fb615ac366c00b0d99258e00986d691df0ff420a48e3802a004c00586fc91b30054009800b0dfd21be0f582d890d711a447b48678a9219ae001866b03dd21963fe84690ffd1b3600980150d9921862da843e8d6b05fc35a485d848a258a42cc01500261cea309c01500261b6a2b4c0150ad10e063e084690f85010e05380550702010c0c386128fe706e442c4325864a1fca381c01500261c0a42cc1b7131521560db818103b118d61ef86350735214e2aa84e489e320f43c482ed0f1d0f5e29784d509e213bc1eb838e907b0bbc17987d0901b06240ee47f384d206e414a47d79166149c3e147b78f761ed446b421385fa0164109479590be222c3a788d68ee3185436c47578b12136c2a947559152115c3be474d8e9a23bc3b9474d88a6117c3bd47498efa117c43c47478882110c2e582328e8b135c2dd474185060a041e047178e2e0b92394c28105cd143e28785af0a251c5e08483c08ad3004c38941af842e084c2af8569002a002c0d741f185fa07c238ac26911c5005e3a880168e171c9438547038eb61c0a380c7390e011bfe39f86fe8dfb1cd437e47138e92216237cc74d0df11bae3ab86ea8db71ca436d46d78eaa1b5a368c75f0da11b3e39686ce8d9b1cc436646c98e861b221e3c747078d1a5e3a2869686e700d41b943a187ce0e821cec3e7073908ce1f3823287370f7c1cd439987be0e621cbc3df072d0e6e1b5839a87330dac1cc439786d60e5a1e3c741078d005600a83c68017002c1e3401380260f1a00bc861002d1c2e3b880168e0721ac00b4701901a005a37fc83d002d1bf63f980168df3217400b46eb90ce005a36dc795002d1b5e43280168da321bc00b46cf8f6e005a366c7d7002d1b2642980168d2f215400b43c18782005a1b9c373002d0dd61ba801686e30dc400b437786ee005a32ec6970cb9019e36b806680071b5c00146af8e061b3232cc7030cb118e638186388d4b1c0c352460d8e2a1832347c7150d1d188638986208d431c4c368416d8d4205b2011c6a10045199e35086668ce71a84339462f8e1618ba30bc70b0c2d18ae38b862a8c271c5c30946858e2e1a1223fc6db08fd04ce36d81328d5b1b6c36446538db61aba327c6f90dd518ce37c86ac8b5b1c042d6462f8dfe16b2315c6fd0b5911fe367847e82db194c0b641338c9e04ca033c63300cd188631580668c3718bc03340238c42008a30bc61b0045184e30b80228007184c00142f185e223624c5c02b131507c613d81f09303113c4c048e385da238a472c51d11c901460148050934311444e648c986ee23224a6c519129924d613b8934866b09a419a41c3805a070a068c02b01a1070601681c08afb0f8c2be457b87c615ea255c3e1095512b61f084ac809f00a4027404d805201321cdc02f07350e660178398872f00bc1cb43ef87ba0fba06ac02b01a9034e01580d28c0f0d0c30343a186e60e821c7c371071d0fd61f283f481c300c407041cb8066072a0e4c0330391163e4d9889e897b0fa425e440d86ea10321c8c371072112ee1f484ba873b0dcc1ce439f87d6163a119c373073d047e11989a0812b047c04a413d87d204f204bc031012d273e2648500939b0fe4065842e8c6318c403341658006059431b46078b92181a4e5c1e7128918363068002924f06ec0ec471b8aea1402386c70d11aa13aa345c6a10d151a0e38d8682810f021c49346fb895e180a323c52b0bb1096e38d86fa849f096c12780788c1f07cc17141018202000c307864693931c6438249c78902180a4e2c03100661d7c2e482a09387036c22049c184f607d417149bf87a20f642cd49bd8a4a17624ddc4a9094a0eda328c65100cd26e622c8878936f14943dc46518c561c4c32845b18b121802223c0d90966110622085b1088d1bce01b80f68c631bcc318442b8856140a4dac45d0ef926ce22788a89363121417249af87f2113c48785d68823169c20884e6935b035c221448387f210521a5c483090210fa12ec25d0a56147c3e3425d8f72148443e425184ba09421a4c349069601e24d5c3310e09)) (q (ReplayFast.packedGroup 6 0x25d2477c09d11dd0f4e2ce83d30b312bc62ad85810b352bbe2c08604945709dc5154aed80ce1bd24ebc9d709e52bae2ad84ee95d315341714ae7893220624d6c40913592a36318863b01a90cee45f831f10350ce62e2850f0a16137419c833b039119462648aa313bd055e328815694d319dc14b48ed8cc629a2406c6bd12b10e46294880c828306ec0258a8d15cd001e20188ed012605041c8800701c12b9e0dd804b0d02199c4ac829b0916076c135818b0496090c4c546b58d821b9420b86b509cd2b960fa855f0afe154a52dc9ed0bc105961b6816487430e8452d4109801a0422571c033006a143a564c3e707d6143a500c3e1140124c6014893086d30da456448d7805a235a062c02b018926ee1f089ba8a27171428940c986da03220b2c02b02c928c644c8a3081bf173c06f47b78e561eda549c44d1525296e01a8a5a92f3146c4bc49778b9e25da4bec4d512f903462df80d095c314c448b40ad84f202b256fc44f128d18d601786349567159455946cd8fb61b3242cc82b10b11c0e44b8702874300d41d04233806a08ca41bc827106d2b762d782310472154a38bc89b00161c5a56dc17503952b6618188fc93db16f44f64931808a00fc49845ad8d0216b256bc309123d1b8e1bf85ed0aaa1b8c4bc4ad585f6209a1cfc1a7073e13b2569ca890d552b460fa82e69587158c2f649ed900e16f42e088b10b7e230c4f682bd057e1f2c3c28881153706ec2918a9a8e2f226c00a80130da1042608482830022001c1e2871715860b9a53ec3310dce29f42184acf8ac217b21cec03507392b362dc843e9597131c0d98510925f146c264892e95930df41c18674958f10342dd4423887217fa1c8c42307aa0e42562c27505f60b92490c19f124101461c48050958708c40fc4ac187d60fa42ff4abf85f60c0c41b8319109d1e6e26d857f0a29184e3cd86129483257c18f8a40957b225c2b085710e052aee44b856b0aba1c0a11ac231046a05f2513c5c7144d240e1f483eb12052ae61e38013002a0dd41b986f90962171c224843f08d6038255bc4170b4e138a2c6c5a90b1a176219dc5c506752ad60eb86650bb1163646684e48677163419d86008a03088410f8500956714b449b4a458a5a2912558c57f09b61432555c82b09222aaa557c2eb11f92ab62ae85ec9557127c42c49a38a5a268a554c5850b8a17fc0a18600954f14842ea4aa592b206ec2d48500954723342ec4aa18146260254fc70512d12a7609c8504873f0e3c1dd839e91af06e40db88d69537032c22a8395153610c42d585a70532290c2814a9b8d961b1c340864f053216a42814a998b7a14c42894a97896210fc220840901c204fc301493194ae18b2289c5851262266c28984dd046a072254ac5ab08612a4e0658395134d2a460ed88fb05352a3e04e80a50c192a3618e831b0d02199c0ec81db0316060c125898b0c5a295c14c4a8b896211a422049e789c6279c1d34a899196104a4cbc37f132d29462518a508a6b0e5421840d18a6a144a047c08f01a12a0e2df85e0904f209c4184093888a10fc0a0809301c129de53b84ec8bc7178c5414a8787f210b2542c3a709fe1b9c3544a838bca0eda540c037075529fe060844094fb169c27f4a7b89b616ea53cc6e709fd0e7e29b84ed079e08b62cf8597045a0e7a53bc027071d074628d84c90d8a1b1c49186330c9e139c1d481d10a0529d614c867701d5209e41382b90fd929ce2978a4c94cf12643c7491d848a2952371c6e30825209e413882b092e12345334827904e125441648278bda29cc4198823123a1fb415e830906160afc15487b10fa21e3c3b58809031209140518531106a29d4361866112462734413491d906617b448e882691d723ac074491d949a20bc48e876b057e1fb248ec44d06fe29dc3c780a302a224743608623148e03a43d880cb0562202253bc30b0fd929d635f88d50a2e1324273837f104d29ce24a882d10562324207853714e313bc2768a6f804e275e1ea838e885f10bc4eb80e894db067c5314a6b87aa13d2534c69d06ad29962f6848d14c9299e2ae885894a329442ff4a65905615842b888588e8f0304251874694c714e44904a618b8211944764a5f846a08dc3004925845e2492307c2810c1d2976141810505c924960ba81f884c309844924a5b8bc214c41194a59837625642828a438c9e19f2200c5a50be90ffe2ab8a4281930ffc2008674818b032406288d694af09ac136860c94ab06244c7458b8b161802529c523072a0ea41d5837907da13b42cb84c714a315d427f4a4f8b7e14442858237039129362e084690bc1292e20b88eb01d529262d38412948f028c0a8896c923b114448e40ad860e02b4148448388a2120a522c4d511d1290e26589de948327242fb4123862e048c1ad46698cd21bbc2bd4a3f84de1334315427184e20ff43154a3d844a08840eb412382460b6a193c269018e0c9a51dc5810bfd28e6121832106b128de334862c92eb248c4658389031625d251ac26912b128ce19485f485bf0ca416f4a318eba21b41db4a2f8f420c1c3f04a2d88be21d205cc7a1015a02e400b4a2b84f21c02514c36d06d2104a431c88f10c61d4c1db4a27880e16ea4b2ca250c2200fc4b24a25830206dc0eb47f3852a1fcc14b49f193e203b2511c8dd12bd28860ee816903b527c64f881da864f) (q (ReplayFast.packedGroup 6 0x4c00a86f8911b004c0058015002d2226295852710f506a600581a887170e341c583c7002600541b848858026005400586ea90e7161448248618b0a14b44d1859707260fb41d54843892e1234381482b8a5221fa409c0150d911fe631a83a88fb7157450c47bd8692180c30084b90eef161c03c4741913e1ca624c879c8e1b22e4371c4990f51195648f87d88c1f04b407646078b0a14322b7c53714b50a7e2588941053e110229ac5850a1d115e1ce89a2885310a43dc851b0f8d10a6294851d10f9107e21084f509da05cc2db84d700260f1c0058a0287d724cc2c2829d0a1d001e2018007088908462da841f09e501be037821084a301bc128405980de01621f4c06f157109860378260801701bc005401380de004a00ac06f0029021e0378086869301bc1a4434580de0d1201ec06f0079093e037824e84c701bc131425580de09521f3c06f119101e6037807887cb291c44043bf893222e209ec13d08850ef622d88788773136c572437b8a6e29321a0c97b09cd0cce1bc8ab285fb0dec209418f86260d62001c0030caa063a0e4c395085901de202837480eb05d40e4406f80ee01bc3bb82bf0ff101be03b806f07ca0fac2cb853d0a621ef4449887300ea222454d872880eb01dc2ef85dd01c60f9c03a83e9087e1104204860f01c10b961fc81d1085907ce060843283c30c242f640958e12175203bc07700de0f941f5859680ef225c04a888d07ca01bc1f5859b047a145c1de83bf077201dc0f9889b0c12175438888d103c20b9442c41e1877a0efc1dc831906b20bbc24c861280ef0f9403783eb0b3608f41a883bd077e0ee440981e100ee18242ea871111a20d6417584990c260bcc48f87da80ef01bc03b807507d20fac44d8605069a0b962b785ec83c30fa41f581e084b3218428a423583760a6a04ac09510850866134893c812b02543fc417b85ee17b204ac8d300df15940bd806f012a22442b687db0312225c448888d0a2e155424a888510e6084e22c837f0e1a17620fdc0c1089107962e38a9682f701bc44b80950aca05ec44885270aaa0f941f5859d047a09643ed818903f6224c4a689230e0e17640f2888c83f722442938ac90366223455a81e5892a084a0bdc0950ada07343a0406f877a0efc4b180950aaa15b4037860f0a62224c3ed87f902f60ae4122884283c30c4418f834082f7204c52a87da80df1f6c0c481cd0aaa01dc03783e507d6167411e8265055a204c0bd898f112505ee1f3807707d616fc2858ac909ba072204ac56d0f7a02540f081df135102563ed82fd112605ec2aa83bd077e258c04a821903f6204c0f2833283f70a943fc41f38b922b020f2c5191056210c176807700ea0fa41f5829304d20c4c1a686051136179c30485d50e0a1c44383868311a2248c16c835903fe25320d8c15111c102562b787f904ea0b9c04a81e303ca26a204ac075012a0a420bdc555077a01dc1df83e507d615b44d9896303f607e4492801102f205c40bd823503621ef417e889308522404421856f03e6225c28c8609113622344828889092a22144c0809b05221fe20f9c3bd00ee01d40f982b10bde0d3c44682e50932042a214c3e907d614f444b842905ee0b8442186050c12226a214c53d112e21cc28b83eb0432210c304889b111a24144448453092a22141fc86e284330ad43fc41b187ce0fac0c481b111262b2428a85310a2e172c43988971112114c44685d90e0e248c275849506fe22120d8c1890ade06c442182450432225c46686e510e622344bc8495110908661f483eb0c12226c4c78607102506c628e84c903120f9c1de807507d2086444b894d0dba223446f86e70932042c17281b10622204c0dd86510536140c22580c10852110444442358aaa08d43de818908ae2b2444985350dca248c33387070e8226a411e8aa7112e0ab436188128e8301dc03783e507d609942ce453580ee01bc4a688970ff226a415c826488af1ef40c48555077e115c4498535112e21cc47d897904321fe44428843055224743a048fb83121b9433388cd10860ab4409848b00960b143bb48cd8cce062412286c30e53204c307c2a90ff115be17d87f88a6b1ef44a689230e0e2a9a22bc517031214c443988970baa1c1c49184eb06fe221424a888c846b08d444982fd8a662b2211ac07700ea08d428b853d10e6225c3fc82fb05220ad404a82a505760b942ea88130eee0c441a7870508be240c46f83311112261406582fc846b08d4199c897057a1fe211ac3e507d6240403b80750a32175438288df06621fe417d8291054a0aec4098777046a0b9449d834f120622244c280cb08ae21cc17ec5ab0a6908d603a809484330ae43fc421784da030c14c4213910a11644394211893e124400a41f393da0fac1f485ff113507c6234839c838723ec36141af8f7e228429388a480bb16a414a405985fa07cc02c856d00ba065410c4191838627a202cc2fd00b2183a083c8cd1251017614081f305fa0b8c173813b00b2003c0048107049e06440d7405983e6003c004810705fa0a0402e8059002a0ccc1a284df0e5204ec0f8834f046a08e41088552832307cc0078009020e0bf41408191133a084c02e801509be1ca411a813b00f106be10b856f035d11b6236839c95e70f642f6493d86520a523a0c48f09362762083c2fd020e1d0449e4975814a) (ReplayFast.packedGroup 6 0x1c5a024c04911ad070e0e1895889bb1374019480d91be2032490c99f071d226e5798afa8e8f135c44d44dd85761ffa23ac52512910fd629984d512410cce26b8aea828f0f8c1f085f881e70bcc1ad40338ffe0afc01987ff10922c3c40c88b70c1203cc45a81470fc212743d087f908ea1a1c3848a450fae17520a3c849116e182401987c3161e206418f849d0f42293c34e87091625048e2ae888c81e7212445b87c3161e20643a7885f1116038c1eb4033886e038c445885f0e9e2c3c40c87c3109222dc44f83d7116a03cc01987ff133a22cc3eb81231152212445b8609028d048e42488b70c121754383892311961c1446f87510b9626e443c837f024620c431d8acb098e1f840c484e6824718242f383350e8e2902019c0e31116217c3a78b0f10321f0c42488b7113e0f5c45a860907ee00cc04d899d0fae175438388cb13721052019c7ff0b72038c445885f0e9e2c3c40c87c3109222dc44f83d7116a1824079803311661f5c2ea87050e22234433381231152051e1fa89ae824716e418f84090246051c3f08309126a2b041484147848a06240a3835e82471c6446f80c1087a048a019c89f116e2124304897f0fc200cc19988a8806722dc42487c310320c7c01989b9144500ce42488b70c12293c50787a1006620c21ebc609063e148455387050e2210ac33383d682170b8c08582e68503137414085ba8163073c0584089811216624e7c1a30785272e247838a934b2b4c1d3489787f20ff4069413b8d72104a085c13b02151af62ae85688d3f1a7c48f87cc8d3f0c2c18687cc8b1b0e740b745438aba26ca141c283020a2b44009434f8376273a0cac1bb043101ae10f822108020a5201dc1950075017e1a78a2f00d6017c09044718b6602a21b4c18b1641096634f885c8163175438389230e0a1c642d285a904d609b42c685f509ce150c1b440a984ce16e44d28296806713542e5830b016202a413a863b0522065c0d3837306ea00cc54b41238b960a6c14b81b30b4a1af42fa84a30aea096206bc5b3159902a605480d681e72c3c22580f3024611c423388190f8621243d088b7115221e418f86090a56176c382842b109222dc304844b0bb61c44468831f149e1f8445a87050d0611d43fcc48f112d11d6424831f0ac6136c572857f1062154c13482ef1395048e21b87c301e6048c3d041d38496054c1af412388ea038c4248b0f10321d3c45b86090896227c2eb87050e22199c42f888b084a21e429583d7116a172c18f88d1149e1f843ff870f0ca61c1c49188cb0d06237c4ce88b306fe2b2c41882690bce0bbc10c83250246063c12581d30ff12b2e184841308360fdc04d8b24949f0914179835892f700ac016829a8a5f0bac5648a0481e71274079416f8b7e14bc0b740d78506035c4bd4a2f826e0d3a50fc25d1182148c43f40f381e610de15f87fe81eb2c0c3f040f3961e206407180f501e610dc165480d84d2179c10c8acb0c550cce45b8333135d10ae37388df03761484406823500ba10aa21bc4751116217c3a787c3109222dc304844b0bae1c143888667084a21e429583d7116a172c087831f143e0e4c21b8879109222dc44f8a2f133a22ca517c52b063e18242eb871111a228bc38786530e0e248c38288df0e9e222c1bf83a901062c9441885e7064a0cd410c8a4f14812c9613a863b0522131c0bf84e6943f172c08787c3109222dc30485d70e222344517870711961c1438c8a1f10f2227c47e88b3162f0dfc2094a2f85d62b245174a4f825e074c0ab835e8c7709d42dd43d78dce237c18f81bb12b2203411a8aa504d609b4097857901a618dc31d8b170c1905be26a8a4f0a2200240b783d68ae715cc48e4b23852a0a5c06688d696430e242734b1f8fc60dfc3ec480d91be1c644064b1d834e065c367497f861225fa58dc31f06322022083c96906fe041a58cc37f12512c5e318824b003909fe0dd827e92f710244bd48c9928e2c5a180c3010bda2ba44644b1788660e5443a4b1585fe1f32589c5d5162314ac43c417d83ce05f2587c2a70ffd28b651c8a1906b628b41b04b0d85de1fb2585c2450fa12ae64e485da8de70bcc55c414783ba051c37949438c5e1a1a374c6e906fe250a584c2ef0f152c1e0c9819d002d2b7e56f89ab0bad287e1fb85a3143e1122582c20109c92c0e186891e96030bfc48f4aff86022bf62f68af30aba2bee248888c95f3247c3f041d186fe074256dc22f15b52bde1ac835b0496055a03fc07f02ad2bd62b588e2959309141ac4ac18346005a55cc24506c128de51b81ee952f13542968510945b092c4f44a198296054c30d49a9801a001400b439987be0e624cecab307aa037213fc245156904f60d98ab481bb2acc2b2838f004e25f205ec56512f9026613f840901ba04f404c40af815e02f4501497b820a0262026c3a901060132492c00b002a249249ec49713b10fd61bf8878871b15941fa40b5871a02d2285c5ff0872142a49dc4b70bfd124e17081f687eb14b455985970b320f54044c08907e9066e0cd8492924b004c38546d78016004c00a86d6923b0bfc2f643e980160fa2482c4970e05240e2cb80890b31240618885750946181247dc45d145914561ce85148a6b14cc29a48e18b12136c28a48cd89321e32464c491093e1c0a44dc56109e5225e24d888c912712344ec48918016)))) (q (q (ReplayFast.packedGroup 6 0x1f622a2c245031229540e1855504d22b542f642718a4615141bf827112fe0bac48f866e8a8b0afc400436d8bda2bcc2ae848d0dad09c629181bb063e0dfc264897f0cde15b448e88270bce09a410c86790cfa1a14491862b04e2193c16c897909ce0da41b689d3069e088c2a28183005e19aa337c2bf0f990e7e15982bf0fd50d7600185ef081e1d9c1ae85370aca0dec15483e70b1a0e7c277435d80061d9c4c3876b0cde1d8456b876505e6091454b87730eea1dbc3bf852906fe0d743b4818912fe1e042df88f70a6207c4234877b07f209a4406835702a6052c4ae855509d61b7437288df0ce62c8c02a820a92bb125c24684c312ba2492406c699101a1a6a4c3c2fb0bda2bcc2ae848d124925fe264824503120d0436145638ac6252e246861291d312643b047f38bda2bcc2b0848d0c260bcc366477194e616322e9c4990f1512a624688e282af2a6c3fe41298252055a1aec2a905661d9a17ec2d902d60702173c04b03b5008e02a818d0082008c4f2420386fe1324342892304060b62166ca4909c5080e4bc820309cd0a0e29c856507ce13b207ac2f302a603d2135c5e7106e0bec0d1c5ed091a2aea0ccc5af0aa503d6124835c81e711ac4e140e788b2174a06ac3f9089a072205cc19f01530f9c531409d87f226ec22682fc8133067c58e4059899214744ef402187f2113c20a401f86121f42001c7ff00b21f0c0018609057a22da001c0030bde0d443ff84dd0efa0c2c02c87c3003e0c243f0805f0d3a1c2415e88b7136a175a00fc31905f620c2001c0590f8617bc1a8840f0ffe1374001802101ea0af445b89b50c12175c38287110d06234400f82a510622064176826913ee063a00fc3510bde13743be80030042103c3ff80f502fe01643e182bd116e18244da85d70e22234402f810f0e0e232c382871911be1d3c13a8291054a026c40c801f029a05544c68a41013a17d202fc7a113b603ca010c0590f8603543ff400380b21f0c2f78351081e1ffc26e877d10be1d3c3f08199017222dc4da86090bae1c14388870711be1c6446886231196035402f82a50132206407388310bce09a419a8219064e17d42fb8985018605a411288a9000602a40108155140102e63ff8059057a1f0a02cc3510bde13743be87ff00b202e418487e1048a0bac18587a113b60d5c34e8641033b291c43c410582aa18b205cc19d15f2062408240598ffe0c6441882fb033a05fc2f783510ffe0c644188275063e2064191832109ba1df415488b7136a18242eb87110e0e188c46580590fc2061c0c082910136284c477879480b30d442f784dd0ffe0c7c40c831910620aa43be819d01320aa40bf81cd0f42016405c8a06833b17bc1a8840f01e900ae0158a8c82cf012c29581dc81eb2b043ff805f01ea059c15e87c30146054456b87e105e609141ab869d0c8228ba07ac05f0ffe059c15e80f482cf0c7c154881881eb1f0c3ff87a10616017c56080f5048a0aa440c8aff11fa20c445982ed04d2070c45a88f702ce05540a6828308961d3c42f888b10f214a41c8865f033a237c192862c82cf0d5c34e86630506059a0cec65f0cc2237c4ba87f282cf077443c8529020b23f4459405f8ffe2b0426e88b70c1226d44af871111a2017c18582fb0f421b7c418405f95821ffc04c805e81ab0c7c1528818813322dc30484dd136a257c38888d102a2188c05180e901de1c1c46587050e32237c3a7888b11de10544c684830b560fec04c87c3054a206418f80c714820a544a585f5095608943b8409982a203a450b8099064627a431c831f01a902661af85f7048627fc3b884aa80bf22dc56084dd136a257c38388cb0e0a1c6446f86090e9e1ffc04c81a310320c7c166801f02aa053402f898d0bea17dc04eca01044a261c14a405f814a027407282970536169413585f5044a1e5200fc819063e07f43d0895f0e0e232c388862311a218243a7885f11160d7c1ad824104920bb4418849f00be026c05c80ef01d2059c063898b1402007c52085a3082d017e13a8291160e06740828a5d05ce08c402f41a3854a22dc26e89b512be1c4433387c3048a068c141c04b10f1068e3e188b71622077204cc8b7158213744da895f0e0e232c388862311a21c1438c88df0c121d3c3ff87e10132206418f80e71062179c1348327066a08642fa85f7130a089445482cd033202a40aa80e5140102a625188b7136a1d3c0548291013603bc4a58a00815316cc23d80a881cf09d414140998fc21ffc139828310620c643ff87e104e60a0c41885e7054a1f0c3d088b7158213744da895f0e0e232c388866711a21c1438c86090e9e17d42fb809906be05540a68491093e223407385170fae135c47440e783ba28f40738a00813322dc4da895f0e0a1c6430485e70bee0a943e1870711961c44311874f0496090c04c809b13fe280204cc7e10bce0a943e18273116e26d4148893512fe28440d187d7002e25d4046809911520fe42548a3f0f2902662e7847b01310a0e3d0875100b2127c05c84910522223414189ce95a32b9c3c64acd923e1eaa3f9ca570fe52836506824c959709141c84ac189ba1df254bc311063e0c643b4876b04f60bec56285ed15e612145748924948b127c24888d8945f25b443c4a2395e6288a07ac0f50f4108562b181f50429288e4d884a089bb137445c499f8aba) (ReplayFast.packedGroup 6 0x1f0a0aac1a1063e1fac3d688010fee1ccc3fe87fb0ffe170c13d815503da200a1c4c49506bb06843fd424b863e0aa40f9c2fb06b90556190832306220e5422a804b0a5207cc31e865f0d520ea41d5837d070e092c0aa89f0870f188435b83ee83e70c441ca84c906621b9c49784ff036617c40f982a0870709dc00b433f90f222a440c8a9b11690bf606588df06622a544c241ed88de23da003c4650b82001a06fc4650806298424080de83c7092c0f1404983da0124402419186420642138c245049628da024c2fd00920d442f78270809307b402487fa867b11cc26e42fd8efa068424a877883db17bc1a8804903da22943c18271892a1372135c4c90b5a25620f6c2bf02271de424a877c81a72b5c3ee40bd95ae1d9204fc51f0a3221ea016c02f005a140a02acaa70e0e248c29084c906d21c4433388d1031209143798b1903ba054c02740498f7a000c0d088050f0609ac0d182eb06160bec18487a7106e151c4608909054e0a3440f80bd009100e6134894505b607a40f581ed01fa03ec07f803906ae054c50c8113076e1964308855905fa063410586710cf900e6134894503d607a434c869d11be0bf432b865b0c1a019c0538055031a0e2401c8616809309a40d087e7048a22544348759117a012434386890d061a1433d833f0c3e1a6438e833504320c941ab814b02a6286403386390dea225c31784cb0af617ec06980fd013e09c41c140d3912e235c06980a70712109c20b404983421f9c45e818904d2091444a88690eb2251416d81e903d607b407e80fb01fe0ed42d3804902a628640888113076e18441c38559067a1062024c7e7048a225443483570d321a6c34e88df0cc6086443f8391008601221dac26905b603ec07e894503d6068445e8189048a2254434875909d20d5c0a983b489d309a443487590d321a6c46f825b066a225c31b84e90c19151e0d08783000624241538547103d18b644b825a8a8f068c17d883704d20c243f3830b0f4e0bac135889510d21d644ac87150cf21a144a282db03d207ac07e8a190c2213a6021887e876b251416d81e903d607b407e80ff022618b430683b7070e156427440f58cba1a6407a835b06b2052c120861500ce1b6437b865b076a1c84340868b05f90ed62fa85f70af60ed42a48547095625141fc89428cbb09a446f86830e3208644a285f5044a152417e857b0cba1bda3dec31f034220143c182a7103d0246095809100551abe1528b1a8bc729a403f440191be1c64200898488ff002c00a8a0288c304944fd85a5052d0e161778b0d0ed60aec3d842fd84d2179c17e82188707052c50c86af0706178c1db83fb08fd0e0e1c286150db20e0c1db438587f612944fe841906fe11821c1c4ab070a2432094c2bb0fd502860a387270f1e179c2fb835b06b2021409440238142008a109c5250425080e28d8202828314a40a040238706008a285c5cb0a15194628e8650890b15cc242434f8b921ef217fc51d069d06c617781b0842b0bfc10a4399805e0e6201dc2f90075111e23584469027073450f47f9892a1fe23f9c5c712751b762de86008b6317142d8422f8b8a23820f8c1f1074101d611780748a7709cc51543a385f62c52047c6390c52113c2ea87110cce1c1419880a7013e023c30889af134e28841d1804e84e3015c08d41e382a60d82074ca57052d01fe0a880a301d100a6014807e812b025438f41a18006103c13886dd0a7602a42b2828303420e3c1f881e30b3d066e1f3819a86db0bec1b646dd8dba09c415e88008dbb000c13886dd058e14f41588a4d057a1d9c3f587fd0196174c3dbc45b02a2028c47589728dbb0af43fa4655858e0af43b34105829a0412214c44d12e509c6001840f073e09c21c0c309122509c613887ad0caa038c13887c50006103c05f87b9104e12643c38381055223dc3d787c708522b5c17787ab099209a405181510632179c1bf802304061a6c33c8357064e086419a8249048206f406187b6870309c400184990f0e19543dc87c508d21f041bf845b02a2028c1c086c10c4603a406582a90f5d19561388763057e1eb2186c7d9061a1952138c003081e0e7c13845638ae21b32242c2eb09321fca138c27101c6000c20784850fea02fc41383190ac60bac17686548ac7103c07180bf104e1b742b184990f2d158e32a80e3017e209c2b182a9101d2036009800b1025158e0a882450e2a06c42b146dd86160c243cb87d902a209141ab869911be0aa44078269036225642b1c87710d621f2242c003090a2004001837f08b61264406878a890b038c20780bf104e121417784990db9121620780e3017e209c18c895d11b609a418c837f090a26ec24c89b50ac61e224dac529009626d24ddc52900960c2c50289b5848a25fc1c887a50cbe23dc46f8469130a1e7a4aec95d11b70db418583090f461f8c0a88a47048a236a4aec95d05522b424aec37f08b620360518a47097a18fa05fc2fb04ea126448f85ed15e612342ae8013001600540d680bf05211dbe00986c88dbb0bac2788563892e158c2f64485863e05440518a470c7a18fc32088df1196248c34e8219139a073c1ab435d86222c6c13a8ac505c617b457984850a9a2762138c003081e0d74138839f8a6e15941f38a7084e3000c23988f704e20afc4014271873e0c7c13887f510f61514315c6550612)) (q (ReplayFast.packedGroup 6 0x1824527869d0e120c32026c33f009a073c02a81f3016201ac15d85d280d712643c3404d80aa073c05881f3067e013417582f3070a2b3415d87cd092e123447187f500721824292845906fe175438381151196248c11e841308360854208404d825201540e780b100721824026806b0baa14941b5406b8e0a1c4446f871911a201aa026c12900aa073c05881f303a6013448340f5807218242f3826901e9013601c86090a4a11641bf85d5022a1c1438887070e1e237c38c88d11196248c329897b028e01320e9c7b90e561eec01c86090a4a11641bf85d5022a1c44383870f11a2232c4918653009b0d6c1c4804c80d700e4304814712f60d641ad8153029601ac126412980aa073c05881f302521eba058c039067e182429385d50e0a1c4438388df0e3223443338923016223344bd81d305e207fc0fa85f50bf216942d085e50bce0a5c14a8369036e0bd409786910d1a184435080cd095507d619f80b103ea07fe24c879283eb00e430485270baa1c1438c833f11be1c44468866701622334178836b0072149c30485d50e0a237c38886670e3223440e982f104da1b9c0a3897b03ea1c3c3298707124611641bf81ff12920cb2136c97b03720c941218a3d052a007417a818304da1a4a196c57b0de21bbc37b86a50d1e0e6c17a8083066a0cb430a42f1807218240a38527031209140eb835f03ba06e42308028816300e430485270baa1c1438c81470e22234437388df149e0bc44bd81f50072182429385d50e0a237c4bd80b10e222344527836b8c561fd2178c7cf15ae1faa0ffc0390c120e220fac03907ae0dac4e841d392f600e4304814714720d6c2308af6816300e430485270baa1c4446881d30e0e248c38288df08b20dfc08a8243016216942d089f5052902c629385d50e0a1c640a387071246237c2fa85f7129215ec37b8615025e129c14b80b1053507ce19f876903e623a419f8767007218240fa870712461c4446887050d06261c56b876b107a1d942f382690cba2514264851906b207fc58241f380720cfc30485270baa1c444688767130e2b5c50e876a839f07cc0e782f0861b22242ea42f1854e20020e7c1f30072015419f8609039e0bc2157c30d0f2d073e0e782a7055e1eb2026c14b02a60dfc22c8525040e090450c86350c520e9c0268387014e0f220e7c1cf07570a9c2e943a98bda2bcc0eac55d1295073e153871111a200e43048a4f0f9a1ccc3828719028e1c3c329870712461b9c3fa845906fe04540e7880303aa2c3424b83b909510756121837f0072116430481d30a4e0d6c516814b0d4a0e241cd83a707520e1c0ea83cb04250e261bf89ae839f07342e884f70a7e073a08ac70711961c44468835906be045420d435d892e12342f6891f0aba1b320e7c23d0992149c4bc8b190aaa073c38d859885e30bc42ea41f3867e1dfc0f9876683eb1754292877283e700e4304898715ae1dac3b281f50baa1c444688a0f03e5081e4bc8207163107d629381f3854a1d8a0c8c00d000a1c2a02ac055063e20543bc82a70ff5015618f80550fd62c6c18f81f280ab0c641ae82a70fda0d74153880106ba0a9c19f85d304f60c4419f805505d60bcc17187cd03ea125c2544055867e00e418882f10fee1ccc3fa837f055e1eb402a87cd0746125c4e084a880ab00e430485d50e2223440f18a2d0c5200e430485d50e0e248c3888667063e0624122805509ce075c266819086bb0c6419f876b130e1d9a19fc5ef06a21374001877885e3149c29282af0f71092e153876a837f29e438241bd852a0a5c0df81bd131508560bf82148407024408c40df834622da054c5450fc100e606f8039100901261418a6f015100e606f88b701be068c06f887f00920bac55f830906161f9c3d381510496125406f804910fe2afc17d883706121f9c18587a702a222f42f382eb112a1d6443488a508b60dfc05180390482092420d86b90d821a0c32682f104de21ba01cc0a306fe116c0a881a90bce0d5c34c869b0d3a1a0c4658641082e01fc07785ab00820b6c10182d901f600e40f581648353012c0d4424b81721f2412283570d3a190452381a1892a229206fc0df0ffe12541ae80df857a037c0d085c10496119447a424b81be06841bd841883530bb40d441a18092037c1258837071210740d083ab0ff60cfc47b842115650cfe2b28537067e170c47a87f90842254a20ec3ab11fa0aa4184830b11521e843f08819048a06c21d5c495073d0e263e181a1092a1efa125c15504960d720aac2fb11f9037e06f804902aa0e2441b439187561efa1c4c3910ffe0e441c443b58d3e1e2a1c8c391076a0e4420e87c3009612744ed88b30f420bbc0d4842795ae1f8220ec49507210fbe3cf878d15361e921c8c3ef072210660d0889e87df068443a439183421efc450804b15ae1f7417681a902a21ca20d4c24511da0e420aac1550352092e24a87fe8353055417d81738bda15743fc415586ba068444f80e3017d037e18f815506a201240718319106e092c16480df04960d742e1827b0a6e23d42b285730936123c210841d09ea13b43a281730351037e18f80df02ab0fbc0d0815487df1254158881882ab0ac440a40df81c6055412585ef06a20d742328403092a17042f082c904f6037c2dd8509046505560d0815510ea0ed624a887882ab092c0aa43ab892a) (q (ReplayFast.packedGroup 6 0xc440ff848d01960c4c24c845107f20c4424b820303c621642518aee84070bec07980a3132201fa0ffc78d0146125c24681d583aa18144ec84c103e7260428b895483c7114418980cb13421e3c365862300fd07562c0893c834709d456282fb05c61224579854f03370f1c0ff40ed884a0c4420780ed03360304139806b138a172422883f90552081c30187a70946078a0cdc2730b920a8415289330c06297c0bbc1cb002205dc2dd8487081903b6188840f033603b42d985bd103e0c4c41b82fb0602068c51140ed83aa07cc4ed845107f20c4449986030946251c21786cb0146188c340878d0f4e1e643c987a501da0c6c18e82bd0f0e06ec498829883e70c441858933093e18042f684910aea16042aa8abb12c626cc00589d90026005415e86eb11ca1b3a0eac31108a20fe43018499094607540f1c151014610ba0eac78d062620dc17d80f2833701ac18880cb103e03944f686dd1266180c2c0881d0946206422886fb101e2764025810501a905360bb8011158d01ee188814d062601ec22e819b0ffa205c15488ae8337250440c81e30ffd01ee0a68313062201ec40b85c90c02160445486fb092e224203dc14d062225043ff8311128201ec4ed830b033501ee1888313062a07cc0ea827300d627144a082a512660d3c44587c3033622d403d830b0a421e842ec80a30e22188c326820300fd081e24f8601138e16040ffc01308fd066e4a085c7033507d64b4887883e725040ea81e3855222da0eac9411031073e3fe89410ffd04b613a82fb15e617b4171854d02590536188814d0ffa20bc17d827515e617b44d8855d11210536188814d10621ffc18881ce83a712f438341cf8b8e0bec0cdc6030c022bcc25b8581111905364a087fd105e0bec57985ed0aba04b62468890825304c409440c5876e134c0624129824e04b4217409d910e027208ac0cb085d04161ca86c703a218cc327881b0ace03d629b8a5281d311a40f240e5857a1eba06dc6030c0212d43bb40b187de1e5a052c1a70521027642d874b076d023e45782bd0f8101ae001806b0ba6036c035c0b100d600e4304845d0bae1c1446f86af011e25ec1528736811f027401c860908ba175c38888d1016201ac07a86af06b21c1438c81cd06b602140a681150482051c38388cb0d06237c082808f01ca28a40528a8f01d204a41528808825309bc0f58944822b051c502891f0fa21cbc2f38a0c81eb02c4035809d0072182422e85d70e2223440a886af06b502c607a80b10ba6000a07ac0b101b7027401c860908ba175c38388cb0e22193431188d102a2028c03f835b06c203bc18f83210102034c3fb802101210146040820700a1034e05181188163000c17d80b101e5023e4c68a010bed01ae04e80390c1211742eb871111a2000c069806b15ae174c01c860908ba175c38888d10dbe1fb2035c0db00d600e43048a67141e023a06dc0390c12054436f836116161ec2069c00301a6036c2e940f38bda2bcc24c81d481b72c0406987ad0072182422e85d70e22054404e88d106c209143e640d38006103c07180bf85f623f405f40b1813a00e4304845d0bae1c4432688d102a2028c1ad8311158a03e408c409d80060bac04e82f306b902761758003013a0ea2050c55d0c25027624c8002811f12643c4401f80aa00e419f86090aca0f9c06d801f0baa145c47e828d09dd007e19f805501b60e04069808f0aca0f9c05880a1009200e430487050e221c1c38c88d11196051c51c81e306b2293c11e862b01ea14b4119801f0bce17d42fb84a30e5e1f543f283d70aee1f3c079809d0fbd007e00f8a6481eb27ac05e40db81a600e405080b100aa159419f808f009218243fa87f70e661fc43f684590bce175c38287110e0e1c6446888cb0bea17dc51c81e306b215d4251823d0b3214b4119880307ae15dc3f580f3013a1ff2069c08f06322c6c12587ec811f0cfc02a848d0aca02c40e680a1021e012401c86090ba226742f6881304660bec2ea871111a2078c1d187f70e661fc44018245149e28b41eb831106461fac13d808f0ffa11ac06d85cf12ee111c150840915b60ba2047c08f130102f653b84ee8163028408780490072015419f860906a2159424680b1017a1eec39587b50f621ee418c85e708b2175c38287110e0e1c6446888cb0bee17d41ac835b094615d4110823d010a052c2cd8599049a0fc429689f904661f1c2a081150f5e03cc04e87c0817b159405c853903360c3c2f640b18aca17b424b82fb0f5a15941f380b0814302f402a8039067e18242b280d3055e11642eb87050e221c644688a3909321e2448e80a106321e3a069c0bd009200e419f8609048a03d4129871111a20d6418f83ab0f1902f602a833f0aca0f9c24c8787092e02c614185391241012602a8aaf0072182406980490ec602c438888d106b21d9c12280bc80930154024833e81a72a5c3b340b18baa14ac3b94055809a015407a879c80ab01343bc80550f7e0aec3fd40558072013445080550c12149c2ea87fb0e22234452780d2809b013405887a301eb126419f40b1809a02c43f18ad7100102c60268801009a0cfc02a8039039e206c05882f3111e1d4c1b6883301ea04544b4887a822b09a42f382f300721824382871111be1c64468835906b609040a58a190c720cd410c85f509f618b2058c03900aa) (ReplayFast.packedGroup 6 0x103c087817700a6028c1a880e30b8e17fc2c3819d00f604fc1a682fb0ffd067620783f7080e105425088cb07a21c1c2cf85170bb105de2fe8481137e1282094c88b014605442aa856d0aca1f844598651048214642ec87110e0e188c465892300fe03bc55b80c700a104563a88351021e038c0b080a302a2103c04580d39152032c103408b8b8e180430189c70b0e12e4250807907a20f6c2cf808b0a2e00dc32285d881a3010445b407b88f62462020c0b10082125c03d845d02a2006c06883f3034612342e4819b04e6238a068c4970b9203440698a3b01bf12341e340d3892e12bc1e384c1034503462e480d0812310542d5898d02a2006c38280910e2101ee24680b10082037c45780a302a2006c55d890501a616041f9859b047a0d5c03d869a81bf172409440918d06024410e82d88083037c0bb8351092e06740208817022a207449985c50b0a2aa42ff834d095e08c40e289d8822b02c4051880f0a3e2602020c0b102a2125c22e80a306a2010449985c50b0a2aa42ff834d095e08c408a81c58aba1d5a020c45d0162006c0208269106a20bc065807f0c7a190c46f82fd0e1e0a6c27c85d8834716042ae89550b36145c11e85d911ba0d5a0cec0b10146067440b848d0e72125c4ec81d5068a0fcc0f9419d892e117405880a302a206742e285850bfe12bc0d18115822a0fe444841a3926615742f682e10ead067624b845d0082068c17d85ed0aba12340ce41a38ffa032c10a419d8b56224447180cb0405045625184af022a2242020c45d0162028c0a8801b0bc6032c443885b115a010443b417786a204de4a084b10b8e17fc11c8a3b10e6125c09b834d027e08cc22485b9080e066a09bc4970b8e12c451d8941084a0d1c24683e8808311744b487050e22237c311804081bf02c400d881f01be04dc40288af05f61144065883704d2178a09bc5c7025312c451d8842823b06ec2d585a712b2290c2834041808203ba058c0b10ffe174c058c0b10f4202c41858afc823315744b140db826e0d32058c49901b61e9c24c82a9057a1e1c0f880e301d202c206dc11909321e5c2e4849904a61c3c329870711961c14198845d02520fe415287870a56012c58b895b0f46218408e87a501b628ea094c94f0f3d046624c878d023225443cf411d892e252a08cc49904a61c1446f845d00360fe40658985040609a43c741058a620faa07ac469053d036e25180d481a717243ad80d18692036a062c8f70a621614211850e808f07c454c853d0b0a2b8c49980d1119e07141a28aa9069901060238041037902c60e681f1153202c2047c1cd03e22a6440e8395094612bc54386c7020a0744319864f13b2206c2ad80f480fb23dc29885850846144a037c9591486274202bc5d1057a023c3e181f101d1014e22e88b68037006c1758176803701ac037880700de01ac08c817705f60c2441c87e9062a014c1fc8451014604a40a8806b00de21b444c875d09061ae436086230c9a01fc07780d3023a0b5407f82d1003601f402b80c504b505de035806f025b17b4579810311710466037806b0f5201ac03783be81a70544069405380d601bc403806f00d6014c45c40918146188c04880ee80a704b4037806b05522314037806b09321ea4051812d08ba014c08c83090fd20a943e58565117e149c0c489890c3104665798103891a267a029c45d00de01ac24c87a901460c44081883905de054418b8315025a17b41848497091a1fa438b854100a6046407740538c7e1924465811d13fa015c0298a3082331174051829300de01ac44c80910d821c4420d85d9074a2202048c0a302a2188c326807f0232047403e8090825b01ac03788b900d601bc410831310720c44403810384ea0bec57985ed091a2ba438b40ed87aa15c449b407b9196120a037c31100f6040c037819d16121fb409685b304f603b43f5412d80de01ec0ce878b0146040c228806b06a60bac188812d100a175c0bb8706833b01bc24c87fe80df01bc081414d854a06743e1412d93da072a081c311039e01ec188812d029a040c13a8273034620c2081c07b02060c4417585c90395040e0a6807b0206068e17783130f19040e188807b025a20c403d8311025a05342078102829b0c4403d812d029a0c4c0d182731031068e035831103c620620a6c31100f604b40a685c711510536188807b025a20c41888275034504b64a08499025a1e7c177882e80f701ec03787ff00f601bc0a687eb0b920c4437d86010b02125c471414d80f601bc065814d0b7a20143ff821588a212643c580a3040f01fc31f8177919600820a6c07b00de0c44076c7ff0196114430184a313421b2c311807f0ba501be076806f040e172422883f9084a0c44207814d13b6180c30084a31266161c0bb80c1085e028c3d0417784e60a841528176839718044e3811e829b0c442e4845107f2103c30184a3029a2b7c4a38355066210bc38280a304a505362e4827306221bec300842501820a841528237029a24cc0e5411f95e6047c2f6420780de09cc188806b03c727142e4820683470c2c3008af30bda124408fc54b033501be212831103c6068c2d98819062601bc207883102070bec511406f861617b42b6806f0aba2aaa037c491061617b456282e315d2040c03784bb023e18120d1c3110c0618040d181ff925620620f1c49901da))))) (q (q (q (ReplayFast.packedGroup 6 0x21f20b0c8b5092a05844618497091a068444283090bd6135c2c080970aa6047c0fb860504521304578416182fa2134451801b155e05820e5c2790dc1068e2f386b28343125c2468acf110901ee31883990daa01ea0bec30302f906762d7860282fb22d40bbc497091a2ab4442414d854605320b0c01f11450536426812b1146006c15387808283006c15f8780827319a40f7412b892a22d2049c51f072a024a08ac52500a6213a079c5310b0a0ce2037c39500dd025e004819713ad02162ac820b079a13aa02dc5e71465014e0a687b30fde0afc154876d101620fc0428053108a001c4238a9b109a07b442440539092021442587ef055205343d982bf0eda20fc22d804b1016014c0f88097109a05dc0dd8a9b0bba177c42381e510a202b40bf812b01e6016c411879104d20ca40518a750bce09ac06083f7088902b6264837f0a520d0424540978fde07c415482bf0eda20fc042884b0b7e14c44ab8a4d108e05040518160810b1fbc154814d0f6614dc0428177109a04543b88848811716f42f78537011615ba02dc307027202b414886ff0b72016c04b844482ef02143f782bf05521db4405883f153627ba0b0ca450f2104d629182e6810b02144248a4d0bc2211c2e1880b026a053615e87ee80a720fc0298848800f001c23283a08127032c19882fd14fa2404219405380a6021615f87ee80a71fbc14787ef03e21db424a884508b6014c425837f01361cf4420814d108e170423482a9149a0af447b880b0126145c14487b3109a0fdc0dd804b0992105c52586b50d721afc06386230cce1b9c31988d512da076c1d684e3010a14041e58386829b125442280531096026c154814080a7014c24a884482830afc3b6880b08b60dfc1fc80cb1496012c15e87b2827309dc48d41358f661db447b883f15362132095c17f132603ca094c2690d161a0414a82d9036605f2093c747144e13cc2b8847e824300e4453801b0f0901de14581a7032e01dc3a2411f85c208c40fb411788be26f208ac46f1091043e19582d9044617d2082c5c50c0d040e232839c81eb14cc4cd40f390961f4c0c487b281d30c4c51a40e5834e065c1ba40e18eaa22da069c3950a3e140a068c1270c1d02fe2298047125d02e61f18aed0af902c61348313130902a62f7856e812f025c0708135024102460e3853480fb01ac03e408f8bde27b417d8275092a072c24783470976047c2ff407d80360e42035c07d057a01aa045c49b0aca123c20f406b803601aa03fc6cb0d8e1a0432782990b52141a03ec8b70036068203dc431086611f4256406b8ff61ffc23780578a7a245a00dc06b00ae006c175891f00361f8417987a080d7006c17585ed091a0bac2a182f301e5015e00d82eb09322bf2010c407096e110a00dc02100d6201c03580210036015c3e588b9093201ec3d4830902a21fa412283570d3a19041f2407b892e040c2f64057804201ac02b88b909321ea405180b9117e117444085250bb21c1c465897080af008403588c5004201ac02b82a9100d015e010806b100e01ac01088b900d60084410840f11020af43e580571162032c54d88c30ee222fc3db86e280af01ac440804b08b607c4436875f11321d7400d8469149a0dec47b8517117e230c1bf8141037625fc35886e50dda1fa41d6897905fe0fb42aa85750b3608f41278a91096629fa023c1390bb1010608288f7018a161421c829d0c09008602087ff00420aa40208057008e008420780e308ee23da02bc04700d600844f680518a6223dc062858500fa077c3f9850b07a616dc26d819a808f011c01082bd00820144035840f01c611dc2b7807a80a30d440718051059201440108233008202c402b807b95ae22d400d8819116602a43e1405780d60ef44f680a3021e103c29b88fd0aca0a3406984f509de1b041ea85b50c46128403f84b703f5014601082bd008f1ffc020c0210082114422d804703e203d443b404780420104228845b01c607c40748876808301440238041004202c415880570fea028c3d68a470c7e232c214880080af0084029c40f073d01460238041004207c407a87fc808f00841548041804202c42078351026e125c02080470aca14dc1f380bc808f1ff43f580cb0fea1edc400404186a2011c0358137092e27b42e8840f01c60af405f883700820144072880f0096023c51d889280a3006c13480cb0bc5010607180570036205c456887704d2291c33b8958804302c402080210d3a1904028814d0ffd014602080530162008434e864100fe03443a88709025220642c28aa9019617644548517071a1fcc3eb82610b320f4c09140218162010402980d102a2043c00d840f06ae08f403d85c900420144499407b803602c40a88357047a0104087840f00f624cc2e280518b0a05dc2ff40218162028c08a80b10146054400d8357111622d401085550ada15943f088b30ca2090428c85d90e221c1c311864d1196248c03f80ef129a2adc10280510256045a010c88b047a172414980b106a2043c0718161014605440458343106207d438388cb00420242045c751081e022c4e388a9094226041e889f2825302c402080d100a6028c03d81158d361a744658709116a176428b85210a321ffc3e188b3033e034e2b2896f09e901ee058804101a2014c051815100360d5c11e88b5103204a42f6811501a6) (ReplayFast.packedGroup 6 0xa4c29383510ffe1d3c42f888b09ba07ec13581d104b6231c1a685ff043608c40e2806706161e840428297018202242ec844b007600dc0ee865f0cc2198c341866d12461a7403d408985da062412287050e221c1c34188d10ce6248c03d408585da0624122867911be19b434289230d3201ee04283ff06ae052c0a983b70bd203fc16d406781ca226c5798481094100ee1858163051e03da000c7ff05760c8c424877d0036227c3ff80011166067c01d40018efa1ffc1528819000222a406585d101c20c8c424801b113e1d3c44580671172039417d8309061620c40ff87e10f42276c05881b1039619fc12482410a32149435681d103f601ec2ff80fb094604ca033c0cb0c120c7c4af870511be0bf4200829b072615d40d984fd03de078a000c7ff054a206410082fb10620c8c424828d05d602ec3d0877d0036227c0e68001025622cc01dc53906661fe2000c7ff054a206410082fb106209a418487e1064621240ff82eb0efa02ec09189db0036227c01d8403039a1d3c44588b90112171c3a488b30b76131c14383570492090418387050e0e237c4918327052a019c32d8301062e0064000818d002e03e40e04317852e030c42f888b0f2a06f40c2885306350a1e34e8709060d08063be83231092006c072889e8327182418f835b0d3a1c2418b41238ffe0c8c424801b113e0a1c072c5ed15e6123c09140bb8646212402fc77d0036127444f403b864621243be801b113e1ffc13b819300760c2c05d403b8ffe0cac4598277064621243be801b113e100c152881913b60c9441882010b7603942e385191172182418f85d50e22234402f835f0fc208f42b6803a864b1e843ff832b11660c8c424801b113e0734177812b064a22e2195c4d914d90c963ff82770806171c2dd820189be1fe20e5c77d0ba222a407088e7016103e613485190bb21c14388870711be1a0c4688923052e0d5c4a680c10402072c07c82d6825718242f386df0d321a7409587090a321752191c2b50ffd0c8607a8878863b06841018552829f07bc12f855d04061662077c0ef01d6053c4c540899172159429c849b0ff225542c08088863707ec18a43178e92257a18ac1d103de050a186c5170a3207ec0a1c6010bfe1664481814304aa08ac171834c854307441504307822e21e2180c52510f1039620181f30b75001600280e480ef001403b4127800a049a057c005015d0946002825084c3001413042f5800a0dc2178c00506ed0ba600283c085cf00141ba4087800a021a171c005069109560028344807b001401e424f800a093a125c00504a901e6002807881eb114c4b340738312084a038c45d0bb101a61cb8a0a806b148413f4031800a1c0429d85c91405003e37e800506a2003c38585ef09ba0ddc1b883c107861fe43898055003e138408c84f3090a069424c84f0801f0d44007400d800a0034385400f800a1bfc006c01b0e260f0c3fc4005801a0014007801701ea003c002800d006211bc23980730e1500c603880f5001e0014006803105721bf2018c005001e003436786c9001e003400280690dfe00e436880310df203d401a824a81eb01a43ad404d81ea0132079c0f300990416082804c818b031402641c5838a0132048c091009903b6076804c80830104026405180a2013216ac95700990a06140804c85a3267402642c987ea0132163c4f710250ac62c6804c82df05bc02640dd81ba0132157ca7b00990a861c6804c853f16c4026422f845e013214ec45700990a2e28a804c85131e6c026422d89ee08b2141c513009909ee49b804c84df2ac4026426d92fa0132135c93300990976559804c84b72aa4026424d95320132125cae1009908de541804c8467268c02642238eae0132110c8f70099087627b825c842b2664026420b93360132103c8ff009908162c4804c840715fc02641c7838e01320fdc5c5009907ce2e5804c83e316fc02641ef8a6601320f6c4f70a7d07962e6804c83c7143c02641df8a1a01320eac511009907462c2804c8343136c026419189aa01320bec4f704650586296804c829b14c40264073801e00340028713003605f439f407180d2003c002800d00e201cc37f80390ebd01ce034875b001e001400681cd00e21bfc03e82c70e4901c603482c30eb500d6034875b02c22a6c39282bf0e6900c6034875b006a00c45454069829a0014006800f00d20584149807300e205f437f86090da216042ae873515ae17b417d834d03ee0664300417d829a15744698734829b003c002800d002e12340d040df88ba024c54f40698e6a01a4039807101be064441240df81be0534181873e829b037c00d872502c205f42eb871111a2003c002800d06160c2417d86db0e621cec1898a4f05761cb206fc14d0bda2bcc06f4081956a02040ec41cf8096249a0bec00f000a00340c8871308b21d0a06fc55d01bd05860be800f000a003437f81610e71068624b83c682fb05f439a4191801e0014006817682fb0a8c39c401f8036007a0b0c07300e201a40b08191003620940bbc495002d05861538734829b003c4d4414188b2191a026c04d100504de1828ac282570ca432e404d916a013417d8176809b04ac0be884d009a23040a088a2809b05f4426814d116a1254451801b02c222ec02688c3026e22b422783f903421764292887c83431c1c465841306fe)) (q (ReplayFast.packedGroup 6 0x256013861a811f009c4c5408586520aac3f5407f91ce065203dc8d900260054005800e80cf1d9400d87d280c717640948710806f051c3024027806e2104013806b00c615742f682eb014a2264032c5c7024e28ea031c105039d00de3fb8303155a076a013c037004e058444c4027804e221c3fb83e107c60f7c01b889505520ae415f881110821dd4065807d003606ec441807f011e10d44148313023900de43880270a3e221c229803700c31c1407a403787c20cc437380370391009e1d983b1075e0194031806110e21fdc013889903f6074402085ff112a019c22981270139019e013889903f607442ff812710e21fdc013889900822254443829d111e149403383e107be0f7403d4041857a07ec020814d05520e74141405f80d60b42013c8710fee0f7c1ee802702c21494042802710e2058429287f707c20f8c02f830305f621044148319012a17e202fc871004e058405787f707c609cc13a88111052017c4e4805a815f009c43881610a4a039c3fb82910baa1c1438783310e32194c2f985a30bce20a4057845f08b21dd405b8882815f009c43881610a4a1fdc1d983b1075e0194031806107c20f7c1ee83a7085a0dfc04e888303e6100c14080ae82c305843fb40e78fee039c0b0c89500720ae442040e7804e21c43fb83df07ba149407380858c12210418180850bb21c3c32983a706fe05cc44140e790e2009c292817f0baa14943fb87050e0e1c6449185f30b42179c27288290aaa023617d85ec80bf14940738066804f21c43fb83b307620ebc032806300c2218c0c88027011a1eec0b081ff0a56069c0cb82e9081609e42dd805f03e907fe1d9806100ca0ebc1d880630176218a0b0c03903fe2102046c2c90fed009e1d9806100ca0ebc1d8806310c61fdc0fa83b300c201941d783b100c6218c0b0839d03e61fdc12e80bb004e065c007808d04f2102415741ff95b21fda0facad91081017e30481f303ca221c40884531572017a0b0c1910fee1594536825d02c2023416a8203063a079403a81e2811b0f5404641db95e6073e058808c821f049c2ff409388aa024a028c5e7021d010602080508397090c13841c38a46073a05fc51b017d0706035874080031314000415b82b600020afc15f000105660ac800082bb057400041b188c600020c9c46b0001059e261800082c70fcc0004153898200020a5c4b30001051e25a8000826712bc000412789620002091c3f10001041624b80008207126400040f9897e0002072c47300010386234800081a711bc00040b587b229aa058c48d0001029600f8882811b0054009800b0d2d021622c806680f70fe44cb406780ce000203bc941000101ae24a8000806f169c01b403b807626ac07a4067892a220a02fc609063e051a027c45f12cd00ee22981c8806f0f7c1f184fe8067040c2f040178d06237c134829505b206cc0f3823a800b25940ed80450c35000e0b081910209000600088b70006212401c88b9000a005c3be801b0116227a00bc001086e22da002c001116e1ffc00282bf0ef9001600088b7000621243ff8ad70fc222cc00d889f01ca0bec1548001116e209c001884900721ffc15f877d093a276c45c806b0f8607fc01d4003800222dc15c87fe8003000c42487ff000a00043f040058606247a000c0010f86001444f87ff0006212456c88b30fae21e44dc85d90e0e232c491837f0312292427340058ffe000c424830301c9000e3ff8427000a22e4001889f00020d44019877d0c121f0c24e807b0d3a1c2443c852b12c100163ff8005002e0bec0724017800a00dc45980170b921ffc13980e50aca1fe403b82110e89005e00b877d1062001401b88b300021f0c40c82a1010a1c5200bc00501ca00dc45980050ffe20c400087c306161e8402782a1002e22a4153881903fe09a44ac88df0e0a0c8200bc7ff08ce100c05a8383002d013e00287ff006e22cc0008279080a005c454804f032207ec2dd404f811a038c41882ed0f8609143a7885f0a420a9c40c81ff04d206ec38a86bb12b2052c0a986790cfa1a1430e864f144a007430587950c4e07a4027803585b2168406940178b8e1d143fc400580021f0c44f80b110320384002883103fe09a44ac88df0e0a07d2002c0b1103200043e180e10a42227c00d877d006e22cc3ff827505f603e400284d709b2017c00b80ab052205fc01a844b0b8e019c4d6405f81660292002c5c70ffe0bec13a863b07ee10240028291024e026c1bc805e81f31ffc17d827500021f0c07085210162206444f88a90b1e00d40bf829101362602070c037054222ca05dc56504d902c644f801b161e1df202fc9b91222176201bc7ff006e206402f82a70ef9017e01b88190162017c3d082f30b9200043e182450036276c44f80bb06ae0c4430085810ff102ee00087c303121a74331816710f1017e3ff82a700bd02c600087c30a4e0d4445c860900661754001877d0e22227c468849d00f71e844ed86f2806f0d4403d87a105e600dc45c84dd0efa276c0c9403780f61ffc01b883105f600043e18189048a192c4c787ff05f62bcc07281fb09421204044c1d10bfd01ee3ff803710620bec000864b0f86127444f807310f100de01b877d0036227c03d8085893a276a03dc0370efa00043e18313007706a443c403780021f0c122826903120c4c0e182ed059e) (q (ReplayFast.packedGroup 6 0x6c02a403b836e1f3c1898197031e18243f4806b03be0bac1ab82eb032e1f740db87cf06260b3c1a880b1020a17ac08186cd03461e2418780650b021f7c22783f9007628ec30285af0aa6079c08f80970fc60c344c085d902221c1434180ce8077065c251803b0fb1077e05885430bd9063e0db87cf059e063c0edc10309e1075e28c8aa31251072e251803a82b3171c0ac41c7817203d2023c521008e06e629088f0836f06e415187cc834b06940db8196838304cc2a141b9834a1f341538066836f11643ec41b1816206c20cbc1970fce0ae43e641b18ac2158a0d6c1cd084a2a6c10380d30561065e0cb80e300ce069603587dc834717b40ba80b1020a1b320cbc7650cde1f9a0bac5eb078a07ec14f8205044617fc08f8179002208540ba822f087601ac2064159836223ca084c00100d611e2080c1d10515033e16b85a505b903363fd801f100d02de1be855913cd02ce264851b13a902ae0ad815900f100660fe830e801f1e2c00787610196094c38288df066a1e3c17d81c0801f1e2c00782bb0f0d003e0e3879104a61c4446887050e321a0c46f831f0c121e2c07181cd085602ac2978019016e1e24507878f04ea02cc007801102e2065c085848f00a902ce07181a70165003e00781ad0212138408c85ec816f038c0d280b380d6015200cc31f0a5e1c9c3c980b30522099c13a8279052e0a543c7800f019e03340dc81b70bce21740d1805b00321294080886705bd02ce13b893505221e241758ac88157038c05980b701561b6c02a81970175071e15b878a838304140588aad0c2506fe035879c835f0bdc0bd89b1023106a6485876d056a1d8a0cfc2c10ecd058617d8303104501a606580c7012a023c352806882a3067c199413d81da0aec3c2801b056a214205cc39509920dfc38287070e1e0cc437389230ca603544d3892f09fe020c0978225129202e2095c4590a4a0dfc166411d9196248c209841b07f60ff40538411030a0582076c06b114d02fe076806b01b902d60a985fe8127147c07a8395037d00d62c08a3b028e0962012c7fb0047008c2b2810515ae008c01288a7006a20542e485ed016215a4020c4d70b02154c04b811f0c0100d601288a7006a22742e381d6806b024c4228025114e01040118ad70fba02d43bc82bf114a15940ff8155105a09a418982bb0f7e06ec07486790cfa1a1432780b1020a15a426b85810aa6079c01a8874816b024c422804100462b5c3ee85650bda0c2c046879d105a054438a87bf033e14e419980b5039500960118ad9108a04740208ad70fba21d40be80250f7e02fc095808d105904ae01c851f0c12179c1218a0f09461a6434e88df0e1206542ed88150896114c4e1889c817f2b5c3ee8845004a1efc01c804110ea147c01186090ef2258438888d1141e05544164025908a00e402088750a3e008c08e86090bde067c29c84f5066613bc11685b7079e0e3c01282bb05221de44b0871111a202fa08ec565004501061688022806f092c1b280368047047401188a10082229456b87dd03ea0c0c4228055114e07ec01381a9024e04cc3df81af113a0624122810510ea0e742b48453027a0a2208ec11d03ea008c3df81a9114e07bc02088a511420bac181830b05f621143ce882d025601ec40a81a1040607940e381de835307bc135802704b604cc0ed82610475047608e88a1008222940118ad70fba0d440e088a704d607d4188830b05f61e744168151035221d2115c0b104e107fe17987408047008c43a4199845608a40cc858a8047008c08ec84501270c0c0fa402383fe205402088a511422b5c3ee80930ef2008c0fa4093812622740be80e300aa229c2e38193024e0d2c51d84410ad203c41e880008047045c38888d10e0a237c28c84c910ae0bac18582fb0f3a20b40a8802304d20c4c4968249023907fe02088a511422b5c3ee82a3054a0a9c42287bf0ef2012c08b86651595075e0588127147609c205fc30b05f61e7436f882c8127024c05f82a3108902fe04988a10082229456b87dd054a0a9c07a87bf0ef21c4402586671595024e02088a51142205405f87bf0126229c0eb839508a6146406581170e0a0cc417e8a7d0be22322049c8a10082229440a80bf0f7e03d4382809303af0aec3bc40bf837602fa020c2bf008101660eb8995125d010602082a9102901060ff884515ae1f7415e87bf0ef20104450887500962b2c33089230a3a091435d882d05f601642f640418ba207fc42280390082229a141c0fd01fe0582140c127087d09c60828568811313944a684c7011109b617c891e84b3093c2cd42438072182418c825883eb17b457981f480b315542b680590fb9090608286bc8477048c0b180790ad2160c2ae85988463058c00042118376012c0e1813510aa061c11f8247011d080607085e083ff0ae43fd41f58aba072a0edc1470bfa09842ce41cf81c20e720e0c8450382038c16880548383211402488450c12073c16888a10baa1c4433388d110ea012c56587dd0ada247441686df038101ee058810500f5073e2958874839702c42b441bd80362144403812d860604b2044c27303ca16ea013c1fb01110016013800481df009c0774161804e19d2094c027070d047601381bc81cf009c0e54029804e00a2015c027005503260138a18815f009c46b40a5804e032204ec0270c61) (ReplayFast.packedGroup 6 0x232c38283310e6602c408280f111c601942c087fd07f2104c1bc87f50172035440084a3159e135c3a385ff0c0a154c56e820f02e2124a059c007100a17640598007100a257c40340b3800e2014059851f0fe902ce1a88007100a009c0e8812702661ff414e80f1100201ac18687fb07f2113c3fa85d906fe243a054c80104ea06ba019c033111206ec05984250a2e06cc1ce81e3040602a205ac1bd114d02ce0dd80330a5602cc0f98876816700cc0d981bb0a2e222413780a984ba272c1684033815200cc052c2b9000d00ce05980e3037602a405285170366014c01c80330a522202019c053024207c405a81910066075205ac8bf0072212a059c1bb01520294059805300721e1419e8220816706ec05482c5052608840e681cf01a605bc3b985290efd02a605480ad905622f2054c0b103760b4428b81bb03662af413d838b04de080c0f9839d03c502960dd81b300060294294887f039a0a4c0d981bb03f602a412640a58a2e06ec0d98293039a22f405680a500a502b60fd81cd01e602a6062839c814b07ec1268033046e2284236801b0efd022e08281030c2501be38285d4800f001c11088650fea02d4400806f06fe174401a880700721fbc00382c50ece0ab43f58221089602942e88035100e00e43f782c500de1d9c15687eb0196022a052c3f901960cd4544867880df001c0598220800f02d43fa85d1006a201c01c87ef015214f43d680a50ece01bc3fd82ad0fd6001c0ab406f815214f43d680b5100202b40c4806e815b1fd405a8801014a1d9c054853d0f5a012c2e88035100e00e43f782ad015a1faa037c0a90a7a1eb405a88010306062c1da80a50ece028c05a88010fea116c054853d0f5a012c0be85d1006a201c01c87ef0fe20ab42ef85dd0fd62a6c3fe806f01d603bc0608579088a0bfc1fb86e880df02943b380a90a7a1eb405a880100de18fa052c0b5014902a605a80a9014a1d9a054c5d1006a201c01c87ef055a1fac3fa80e10ffa2a6c05440e18b82080205ac5d1006a201c01c87ef055a1fac3fa80b511ea0b0c2e087ad058a1ff40d68766816b174401a880700721fbc15687eb0fea039407087670ffa06b4054c2c30f59022e2e8883701161ff42e087f508b600d440380390fde038416187ad0096040c3c580a301d618fc03788f5100101be49188cb0ba200d440380390fde1fd44e6818900dd022e3fa845b081e00d440382930ba200e43f7842507f20e740458a93058605bc3d6880100960dfc52580a302061e2a045c6c51196174401a880700721fbc3fa817b0162040c4f1878b1002028c214407d872a0cc43738a5101a9015e51a87ec806b01f405480350ece015c04587ac8167034c3fd407d80fa02cc3b3407d816a1fbc2e8808b00f902d616182c5055a1eb43b380b50fd5022e045806b0ff503c62ae8af48117022c00d87ef12720ab401d87eb031202d43fa8221009602b205ac1cd01c2073c3fa87fd153603ca045c5bd100202a404588fd0ff6006c3f7836301f2180a059c0b31002039405440b389c20296072803480df00ec0588105026e238a01ac2b3006a1fac05282c50fde27b440380570f5a296c3fa88010442146c2e886dd0aea16442c082ff0bda1bb44e3868111c603a424d88370ff60e8c1bf897e806b2004052880713da00d452d40598162238a01ac0e30caa1eb43f587f5044201640c4803480b317443fa83110a2e0b143f780e30caa1eb411080590ffa01bc3618245006b00d401d406f82fa197c33088df124608d405980c111e61fea02cc1bb00de09a441b8b01007609140c48058814b174401c82c50fdd00d601a8593016900d601a80a5028e12042fe824f137e238a052c17d06220004078815b088209543fe87ed04d201ba01ac55f0069020e472803a80c30c1401d402d88a600b40c681d6805b114c0eb802d0dce0182016c39508a6149401680830ca61c3c07a402d925e0e5429284c909fe08940c284530bb20e5422984c90a4a1c14383870f06621b9c4918653005a13fc27183a708ea15640528129039204bc218414389921c14373802d081e007c05c41398ab2155c465852506fe28a408e411b84b607ec0e885990496050a08bc25b03f607440f7831504a2166203fc52100fd04461bf845908361b0435f864d11aa2c644bc818d030a156410482830235018e1948062819f16e4203840904c6042a01dc7cd00d6033c0cb87dd00761f4c18181110fc617b42aa87d9022e1c1c4658923025504460d885ec819f1d9401d82b70fa500ee01d87d100cf0e8c0ef405b8b02154c1708600807700ec028c2cf03b500ee03381b70f9e00ec18982690d32237c14a81b30d3a1c2438c868306a2033c02887e9004e0704088405184d2016c02889450a9205ac09c4111832e000c0e887e3061a1752067c1970c121fa401381330a86068a033c197036e1f3c01d869d0e121a6446f831304d20b3c1a889590f56019c28c81a50bb1029e058854280cf1f8c29c88fd020602c4082830f02a21b3201dc03b0162041403581030d9a1f7416784f1003e1fa41a880670a821e240db87cf0626065c3ec80a70ac217b40d1830f12d21c1446f80e905761eaa053c1970fb211640db87cf04d21f5439787e3163e14942ec87050e0e237c34188cb12460a54209841b043e168c1fe80a708220b640b4866a80ab)))) (q (q (ReplayFast.packedGroup 6 0xa5c0d9826b04b6000c1a687a304360aec3c382450066062449681dd024a00a2034c02f0f160274504402f80d21e443c780a50f52077c05c878d0f162b643d180350f4e1e4c12987050e221c1c46f8667066a0864060802f056e1d82017c1890a4e117419380c3005e25d405740c1856a1e1a05cc78b00d202d61518790814b025c0504069812e103c034801f0f52028601385ed15e61204050406980d2077a04bc0970f22006c3b080a501670aec3c540a5812e1e4400d8761014a1e34153878a814b00d43d380970f221e1c129870511be03a43c7878b05f617b4058855d0115027600d82a70ec1025e3c58ad9006a1e9c129870712461e8c04b855512f21e5a04bc8d30f15022605380890bd9014e03580b4806b025c01a85d1014a014c0358120812f0afc0034035806a0afc04b80530092006c05c4097857200d2006c0150019025605888d8811f202c40a801b0ed10036009800b001901f61fc84c906fe01f409d408d816204144fc403b84da00ea041c1fd02e9020612c803a80df07f408f406983fa13c202ec2570075015e106803a80a307f4132404f83fa07e2023c1fd03ed01160fe81aa807f171c087402f808a286a002c1bb0a4201c438288df042e1c4433386230dce0cc400e845d005e00140ec8081147a00fc03482350532295c02340058376085c0c381810c1a1a8c002805d0536140c0658396800b06040dd8217030e183411380470532031c04782470009011e11386950d46006c2d482690a060e5c4d085f102620cba017c1bb0096070c108813510aa061c11a8247047e184406880948043103447c401d809e025c0c9801d024e01dc2e385ff047202ac00083d1062206ec29080d707a2049c2e3823508e2030401080d4803b011c04e801d00a2015c069806f063e212c0b0802e80af18240b08aad00f5014600e80471072020c046401d813a011c13480b301a6256433c867d0d0a193c0dc82ff0b42007416c82eb0192214402b805081931824425802f959e01ea00ec269013a02cc4ac88df0e0a034c023801d0c1202e44b4883e803b13242d08269013a02cc4ac867d0c3a19e4342852114b200bc023885100ae00ec176870d003a0b6a059c313127d0076264809d008e025c212852105a6034c00e803b00ae18241c0884a80af0e0445f401d84d20b4c4ac867b0e3e03fc07d80fd099e13441b785a1037607a402b84ab0bf6214438a80e701920074308409d808e0adc02740578da61b54308809d048e0072023c0e109920bfc03780470dda1a0402b88070c1206543f787ed05ee05cc079405781c20bfc3768681012e148402b87ef0fea01ac05940e18a42038446f87050bb201ac079c02508b21fd2070c0e10fde025c02b8807032a1fb450a817a80af01dc188833700ad038604b80e101a60c4418f89dc81c31824403806500b3041402c40d78cfa193c282839301ae0d2c06ac065033501be290806f05fd025e04b81bb0a42038417f86ed0dce1a0438282190baa182402781bb0a4203cc07a80d5108e05ec41740f581ea0adc41f40e183761484070856500d617b401282eb003e03cc56c884701ea20fa079c7fd01ea1fd2070c8ab01ea21ea04bc097116206ec29080f51101020e2aa85650ada020c45f409781c2025c2b6803b0aca15540dd852101ea239443d409780d603cc04b811281eb0e5454e80f4812f02c408285ed00d606ec290802507f2113c2ec80470e0a1c1c26386e711961414209839506f21fd4279809701ca069c3b7411380d606ec29088a1089e176438286e70a0a0e5443d40f38992011c227802481c303542f6806b01aa0384455810501622244077c7fd01cb135c2c0855302aa0e0404b81f7023e08a4302815315e1038617f86ed0ffa1a0446982fb108e03a441740d58aaa15942b680831155034e0698521154a01be373806e81a7148446f806e817301ac011404f80d6012402780b90aca17b408185210bb2011c38385a71196009405ec01b082a028c504878a817301ac47d404f80921484027870500e202a60358024809f01240dd85210526237c3738aa50d4e0bfc28280c101960e4c455804f00360cec0ac88a0809f012437382ff0376148446f8aa5062206e4425804f043202a4419404f837616a426488bf009e1c1446f805d05320c4406580771155013e027887a81130c2401d40498112157402087850092034c3b640918a7202f2020c7230bde0104082806b01121de42ae806512aa046c3bd815302ce1dcc51d8917089a16bc3c180bd0a3e071c3bf40418bde01ac044877900ca1dec3b9844d00821e0c4f685370a7a053451d877f0ec60e54251837f05c901063b9809100821da2048c51700d61de4044855d00ca1dec3b980d30eda11342f7872301221d9c38281e111be17b40ba82fb01721dac3bf80e90a721d8a069c8d30ecd02463bc87850ee625a422c81170c8e1d8a044c0b101a501062e4876700821dfc04885c90ece01043bf808901aa15742b580b1124903560f0803b01620414016892500ca1dea020c565070201ac05881050bda0104492409186fe044a044c027018a1d3414e839d0efe024429287630bb21c1c4918767011217b40f0813302ea034e0828924811315542b6855d0ad600ec4928189090e0222062c127004d0126035804881671fec003880508b21fec2f780b30e0e) (q (ReplayFast.packedGroup 6 0x120c47785ab0b4e0594015818103d606d40b640158312041a009caad00c2040c001855d00d6234c1dd814f01ba23ec2ec87071196248c3d680250fea20040518189139900460068103000e2ab417b80010aba01ac4698013063a053c101801902c600540f982ab00ea00441378595003605740c982ab03e60bdc175802902a60abc4d6843d021a0d8c0a280790fd600943f687f5010a179c22c80168037064c0bc828502a626b200ac2ab00320e741dd855d00d6037418e81a10406053c556806105ee0bac4698001005201d43f5801103c616cc2ca8015008e01bc01287ed0ffa179c194844f002f005c4c14015808a00943fa845900290066556855d04060d9c2cd40158fda179c0314013801a001c55682f700d60004014855d11a60aac00987eb01c6157446983510fea11640cf807f0fd9004e2ae88d30ff500462ae831d00ea0a22007c55d0776135c0484007801a15744698006801b00d400681050e050036006810511a6238a006c56b001a27e415a80f0801b15ac4b180a70aaa0624035824104262032005c56b12c60026292880c8003002c053856b0aaa0004004803501622aec4b180b100d608ac47182b513f201cc406400b8002234c004805880030414004801b00d602c42b480350e0600040938891089e051c005801500260bc40a9800d001e037418d811b03a2040436b89f90a2e166c04081b3047a0062007c00901620004406806b0ad2049c44883f9006a072c381400d8002002400d806b0162049c44888d90b9207ec2f6800d13b1000600480b1003601ac46c8027000217242e385ed13b20234006c80d0ad200d4381844f11c6022400a800b00260bc428f801113ae29b4034817f04fd00060138009006a02c4381801b00d615a4005801500260dcc17882f505ce2364006800f0bfe014c21f8587011a02ac40680010a3e01f42c984ed0dad006e00d803501622aea00dc01b0042007428c856b0aaa00242ec8707124600b400a800b002620340bb89790e2500b6099848f004a25e431240218ad60024010812702662244229880c80430024035862508b208aa00ec56b0aca002405886d68037029c2b58009006a07ec01380c502661f6c55d8963002a002c009889105e20dcc1058101009a145c0d9880d13f2114c00d400f81f2003a00dc2450033062455a40118e06008436b400f801e01dc3018605033a17242ba8027006a00240588105011a1c0c4ec801d13f21894471809314da132436b400f801e01b400480b10206041400a800b0026004446382930062238a008c013002a238c13a803b05f6013c085400f81520b8c12a80270896002401a840f001e006c02481930c4a02c4082808b011a1c0c42c80150016004c4ec851f05de0bc437e85d90e0a050c46f86d7023203a404c89d6801f0024082809480131604004800f02ce0062007c58100121814008800f007900861bf802c802300240138581006a157403586050bda17fc2d7855305c200940338add0b92036c0008625072a11341f681030006150400888690eb2001c04480e5117a0dfc264851b016e0e9c08e86aa8023002401385810aba01ac30285ed0bfe16bc2a982e1004a019c56e85c901b600040088625072a11341f6834d027e147c2ec89810e1e026c3298a8101ed00462c0803500d600242ff802500ce17240138041011e006c42780df107d00262ae8581006a051c0a989550b36098400481c50aa6135c0f640098b0215740a9859b028e0664130824b0102255403580350aa200442e481fb0bda002402382fb0595002601a800902e2275c0f640118aa2051c2c0855d02a6166c1258199010201ac03283c50c0217b402d806f069a004413e8020803315742cd8199007e00d42ff86050bda16bc2e48087006e154c08482e100ae040c463801905760142041c2eb109e20ec39e81610222212a033c03f006a22bc43b845900ce00fc046855d007e051c0a985970b360204130855d006a103c2f6808301de07b2033c035007e22bc01389690e0e040c046800300ce1ff2046c0b1020a2242033c0891246009c01f874b006a22bc207855d0bda0394455813912f1001e003880480a70b9c1b9844b089e0a0437c40398072213a017c391081e0bac033801f005200bc3e0803f0b020232017c2eb00ce014c01780690f8900be2278425081e007c014802f0bb21c1c46587b907f22c5a034c40f05d6019c00f80290aca041405880e513f1019e18187b2805f0e740174053806a1f22019c139025500be3dc8525043a08cc3e24029900e03b4014802f027a04b442882a710421f2c0198155107215942f6828d017603a446f88810e0a0502019c029117e04f43e5888101da116432387071246232c3ae8103000604ac09c8088805f014c3c24029806a2312007c15f0461000e0df878b00061e3405a8003013a1e32001c0350f4e094c38389230006025c207802900661384293800f00d21e7c01787a900aa1e4417b80cf0f1618ec2f68067098e2782034c033006a1e9c12987071196113c1fc8b170f2d003e01a87a703f607cc3d4800f0f3d00ce3d18097081e0b42017c09700061e2c17d80a080531e1c014801b01661d82014c79101821e2a001c02f05d6103c3c58a09003e1ea400d8761140a0c0c3c78097006a1e9c12987050e22237c468866700d21e341898269052a) (ReplayFast.packedGroup 4 0x113c03f880b054e040c0018aa10091002e003800b000201ec014400b800200a401a85410aba01ac0128055001620fc0f681cd0fde02242f68a09001a020a005c001005201ac00480350072027c0be8055107e002c3d987ef002a0222005c001005200d401c873d107615742a081cd001601743f785ed05d605845048111001b028c0d4400b86fe0004014803500721574006859904c20fb422c810302ce054c001800b108e0fe41ca89a4801b058c1f68001005200d401c845906fe13242ba8583150a01e41ca88470296040c0b380030017110406c80490146074c0384009909601544504007806a001c28b80091576002c12f859f10fe048c381814f00d6146c00788bc801700d400480070f92002c05680070a2e02fa005c035058d00260038009043a01ac1688009000e002c44487c4801700240038527136d00260358007001a053c005800d029e097c00385170b3e0b4409180090dad003612f80070a2e147c28c81190b3e21ec091800f1019001e00685410aba01ac0818003000e2ab417582f700c200440248013002e003c03588d3004a1fc439987ed0fea20040518110802f0004014804900262ab403082f70206157403588d311f6176438887071196188c47d80030f5a00943f687f500fe010c051804b12d6285c0758149017a))) (q (ReplayFast.packedGroup 2 0x1406687ee800b002c2b285ed05d6001c0008029006a01ec26b806b020600e45368089004600bc00f852110761cf40b0800d108e003c024845d000a01c4405870704e6173c46585bb07ee02f2007c5650bda0004014803500d60bac011801f02c200e403d84d714da00bc41f82a708b201fc405400d8a42) (q (ReplayFast.packedGroup 1 0x1c002802500aa00243f780070206000c0008029006a00e441f8459022a1cf4044891508b2232c4918032800b017c00080070016159403585ed05d6) (ReplayFast.packedGroup 0 0x2c403580010052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1862843 : (runProg 6 (evenMask 217) (s1862843,get4 s1862843 0) p1862843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h28 h48 h58 h59 h92 h100 h110 h120 h122 h125 h126 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1862843 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4028 u26 26),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1080,(R u57 Z2080 57),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u7 Z340 7),(R Z4113 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1279 121),(R u110 (R u101 Z2304 101) 110),Z3579⟩,⟨(R Z621 u5 5),(R u126 Z1536 126),(R Z2616 u59 59),Z3841⟩,⟨Z865,Z1727,(R u120 Z2834 120),Z3955⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4049,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1139 7),(R u110 Z2154 110),Z3338⟩,⟨⟨Z451,Z4134,Z451,Z451⟩,Z1393,(R u110 Z2377 110),Z3620⟩,⟨Z699,Z1562,Z2656,Z3886⟩,⟨Z906,Z1817,(R u57 Z2923 57),(R Z3973 u48 48)⟩⟩,⟨⟨⟨Z156,Z4068,Z156,Z156⟩,Z1184,Z2218,Z3434⟩,⟨⟨Z493,Z4159,Z493,Z493⟩,(R u92 Z1437 92),(R u110 Z2463 110),Z3715⟩,⟨(R u71 Z749 71),Z1591,Z2700,Z3914⟩,⟨Z940,(R u101 Z1898 101),(R u121 Z3028 121),Z3991⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4090 u48 48),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u120 Z1227 120),(R Z2248 u48 48),Z3509⟩,⟨Z540,Z1475,Z2541,Z3778⟩,⟨Z807,(R Z1632 u28 28),(R u126 Z2784 126),Z3939⟩,⟨(R u92 Z1005 92),(R u37 (R u7 Z1973 7) 37),(R (R Z3099 u122 122) u128 128),(R Z4010 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4034,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1095,(R u121 Z2106 121),Z3271⟩,⟨⟨(R u71 Z370 71),Z4117,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u92 Z1317 92),(R u101 Z2317 101),Z3595⟩,⟨Z644,(R u126 Z1544 126),Z2623,Z3860⟩,⟨Z877,Z1732,Z2843,Z3961⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4054,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1158 71),Z2179,Z3353⟩,⟨⟨Z467,(R Z4140 u48 48),Z467,Z467⟩,(R u92 Z1424 92),Z2401,Z3652⟩,⟨(R u7 Z714 7),Z1566,Z2663,Z3898⟩,⟨Z911,Z1842,(R u57 Z2927 57),Z3979⟩⟩,⟨⟨⟨Z160,(R Z4072 u48 48),Z160,Z160⟩,Z1196,Z2222,Z3452⟩,⟨Z500,(R u92 Z1441 92),(R u57 Z2490 57),Z3722⟩,⟨Z759,Z1597,(R u37 Z2716 37),Z3922⟩,⟨Z964,(R u37 Z1906 37),(R u121 Z3038 121),Z3996⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4097,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1248 57),Z2255,Z3519⟩,⟨(R Z569 u28 28),(R Z1499 u125 125),(R Z2566 u58 58),Z3786⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1666 1) 37),(R u120 Z2792 120),Z3943⟩,⟨Z1025,(R u101 (R u71 Z1999 71) 101),(R u57 Z3124 57),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4039,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1121,Z2126,Z3322⟩,⟨⟨(R u1 Z398 1),Z4121,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1339 u122 122),(R u126 (R u110 Z2365 110) 126),Z3601⟩,⟨Z653,Z1553,Z2644,Z3864⟩,⟨Z891,(R Z1761 u100 100),(R u120 Z2886 120),Z3965⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4058 u48 48),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1169 71),(R Z2194 u59 59),Z3386⟩,⟨⟨Z478,Z4146,Z478,Z478⟩,(R u92 Z1429 92),Z2414,Z3660⟩,⟨(R u7 Z725 7),Z1580,(R u120 Z2678 120),Z3902⟩,⟨Z916,(R u37 Z1879 37),(R u121 Z2937 121),Z3983⟩⟩,⟨⟨⟨Z164,Z4078,Z164,Z164⟩,Z1213,Z2227,Z3469⟩,⟨Z514,Z1459,(R u57 Z2503 57),Z3750⟩,⟨Z770,Z1606,(R u101 Z2745 101),(R Z3926 u48 48)⟩,⟨Z973,(R u110 (R u101 Z1933 101) 110),Z3052,Z4001⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4103 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1254 57),Z2265,Z3531⟩,⟨(R u92 Z578 92),Z1508,(R Z2591 u122 122),Z3821⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1692 65) 101),(R u126 Z2796 126),Z3947⟩,⟨Z1051,(R u120 Z2051 120),Z3231,(R Z4020 u26 26)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4043 u48 48),Z35,Z35⟩,Z1127,(R (R Z2142 u46 46) u58 58),Z3331⟩,⟨⟨Z436,Z4130,Z436,Z436⟩,(R (R Z1365 u28 28) u59 59),(R u126 (R u110 Z2371 110) 126),Z3614⟩,⟨(R Z675 u46 46),Z1557,Z2649,Z3880⟩,⟨Z901,Z1788,(R (R u120 Z2907 120) u128 128),Z3969⟩⟩,⟨⟨⟨Z152,Z4064,Z152,Z152⟩,(R u71 Z1175 71),Z2201,Z3425⟩,⟨⟨Z483,(R Z4152 u48 48),Z483,Z483⟩,(R u92 Z1433 92),Z2427,Z3707⟩,⟨(R u71 Z742 71),Z1586,(R u120 Z2686 120),Z3906⟩,⟨Z922,(R u101 Z1889 101),(R u121 Z2944 121),(R Z3987 u100 100)⟩⟩,⟨⟨⟨Z287,Z4086,Z287,Z287⟩,(R u120 Z1223 120),Z2237,Z3501⟩,⟨Z526,Z1469,(R u121 Z2523 121),Z3757⟩,⟨Z791,(R Z1628 u28 28),Z2772,Z3933⟩,⟨(R Z994 u28 28),(R u110 (R u101 Z1939 101) 110),(R (R (R Z3076 u28 28) u58 58) u59 59),(R Z4005 u100 100)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4107 u48 48) u100 100),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 Z1271 121),(R Z2273 u100 100),Z3574⟩,⟨Z599,Z1531,Z2604,Z3830⟩,⟨(R u65 Z854 65),Z1712,Z2824,Z3951⟩,⟨(R Z1072 u69 69),(R u57 Z2067 57),(R Z3236 u59 59),(R Z4024 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4029 u26 26),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1083,(R u121 Z2093 121),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u7 Z341 7),Z4114,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1280 121),(R u110 (R u101 Z2307 101) 110),Z3589⟩,⟨Z628,(R u126 Z1539 126),(R Z2618 u59 59),Z3854⟩,⟨Z868,Z1728,(R u120 Z2836 120),Z3957⟩⟩,⟨⟨⟨Z61,Z4050,Z61,Z61⟩,(R u7 Z1145 7),(R Z2167 u122 122),Z3339⟩,⟨⟨Z453,Z4135,Z453,Z453⟩,(R u92 Z1421 92),Z2382,Z3644⟩,⟨(R u7 Z707 7),Z1563,Z2657,Z3895⟩,⟨Z907,Z1822,(R u57 Z2924 57),Z3974⟩⟩,⟨⟨⟨Z157,Z4069,Z157,Z157⟩,Z1187,Z2219,Z3437⟩,⟨⟨Z496,Z4161,Z496,Z496⟩,(R u92 Z1438 92),(R u110 Z2472 110),Z3716⟩,⟨(R u71 Z751 71),Z1592,(R u37 Z2703 37),(R Z3916 u100 100)⟩,⟨Z943,(R u101 Z1899 101),(R u121 Z3029 121),(R Z3992 u48 48)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4091,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u120 Z1228 120),Z2250,Z3510⟩,⟨Z546,(R Z1495 u125 125),(R Z2562 u58 58),Z3780⟩,⟨Z808,(R u92 Z1633 92),(R u126 Z2788 126),Z3940⟩,⟨(R u92 Z1007 92),(R u37 (R u7 Z1974 7) 37),(R u57 Z3116 57),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4035,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1102,(R u121 Z2109 121),Z3317⟩,⟨⟨Z386,(R Z4118 u48 48),Z386,Z386⟩,Z1319,(R u110 Z2356 110),Z3596⟩,⟨(R Z647 u69 69),(R u126 Z1545 126),Z2641,Z3861⟩,⟨Z880,Z1755,Z2847,(R Z3962 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4055,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1163 71),Z2188,Z3382⟩,⟨⟨Z469,Z4141,Z469,Z469⟩,(R u92 Z1426 92),(R Z2404 u48 48),Z3653⟩,⟨(R u7 Z716 7),Z1568,Z2667,Z3899⟩,⟨Z912,Z1843,(R u57 Z2928 57),Z3980⟩⟩,⟨⟨⟨Z161,Z4073,Z161,Z161⟩,Z1199,Z2223,Z3456⟩,⟨Z503,(R u92 Z1442 92),(R u57 Z2493 57),Z3724⟩,⟨Z761,Z1598,(R u101 Z2729 101),Z3923⟩,⟨Z966,(R u37 Z1908 37),(R u121 Z3039 121),Z3998⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4098,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1250 57),Z2256,Z3524⟩,⟨(R Z570 u28 28),Z1500,(R Z2567 u58 58),Z3789⟩,⟨(R u1 Z823 1),(R u37 (R u1 Z1672 1) 37),(R u126 (R u120 Z2793 120) 126),Z3944⟩,⟨Z1028,(R u101 (R u71 Z2000 71) 101),(R u126 (R u110 Z3204 110) 126),(R Z4017 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4040,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1123,(R (R Z2138 u46 46) u58 58),Z3325⟩,⟨⟨(R u65 Z415 65),Z4123,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1341,(R u110 Z2366 110),Z3603⟩,⟨Z654,Z1554,Z2645,Z3866⟩,⟨Z892,Z1765,(R u120 Z2891 120),Z3966⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4059,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1171 71),(R Z2195 u59 59),Z3388⟩,⟨⟨Z480,(R Z4147 u48 48),Z480,Z480⟩,(R u92 Z1430 92),Z2415,Z3663⟩,⟨Z728,Z1581,(R u120 Z2680 120),(R Z3903 u26 26)⟩,⟨Z917,(R u37 Z1880 37),(R u121 Z2938 121),Z3984⟩⟩,⟨⟨⟨Z261,(R Z4080 u100 100),Z261,Z261⟩,(R u120 Z1215 120),Z2231,Z3486⟩,⟨Z515,Z1461,(R u57 Z2506 57),Z3753⟩,⟨Z772,Z1610,(R Z2748 u125 125),Z3927⟩,⟨Z976,(R u101 Z1934 101),(R (R Z3073 u58 58) u59 59),Z4002⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4104 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 Z1265 121),Z2268,Z3534⟩,⟨(R u92 Z582 92),Z1514,(R Z2592 u122 122),Z3823⟩,⟨(R u65 Z847 65),(R u101 (R u65 Z1698 65) 101),(R u126 Z2797 126),(R Z3948 u100 100)⟩,⟨Z1054,(R u120 Z2057 120),(R Z3232 u59 59),(R Z4021 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4044,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1129,(R (R Z2143 u46 46) u58 58),Z3332⟩,⟨⟨Z440,Z4131,Z440,Z440⟩,(R (R Z1366 u28 28) u59 59),(R u126 (R u110 Z2372 110) 126),Z3615⟩,⟨(R Z677 u46 46),Z1558,Z2650,Z3881⟩,⟨Z903,Z1791,(R (R u120 Z2909 120) u128 128),Z3970⟩⟩,⟨⟨⟨Z153,Z4065,Z153,Z153⟩,Z1177,Z2207,Z3427⟩,⟨⟨Z485,Z4153,Z485,Z485⟩,(R u92 Z1434 92),Z2430,Z3708⟩,⟨(R u71 Z745 71),Z1588,Z2688,Z3908⟩,⟨Z926,(R u101 Z1892 101),(R (R (R u121 Z2945 121) u122 122) u125 125),Z3988⟩⟩,⟨⟨⟨Z290,Z4087,Z290,Z290⟩,(R u120 Z1224 120),Z2238,Z3505⟩,⟨Z529,Z1470,(R u121 Z2525 121),Z3763⟩,⟨Z802,(R Z1629 u28 28),(R u120 Z2780 120),Z3934⟩,⟨(R Z995 u28 28),(R u110 (R u101 Z1940 101) 110),(R (R Z3078 u28 28) u58 58),Z4007⟩⟩,⟨⟨⟨Z334,(R Z4108 u100 100),Z334,Z334⟩,(R u121 Z1274 121),(R Z2275 u100 100),Z3575⟩,⟨Z602,(R u126 Z1533 126),Z2607,Z3833⟩,⟨(R u65 Z856 65),Z1723,(R Z2829 u56 56),Z3952⟩,⟨(R Z1073 u69 69),(R u57 Z2070 57),(R Z3237 u59 59),(R Z4025 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4031 u26 26),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1088,(R u121 Z2100 121),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u7 Z342 7),Z4115,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1282,(R u110 (R u101 Z2311 101) 110),Z3591⟩,⟨Z631,(R u126 Z1541 126),(R Z2619 u59 59),Z3858⟩,⟨Z871,Z1729,(R u120 Z2837 120),Z3959⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4052,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1148 7),Z2170,Z3341⟩,⟨⟨Z455,Z4137,Z455,Z455⟩,(R u92 Z1422 92),Z2394,Z3645⟩,⟨(R u7 Z710 7),Z1564,Z2661,Z3896⟩,⟨Z908,Z1834,(R u57 Z2925 57),Z3975⟩⟩,⟨⟨⟨Z158,Z4070,Z158,Z158⟩,Z1193,Z2220,Z3439⟩,⟨⟨Z497,Z4166,Z497,Z497⟩,(R u92 Z1439 92),(R Z2486 u128 128),Z3718⟩,⟨Z754,Z1594,(R u37 Z2710 37),Z3919⟩,⟨Z950,(R u101 Z1901 101),(R u121 Z3036 121),Z3993⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4092,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1229,Z2252,Z3512⟩,⟨Z547,(R Z1496 u125 125),(R Z2563 u58 58),Z3783⟩,⟨Z810,Z1634,(R u126 (R u120 Z2790 120) 126),Z3941⟩,⟨(R u92 Z1011 92),(R u101 (R u71 Z1988 71) 101),(R u57 Z3117 57),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4037,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1104,Z2112,Z3319⟩,⟨⟨Z387,(R Z4119 u48 48),Z387,Z387⟩,(R u92 Z1325 92),(R u126 (R u110 Z2358 110) 126),Z3598⟩,⟨(R Z650 u69 69),(R u126 Z1546 126),Z2642,Z3862⟩,⟨Z883,Z1758,Z2850,Z3963⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4056,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1165 71),(R Z2191 u59 59),Z3384⟩,⟨⟨Z472,Z4142,Z472,Z472⟩,(R u92 Z1427 92),(R Z2406 u48 48),Z3656⟩,⟨(R u7 Z722 7),Z1569,(R u120 Z2674 120),Z3900⟩,⟨Z913,Z1844,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3981 u26 26)⟩⟩,⟨⟨⟨Z162,Z4074,Z162,Z162⟩,(R Z1205 u56 56),Z2225,Z3458⟩,⟨Z509,(R u92 Z1445 92),(R u57 Z2497 57),Z3727⟩,⟨Z764,Z1600,(R u101 Z2736 101),Z3924⟩,⟨Z970,(R u37 Z1912 37),(R u121 Z3040 121),(R Z3999 u26 26)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4101,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1251 57),Z2259,Z3528⟩,⟨(R Z571 u28 28),Z1502,(R Z2588 u122 122),Z3792⟩,⟨Z833,(R u37 (R u1 Z1677 1) 37),(R u126 (R u120 Z2794 120) 126),Z3945⟩,⟨Z1032,Z2011,(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128),(R Z4018 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4041,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1124,(R (R Z2140 u46 46) u58 58),Z3328⟩,⟨⟨(R u65 Z418 65),Z4126,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1363 u28 28) u59 59),(R u126 (R u110 Z2367 110) 126),Z3608⟩,⟨Z664,Z1555,Z2646,Z3868⟩,⟨Z895,Z1773,(R u120 Z2904 120),Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4060,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1172 71),(R Z2196 u59 59),Z3390⟩,⟨⟨Z481,(R Z4148 u48 48),Z481,Z481⟩,(R u92 Z1431 92),Z2418,Z3665⟩,⟨(R u71 Z736 71),Z1582,Z2682,(R Z3904 u26 26)⟩,⟨Z918,(R u37 Z1885 37),(R u121 Z2942 121),Z3985⟩⟩,⟨⟨⟨Z264,Z4083,Z264,Z264⟩,(R u120 Z1217 120),Z2232,Z3495⟩,⟨Z519,Z1463,(R u121 Z2516 121),Z3754⟩,⟨Z775,Z1616,Z2753,Z3928⟩,⟨Z982,(R u110 (R u101 Z1936 101) 110),(R (R (R Z3074 u28 28) u58 58) u59 59),Z4003⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4105 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 Z1268 121),(R Z2270 u100 100),Z3545⟩,⟨(R u92 Z588 92),(R (R Z1525 u26 26) u62 62),(R Z2593 u122 122),Z3824⟩,⟨(R u65 Z849 65),(R u101 (R u65 Z1703 65) 101),Z2806,Z3949⟩,⟨Z1058,(R Z2059 u100 100),(R Z3233 u59 59),(R (R Z4022 u26 26) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4045,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1132 7),(R u110 Z2144 110),Z3335⟩,⟨⟨Z444,Z4132,Z444,Z444⟩,(R u92 Z1372 92),(R u126 (R u110 Z2374 110) 126),Z3616⟩,⟨(R Z678 u46 46),Z1559,Z2651,Z3882⟩,⟨Z904,(R Z1813 u100 100),(R (R u120 Z2910 120) u128 128),Z3971⟩⟩,⟨⟨⟨Z154,Z4066,Z154,Z154⟩,Z1182,Z2211,Z3432⟩,⟨⟨Z486,Z4155,Z486,Z486⟩,(R u92 Z1435 92),Z2432,Z3710⟩,⟨(R u71 Z746 71),Z1589,(R u120 Z2691 120),Z3909⟩,⟨Z932,(R u101 Z1895 101),(R u121 Z3026 121),Z3989⟩⟩,⟨⟨⟨Z293,Z4088,Z293,Z293⟩,Z1225,Z2239,Z3506⟩,⟨Z535,Z1471,(R u121 Z2529 121),Z3775⟩,⟨Z803,Z1630,(R u126 (R u120 Z2781 120) 126),Z3937⟩,⟨(R Z996 u28 28),(R u37 (R u7 Z1962 7) 37),(R u92 Z3087 92),Z4008⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4109 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u121 Z1276 121),(R u37 Z2287 37),Z3577⟩,⟨Z605,Z1534,Z2613,Z3835⟩,⟨Z859,Z1724,(R Z2830 u56 56),(R Z3953 u48 48)⟩,⟨Z1076,(R u57 Z2074 57),Z3257,(R Z4026 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4033 u26 26),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1089,(R u121 Z2102 121),(R Z3263 u125 125)⟩,⟨⟨(R u71 Z368 71),Z4116,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u92 Z1315 92),(R u101 Z2313 101),Z3593⟩,⟨Z635,Z1543,(R Z2620 u59 59),Z3859⟩,⟨Z876,Z1730,(R u120 Z2841 120),Z3960⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4053 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1149 7),Z2177,Z3351⟩,⟨⟨Z458,Z4139,Z458,Z458⟩,(R u92 Z1423 92),Z2398,Z3651⟩,⟨(R u7 Z713 7),Z1565,Z2662,Z3897⟩,⟨Z910,Z1839,(R u57 Z2926 57),Z3977⟩⟩,⟨⟨⟨Z159,Z4071,Z159,Z159⟩,Z1194,Z2221,Z3445⟩,⟨Z499,(R u92 Z1440 92),Z2488,Z3721⟩,⟨Z758,Z1595,(R u37 Z2712 37),Z3920⟩,⟨Z952,(R u101 (R Z1904 u69 69) 101),(R u121 Z3037 121),Z3994⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4094,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1235,Z2253,Z3515⟩,⟨Z557,(R Z1498 u125 125),(R Z2565 u58 58),Z3784⟩,⟨Z811,(R u92 Z1643 92),(R u120 Z2791 120),(R Z3942 u26 26)⟩,⟨Z1023,(R u101 (R u71 Z1997 71) 101),(R u57 Z3118 57),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4038 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1107,Z2117,Z3321⟩,⟨⟨(R u1 Z389 1),Z4120,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u92 Z1326 92),(R u126 (R u110 Z2361 110) 126),Z3599⟩,⟨Z652,Z1547,Z2643,Z3863⟩,⟨(R Z885 u26 26),(R Z1760 u100 100),Z2858,Z3964⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4057,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1167 71),(R Z2193 u59 59),Z3385⟩,⟨⟨Z476,Z4144,Z476,Z476⟩,(R u92 Z1428 92),Z2411,Z3658⟩,⟨(R u7 Z723 7),Z1577,Z2675,Z3901⟩,⟨Z914,(R u37 Z1873 37),(R u121 Z2936 121),Z3982⟩⟩,⟨⟨⟨Z163,Z4076,Z163,Z163⟩,(R u120 Z1212 120),Z2226,Z3465⟩,⟨Z512,Z1447,(R u57 Z2499 57),Z3739⟩,⟨Z769,Z1604,(R u101 Z2742 101),(R Z3925 u48 48)⟩,⟨Z971,(R u101 Z1932 101),(R u121 Z3041 121),Z4000⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4102,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u57 Z1253 57),Z2261,Z3530⟩,⟨(R Z572 u28 28),Z1503,(R Z2589 u122 122),Z3820⟩,⟨(R u65 Z840 65),(R u37 (R u1 Z1678 1) 37),(R u120 Z2795 120),Z3946⟩,⟨(R Z1046 u5 5),(R (R Z2035 u48 48) u56 56),Z3211,(R Z4019 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4042,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1126,(R Z2141 u58 58),Z3330⟩,⟨⟨(R u65 Z424 65),Z4127,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1364 u28 28) u59 59),(R u126 (R u110 Z2369 110) 126),Z3613⟩,⟨Z673,Z1556,Z2647,Z3875⟩,⟨Z899,Z1787,(R (R u120 Z2906 120) u128 128),(R Z3968 u100 100)⟩⟩,⟨⟨⟨Z141,Z4062,Z141,Z141⟩,(R u71 Z1174 71),Z2198,Z3424⟩,⟨⟨Z482,(R Z4150 u48 48),Z482,Z482⟩,(R u92 Z1432 92),Z2420,Z3689⟩,⟨(R u71 Z739 71),Z1583,(R u120 Z2684 120),Z3905⟩,⟨Z919,(R u37 (R Z1888 u5 5) 37),(R u121 Z2943 121),Z3986⟩⟩,⟨⟨⟨Z267,Z4085,Z267,Z267⟩,(R u120 Z1221 120),Z2233,Z3500⟩,⟨Z523,Z1468,(R u121 Z2519 121),Z3756⟩,⟨(R Z780 u48 48),(R Z1627 u28 28),Z2760,Z3930⟩,⟨(R Z992 u28 28),(R u101 Z1937 101),(R (R (R Z3075 u28 28) u58 58) u59 59),Z4004⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4106 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 Z1270 121),(R Z2271 u100 100),Z3572⟩,⟨Z594,(R u126 Z1530 126),Z2594,Z3825⟩,⟨(R u65 Z853 65),(R u101 (R u65 Z1704 65) 101),Z2817,Z3950⟩,⟨(R Z1070 u69 69),Z2064,(R Z3234 u59 59),(R Z4023 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4047,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1135 7),(R u110 Z2148 110),Z3337⟩,⟨⟨Z447,(R Z4133 u48 48),Z447,Z447⟩,(R u92 Z1373 92),(R u126 (R u110 Z2375 110) 126),Z3619⟩,⟨(R u110 Z685 110),Z1560,Z2655,Z3883⟩,⟨Z905,(R Z1814 u100 100),(R (R u120 Z2911 120) u128 128),Z3972⟩⟩,⟨⟨⟨Z155,(R Z4067 u100 100),Z155,Z155⟩,Z1183,Z2217,Z3433⟩,⟨⟨Z488,Z4157,Z488,Z488⟩,(R u92 Z1436 92),(R u110 Z2462 110),Z3712⟩,⟨(R u71 Z748 71),Z1590,(R Z2697 u100 100),Z3910⟩,⟨Z935,(R u101 Z1896 101),(R u121 Z3027 121),Z3990⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4089 u48 48),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1226 120),Z2243,Z3508⟩,⟨Z538,Z1473,(R u121 Z2532 121),Z3776⟩,⟨Z804,(R Z1631 u28 28),(R u120 Z2783 120),Z3938⟩,⟨(R u92 Z1001 92),(R u37 (R u7 Z1971 7) 37),(R u92 Z3098 92),Z4009⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4111 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 Z1277 121),(R Z2299 u46 46),Z3578⟩,⟨Z609,(R u126 Z1535 126),(R Z2615 u59 59),Z3837⟩,⟨Z864,Z1726,(R u120 Z2833 120),Z3954⟩,⟨Z1077,(R u57 Z2076 57),(R (R Z3258 u125 125) u128 128),(R (R Z4027 u26 26) u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1862843 ok1862843)
