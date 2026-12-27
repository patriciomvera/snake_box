import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2305139 : Store4 := (node (node (node (node (node (lf 155653) (lf 62125695688745) (lf 15101304989) (lf 3244397)) (node (lf 82209907429036952849055752) (lf 1414163271698956314) (lf 132506789404901) (lf 98966247473176)) (node (lf 10805780629) (lf 127008023060679) (lf 25233924200) (lf 100067638165556)) (node (lf 29139809902627) (lf 5839167571) (lf 3375401) (lf 136352864600136))) (node (node (lf 4630814725) (lf 7084346957107568115856) (lf 122609909481630) (lf 3424633)) (node (lf 46732801122323) (lf 12685058205) (lf 7449976939) (lf 92369446043676)) (node (lf 85837127663781805736230924) (lf 8560262142083443753096) (lf 17249018081) (lf 12214362166)) (node (lf 6641602578041397330052) (lf 1761367) (lf 3350935) (lf 123159530176596))) (node (node (lf 22541666164741) (lf 1387141674136010772) (lf 13060772241828601151522) (lf 11543085063)) (node (lf 117110136316053) (lf 1441187618913386528) (lf 15906480301) (lf 94569274638376)) (node (lf 14966579351) (lf 14832738501) (lf 3482023) (lf 12885549120)) (node (lf 10920940892388331929608) (lf 136903762043081) (lf 3539273) (lf 16107995248))) (node (node (lf 253969) (lf 12282306713) (lf 13208364209366475784230) (lf 14228185172)) (node (lf 84023517546408279781031942) (lf 11953832472922519257092) (lf 13577312605488510992432) (lf 11275321384)) (node (lf 88521223381137) (lf 1712209) (lf 3227927) (lf 15033983072)) (node (lf 103915460010125) (lf 9150593986187708924056) (lf 3342685) (lf 103915460010125)))) (node (node (node (lf 1204357) (lf 62126769446957) (lf 14832738461) (lf 3285391)) (node (lf 1543675923) (lf 4362575901) (lf 132506789404873) (lf 13087473688)) (node (lf 7969714099905612644488) (lf 44535120437257) (lf 140754200363224) (lf 109963242962996)) (node (lf 29139809902597) (lf 5839151123) (lf 3457325) (lf 14362992726))) (node (node (lf 13221666949) (lf 434227) (lf 53332689952801) (lf 3539321)) (node (lf 46730922074117) (lf 532527) (lf 1941613) (lf 105563585773596)) (node (lf 8117414157133615939724) (lf 1695949) (lf 17248821441) (lf 13893025846)) (node (lf 56627600613411) (lf 1540278906820018198) (lf 3547567) (lf 136353669906516))) (node (node (lf 79791760605864921497911300) (lf 103915996881045) (lf 129757943210180) (lf 12214255623)) (node (lf 7822122132367603810436) (lf 17248559265) (lf 69826572574823) (lf 11274838056)) (node (lf 35736342732825) (lf 14832738445) (lf 3178761) (lf 123158187999296)) (node (lf 1400875) (lf 136904298930389) (lf 3342667) (lf 136354877866086))) (node (node (lf 1433745) (lf 12953493657) (lf 130857387475110) (lf 1867783)) (node (lf 118209782145171) (lf 112713432342661) (lf 9445818464107210014896) (lf 11543273516)) (node (lf 123708011454617) (lf 62128917192777) (lf 3424537) (lf 15436636262)) (node (lf 8707709976289488437388) (lf 53332555817045) (lf 3408225) (lf 8707709976289488437388)))) (node (node (node (lf 1335431) (lf 91880723694654925561987088) (lf 69825498701911) (lf 3457393)) (node (lf 10134659219) (lf 35738221977629) (lf 132506789388489) (lf 116558433779736)) (node (lf 6107144219) (lf 12101532530700077006856) (lf 1941725) (lf 117659824472116)) (node (lf 125905692565667) (lf 51132995510293) (lf 3375413) (lf 1867983))) (node (node (lf 188423) (lf 417827) (lf 12986944728738600452128) (lf 3359103)) (node (lf 46732801122309) (lf 8523358239) (lf 1639370194860736556) (lf 116558702215196)) (node (lf 270367) (lf 5436448837) (lf 3162371) (lf 15302311990)) (node (lf 127005875298467) (lf 118761685827734) (lf 3342661) (lf 136353804124246))) (node (node (lf 24740957921293) (lf 12282282134) (lf 1892455) (lf 1597447)) (node (lf 1237015) (lf 565315) (lf 69826438291503) (lf 13892911144)) (node (lf 35736342700049) (lf 663631) (lf 3244303) (lf 136352327729216)) (node (lf 11678343330) (lf 136903762026649) (lf 3490133) (lf 16644030584))) (node (node (lf 927837191354318982) (lf 12953395353) (lf 62129454243881) (lf 16107233392)) (node (lf 10330320810210796666888) (lf 125908377182341) (lf 811059) (lf 13892943916)) (node (lf 2886000675) (lf 101553310987325458780586000) (lf 3195163) (lf 1032259)) (node (lf 11879702695) (lf 53332555767837) (lf 3162467) (lf 11879702695)))) (node (node (node (lf 873787397950718084) (lf 106114751766697) (lf 105784551419033653416149022) (lf 3391859)) (node (lf 1220629) (lf 106115557073053) (lf 128108474212521) (lf 126454038577176)) (node (lf 51129505521691) (lf 128107668906181) (lf 140753327849660) (lf 131953475846196)) (node (lf 125905424130181) (lf 120960776315076) (lf 3522869) (lf 16643981391))) (node (node (lf 1237127) (lf 1387141674136125476) (lf 9445746396616225063072) (lf 10200743943)) (node (lf 117108525670547) (lf 1040431) (lf 16175177933) (lf 126454307012636)) (node (lf 10805829787) (lf 7315628109) (lf 3326211) (lf 12214845494)) (node (lf 22542605918217) (lf 136903762043093) (lf 3342663) (lf 131956428636256))) (node (node (lf 112710479093893) (lf 16711606453) (lf 13208364209916567371846) (lf 13422878792)) (node (lf 30238650343447) (lf 1614019) (lf 131407076245678) (lf 15302197288)) (node (lf 87045020344130017658339344) (lf 1712335) (lf 3490065) (lf 1695939)) (node (lf 90673421238057828838834188) (lf 9150593986187843240136) (lf 3359067) (lf 90673421238057828838834188))) (node (node (lf 5435957257) (lf 864791196094234776) (lf 66528037642313) (lf 1106046)) (node (lf 1261025489527668744) (lf 56630687899719) (lf 25233924200) (lf 126455380754476)) (node (lf 11476967587) (lf 132506252353741) (lf 3391779) (lf 123158724870216)) (node (lf 16040452263) (lf 12839352759550854397980) (lf 3424615) (lf 16040452263))))) (node (node (node (node (lf 286739) (lf 35737416605737) (lf 14832804045) (lf 3309933)) (node (lf 11879587985) (lf 1548349) (lf 136904835916005) (lf 100065759117336)) (node (lf 14563877013) (lf 7896134315035445444742) (lf 141303956185305) (lf 105565196386356)) (node (lf 29140078338083) (lf 6107603027) (lf 3408169) (lf 13422805064))) (node (node (lf 11074117765) (lf 8855234388183685070992) (lf 1843297) (lf 3449251)) (node (lf 29139004497941) (lf 12684992669) (lf 7449960547) (lf 94568469331996)) (node (lf 103914386137229) (lf 876621) (lf 17249018049) (lf 13087719478)) (node (lf 8412490009117514285188) (lf 52232641372183) (lf 3408193) (lf 15302557780))) (node (node (lf 22541666230281) (lf 12685058213) (lf 130307766132901) (lf 11543830572)) (node (lf 117108525670533) (lf 12953559217) (lf 1080994217999302828) (lf 98967321215016)) (node (lf 1318945) (lf 15906480325) (lf 3514795) (lf 13893107776)) (node (lf 10920940892388331913224) (lf 119311441666201) (lf 3195211) (lf 16644866168))) (node (node (lf 385041) (lf 16711606441) (lf 131407143297191) (lf 14362402902)) (node (lf 118207768879251) (lf 11953868503918561476612) (lf 13577312605488242360368) (lf 98967589650476)) (node (lf 106113677893785) (lf 53331750395977) (lf 3277079) (lf 1867843)) (node (lf 8707709976289488486564) (lf 6376104027) (lf 3162463) (lf 8707709976289488486564)))) (node (node (node (lf 1335429) (lf 35737416572945) (lf 1826911) (lf 3342703)) (node (lf 1812127763) (lf 4094074925) (lf 132506789404841) (lf 109961363914776)) (node (lf 1269787) (lf 12101532530700077023300) (lf 2105581) (lf 12080242740)) (node (lf 95119098552483) (lf 1744981) (lf 3522861) (lf 15033172047))) (node (node (lf 13221798021) (lf 3557187619) (lf 53332555735073) (lf 3187075)) (node (lf 46732801155093) (lf 532511) (lf 62129722712109) (lf 13087506460)) (node (lf 8117414155484147122316) (lf 1679555) (lf 141303956250849) (lf 116560447045686)) (node (lf 56628003282983) (lf 1540282755446259734) (lf 3178821) (lf 14228111444))) (node (node (lf 110511187370117) (lf 103366241058964) (lf 129757943210148) (lf 12214919222)) (node (lf 7822230220957885309074) (lf 141300197630113) (lf 62129856897071) (lf 13087604776)) (node (lf 53328528777241) (lf 15906480269) (lf 3326217) (lf 15302393920)) (node (lf 3154485291) (lf 123709622493337) (lf 3178833) (lf 15436071014))) (node (node (lf 1433759) (lf 16711688373) (lf 1908841) (lf 1867911)) (node (lf 118209782210711) (lf 125908377215173) (lf 9445818464107209818288) (lf 13087637548)) (node (lf 1335331) (lf 53331750363153) (lf 3473689) (lf 16107724912)) (node (lf 3288719399) (lf 53332555816989) (lf 3440993) (lf 3288719399)))) (node (node (node (lf 1335443) (lf 91882494649641645491191824) (lf 53332690001951) (lf 3482023)) (node (lf 10403094675) (lf 33538661785629) (lf 132506789388457) (lf 117657945423896)) (node (lf 10404368998033204142098) (lf 128106595147973) (lf 1941693) (lf 123157382692916)) (node (lf 125906229436579) (lf 1531274456545771540) (lf 3391797) (lf 15435874383))) (node (node (lf 319495) (lf 417811) (lf 1585320401457250336) (lf 3383707)) (node (lf 83418980732527781374738436) (lf 450607) (lf 1639371844329504812) (lf 117658213859356)) (node (lf 2080595991) (lf 6241787981) (lf 3195139) (lf 126456051843126)) (node (lf 6715398561535624495238) (lf 122060220711062) (lf 3211591) (lf 14362329174))) (node (node (lf 24740957888517) (lf 12953510069) (lf 61029808365639) (lf 1105987)) (node (lf 17044108140563) (lf 581699) (lf 110620845065368920025317422) (lf 116559507521576)) (node (lf 53328528744465) (lf 647239) (lf 3260687) (lf 12885934144)) (node (lf 1417261) (lf 136904298930377) (lf 3359063) (lf 1417261))) (node (node (lf 1187857) (lf 16711688361) (lf 66527500755017) (lf 16643981319)) (node (lf 1261025489527685140) (lf 7822338331541218279556) (lf 679987) (lf 116559775957036)) (node (lf 6644097059) (lf 101553901283135817486237712) (lf 3490077) (lf 1597566)) (node (lf 16040468655) (lf 53332555702301) (lf 3195235) (lf 16040468655)))) (node (node (node (lf 1089541) (lf 132504104607917) (lf 105785658223678075989245982) (lf 3252619)) (node (lf 29138736029715) (lf 12953559213) (lf 136905372803273) (lf 131951596797976)) (node (lf 51129237069837) (lf 128107668971721) (lf 8523735135) (lf 136351522422836)) (node (lf 125906229502117) (lf 120960776315028) (lf 3359035) (lf 16644694136))) (node (node (lf 1368199) (lf 1387141674136125460) (lf 7181492323) (lf 10201653272)) (node (lf 117110136283283) (lf 1040415) (lf 16175177901) (lf 131951865233436)) (node (lf 14966595743) (lf 14027432133) (lf 3350935) (lf 12885450816)) (node (lf 57727112241161) (lf 119311441764505) (lf 3424585) (lf 136354475212896))) (node (node (lf 112711552966797) (lf 12953510057) (lf 13208364209916567371814) (lf 1695751)) (node (lf 47830836387863) (lf 1630403) (lf 1974385) (lf 126455112319016)) (node (lf 87046201075363972919820304) (lf 1695943) (lf 3490067) (lf 14227767363)) (node (lf 90673421238059478307602444) (lf 9150593986187843240088) (lf 3178845) (lf 90673421238059478307602444))) (node (node (lf 3288604689) (lf 1116992775226982552) (lf 66528037642281) (lf 85772107743256)) (node (lf 10268893333) (lf 98530627489893313900199942) (lf 25233924200) (lf 131952938975276)) (node (lf 11476983971) (lf 132506252353737) (lf 3522851) (lf 15302459464)) (node (lf 1450033) (lf 123709890928845) (lf 3539303) (lf 1450033))))) (node (node (node (node (lf 9518817198302440767492) (lf 26941055115281) (lf 121510330736797) (lf 3342701)) (node (lf 14027202705) (lf 4362575925) (lf 128108608659657) (lf 105563317338136)) (node (lf 14563942553) (lf 8486430125394151096454) (lf 17249018089) (lf 12080144436)) (node (lf 29140078370853) (lf 5704933395) (lf 3457321) (lf 14227767375))) (node (node (lf 13221601413) (lf 8855301943827497287824) (lf 53332690051153) (lf 3473785)) (node (lf 46731190542357) (lf 864795044384964764) (lf 7181459499) (lf 98966515908636)) (node (lf 8117288054694580748428) (lf 876635) (lf 17248952545) (lf 109963377180726)) (node (lf 8412526037914533249156) (lf 1540282755446358086) (lf 3440961) (lf 126458065109076))) (node (node (lf 40134926016521) (lf 12685058197) (lf 128108474179749) (lf 12080021511)) (node (lf 117110136348821) (lf 12953559201) (lf 1957999) (lf 100066832859176)) (node (lf 53328528793625) (lf 13758931085) (lf 3547567) (lf 116561118134336)) (node (lf 15637749925) (lf 136903762043033) (lf 3244363) (lf 1867902))) (node (node (lf 9961593105864873607174) (lf 16711606425) (lf 130857454854342) (lf 15033171975)) (node (lf 118208171548823) (lf 117111747322053) (lf 13577312604388730732592) (lf 100067101294636)) (node (lf 123705863938201) (lf 62127843418185) (lf 3326231) (lf 1867971)) (node (lf 8707709976289488486540) (lf 12765570287955625000986) (lf 3277151) (lf 8707709976289488486540)))) (node (node (node (lf 1597573) (lf 62126769446953) (lf 53332690034775) (lf 3375473)) (node (lf 3422740499) (lf 4094074909) (lf 136904835915977) (lf 10201194520)) (node (lf 2080612379) (lf 12101532526851584983048) (lf 2105565) (lf 13893009460)) (node (lf 125905424130211) (lf 51132995624981) (lf 3178801) (lf 15034081376))) (node (node (lf 1105927) (lf 3557187603) (lf 1585320401457348688) (lf 3219847)) (node (lf 29139004465157) (lf 1040449) (lf 62129722466349) (lf 109961632350236)) (node (lf 8117414157133615890572) (lf 13826097346) (lf 141303956250817) (lf 117659958689846)) (node (lf 56628540153895) (lf 122060287959238) (lf 3195205) (lf 15302574166))) (node (node (lf 6198790635083801870468) (lf 1499191) (lf 127558718357668) (lf 12885426183)) (node (lf 7822230218758660702340) (lf 1153027620096835744) (lf 69826572574767) (lf 109962437656616)) (node (lf 53328528777233) (lf 8707854109071898083468) (lf 3162383) (lf 126456722931776)) (node (lf 3020251171) (lf 136903762026697) (lf 3342673) (lf 136355548954736))) (node (node (lf 1695903) (lf 12148088985) (lf 66528037642343) (lf 15435874311)) (node (lf 1253401) (lf 125908377247941) (lf 9445818463007429755056) (lf 109962706092076)) (node (lf 2617548835) (lf 62127843385361) (lf 3490073) (lf 16643981379)) (node (lf 909359) (lf 51133398294557) (lf 3490145) (lf 909359)))) (node (node (node (lf 1597587) (lf 106114751783085) (lf 69825498701855) (lf 3539313)) (node (lf 10403111059) (lf 11658630518499183001628) (lf 136904835899593) (lf 123155503644696)) (node (lf 10604470418) (lf 110514274869385) (lf 1810621) (lf 15302295604)) (node (lf 125905692598437) (lf 1531270608053633044) (lf 3473717) (lf 15436734566))) (node (node (lf 581639) (lf 1482805) (lf 1585320401323032608) (lf 3441023)) (node (lf 86321931657363) (lf 450591) (lf 16175177957) (lf 123155772080156)) (node (lf 253975) (lf 6241755205) (lf 3227907) (lf 131953610063926)) (node (lf 1384489) (lf 123709622509781) (lf 3227975) (lf 15302656096))) (node (node (lf 42334217805837) (lf 12282405033) (lf 61029808365607) (lf 1597575)) (node (lf 30238247673875) (lf 680003) (lf 132507192058031) (lf 117659019165736)) (node (lf 53330676293657) (lf 778319) (lf 3293455) (lf 13423370312)) (node (lf 90673421238059478307651620) (lf 123709622395033) (lf 3424599) (lf 90673421238059478307651620))) (node (node (lf 2214731785) (lf 16711688345) (lf 66527500754985) (lf 16644104312)) (node (lf 1261021641035644936) (lf 8412634141899923931268) (lf 203416228479026) (lf 123156845821996)) (node (lf 87650737709102135901454371) (lf 123709085556937) (lf 3178785) (lf 116561655005256)) (node (lf 11745452199) (lf 51132995575837) (lf 3359079) (lf 11745452199)))) (node (node (node (lf 2483101701) (lf 132504104607913) (lf 123710025162911) (lf 3375481)) (node (lf 46730922074131) (lf 12953559197) (lf 132506789159081) (lf 136349643374616)) (node (lf 51131384602653) (lf 8560262142083443769540) (lf 210015244632158) (lf 12080627764)) (node (lf 125905692565637) (lf 118761551593620) (lf 3178813) (lf 1032271))) (node (node (lf 1630343) (lf 1387137825643986964) (lf 6913024035) (lf 11274616839)) (node (lf 86321931657349) (lf 8523276335) (lf 15906676941) (lf 136349911810076)) (node (lf 10671579287) (lf 14832771277) (lf 3416479) (lf 13087801408)) (node (lf 10920940892388331929636) (lf 136904298930391) (lf 3457353) (lf 15033417824))) (node (node (lf 918828891648401540) (lf 12953510041) (lf 13208337187768711561254) (lf 1695879)) (node (lf 47832447000599) (lf 1613893) (lf 62129856946257) (lf 131952670539816)) (node (lf 88521357631641) (lf 1827023) (lf 3178773) (lf 14228676692)) (node (lf 103915728511141) (lf 9150562459341049888920) (lf 3195229) (lf 103915728511141))) (node (node (lf 5436088337) (lf 1116998272919339160) (lf 62129453998121) (lf 92369177608216)) (node (lf 119307280507029) (lf 98531217785703672605851654) (lf 3080313) (lf 136350985551916)) (node (lf 1351717) (lf 132505178546321) (lf 3211559) (lf 126457259802696)) (node (lf 26941189365801) (lf 15101305045) (lf 3359083) (lf 26941189365801))))) (node (node (node (node (lf 1106053) (lf 62125695672361) (lf 14832803997) (lf 3211631)) (node (lf 1204243) (lf 4362575917) (lf 128108608659625) (lf 10201096216)) (node (lf 14563877001) (lf 1646665) (lf 16712016089) (lf 13087703092)) (node (lf 24741763391493) (lf 6107619411) (lf 3522857) (lf 14228774996))) (node (node (lf 11074183301) (lf 3691421747) (lf 53332690051105) (lf 3506553)) (node (lf 29138736029701) (lf 532535) (lf 13355938164705535475754) (lf 100066027552796)) (node (lf 8117414157133615939732) (lf 12175328519692063703106) (lf 17248952513) (lf 12214460470)) (node (lf 1368103) (lf 1540282755446358038) (lf 3522881) (lf 131955623329876))) (node (node (lf 40134926082057) (lf 12148056213) (lf 130307497435301) (lf 12080701492)) (node (lf 6641530511650192507012) (lf 17248559281) (lf 69826572574827) (lf 105564391079976)) (node (lf 18143888220177) (lf 15906611405) (lf 3383707) (lf 117660629778496)) (node (lf 15637815465) (lf 123709622493385) (lf 3293515) (lf 131956831289446))) (node (node (lf 1302673) (lf 12953493673) (lf 127558852591782) (lf 15033491552)) (node (lf 118209782161559) (lf 125907840344261) (lf 9445818464107210014928) (lf 105564659515436)) (node (lf 123708011454621) (lf 62128917192781) (lf 3408153) (lf 15435874371)) (node (lf 8707709974640019669132) (lf 1810525) (lf 3318163) (lf 8707709974640019669132)))) (node (node (node (lf 1204359) (lf 62125695639569) (lf 69825498701915) (lf 3441009)) (node (lf 82814444134824463330082835) (lf 4094009373) (lf 136905372803301) (lf 13892780056)) (node (lf 1946378259) (lf 12101532530700077023240) (lf 2105533) (lf 116560312827956)) (node (lf 99517413499043) (lf 46734814781461) (lf 3309873) (lf 1867855))) (node (node (lf 73735) (lf 450611) (lf 1585320401457348640) (lf 3416479)) (node (lf 46732801187861) (lf 8523358255) (lf 1639371844329750572) (lf 13892812828)) (node (lf 2214846487) (lf 1679437) (lf 1157561459784024256) (lf 123157516910646)) (node (lf 88859811120685952352403462) (lf 122060287959190) (lf 3227973) (lf 126458199326806))) (node (node (lf 1155085) (lf 12282290327) (lf 129757741613220) (lf 12886007872)) (node (lf 7822230220957885309060) (lf 1597507) (lf 69826438324327) (lf 11274936360)) (node (lf 53330676293661) (lf 1695823) (lf 3211535) (lf 131954281152576)) (node (lf 7181017131) (lf 119311307448473) (lf 3391829) (lf 16107159664))) (node (node (lf 1695919) (lf 16711590041) (lf 62129454243913) (lf 15436144742)) (node (lf 18143619751945) (lf 125907840311429) (lf 811091) (lf 11543371820)) (node (lf 2885984291) (lf 62128917192721) (lf 3522841) (lf 16644595832)) (node (lf 11879702699) (lf 53332555767885) (lf 3514795) (lf 11879702699)))) (node (node (node (lf 1597603) (lf 132504104607919) (lf 69825364451415) (lf 3359091)) (node (lf 84672462880915) (lf 12953559221) (lf 136904835899561) (lf 15302066200)) (node (lf 1286173) (lf 128107668906183) (lf 17248788669) (lf 126455917625396)) (node (lf 125906229469349) (lf 1531274456545656852) (lf 3506485) (lf 16107823216))) (node (node (lf 1122439) (lf 33538661720085) (lf 9445746397716005126304) (lf 3539327)) (node (lf 117108257235091) (lf 1040439) (lf 132507057823949) (lf 15302098972)) (node (lf 778271) (lf 7315497029) (lf 3252619) (lf 136351656640566)) (node (lf 26940786663461) (lf 119311441764553) (lf 3293511) (lf 126458870415456))) (node (node (lf 95118293049477) (lf 12282405017) (lf 56631493189671) (lf 13422362631)) (node (lf 47830433718291) (lf 811075) (lf 131957436039342) (lf 123156577386536)) (node (lf 53330676293649) (lf 909391) (lf 3326223) (lf 1695811)) (node (lf 90673421184014633310388236) (lf 136904298930329) (lf 3539287) (lf 90673421184014633310388236))) (node (node (lf 3288473609) (lf 16711491737) (lf 57731273269289) (lf 1032199)) (node (lf 1261025489527685128) (lf 1630279) (lf 2039929) (lf 15302230060)) (node (lf 11208532131) (lf 132505178579145) (lf 3277089) (lf 117661166649416)) (node (lf 16040452267) (lf 12839366271999406604316) (lf 3408231) (lf 16040452267)))) (node (node (node (lf 4630585349) (lf 132504104607889) (lf 123160269275294) (lf 3408249)) (node (lf 29139004465171) (lf 12685058221) (lf 9150666052579047833768) (lf 10201579544)) (node (lf 85837127663781805736280084) (lf 8560226109437932765320) (lf 17249018097) (lf 105565330604086)) (node (lf 125906229436549) (lf 120960574849172) (lf 3195197) (lf 1695870))) (node (node (lf 1122313) (lf 11363464594523139899412) (lf 7181459491) (lf 11275395112)) (node (lf 117108525703317) (lf 1581121) (lf 15906676909) (lf 10470015004)) (node (lf 14966579355) (lf 15906513101) (lf 3449251) (lf 109964048269376)) (node (lf 10920940888539839889416) (lf 123709622509721) (lf 3490121) (lf 15436906598))) (node (node (lf 139271) (lf 16711688375) (lf 13208364209916567142438) (lf 14227767303)) (node (lf 84022336846697872777953286) (lf 46734143692805) (lf 13577312605488510992464) (lf 136350717116456)) (node (lf 106113677910173) (lf 1958095) (lf 3211543) (lf 14362894422)) (node (lf 130304007577741) (lf 9150593986187843141784) (lf 3244381) (lf 130304007577741))) (node (node (lf 5436219409) (lf 1116998272785121432) (lf 66527500509225) (lf 94568200896536)) (node (lf 119307817394327) (lf 98531217821735768159698950) (lf 25233924200) (lf 11543756844)) (node (lf 24741763391523) (lf 8855446076609906933904) (lf 3309863) (lf 131954818023496)) (node (lf 35737416622121) (lf 15101305037) (lf 3195245) (lf 35737416622121))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a7c45f86fe80d31dcc3cf832d11661e0c38e88c1113a1ecc3b9879f0fb622ec3a9829d06fe1f3c23c84ff0c4a15042de86210a7e17ac30f853d0b9e164c27b822907160cb428c85290f7a0da435780e305ee0c2c16e87c5089e01a40be838f0479038e3c187730f3e1f6c14e837f0f9e146429487bd06d21c7411480e302be039420588710866049c0bd809901fb05f411e40e5875a0ecc07283e081c7107c1d683b307c203f407f80e3022a049a357c79f114e0c2c17b86ae917713f414287730f3e1f6c114832d0c3a187c2a3853d0b36164c43b823b02fa026445d88a90dfe1fe437087c51193121c22548a9854622a2463c05b02592316055839486ff149c43940858ee61e7c459832c80d31e7c24386e1111e1bfc02d8069069a0b74222839503d20264165812c80d30dfc034808502f1230638e88c10d7d230e23984fe91830a3445ec0af115f08a444d489f85ce112244ec229113a1afc14680af11352276457850b0452227c04c84fd0c3e14f42c985cf047a20bc0be82dd1139227e457850d0a1e142c11487730f3e0cb444f828505161d4c37f805b025a0b2c0b181e90d3e05f4432c0ab10c9227e457850d0a1e142c11487730f3e0cb444f84fd0c3a187c2a3853d0b36164c11c88bd02fa1bfc454c05b0256079c08581c90501227e11488c10ea622a427e80ab0c3e1a7c29e81630b26227a460c4f7057e13f429788a90c3e02ac29e869f0b26059444fc239025a05f444f48af84521dcc3cf832d114a22bc04c80af01561afc34f87db116e1d4c45d851905461bfc27e861f0a7a164c45fc7f90dc20a9c1308738917b1fe411c86e102fa1f14249844a91771dcc3cf87db065a12e4289834b09821f3c09686ff041222e60a187f4916f0a740b18519116b0d2c09648af8ee61e7c19688af116712f43e248b18fee08fa457c7730f3e0cb44528229115122b61bb88ab843a13b242bc3d510ad22a611d85930b2e14f42a1861f0ba213fc417846b114f0b7422487c4914b1e7c3b98283051a0a2c35f86ff0fb6228e26085189137221427e48798ee61e7c43c832c842b12f4225417b8ee61e7c3ed85190a461f4444d871d0452050c04c8679042a1a7c05f80bd016a1eac00c817b11431bfc448c28b0c1f2214280417b8ee61e7c3ed85190a461f4429387cf113614a43de832d00b6079c0f4817b03f60864280861f0c4218943e2853d0a7e1504225844f0b9e183c2de82dd05ce0e5c3c1849f0856224210ac7730f3e1f6c28c85230fa2226c38e8229065a026407685010c3e14f42c9823b05161bfc02d81e7025207a4049821503a2002c3e280cd05da113a07dc05b03d10246048813d0a1a1dcc3cf832d048e091407d80d104a609643a987d101321a7c44d88a10d7e052444c48a19136026444c81430252227e1a2889d889e1f1244dc46b08961f1209ec13d0229225e0238501112e03d244cc50101e6225e31388958bde15b2449c5010c4214fc2d282c102920a9c34f82570e712246271830b098a0bdc234488f851608a43fc488d854e094439c488b88fa0da418748898fca1462443c301090a119a442c7e10475220e0d68477037d22064398341065921fe3f082388ba702ac120455d8c66174a298c08300e102ce00280b30a6218ac2ae487d833a064400c4829890a20a2401c803073121ee0cc82f108991abe232846703f2135a318c6310c661642355c6af0d560cb243cc7e905ca0e6210bc21f042e01c243bc229050a08e243ac62d0a6521ce28c84b9065921c609f841e90df0e041d3486d815608ec279839490d711fc28048698992137a433c22910cb210411e48638b860c9a2b9c5430ae5218614586e490bf166411f485d8e9612d43a7485b856e1d4a29dc565064e14ec2e448598936142242bc3750871215605f8853880e0e6a428c7fd047d063e14f818f0495213e14f884d89761462422c241108a164a425c4fb10931504312484786020ec23f6c7ed0581211629e85a305811fd63fa82c08b4f169c1604843896a112a420c593107f14f430f84fc907b1fdc11e483b844e08f241cc5430b2d20de2908748906b15042ca45898c261622415c82b104d20ce21a853f0bd520c63f48518905f0e041ca47f58b4a14fc31084fc8b4f1fd42d3482d832a20922b8c62d0ae120ae41084fe90530bac226482787e20e5a412c4bf0895208e173844e90431f9c30f475d8eba006240fc709032e1dea40ec46d09f5206e17584489033126422448178a5210e240ac7030a461c6a409c4bd089e0d0428c481180ca0c9c2a7862d0b8517b62f785ec8c1b138428e880f0c1917e631185f8901f18cc318480d8c461882405c20302920b02404c193033e0062403c40b0a392016285844910070bb419645d58c6a188c2ea45998a8a1662400c5930fff18bc2b347fd8fe2165a30bc61709e9152603280490a9a18ac2a447fb8b72155e032853b0aad1fe60c282388fef16643fac4ff0a8a18a23f9c2dd07291fc62a185d08fdf08a411d417983d207940bc81d08beb18cc2fa47ed8c42188c2d24537800a0194299862d0a9d14d600285370a691fae2a285a68fd3100c19647e78c5e173a3f2c3ff06591f8e00283270a6a186c2e247e18c3e1f7e31785928fbb1534315858c8fb7102419647d986ce0fcc21a47d785d60e623eac7bf08da1f023e9c4f90ea1) (ReplayFast.packedGroup 6 0x1e0c03487730f3e0cb42e581f5050e0a0c1508515053e1afc37f820311821ef442b85a6850f0a240fa87730f3e0cb435f87db116614620fac1f501221e0c3b9879f065a142c357426f80b6079a0fac0e30dc20a3c3a980690ee61e7c19685d10fb60a84123826f03f6083410187cf0dfe12e402d812b02f2079404a81f5111909be2e887730f3e1f6c03482a1048e0cb4147875304de0a1c37f805b025602540be80e30dc20a9c39c825904a21f440d385cb117109be147875304de16940a182c08b4b01a412385d105421dcc3cf87db02fa038c370828f0ea60cb4096812706960d1402d8059012a223415381a702ee1ce40d1825908921f4423588b88a7f21242c2426f851e1d4c2d2853f0c4209bc34f889f02aa1ef444487c484df01a41378892911301a42e882a101221e0c3b9879f065a12f417388890892148423585010fa1227e03485d105421dcc3cf87db051e1d4c0488783065a1f1425e82e70a32112423585051199224e3e885cb0a01174603482430ba115062a085848b9702443c187730f3e0cb423587c5097a227a144c2890f89150e03285cb0c561532144c0e30dc20a3c3a9828901221e0c03487730f3e150c19645d1851e1d4c35f828901c61b84048878300d21dcc3cf832d0ba21f443e28543897a0b9c2a1844908d6224a466c5a70fa1038e3b9879f065a01a404887830f8a12f40cb80e29197130407d48578286052442b869e9183053c2d3428f80d20a3c13386e0851f0a3c3e2433f867e0cf428c4821870213fc4108392851f01a404887830ee61e7c19684bd05ce1124227846b092a1214248817d03361f443e587cf0dfe081c14788b9837a212e4258584851f06b4129873881230a3c03480910fa2148c3a985d184b21742048c28f0ee61e7c19687c5097a01a404887530a4e14a43e787bd08f20da428086250a8216142de82670dc222e40be819b0dfe081c0e1804704d21a7a45cc2670dc2113c16e82690622011c34f409180d222e4147850f0ee61e7c19687c5097a01a42a1809104ae174245fc19b0495150e0fd82030dfe066c0f4827d868a113a048c69f008e0afc0da84f700d21f14147850f08fe21ac31285410b0a09f43b9879f065a12f40e181c102fa069c125809104a10a3e3b9879f065a1f1425e8069114e1f44147829705420a7c3a986bf0a861bfa3f6c2030fd922ee240844a8fdb1fb443545438506090c225854311731b8412a85d08a8711ac45c428f914e1f443b9879f065a1f1425e80690a3222243ed83410f7a1afc224844f08d6066c0cb86ff0dc20a3c28086270a8615b4454869f04d21d4c45cc203112522a6052838e914f01a412c826b108b1ce415387528fff14843de45c586d210d21e2c5c5064d04f63ff85ce810b039c1d84069810a01a207fc42701e501a63b9879f065a1c7403487d1078a03fc3e24095812a04f2411c7db0fcb0a7428c43c5850a2294104c5230ea503fe03487d10e3a1dcc3cf832d04121afc3ed80ff013202ac34f87e5078a1d4a3f2c523116d0f1613285d081ff1c7407f80690fa21f943de83c50a46147c3a987cf10461b841068845054e0554454482380d21f441e2852310461d4a1e2c7e50f7a1dcc3cf82090d7e1f6c38e822901fe08e403487d1065a146414e82a30ea61bfc1e286e11047098c2e8c2a70e710f162c9853d0b06080c411850908920f141738782878b165c2a185d10b2614f42b388a7072a0e043d983c50d3e055444e482388d6120c46081bd0f96055445c47e584121afc38e822901fe08e403487d10f3e1dcc2908889117e0a743a942098e3a08a407f82390b2e150c2e885930a7a160c03487d10f3e1dcc05782090ea6148c46587bd0fca151c07287830dfe208c235848f0906125c3e787cb0dc2081c45d48cb8b2e150c2e885930a7a159c1f888cb092a125c3c186e1071e09d434f438f82962272104c71d015e08a407f82390b2614f42d180690fa2233428f8521071e1f3c3de820d0412053c37086ff1182065422548cd815e165c2a185d1117e1ef41f8814f1182232e22482dd072d230624784970f9e1b841068844917f165c2a185d10b2614f42c185470f06208c235848f0906125c3e787cb0dc2083445dc1c3037a011c45cc1ad11531a7c13287389047142445383bd072a0e043d9454787a6058624a850881ff01a43e8871d04521dcc3cf832d02fa112c227848f092e0d1419d83410f9e1b840c286ff01ca1d4c142820d02c208ec2c885930a8e14f42cd85a301fe1afc1c788230581227602380f89047050c0a4814f0d3e1ef41eb8438871f1484160814f0f79058604c80af01561afc34f82a303ce07a409681ef02c20892072c29b0a461462034c71d0ee61e7c19688c10fb601a40728753053a13f430f853d0b2602141c7817d0d5f208c3e2438f845208e411e828b013202ac37f869f06ff016c0b1812c81cb1dcc3cf832d116601a4460871d108203920bdc46b09fd03fe151805b03ce07a40e481fb05020b0408581430251039614287730f3e1f6c114832d10ee08ec0be809901ca1bfc151805b03d204b40fd88b881cb05f43fc86e10f8a038e24c844a80d31dcc3cf88c10fb61c7444e87b309ee08a41c5832d0cf21e0c03487cb060a230c30e861f0c42151c29e853f0b36164c2f5808501c61d4c1428877047605f404c80ab1152)) (q (ReplayFast.packedGroup 6 0xb6a167c653059d0c0e1ad8302860b0d6c18245c78cba171a17fc35305fd0bf61a982fc85f70d4c17d42ff85a60bfa17ec2d305f90bee16982fa865b19541964017802e0cb2006c00d0659005600a832c80331dac00c461b8ec2006230cc6890031184e3b780188c231c8c00c45ff8e7a00622fec707003117ce3af80188be31da400c45ef8eca00622f3c7730031178e36580188bbb1bac00c45d98eaa00622e3c75900311686328801885b70b6c00c42cf859e0062195c32b00310b6616c8018800b168400245658b4215922a5c5a10a950c9e2f3832680cb179c03245b78bce16da2b0c61b0ac116d630d85b48aab18b42aa45bf8c5a218a299c62d0a6516f631685fe8b7718b42ee45ad8c5a16b22cfc62d0b3d110631584408a9b18ac2a645a98c56178a0bac5a902e9161e2d485868b1716a42c5457b8c4616ea27ac62f09e915463178550811f17bc04740818bde02022bcc5ef0b7d156e30986108ab3184c2de44a78c66129a1f2c63307c913d630c84f4894f17f425344418be211022aac5f308810f962ec83e4864f171c19341758af605d22a8c57902e9023e2ad808e8103156404040658aaa01922a6c54d00c914e62a88064800b14e400245c386ae170a21ec2d70879188623c86208a930b6444043fb805e1522143c3fb050d134e20488b6835f00cc0d740df8062037a220c2d708810dce1a8837285c30b44170441b86ae134a20cc35508350dc61aa841885c70b441714049805e012217fc03505fd0bf601a82fc85f700d417d42f386a20dc2070c03101c1013616c82f2806f00dc02641b3807606ca20fc35d083d0bd616c82f489af0d7c26b430385b60c0a26cc35f09b10c1616d830490e30d7443848cf870203741d34875894214722a9c55300c9157e00288750abd14ce2998004919b11ec3e044df89be1394263820f1021166e319859a916704a4049812c8c2f18cc30b460782260a022e1c32709a6170c3168606907f203c30e47dd8fba08ea0f2c3470692079219ec33d068e13aa2c9c0ab107e164a304c60900c9229e03281590c13153431585748aa718242a948a586de083c27148a185ba0d8417b831e913f08f42c281bc91270e041c94807898a201a446c1850db1222610b84ea910b221423f84730db5221636684750ef921fe23d84fa90fb1244224487981a2103620583ae870f0e1c20683a48b5f186c2d74873890a11922c0c5f50b01215e11d87fd0725173e27e861f0c5e173c05787dd113517262e48326909302ac41cc0f9100208ea41ac229050a08ea419c0690f5520c6146823a90470edc1cd480986d60c3a310c3690a0220cc31048058bd610d23f1c0ab01f110f621d843d0fc5200e02387ed86d20c422c9c5930b9e1fa611e87dd89e60e4a3edc40b0765161641a85848d5f08443ee80648c1f052c21a45698c4615a22e5c7bd0a521d4a2b7c7c50a9f0304285879f0ee601a43d587e9065a19e440282ed1006113c235839f0a0602643e8854f0e3a08a42b7887d114115be114809901721afc2b6c28d0c1d153e05d88088a8b08a41da428f8c5203e4136c5450add030606085cb0dc107d62a7806481831e7c3b9832d116601a43d587730f3e0cb414787730f3e01a43d5883104da1f44060869f03ea1fa41cc839f079a1e0c023856c8ba3200407c456d81320a0c12280f90e3a15b411488390475172e13687d104c609cc4224277867613b2136c7c50f3e1dcc03487ab0fd20cb425e82ed089220c41cf844f08d60a0c04c824908421c72060c79f0ee601a43d587e9065a16943c180c10e3a2294136875304ea1f4413b87c505da0e7c04c8421884213fa136c2bf0f8a03043cf877300d21eac3f4832d0cf212f41768831073e113c05f80b710fa0a92060c5a50f0607d43cf877300d21eac3f4832d01820e6c1cf83d106861f444188283052e0a7c3a986ff0fda09b437045a580d21eac1e78878884308a444243b590fe13fa144c2dd061909de03487ab0ee61e7c196828f084107d60a1879f0ee601a43d587e9065a07d437083b50fa209dc139869f0ea6055414487bc876b1dcc3cf832d00d21eac14783b48a7b05543de43b583ea1b843cf877300d21eac3f4832d07320e7c08180990d3e0ed43de83c70f06108429e871d04522294307453d818a099c35f81490ea510863b9879f065a11ac23c87cf0f8a12e422443b58132052c35f80c50e3a08a4452889a83eb1e7c3b980690f561fa419681f50e720ed434f842104a6097c38e87d1045222942d28399073e026411d85930a7a187c2e587bd02961afc45988228b970f1c43587828b4b1e7c3b980690f560a3c19644218ee61e7c19680690f561fa40a183b50d3e06d43a9814902aa1afc3de8287079209fc06282a1073e0d0c41841f5836a1e7c3b980690f561fa4196824d03ea1a7c1dac103051f0bb43e2427b89fe088e3f0888e82070e64081839e83eb050c3cf877300d21eac3f4832d01da07d428982230d7e05240a587530f7a0a5c13d828987920a1e21c833b0731088e150882304f107d607681430f3e1dcc03487ab0fd20cb4418833f10e60d2c260834307320e7c11186bf018a02e4094827903ea0452111c1430f3e05240a587530f7a0ed421b842103eb019c03582230599038e09f811480d301a445387d081231234284406981c61b8414787530122) (ReplayFast.packedGroup 6 0x1af42d1817d089e0d14177812d0252024c06645a3847a16542d185410f921dac2c4878083b7076c079473987060fa41c9466b8f3612f4331465385ce21f2317c2ad0ea118363cd866a8baf1cdc09282530ea11626173848508910ea6235847d08920b9c3c042c188e21324306405580aa0dcc07085650b9901ae0908397086a013c16e83610699019e03580670449076e0688250824b0ab43e84053854e014c395812511ae097c3a241d5801a18ba092c5230e8a034e15687aa80a70a9c46a83a9058223940698053024a2284247865c824b1d3c047c48f0e95014e2eb8235024a1f3a028c1850ba616542c4859700a2076c0ea805500a6023a092c12504be1cd420b84b508921ce4110c2c304ed04963a784b50a320a9422584490e7200ac1a2833b0342139c276801303e608840668067022a04922ebc6530bae1d2c440865d84be1cd22ebc48f097e03943a740d391aa239406987ce83971edc2eb87ae81a70b0432e80d3040e2122069c0d3030a2122069c0d3092a08a440281cb0b29034e06987ce9143097c39847cf8e62097c3a540d39092081c0c280d30a320a0c2e984490e72165417381cb8a821dac3e740d3897a1ce2047c0ab045207340e581cf078a172429a8557070a043c069808e90931b9c12f86e48f9f1cfc3aec25f0e491ce6476825f0cf31d0c3ae465d8582194c32e846b0156125424184bf0a32039414182a3018219343a0864f0d521cfc3a683050452011c32887550e92165c2cc889506ca03d43a380d1077a0ec2329c6530cbb197414d874a8cbb14643ac84c104be23b2329c0ab097e1464072828305461aa4224850904520b743aa85970fe20e5c46283f107021d241de87468bf7174c400889c8baf0e04474457b806200bc07a4505830a1daa160c5230a3e0b043e782ad0e9d0b0629182c10e3e14143a585030cc2148c32782090a421254241873f0e9a0c1402384c901d61d1c20882f90af61472075c0eb076114162918505040e1b9c114874b0cc2148c32e85fb0d520e040a586530e8d141628285230e9608a433082090a46175c3a38381082219e42fd86e70516223c42485910b2e00fc023855d0fe217b439f83a5118a228421945fb8cc2148c2fd865d05061aa43aa87fd11d119e6330820908220e04291814b0d521974373888f0b22168c2ae880f0e9a0e9428e82f7098a119232ec2a30bf5175e11482090cc2148c3a0873b0c9a02ac2eb86530dce0a2c44788490b2216540238043101e156c39f824f0e9a11c426484e10a3a0ae4255865c8ca7198429180ab0bf60a0c15187550d52165c32983f1112a17b41e086678cf203ca2fdc4bf0a461d0c29e86a90ca61124225802b05ce064431545d784520824330852302961aa42eb823b111e0a0c29e86e68baf16542d1874d049e1cfc23e8369116d168e2ca855b0b22203c23884c909c610a428e453d8e8612fc224844b005606442ff801500b622ca160c52101560834160443d85fa0e92160c835050a1f7c2d182c1055a14f220bc519097223b21d4c739054e235c33383a904be1c0a1d4c8d704b2199a1b2c4c905f20e042e085d70bf60c3c18683a5075211641b282df082e035c21e46678cce1c02477c4bd0ecb1c343b248ed8e52005c00680150c2123ae1f885ed085d1ce629182a70e721c7c12c881481d703ac20f83ac91d302941f8839291c3011c39f473991c21ce2473c48308952396156806891c70ab438e48e1855a096438e424f8782221c12788468e730ab439c44d788ca135c23348df8602221c23284d783f2135a46ac8d50d05237614e812c91b70ab434245d58a3a17541d248d591aa097c34248d591aa235a46cc3ef0b91235e15680c091ab148c34288d3855a1a7a468c36b06c621e2467c4c70b7d22de2ac855b09ca138c25484c50892119416e82f7061503fe06e83810b22165c2ae88950fe2233c07f839291170f040b0457b911615ec31a465d895a21e2153c2a70cb9225e3cd85190972198a440c29b109919ae28c866b0cc7003433146cb8f361bf414d87070d9521e620784151021218e021815301f11dae023847d03850a9e153876a80a3081402881da8cdf1e1c14d87070cdd20de37886fb09721baa402c755111e0a0c37885190dee12f4375c00d0dd51dce00a85e68edf0e141c9476b856e082406047698e1a146425c8765802e005400685fc8ec312d43a5475f87821cfa3aec017002a00342ff47598a3213043a18707002e18aa3aac0ab04751236246873d87821422391c36710211c1e28c84c100191bae00a80170bb119460a583f10ca222a2365c5190982198a344c017002a186233cc879085d19c6023888a8cdf1464260862f802e18ba335c4bd0f85199e135871e8cc7005c00a86128cc3148c41b465d856e1f4232cc2970e29195616f83968ca7029429185210a3e1cfc3a4874f07e2052c1c7865186d215a4402464386a61fec17f463f892a1efa31dc483089a112c1a1804c8c6708ac1168534868f0d1c1a1839e8c5f00542f9462d85b20e7a315c0150bfd188e23f8896803319c400c461b8cce186a30cc63b0c31184e33a86128c23192c30845ff8c9e17fa2fec6470bf917ce330875c8be3198c2f945ef8cde17c22f3c66b0bdd178e33c85e68bbb18fc2f145d98c8617722d0c6590bb10cb632e832c805b00b42d042db807a))) (q (q (ReplayFast.packedGroup 6 0x9b42bd861d101e0aec16b82b90a9a1674312855b0c3e1f9c39c847b03ea09fc16a860d052a166c2798571070a044c140838109de14e42da85530ac6136c2fa80e10c4603d417d8041028a05c422e82530e4a1cc4399872d090a237a13fc73905ae0e4c1ca83ef0856109c16884df10ea16fa030c06100d105462bd854d0aa616ac2b182e10002010407080f480c30144030815101560ea20a8c4fd0c5209b413f804310c603e40a882b707c71c7c294872e84ff0aec15684fd0c5209b430e861f0fce166413f83a9856e1c0213fc57b101e0b5c114823b047a0a9c146818103120adc13f871f0a4e1cd415c8145113a0dd2030c2ad00c103be1c183e3072503ae001837480c3093402884fd0c3a203c16b86250ab6189c07780610c8a1c0c29485270e261c6415d847b05720ea404c80a50d4a0a74096804f01d607d4040c153010103ae3898099053a049c08584550e0a203c16b860d01d61b8a22ac38307d2103c1f2416f846205fc0b7829505010ea627e861d101e0ae423d871305761c1432282d70c4a156c30f87e70c5209b439c886303ea183437180eb0d4a22a40a583f11042077a075c7130e0a0b5c14e8765065e016c2df8129098e21c404a851d075e10443884061849a13f431385790c3e1f9c314859904da161c30e80ab045208ec11e828d03020624153857b01d609fc0318061008603d407c807b00fa110430b8393072a0ea419a847f061e070422b81af0afa16ec2aa832507ed11061c083850abe03821d4c4fd0c3e1f9c31485870c3a203c30b8393072a0cd417085ab0b5e177c1fb832507c6110428e847508aa070213fc57b054e203c16b827f113a0aec15c83758a9a07d42d58533070a0e4c1ca8313866a0b8213fc80f05ae04c415c82178c12056a075c4fd0c5209b4055857b0c3a08a41538599047a06240c0880f05ae187c3f382bb10c603ac44e82b9042d03ae05584fd0c5209b4431861d101e0aec2bd82290b3208f40c48181111e093416b861f0fce161c07582b90e720a9c2a6806503ea085c2c6857f0a6611fc0238213070a070430b8393035e0fbc21d85be81d702ac27e862904da218c30e880f057608a41538599047a06240c0817d111e0b5c30f87e7057203ac13f814485af0d5c1aa851c854f0b5416b861684ff00c43118656828b1ce40fa8533070a0e4c1f784270b7e131c28e40eb860e0a9c1d48423089e0b74225882f072e1214189842701d6147426487ae81df093427e861f0fce18a413685870c4e13dc07781450c8a1c1438587030a52149c38983e107b61c6415d8307074211ec15c81df0132029404e80a90d4a0a74096804f010207d429987150a761b8c103817f037a069c0d488870e2d0206021820f06de02020efc0f301f2218c02081f50aa616b42b181df01c1051627e861f0fce18a42cc826d09ee02ac114888f047a1f8c44e817d0302062402181450b4614a4373874b06ea1cfa0a2c42307c20aec28540ef89fa18942ad861f0fce18a42c384f704fe1914382870b0e0614a4293871307c21c640a5814502a611ec35282b903ea18bc04e80a901de14cc38a853b0dc6081c0bf81c28c5f1c2c38287390e2a14ec371860d840e175c2eec4ab095a16fa2ebc4e509c20d9c467453b897e1d94173805b08920c6c1a6427f89fa187c3f386290b3209b427b80ab0452223c11e817d0302062429d85a30a5209fa2d1c6f50f6a0f841bac4bf06e914ee211814510c60f84285c2b9060e0a9c1ba83a9897e1ba43778641042d0dd6227831908950a9e334878f0ec6085e0fa85ad0a66077e1c28393072a024e1f782e080a3014404986de82431b44090409381261b1415b86e0824b0e541cb83810daa0ef41f886d68243003400b80150bb9024e12f806b8d8e015615686e080a7077c0968129012600340664051854e014c2eb87d100a21f34035871b0d3a1ea409081fb112e18bc0558229050608ec2c8880f0f9a1e6c44086fd00aa1eec3e184b50cc60de421b880709d5048602887cd00d61c6c44b862f0d3a1ea40558229050608ec2ca85410f9a19d43cd88810dfa061402a87bb0f8612d433183790ca610dc21c878107ba011c20e81c3042e11ac2764055853a1af405582830476165c2f687f10ae622540928863115223a40a583f1082210541c280f30242015421a4051821a01443e8412581560a0c14e823b0d7a165c0a588ea80a301ac34e87a900a204943dd871b045202ac3068283053608ec37e85910b2a061440785410ed61e043e1866b0f36198c1ba8589086e1f2420581db89921472028c06b00a2049610386ca80a31ea434e871b045202ac3cc86730eda0494141829b053a08ec37e86bd00a2165a092c60d00d701ac3e68527021b04943a8406b8e3608a434e87a901561e64339876d024a1d4429487bb00d60a0c14d829d04761bf435e8597040e01460a583f1112a15cc3f885ed0fb203cc08f83930e720434087838100a20384255853a80d71ea434e87370e3602ac09287510a521eec3e882290f36142c33187c310fa08f42cb85730fe217b40ed81fb040e1bf41d486bd051a052c1f8806a875303ec02d819d032204b409480930c25076e3d4869d0e3621f41d480ab0b46076a43ec17d030a113c37e8849868a1f3e16381e883b708f444f8597034e22540ed45a38d3a1ea438d80ab0296) (ReplayFast.packedGroup 6 0x203c16b82b90c4a156c30f87e70c52166413680d50af60aec0ef81f5028a024c15681510506075c381829b053a1b8c35282070461054628c84a9039a06ec0fd82cc812711ec280861d101e0ae4314826d0af60aec16b80d503ea187c3f381df0c4a156c2cc8739012605540a5820d0506075c0a886a4841b146425485d703f60b340e6414588f6140430e880f05ae18a413682bb0af60ae406a81f50c3e1f9c0ef86250ab60514156820d052e0a7c03981190dce08c608885dd0375083628c84a9037607ec16681e38eb204620ddc57b0aae17340fa81df09ca138416f82f3098e22742df8111042d051623d85010c3a203c15c862904da15ec15d82d701aa07d430f87e703be18942ad8739012618340aa814b037605143ac86e682a30a0c14e81510e05075e1148754839b1d2c38184bf045220120a8c47b041a05542d34119840e0834373405d80a20174469869f0d0a149c34d847b09f218a42cc815101320464340888f015e19fc33d829b025a015c02d81c98d1e1a220c7c2b70d05054634f86850a521a54293869b08f613e415d82b90c4a156c30f87e70c52166434686390d0e1ce408c86810452223c11e867f02fa1a5c0c08189097e113c16e8395072e0e141f78533000a17240fa84c71149049e25f844e8233018434240eb89ca175c1b781f480c30adc02fc2530d050176028806101d6029404e80a900ba01a427e861d0c52203c2c5858700e6017c08982ad02a1025600a801880bf026423d805f0086083c08c4073855a0cd202fc2b908f60b5c04c82ad05a2049c10380238d521cec093824b0c9a04b40be804f00461dac0de873f00be14cc15d81f480bf05f40e9874302d607340d485ff0346075c3a684a90b12005202ec0a9013a029404c84f7084601a427e86290b0e0aec156833500be02540398043031e046423f847506260cd4354852f04961cfc093874b0e9a04b401181d3096a162402e418f813208141898127866a1aa43a1824b0dce04b4011818f00b618aa08cc1c302fa092a04ac0a5066a026427b83130d521d0c297824b025a008c04a847f0e961cfc25a81930bfe194c00a4095813213f430e880f05ae029419a8313056e1c7c3548127025a13dc125802302fa14bc31485870ec2025415c87430e761934054809d03ea14cc0b585ff0e96005432982510e7e069c02381be82170adc39a405f89fa187440782d70c4a156c31385ed0c52161c21184f709b611ec2978253045e042c02f804302a6083c1b781c3038210cc271843502da103c263811882170cd4129822f101e0ae416b82bb0b3608d415b86490d4e07d4093859f0a66042c118873108aa183414a86e50502066c25f81c9058e078a117c2a7045e1c8219ac29705421aa2075c06100a203ac03442df86660cc41cb41bb853e0a843514175897e1f020b7c36707de139419b839682b70d9c1f7842c81d70ab4075410f87260cd41ca40ef81de15342a985db0bca0dc41c0882f07260cd41fb40eb89fa18a413680eb10c6056c06ac4fd0c5209b402180f900fa01ec07a80630c3e1f9c0ef861d0af618942ad858708f613940e084e303861284264816d01aa13cc1178233072a06bc01085330af903560b681df01aa043c2de85330042061c1cb83390961043e2be82b7035d03560b6838501aa185c0d785550af903ae08780eb02b7044c0a8c7490a4a1d3a089c5290a4e1ee2075c4fd0c3e1f9c30e862904da0aec2bd8113113a03cc07c8041056e0ae40754119800a2362075c1df101e0b5c0fa815b101e0b5c29c85b50aa6158c2ae80eb01c20e0420883a50c2e147422982fc82270ae427e861f0fce1ce40ef861d101e18a413682bb0af60b5c2ae81f50a7216d408984f3045e08c41198393072a14cc1f7842705be16fc0a8851d099e10f2089c4fd0c3a203c314826d05760b5c2bd85530ac607d42b8854d0b3a16340a5861f0fce1ce40ef859b046a04642778381070a044c15b80e10c4603d4020853302de0c4c39f86a90e8e0a840ba846b03761d2c2a8853d039a1b9a0bac16f0b0e0e8c0ba81a703521d34443874a874707340b8821303790c4e293827f856e094c39a41198e72077c40782d70726185c1f784270b7e128c28e410f89fa187c3f3861d101e18a413682bb0af60b5c23d82b904fe043c44c889d01f2010415b811882b708c411985328233154c2b1854d0b5611ec07580e110420c4c41740eb83be03aa087c4fd0c3a203c314826d05760b5c2bd82b90aa6158c2f280650afe15342ba81f508f6187c3f381df0b0e17d40ad82d10222043c27884f3045e08c41198393072a14cc1fa802105be01042df8151037e03d426381af0a3a0e8c22c410f89fa187430f87e70c5209b42bd81df101e0b5c23d81110e960aec2cd82b7021e0f8c299804101ea03841c088210c2e0fd408c811d0b7e1294140410f870a043c08e839282230e0c08883ed01de0f921f1c4fd0c3a203c16b861f0fce0f8c1c0874701c20dc4311851d0e7e1314264874d060221ca1f1c1df0726185c1fa843f0b7d043e0ef859b070a043c1c9861705020fb41fa84a50b7d0b4615b825307c509fe27e861d101e0ae426d861f0fce18a413682bb05ae13dc2118093028a14ba0efc2d505a20e52049c0f9008222742bd854d0b5611ec15b81df1042024c4174145856e052c11a84fd0c52)) (q (ReplayFast.packedGroup 6 0x8c216ac2d50881077e0ef837481df0d5407743fb86aa23421abc35707f50f761a883dc81b700c406d45bb86aa21e2118c355046111060188440804706d401141f9845207e2035c52700d516d625b86528b4f00d4321449b896a126a049c093106d168e29388808b3f1bc437543058f36198a01ec03d0609116e0cf845b08910a9e06e82a68a6f02b404f8181041614da2cec7090ad21c422c6c0c30c250c5e1d98317075d08c6208840f0461162e20187648b0b030c05c85fc860700f4181457d88220f922bdc29d0aeb102428c456988de1324067455f81d20eca2aac36b0865154615186e68a93148c28f874e8a5b1f1c296874c8a87148c3a2453d896a152422741a58012004c0d24531815e028c34840cf85f2104406784ef0ba904e609c853084fb0d2c13e453b802a0034063452b8dca0614362450b844e0ed227ac0af104113c604d823c87d70fac207842e89bf039c1dd83b089b30a4425dc3f10b9d129604f823a89371204224407580f201d4219445d88ea13ea22dc1f3009911661dc839a88af029c04d853288ab0be41d541cd8a56073221fc09d015214ca21ec5d1048110ae1e68858883b07d429c85330c66026c11d43fb899a131c40843f786d211bc434436386c62042044c08901bd0fd623782f9061d0fb60d8825087cb0da4219437186e211221f1c38107490f761b78722878b02ac2fd41f3891e112419d84ed09ce07cc26c43a389361cf21cac0a3071d0dc6015804c81ff089c05580ff0ea90ce61b4847d09c50cbe1e68090864f028c12042f386d2139417986148583104416040cf88b217e431a81d48197032c00480ce862716143b542f38b0e1daa168c49508910b36314826d071d0b1e29081cc854f052c0794295896a152422442818926210a121c7fd047508ce3ef87e710d908c617d85b50789080e22d84590356080a108c597041b22542f6866684071fec17d41f9814620c206dc0db01ae14da0f1c5690bd5076623b82f9061a0b7422441d5882214720e7c46708ca07e40d941cd877a14220e4c83f09f906ee1c28394830f08cc1c284f482eb13cc1c28606828b121422540538516226a028c02300a219f4369805308d6015436384fd0db218a42cc81450d8602ac11481d7047a0a2c0be88250d8105160ba86e080d70a5c28c84b90241014e369867d0a0218a42cc806b0da2235c36386e102ea1b0c0eb828305160a3428c86c10d42130402982cc80d71b4c0a2852700d5051633e86dd00aa1b1c29486e10dae0514055817f82ea1b0a0a2c50105760ae436386250ab6189c2f6861f0fce18a42cc826d0d9218f4367873902ea1b0c0eb828b028a0dbc0a980f9086a01dc1f780eb09c6131c0b7c3270c0612c20a2c5010c3e1f9c39c861d101e0aec15c86250ab618a413681f50a9a1634108816f0b7e131c271851d06d210a40a2417584a605b615b86c4828b0ae407c80f3056e14e41fd85610002007c41780e08223070c0b681c081a7150c179402380a2008c34880d302221a440a282830a0218a43f5859902ea1c3c114888f04761bcc05182a30d6105d61418297053e0a843a286f310161ac20a2c1450a31034e069811188fe11d423d87a30eea1e943d384b50b120172069c0d30f56044438784fb0c521664156888f0e8a0a6c37941118f560a5c0ba40d38f56034c0c3870f0f5613ec3148599111e1bcc31385790452044415687450a521e8402e81bb047a05f43d1817f089d06ee04c80a3118e1ac2088c4fb0c52166444781110de5034e3d5814501a6061e3d3852702eb0ab43a240d380ba1eac3c2875b0cbe05d4379820701a61d1429487a10a021e8c31486270b0e15e415c82bb02fe113c224817d033e064c0de81c30ed617cc02080430eea021c29c84850a6a06a43d2417f85ba0b9c401877482eb017415687450f46066c424844e828b1e8c25e805c823720342804111898201763c381d48047014402e8023022211fc23a847b0d2e1a2c34c869b01aa12e42c441118d3e044414184fb0c52166408d86810452223c11d867f015e0a8c33d411b852e236a088c51901aa12f434b40d58d1e00340e4402380ba008c0284073840605242d34023804601a406a80ab014a055403981450d49035627e86290b3209b430e880f09ee04440aa828303ae1c64323870d028a1a9415687030e2a03543b286530e1222a43898379086e10e420583dd0a3a10742628888822313f430f87e703be18a4136857b0c3a203c15d82d702aa0a5c14f807302220ab43a786e702ea051c3a5817f057207d433c832f0ca616fc08d873f094222a428e874908160de421b411b89fa18a4136857b0c3a203c16b82bb028e0ae40fa82ad0e96187c3f381110506077c2c5859b0b7e073c0ec8187072a0e5c279811b0501061e16e8243089d05fe27e861f0fce077c314826d0af60aec0be818702fe113c22582b705ba12441ca873f0882188a0a3c043028e03e20bac2ad10b9055628c815182a212d425e80958f2e005c006809482a31f043c884b9002e00343b940d58e3212d438a4093897605d2011c0690126026405580a5013a02a401186a501aa051614e82ad0e05035628c812d06961d92011c09908f6140430e880f05ae0ae431485870b1601cc28c82ad049605f40118253056e23b445a86a68047078c01180430385024e23d85010c3a) (q (ReplayFast.packedGroup 6 0x1044154886f05fa16e42b281350119019602a810d0e9200043a986c70e060e2c27e86270af218a42cc864d0e761d0427b8451060e11fc1ec83a104520aec44d8239014202c40c08375000a0ae42dc85e50a71000602a87030c1a043402a87490ea61b1c27e86270bda18a42c3861d101e19343a08451022e00043a283bb079e0c0c3a3873f082211fc03283e5085e026c219836b03aa07b403782bb0aad01be2f0860b07f20c9420d40658e921d4c3a38411022e19343a080ed03aa07b426280630576229a031c07b008a17f40e04001822e043402a87490ea61b1c27e86270bda1874407855d0c3e1cec3a08451049a03b40008063060e0f0c3a38411055221bc17e85b30b720f8c2b281d5094604d40c380de80c70154363811700020e2c086874909fa189c2f6857909ee0f6439f80e708fe0194031836b0bae10cc17b87da80cb015415d875280c701543a4810d0d8e1cfc381875309fa187c39d864d0e821d2c1c584f707b20e8408b80010fce18a42cc8451111e1b9c25f82b90aae14e403285a70c0a163c031817d046e0dd422783850fe5018e27e86290b32223c114847f0c4e15e411e80a1016214d403188b904260da431083910615018e27e86270bda18740b881730c2e0e3421784350c420fec037851b094d000608687490ea613f430f87e70c3a1574228824d01da018c18383c30e8e10441c082a910de0bf409785b30b7216b42b2808901be043c417800105c1018e1c5874909fa189c2bc86290b0e13dc228824d07b21cfc1d0847f02b2018c03d80450bae04440d781c082b31d4c3268741057605642bb82b90aa5015602a82fe850b0dd4142409f845a027c44d42ff855a1ef20d7c1af05fe16dc2bf43e3885e026c1f485be80ab015415685a4811b022406f808d11350aa620883e2850b16f411c40558ca6043447184fd0c52166402a8285055a19dc3b8879d0f061afc23f8877055220d446082ab0a6d194e086865311ca0ab43d58059820a101c05f812d00b2040c176834505e9194e27e86290b320a8c156871d0dc2223c37f4059801a102402c812c8c930a14361410d84ca04322e1c1ed0b861472323c48309ad0d7e074835f012d1916176849a8c87100c06a4639897a005a31ac3bb1065087e10f84ec8c5f003400a80170bcd06c60d88466810b00f4042461587fa184e17683988b1b02e42c6460d850a0a3435446078806177a301c4bd0bf7003400a80170be1177e00a800d002e186a2e3c47f0ef50bc600681a085db0bc4176832d865a005400b82d88a7b005400b800d0bdd14ee00b85a089e30bb41cf43298b320ca2259c4b906ee139a257c4030cf10cce19987488037006c2ef4139803604e222cc01b0a79115e00d853a852b006c14a400d8036003200ac01b00290f7e00d8706802f006c00b4071803601c21afc871075d0d762cc80fc80530e64014839a86b7100c18243598a461d321a7c3b70fad0cce12f872e86530a0c11c43238592008a18cc561010e03820e6c48f039905ae16e88c4823712fc2cf40f78f5e11643d2409b885e0ccc2194081880e100c355406f895e0c8c259401b8c2a184c12d801b0da101b617c83a48037184c30387430c0618bc3cd847b00360a5c14d870d04f61bc200dc6070e86097400d404f823618d200dc62f0f361e7c30186070e8611ec0da84db00da0d641ae83290d1e1404314861f0c4e16643f382b904a61c340fc8229111e1aac37885fb0f1a0aec18c8115003605ac027823d02fa1e4425f844f08960b74037853f05d6127c0d8860c80df0f9c20383970f0d013e30187570cb60d3c04c80ab014e026c3c38535080e14e4095804f0101006e3cf862f0f36180c23d8501057618a42cc888f0de20ca40fc86ab04520ae42c3826d0eae196c1ad834f06be171c037801b034e11a43ca81a904a2034407b84570a7206e4278853486331e34317879b0c061e7c347847b0a0218a413685990c3a203c1ad835d06be021c2af878903aa13243ca84650c7202640558787080e0e6c1cf831907bd18e63ab865b069e18e411e406f80de0744301862f0f3611ec03681150b8e015c321817d004e06f409581fb0a2205e2321c1e7097e1e422b6c2290ad918e61ba88630a7116f62de82408c67203c0ed462f8c0e1d0c12f86128c071e443cb860306be0d640a8848f0a3e139a315c1850481180e30181510f2e0d641af84e70a4e18563cf82ad0e85180e3018607855a1e7a301c1510f2e0d641af87430c061b4410e86068c071e6c30186138e520adc3cf460d86b60d7c23446038c061d0a304c24107ce0a0c28c46078a4e13aa301c46b0f2e140431485990a4e1e5c1ac815106be13ac10d86f104a6223c38645fd834e11a22fdc52902ce100421b418b831a062c26143bd87a60ef418145f98f4602ac34b45f3835a227a2f5c80101e5179617f85d68bbf130400b45dd8db21efc23887c08bb71f0423e877a8baf0114404445781ee03d422b81f48ba3100c47645bd815a18ca26ec3cd0fad027604e876e899b13742668435085a054c2dd453f8a3212de1648050888311ec280853f0ed5105e2938441082d07b60f6851c81ef054c02180f688df1f9c3f44441881223b21c1c5530ac603821bac189030214d21b2c05b02510d561f880af0702215a169c46f06c907ce25b81f282eb0e0c0ba423185a6) (ReplayFast.packedGroup 6 0x6441ab85390bfe075418c41df80021a1405588670ea106be3148599013505c615680010e8a1a142c98751053e05c40bac2850d8d05c6000868501561d242e985970fe2224c3a3839309de02741cb85910b3606ec2f485670bee164c3a8864d0e82218c0ff874b056e0ae415d871f0aae07d429c85b90b6215c42b0817501c203d402380410e7e0b840ef82fb049e056c0b881af0e990a7e3a2829f0d8e1a142c98751050b0adc142429f8e8a1a1405587490376159c431860d0e8a1a1405581bb0ace19343a08229056e0ae415d823d0a72165c2b087f1013a224c07080f3028605dc01142918e9e05f43a5885d091e112a11bc7490e8a0fc435483e702fa08d40c28237019a1b9a024c397086a03e403c82df06120dcc024854b0b9908960c2855104490a16131871e819b193c33c805b04de03ec0f781d10026002c066812d027204aa112c17d036a06143a586e7097e19e4011826f01f607bc0418224846f06143a584bf0dcd084e141860d10ba082e2ba867883ff22540a5838f0ebe083204dc2290479000e0ef800301c21044417809b05c107b61f783670869073e20480d483771f7c237401d803a02ac02180470302077a0c3c077003a1072050c0a10486061a000c1050002211202bc0570d6506be28d846082e705cc3a54135814204d20c3c0a1037505ce15184bf032a05cc0bbc4090cf105ce2258519092614ba0aec199031a18420acc3430985055e050876e829f0a8c426407f860601fa09dc4ab07b904d61c288568223147c2478294815b064c056410d85da0e7a012c02505e901fe241807e821322143e484770f0101fe0e78467001605dc31d407b80f601fa082c00101bf0ab400240ad833e1842034c29f117d001615b871e8003098412b80050e3a099400286e10ea61f4403480010d7d01a63de879d0ee219dc0a7829109fa1fd4056862903fe166404682ab0a71000600080050f56001403440cf8322049a002c261000902ce2ac86248163207404fc83f03b50006000885480eb003402640598b02117a002c2650009015e35c86bb0ad21ab2002c09f04ae0ab4002874d0d8e000438180570ea213f43148599111e1b9c15d82290c4e15e4326873b0e822154354860d011a08e40be874b105212fc227844b0e7e22ec16e846b0e9e0ae41b48539008a0c4202bc2ad0ea21c0c36380050e8a13f4314859900ae1aa4057806e80af1d44381874509fa18a42cc888f0dce187440782bb0452189c2f685870aba1d34326873b0e8203b408b80570e8e10441c083a503aa01640f6861705ee13141f783e9094611a423285c31022069c235820f00ea070202bc2a30002039c1d7840b00ae02f405a83ed0bfd015e000835f01ce045c326874101da01641f383ed0bfe015c096812b02ba0452056c20b02ae1fd2002c005013f0ab43a4408d850a08b42524085896a02ca002c257010a0ab438186c70ea21d1422e86290b32001404c80bf00df18343f74005855a1b1c3a882570e0602143a2845d0c52166430e880f057608a431385ed08ea193439d874108a2000405887470822075426788530d5218342b6809f047201bc0568181029a00141f5808c8167124440d40b181ce0ec401e83af073a0c5420f813b021101fe03f8432811302043584085855a1b1c3a8847509f618742ae808501a2039c0448746810b0ab43a882570d8e11d427d861d0e061d44228800101621d1c042880f081a076c3a7874b0b6a19e2000c2610001019603285e88127167438c40558ad20062000c25700020154132875080cb1f7c3f387dc80b307b4217842d026201f445340018002093407680590e061d0432687530d8e1d243a6847509fa1874313855d0bda024c35480b30e8e10440828745079e1cfc17c80cf00ca0eac1d284d1071204d42a9856301bd04161f884f481671aa43a483bb0e8a183425d409380b21d243a986c70e0613f431385790c52166430e855d00021d3423a864d0e761d040498747082202c43a283cf017e101c39f82f9019e0eac1c385d7099e13441cf82dd026a0d8c18540b18e921d4c27e861d101e15743a68381055208a40ea84530c2d024e07383c3007a024c37382a3020a0ecc33c887108120d92049c6c7111e1c0a02cc2ff00020ab438e86770ee21e7437087cb09fa1874314855d0b32016435f814f0522136404f82850fea1eac10581ff07760f3c29c87b30f06104c09a845480b30ab438e80930dc213f43148599111e1bfc27b80590b4a0f62049c2ad0c69023604d85c880b30f3c15180588003095c0004089882221ba031c3f1015e224a000c261021a015438187410e7619343a986c70e9213f431385ed0002018c35484bb0e8a0eec1e787470e7e104403282bb00df13f43148599013e0a1430e880f03da14e2032c14d0aa9018e000810d00aa1d243a986c70e0613f431385ed0c3a1574326873b0e820934076811700ca1d141dd83cf06061d1c39f841100c610cc1b5806f074e0aec27e861d101e02342b181ed0aa501be27e86290b3213cc1c4889b047206240c080b280c711fc20884fd0c4a156c31385790c52161c326874100c604c403788a680c701ec022836b00c6070c18884c502fa061416e83390e96024c227406f89fa187440781ec80cb000408680550e921d4c38184fd0c3a1574228824d01da019439f83c30e8e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e92042c109010a1df21a8c1090efa061c3a684db045a1c5c296825f11161ccc3d7822706aa05843d24109830e1d341a881090db609cc1a881090db6124c0c3874d043a0c1c01e822d0e2e1f2425a84e9098a08a43e584fd1136187405780a3101e1e9434c81d5056e1ebc26f873286a3061c293874c861309d434c4109860e061c3a6822d0e2e0c243e4810909fe18a42cc8351076a1fe40be86f906bf0a6c1054351845a08a438b4331845a108438b4309830e1d3424782750d32052c0c3874d045a1c5c11281850df20a6c14a4225808e089215ec4030a7908b61a881cb8e660adc3e5401f8296007a06cc519097a14f2020c0410a7901fe03f853c80f30ffc29e401f87e2029427e86290c3e189c13687e70bda03e407988270e7210bc1ab830900f2036400f833105c216ac2d4854d057a106209ec4230f5e072c09e822c86b310443e5435787e2183a1a8c253055d0ac63e582ad06b10abe0c3874c845702fc46e4187855a1f2a0a4c7930ece19b43e58149014613f444d87f50c520ac4157822b0b3209b4120818701f10d160a58224867b169c0d6803086730a74105431586b6225a175c2eb1036113c235817d06290c9614e840705eb14641cf8347001a0bd218cc28301a5070626581ab08bd023e10781c080b306140de404d8a9201341928702809b0ce4363874f0e96123c18c804d0e8a10ac1e883b90e7e1a1402c8746809b1d2c19c874f091e023c132804d0d09023e11a83390e9e09e404781df06310ce61428752865b124414a432584b2216c38f40a981521952069c22904710166023854900b2034a18cc5490a110b4e0018752858f10441d542a78cfa0a0c14d82970cfe1a04152c229050f06141da420b8a4e11620ecc0030181041633c84af097a0e7c080844e81a717043a7885d091e0764322874c80b3058439f8059050e1d3a02cc58704da166412784bf01a61d1402c86a90146041202cc40700b1034e25f80ab03ae01bc141820a809b1b1c1c580ab0c9a1d043a980030a420b1c28485470e8e0ef439f804d0c8e011c3a7874d05a616642c3824f097e034c037424f8dce046428242098a42000c104422d814a0a9a080c74b01320be414182470e0605f415286c702021d4412087df0c3e21fc3a787d308ea11fc3a6873f05d6126a080c753049e0c943a582a50d8e0be414182470e0602640be81010d0a0584120873f0b2e165444a854106321aa4082c38f045a1d22080c1010209093e1278521020a0822127c3250e960a9436382f90506091c381809902fa1a1412085970b2a22542a0824f0e7e0c64354838f0cc1093e17c824f0e950c963a785490e960a1e322828682c30f340b0428783e619e2080c3c90846198408082870cf10a96152818d0e950a9615281950e950a9617c8247004e17fc05c82a485f30be43a54319804e05f405f80b90d0a17fc3b581910231006e00d8518862b13ec3f0824085f3091c381809902fa0bb433c8229080612f430984490a3211ac281883d0ea10b961dc839885bf0ab437e85230dcd05be27184e5094205ba155c3b3062e00f2154c3e70045047e1f8811e81bb02ac0ba80dd0bd5053e2008525029d0a7e0a1889c85230dc42254263856e1caa014c02907320b94196424f8a2e1372091c2ed069a048c1cf423784da2272116c3c90c290896051843c8427166412041ff804a0e7a015c02b05b107de25f81e585da113a0efc3d7000107762b48692826711cc3bd408b8266022c018403586a200d2017c4c709990076017801c806b00bc01a40a1845a0282084c1b5021107361fe8606804b0d1401241b1856e1cc20bac2270ea90136026852102e905e600a800d0a7501fe1ff88a2809b1484088848f096a0734181844b089200ac026837903e613b403f81dd036206820bac48f096a073412c807f08b6112a069c40100b30a8c28c40358086011c0694033806a00bc0198059038105ce25e85de806300c41c14171808e11fc0e140e183ca0d2419e81f702f1033627e87c2813b1434011404189721462001c2ad00060334148800300020ab43a2868501560104314861f0b3209b43f3806f05720aec0eb828305161b9c04e81730d8d027634287450e9202ac326873b0e8206040c48863046e07d404e8532819b000c00082ad0e92038415b871f05720aec06682630d8d04d61ab851c819b08a43a28685015619343a080cd0d521834037814b1072165c3f8801c819b136c06640e1855a136c00180010e8a1a1405580410c52166407086c700de075c14581730dcd03863a28685015601bc066c1770449000e156874500061b1c14281de80070ab4001874f00021d243a28685015619343a08229056e0ae415d823d0b2e1f7c44a87f10bda187c43180410aae14e42a485cd0ac2084c06683e707de152434288630e9e008c0a1889d0e7e0dcc1d1843308221d1a066c0ab026a224c070874701ea0e8c470404189fa1d42001c2ad0e8a077c0ba8001055a1a143a28749019a174c2cb85ed0fe222540b883e7015619343a08863004608a415b82b90576050c2ab8539078a20e407985b10ac2010400140cd855a1d140ef8175055a1d2c14182ad0e8a00043a4817107e21aa41f483ef07ce1a14055864d0e761d0411a802304520adc14582b90576050c11e86e70b22165c25f880f112a033443180f3033a) (ReplayFast.packedGroup 6 0x6ca0f6c2930c55078e1458229080e226c04c810d0f81075e14e840702a9072e1458229030a11fc1da41878e3e1a9c20b873482eb0ab42ff816f84a60adc308415b800e026405180810c590006464800082a7114415540918122000202bc45100ad053e22885dc8293135c0004145865e000209ec49b000104d622881f2824f1624000410f828a000207ec8e7000103de246800081d7211c00040dd88c6000206cc301000102f626a8000810b120c000407f8916000203cc487000101062428000807b1224000403b88d2000201cc46700010086228803c80231204000400f88a2127a003c0210022001c00782b70bc50086325803b00720942001c153086500060c3874d00420d640008099000608b445787168003061c3a6802106b200043db81870e9a14a401080410f4a000c116871701d622f435c4041804200043db8041030e1d340b483fd102e02f400087b707fa01041cc400380021edc0c3874d0a52000a020c02100021edc116871707aa0efc1eb83cb0f5e1f243d2804100f2221403f838307ce100427a86b880ff00043db81870a521d3203cc021030e09c43a64041845a008400087b707961e941eb87c9030e1d3438b85290452226c04c80af01d61ae2010c2af0f96008412d80788043010401087a48083010400087b70d3223943a68529045a1c5c00181d68083021442087c880431efc36d80210fbe187c00087b707fa02143e4861309fe0f1c442402180021edc1fe80210f8e14941c18699045a1c5c06c874d00fe010437c86b9030a0c9a06cc0010f6e0ff401087c70a4a0e0c1168717010a1f2434c80d90df2053c0a486b881b308b44478716804302143e4847b01b218a42cc82af045a1c5c03f802081b3021427d87c880ff00043db8529053601fa05ec33b0a7902161b882ae80f30adc399400380021edc03c83828003000c34c84230002072c001825d0d31008644786f88007000c01086b88007000c116828d0e2d000e00180850f8e08b438b82af017a03643e4889b044e1ccc12d86db08f60cc205ec22d0e2e028c05580bc81b3000c06c83650d71036615782730db6000c1f380850f8e08b438b814b01b21df42e281e3072903660a5822d0e2e0abc12f873300060f9c06e80d90f4a04f4108817481b30af400140bd8f4a101c35c402186ca000e01087c9056208b438b80fd0d32000c01087c9021e1e9405e83cd030e1d3406c86b9014608a43be80f707060c2206cc0d90649043e01087c9070603f434c80850f8e08b438b87670cda2394055874d03ae16442cb880f112a1fc439c81270702043c13986db10c6030420882bb0269049e116871701fa1a6405580210f920e0c472874d03ae165c44a80bd0f5e0f043be81270db60e3c3df80d90d71049e4728362817b00843e480fd0d3202143e3822d0e2e02f43d288e501561d34291825f07061ccc0eb80ff0b2e22542bc8509056a09cc36d88630566169c338863f0ef903f601083750f9103ae269853c804300843df40bd80060e6a017c195024d008600180210f4a13c429e4021855e08b438b802f0db613f4314859900421ae4001888f0df20a6425f85190a7a02d602d807b859204b2017c22d0e2e00bc34c80ab00421ae427e86290b3202d4399883b02fa01ec14188e50e9a0a2c37c8219097e03ec29e40b591ca0d4203dc02f0d3208b438b84fd0c5216640eb402f884609c40004021845a1c5c1f880210df2008e14985ce804308b438b80af010a1f1c01086db08f615b2010c22d0e2e13643a680850f8e06d4416846b093213e43be862706d217b41ab83910d31000e1c287c9010a1f1c001847b0db60e343ea819508d62092001c7cb06d61e941c287c9045a026438b80850f8e13e430f87e70e7218942ad86270bda18a42cc838d0846000c01181ed0536008421a83f10d7200bc3df407780ee1aba017c1d3045a1c5c3c98767097e05bc29e81fb045203f407d402186d608b438b83850f9202143e387a509f20aec01186270bda07b403d80990c3e1f9c31485990f2619b41b4836f084a0e5c1c984f3057214e42d782e1004208f2011c0b502a603b41b587a5070a1f2404287c709f2187c3f3809900f6109c1cb842902860aec15687390c4a156c31385ed071a074c3c987670cda008c15c86af01d6138c19b802e816b0dac3d283850f9213e430f87e7013201ec213839705ba0e3434c815b0d7202f405a85ef019e1efa0adc3850f920264116856d0e2d01ee15d836b0f4a0e143e48099010a1f1c27c861f0fce1ce4312855b0c4e17b430e880f071a074c3c987670cda056c09a836f00f605ba1c8c2710db50e361c287c9045a026438b86f9071308a4029438785ce20621c2c22d06d61e941ba80cb11ca1d3406c87be870708b438b82830a3214f4260828b0df10dd6211827500010dce0c2885086d70abc1b587c906e3097c0e5435984ea1f22184c309010a1f1c1168717029608ec2cb85ed06b20f9206cc29d0a4603621b5c22d0e2e08a404c889b051a0a2c35c86f9018602e42f787bf05da033a020c29d080e01021b2c4090a790d8e139874c81bb08b438b83c1079a1ebc06e87a486a3096c3a640858f7e02140c3874d045a1c5c1a8828d0d7102163df81870e9a021435c8351896a149c2bd853c8213101c25a85270fc902163df822d0e2e0d443e480850976)) (q (ReplayFast.packedGroup 6 0x26e2a7809b092a075615b875c81370bb411a8213022e0bfc227817d08d6026c1cf82cb06b5026e17682350426045c17f844f071611ac04c80270136031c19180ed031a00ac020856d0f01026e04c82ed046a084c08b82ff089e05f423580150806184c04d82cb0f01026e17682350426045c17f844f02fa153c23580410932124401d83b701361f343d8828d09920754318824086470bb411a8213022e0bfc22780270716031c2d080ed0082126401542ff85da12f42888015002e0034309839f0b420f3c063421385da11ac04082ff073e026410984bd097e0c26335859f05d708a4448421385da02041cf809905fe113c01382130d5a1e0411480b90b42033c44d828b0dd9084e176844f02fa02041cf80990c260e2c2a7846b046a010424c849100760d3c18d802b06120d3404d87cd0d7a1ec4264857b00b6075416f86370516084a04dc235071600ac176844f02fa026c14182ea86130c14355829d01350c0625e84bf0cd60e242cf42ff85da02041cf8523092a1ab406180b9053a168431c851883bb0b8429182ed0a9e011c0ee82ff01020b9402b81d7053a15a4301851885ff011c1468395068a15ac0be81850ab6113c37d84a907ed0b860e681730c25077617684bf01ca113c04081cd02fa0a341a2408983ba03b402e86d3097a02242478523092a1e9c2bd87750d62011c298828d054e1bcc07283410392113c0be8344854f081c0c2831303d90226369805d03ba03b43d48089054e003c3ba85a303961bca153c7a903ba08a402e84bd08d60b9c22784fb02fa18a4194809a83bb153c11a815b0057153c17682d10056123c24a82750d36190c345861305ca07740b9402b85da0b442a782a705c200ac12e82f1856e1742170c2ed0a2a040a153c2ed05a211ac34e8643054e00aa168c449089a12f425f809f802e0bc2015c09f097a12d402e80d50c2609d4015409f8a9e11ac28c852302d6149c007815b0c260d3c1e786930d361a74208809f09f1056e34882b704ba1caa04dc09b01da022402e8015002e0034040815b0ad9022616884090111026e076851909f618a42cc84b7073e026404d404f8a9e11ac15f87650e1e100c30985190a0605ac29388150e32003c264834f0e22013c0ea42d9814a0b3427c42d784a61b0a169c08905a20b2c18242d188061ea407c8690859708a414683b4857b239437342b583921462159c1e509d9048e202812285630d4c19e422b82c608aa0e0c471038104162938104855f108c1f042ab88460f6a14cc4230a5d0a26211841e803710dc00d422d8872006a0b4c169003508661df801a83cb0dec00d41d986f2006a0e4c3ff003505960b2801a837b100400d41b98796006a0d2c525003505ce1e4801a82cf059c00d416b8a52006a01dc01b078e00ea082c5250209058606c803882bf0f4c00d411d823a1e743cc82ad0e82097c15b8726823b1e740e482d6820b041408ac2ad0add0416169874b01070bb40824071822a01c4041812881f313f4314859903f100c607c80f5025e00c2086c0130016031a03ec2690645006e17f874900361c4c3de82b704a61cba01dc1cd0051006e03e803b0036043417687b4821b1bd43dd81cd073e08a41458099113501f601d807d03ee1ed203ec01b00760bfc3a4810d00fa1b5c0ca87b4821b07342d1407d8f761ee403e887f0c521664086410f84520a3411c410d836a0a6c11a81cd0a3208a42ef810f047208f414680990d6a043402d812d02560b2c0af88cb034a0452087c17d03ca1ed2077c0990479023e0be83b480fb13042ef403b80fa076408e86d700361eec04787a1015601f407787b908f613e401d810f027100ee08e86d70f42023c05582bf00761ef209cc6290b32187c30481ba821f05cc3da40ef8dae1e8405580ef035e1b5c435810f0f69047608e872f056e1ef208ec2bf0431044e0f78138821f1de42da85de81df05f40c287b506be1bd2047c7bd0d2a0adc12e872e80fb1e8400d87bb05fe1d242e5811302c221fc314859904520adc397808f00fa08f2047c2b70e5e1d24047807d815601f2047c2b70e5e1d2401d807d84ba1a5201dc7490076006c3dd887f0c52166444786f50f6a12fc0c4818102fa0adc30f87e701da01f4264811d089e0aec16a816a80fb006c3dd869510fe18a42cc822904760a3430e880f0572187c3f3858708f619943c5851d0576007404780ee80770adc397801b0f7621fc3148599111e1bd43da84bf02fa08a411d828d0c3a203c15c86250ab6189c2bc861f0fce09b423d8665034e06dc0dc82bb00761474271825d0d2a1f8c03e80ee80771314264810f0076113c3bc813185ee0a2208ec47b10fe18a42c380590dea02ac3118779023a05f43da84bf021d0476055887f0c5209b407a804301e6161c2cc847b0cca1e2c2c981bd0ba604741008131042d0166103805882c30bfc36b81610e5e086612d874882c30bfc15b85ca8037006c33082ad0ffd006e00d8161057e07620b0c1610f79084617382d082c30adc199401b8f7a0ab43a48661039a006c37a87b504ea1a540b087790bbe0bb425e857b08921ad4108808480370a6c00d83df01ca186c260801484230ab4051874904e61b5c0c281ed008e16542a08883066500ae1e7800e800f001c0154139800e04e20fdc00705b107ce003832a80e3001c03841f183e2) (q (ReplayFast.packedGroup 6 0x153c27b80050506082c03484bd04fa113c22582dd05ce0d04235851902d61f3c146828b0c821bec376836909f2189c31285790bda156c15d82b906160c44038800f099206d403b84e280e3047432080790d82011c02285a7114e15f2034c015002e00340fd828b0236113a002c0010a9e001400a8017001a07ec226844f08d612fc2cf801300cf0adc476401389f618a42cc825b111e0482002c4bd089611ac2108229013212f4227834104fa000400c854f000a004c017c29d00f615ea009c01304c200ba002c0010032153c002829d00ce004e29884fd0fc2004a033c25d005f0adc016c6a7015e1caa002c005097a112c235844f0682000400c854f0a3213ec314859904720b24028825d056e14aa009c6b10eaa19ea002c4bd089e0d0413e800105361f3c28c40018032009c00081090cf21b1c3818745097a09f4114844f05ce0d0439f886b0c52166444786e7000a08ec04c80af0d520a8c07d826f0256044c09640058506183428c81e903ce041403381ef03a2004c038400185020064013854f021219e438187450e9e12f4227844b00020b740e38005103a0984314861f0d0a1664055823300de0a0c14580fb0579009e2a7802d04960a5c013825501bd009e0168027097a113c1a0824b00d2112c23582e70a9e00640178257052e037a017c2a1052e0a0c028814300e600bc3694073852e0ab427d86c7066a1cfc3428629014a08da016c027097a113c1a08019048a1464016826704d212da016c54f005a0ab43638255000900be3a286b10d2201cc379402d8a9e006401384bd089e112c1738341013211ac122851900fa13ec314826d055a1cfc0158685053e0272015c2570009009e2a78015002e00340ba40198a9e0bb400c8027089e12f400a8017001a0ab433c802b02de23ba013c02f08d60064176817d004e026c201839f015a02ec063802d0d8608a401586c70c920ed2016c02f0886026c20180830a320bb4013839f017602640168019021a00ac0b580cf03e6161405b86a50d020b3443540cf85da009c04d8403073e02ec00c810d005600bc22180830a32149c38c817d005a033c37182070882040c34040bb832602ec0f9410d8136100c04182ed073e0be4084c2ad0a9d020e2a78109055a020a084c2ed0136100c1cf8249004e006414e829b0342040c08640c78032153c38d82ad00561d42056c09b0806184c0178443005a0c1c00c82ed0a9e0ab424780850a060b8417280830a3200ac14b809281370bb401380190a9e005400b82ad0bfe00ac3b28055856e013e12980ac8077081c220402f80320bb4224844d05a21444123839e805b0064176802f0892113416884bd096a0544288802703260054090861305b616840a483cd007611c4016402f85da153c017844f004e013c04d85a1002a100c1cf80bb00a9026e017804f05da113c2a7819300ab0154384404f85da113c01380190716010424884950076026c0098193002e100c309839f079e0c6c0638123009d009e013800d08060e7a04dc03b092a124402082ed089e11ac00c838b005a100c0f98613073e0c6c05d834d03420784027c519053200ac027402d8a9e006400a8121012a0c1401682cf055a13242ff802b0eca066c2cf820709fa1874312880f0ab6076c15c82bb09c2138c207813a805f00642a784a9097a054425f8511002a005c00681210b3e184c2d08207008200ec1db82c10be10066176854f003200bc24c809b103e1c242278267097a040615686788137006401784990a9e015604d82ad0e7d00be00c82ed0892113443d84bd096a14440c58197002a184c1cf85a111de02641e6830080330bb42a780550892113443d84bd096a14440c58197002a0e7c16d88ef055a0524080802f00310156176854f00f2124c0e2844f097a144400a8017001a0e7c01782ad0bfe099c4778019818e045c00c402f85da153c309839f03720eec05b80550be100ae00c82ed046a0b4404d81dd05960b4a00cc2ed046a00ac168809b03ba006422781f7097a19ac09081cb0b3d0066017829d05da02041cf80bf046a00ac168809b03ba11ac00c80990a9e05f4221851902121b7c34e858d019e0b7c145820706260902084c17d00a706bc27c402f85da08d401582d103ba11ac040839f01321aac35e84bd045213e4227835d0c5100ae176802f00561aac35184bd051608a4227844902fa11ac0ee83b50d7900ae176802f0032136c040839f013200ac224844d097a062c2cf822904e6014c2c6402b85da02041cf802f013211ac0ee802b089e12f4184402b88d602e40618099031a163417585d880330bb4040839f02a2113c22480270032124c0c686bb012a02e40f9401982a20bb422481dd08d602041cf844f004e00ac07680190212084a00cc6bb0f9a02e40f18019019e1bea015c2ed02a21124040839f071608d401580110d3602fc35d42d385da08d4168846b05a60bb417f835b02050bfe146822905da15b41da809902fa0e7c288844e85a70bb4321869d073e02642b642cb822e08d407682d3059603e436f42d385da07340b5839f08ae043425e844f0a32009c14d81a08597028c176814b0602113c0be828d0449084e176838b046a12d4227817d05a60e7c2d18027021a06820eec09b060e0bb41c5854f046a123c24b808505c200ac0ee86dd024215a420182e50da9) (ReplayFast.packedGroup 6 0x153c1d4802d003e0064000854f00da098c028c22902fa13f43148599047a026405580af111e0adc35386e50d0610241bf402d8a9e00b4036825d0032007c0da8515008900b6009801f036a145400c854f005a0adc380825d008b0b14028402d800205f414180279082034a00fc01900260014000817d004e007c141829d005a1b0c36f86d30d4208a4057823f0fbe187c02282e702f61122022c6c30d9a143c002804508d611e422482210db9013e16184ec808b08a4141808f000100b60098027003e00142a78387008a153c287804f005a01c2027c0050926087413b8448805b0a74141800102fa00642a7825b00aa00b423c810a805b08a427c850b0c5200b442f4041827213e2013c0050002005400b8121000e0714224401f8026007c01380450a9d009e2a78001033206340f98027008201e424c849300e50106002805f0a9e112416e834105ce146438485270e3211e41b484f90c3a189c407857906160bdc0a4809303b60adc205855f0e01009e27e854f000206540be86290b3208a415b825b10c208e200fc0050032004c000817d0d861b7c3698229003e14642bd83410d421124057828d08d622c200fc00102fa001400c86d30452007c28681050dba01043148599004d010640e84f9024e11e43664027845208f4087823901321a841458163118e1b0200fc8650cf9004e00280010032065c14b801308d6009c0208061009e0484134867d003e1b7427c86270bda017c1b483570d42102425b857a80bf05ac15a401f823a00040cb82690cfa18f4090846b046a0014293806b0af60b5c1f381c90d421b140528821003d013e2a780010336013c1298034809f009c02080610a9e004c235800102fa013c1298269031e212c0b8404f840e153c15b826908d6017c0008005009e0a5c15f801504a61cd40c3852705b20ad2030c0610a9d00be017857a8083004c2a7804100c30adc1298736808300040cb82350a9e05fc000854f008212441298054808309a40cd817d04fe018423585010c3a203c129822f00aa01040ed8137006600d615b86e48067132428086250ab618a42c382071172070c01984e109c606ac02184ad095616ec01a4055856e1c92013c0190a9e094c1314013852e00040c98197000a00642248007002a09a41a0853e800b00042a784bd096a05442218015002e003415685ff05b60524009866b08da001402a88ee802712f400a854f055a003400b85ff0002111c221827304d60b42002c001097a005400680170a9e0ab42ff84bf0b3e08d40d082730cd6004c15b815c8003153c15680050452009c00080a100ea12f40a884bf002a005c006867900d204842cf81fb030a081c22684950b42020c05bc27501a9020e0558313047d01d600c854f055a001400080ad0106113c2258519092a0d0403a40ad8a460822050c0830002153c156801900ba150c40940838002009c002854f055a0064289844b01fa020c044874481070004289844b092a123c23580fd004e0014114854f055a020c39f86cd0efe0a7414d86ad0dda02bc0c28207113e06b43ae4083800a0004289844b091e113c16e85150a1e0a0c01382290a9e0ab404181210d8e1b7419d829d0d4209d433e806501420b1411640a1815e090c0924083800a0004289844b091e113c16e85150a1e153c1568083001e0276141809d0e9e1a1435482330546160c127409d85060a7414d867b0d461aec1198185040e160c3b54083801e141c0578283045208ec2cb8895056e020c14d825f0dca1cd41538682810702bc33c868506760e5444e81430459003e15b826504ea1c7a000c02700020014114854f055a00643d4866b060a1d4436f844f08960b7417383410f020ae415b87370106003c29385a3112e0ce437e82830d7a0614057823f0b2e22543f8809b006304740578047105e051c0508030810700042a782b70e6e0c14335844f05ce1e041a0844b004e1b7c156875100321ea400280110f9a020c0b5857b0a321af414d80af0dfa0a9c04dc25d0d39020e182834105ba1b7c15687510f5208a4041857b0a321af4141829b015e0fc437e8373072d020e36f807784ba00ba013c0010a9e009c139804480db0adc39b4065815e0da41f8806506ad011615b825b0e6d009e2a78001055a0112002c54f00020ab4002802704ce01163a88679092e0852013c70304e61c6a002c54f000a0ea40008019004e0a5c13582690cd60c1436f844f06821464017c2c90139009e06f854e800b153c00082ad000a094c12c8750800b153c00082ad0e06097c38d40018032009c002876511de113c173844b04fa00042a7806d002201e438c83a90e121c3c23584f905721b0c313857905ba1d940178711008a05ac2bd86a500ee020c1b6809b061a011c03e409b8576169a041c30b06220bdc02383b104321a02022c2b905760da41858311008a169a017c70f08d613e430f87e70eca0d0416e882f0132020c01786a481071c3c052807d84ba1a02036c027000a1d94477844f05ce1c2400c870f0a9e112c23584f90c3e1f9c30e855d06820cec16e800100e6149c249820b06721b0c35282b70e0201f43888381105e01b420880a508161a040b4801a80fb11ac27c861d101e01dc0a9840b0a3a131416184ea80ef03440738681014a188a039c4f7001e01c615b825b0e01001608e8001057e)))) (q (q (ReplayFast.packedGroup 6 0x6e183801b005a0094015803b00020c1c05f840703fe08aa015c02b080e148c00085190182015c062858509860d0c17283030126018a01dc02d004a00cc000805d00ca1c5406287c30d2e092c36c817d00750196133871480bb0c1c3e0802b880e149c3b480c500ad00960168407060e00ac02b8001004a0e7a02bc40700020bd2015c02d0036101c18380570a46000428c805d002e0d0c25c82e50606018c01587ac80c7101c2918519002e0d0c1cc84b90a0e052202ec0b90186179a02bc03301320e24017401b805a05ac0b380010c5e101c28c833f068e0d2c00d80b901c604a2022c51902b20e6201ac3b700690096012807a806b036407583ad02820a22019c0010ded00c60af8090805f00043e1402d80021d2a015c7c50ad21f02013c5270529008620880b08033000438a401380021ada007c0010f45001e24e82b2800b028c15340018a9e0044156800104e60a12000c0110a9e0ab40008005056e096438f4005800209ac00840018022153c156801900021c3c3698745000a0224042400580320014008854f055a150c3a2805d0af61ac4009877508920d0419d82750cde146434885310de60b0c15384ed0f4d0006008854f055a0014000817d003200ac0c880070042013408086c70e061cfc26d8229015a003c224850905ba0d040ef82790a321a1418c824d0506027404182330b2e08042b387f10061003e000819d0022153c15681910bfe021c02680070e7e11f400c80ad04520404002817d010a1114013851905060784151834d0d520d84057800f00de1a142cb8595008e020c1e288950af2150407a81bf03d6083c09783f505620c3a013c101055a01340bb81c90c1a1aa40328026804300040158191000e0044002852301ca0a6c088802d0042048436686dd0af60724350828d00ca09d433e40078022001400084950026112400a8006804300ac002801101ca0064010844906820a42010c02d002200ac14d8111000a0394000819d032205f400c854f08d60214010802f006a015c02282750c32073c0658033031d015e0e480b6808b011402b8409012a15a42fd404584520a34057823f0b2e1fc403182750d2500d613a868a805f08a41f380ab047a165c2ca88950fe2150415b802f0eb900ce074855f012e04fc144402f808e227407a81bf072602a409781a905a900b6008802b0536044400280e50a461d943618719002615ec0e487090d4a09d43288680805700442a7802b055a1c0c15b825f0e0100ae008854f055a00ac363825f02d900ae008854f00560ab4373825f006900ae00080110a9e027c009828b0056075400280190022153c15680ad000205f4016808504ea11241a080450a3100b644785950a8204d415b82750cba081c3b5825f0d0500ae008854f055a08a4000817d009a046439f8083004f003c34240138022001410840118002153c0098101004e00440c9818d03220ab43a886e70e061b1c44787df0c3e21fc3a785b510d61cfa013c54f00260404002800102fa0674177819f089211ac15687510dce1c0c14585448023042400980050a9e040401681270e7e1d4401386c708fe00643a2800109fe18a42cc802f03361b9c008802b0d090046002854f0202049c39f847f09fe189c2bc86290b0e00040be8047007606fc3a781a7002204f40988038805f1d440be8703034208a401780330d09009e0098751000205f40ca81970dce1c0c1458026805b004c08487510a9e0404002800102fa00b43638195032e0e1c37387030e7e0a2c1148473076900b600981090ea200643a2854f02020014000817d036a11d40168703034208a401786850fee00ce114810f047208f435482830132102402d8519025a041414c8164805b004c00c87450ea2153c080800102fa066c37384750e76117430e880f056e1c7c12b8685005a16d43a781db057600ca016c45d056e1c7c314858708ea1cec326873f02e2011c0fe8205037e069c0d482bb04a200b4068843f0c45007608e801c80cf04744534061823a107202ac11d01b5014e08e820280a3047410b4043823a155a016c11d03e9007e08e8538802700040be80190a9e004c00f8055005a01741828765045211d401780d5056e0974476402f815620f2016c055005a007c00c8005000205f42a7805f00c2014401780430a6219ec05586b08087010c23a8052808704743d4869d0d7a08a414683f1021e052c1a283550376165c02185670ae60adc079811f0572022a028c061005a153c00f8019000203b412e806d00a2056a030c54f00260adc380825d000a00b402f80130e36006402a870f003e11d427c86270bda187c3f38681005e1a941f882d9014a052c4158893085e1c2444c82dd0e22102c068831708910156016801f0032004c002805500c2017c09380670e361c24034806b0d4901a600c870f08fe0b6403e4067800a0184093802d00be015400f8019000205f403387a90f0208a4034806b0d7a0a3411f8597112a0e5404d406b80ee15ea034c0ab0135019e0348775045211fc1da84fb05160a3431486f30d621664077806680d313f431485990452043c447823d013202ac034825d0cfd01a6033825d0cf5019e20480b50af5018602a801f0032004c000817d00ba005400b800d060a1d940038229027a025443f86290b3208f4055825d0c3101562a780670026) (ReplayFast.packedGroup 6 0x1541718051066e0fda009c0050592026400787a300260054317400f800a148c3e180170e2a05ac2b7800d09fa0ae415d82290c3e1f9c314826d0b3200ac39887630cd202ac11e800f0023096c36c400f81560e2c07688630312060400e801f0fc614d40a182a902ad0036015873104ba1a5a003c0ed002e1c5404c80070bf10016002802b04b61cc2003c01b0102208c3bd4005802e1c5436c80270032223400280070a8900163e188a1001e00643e18005001a009c2548011009a1b6400b8715029e017c0a280f700f61e8a008c6d9009a1f0410380170e2a1a5c44680290f46008c04080250021008e02687c1002e1c5403b807d0b2a1dec2a08023028900a600b8715044e01343e086d90d2e01ec0558083113e1dec0d680f6801f1f0c45086d900321f0c02687c1040e003400b8715111a009c00280290a26003a014c0170e2a089c02687c10db21a5c3d185f901061dec018814f0be5003636c800d000e006400b827b0e29009e00b871505160062011c1ad00b1006603a8004800f23340178006800b005c38a862f012e00643d184030a3200ec01187c3009a01c401287c10d2e1dec00280848047005c38a80190f4608a431784030ade146401d828300461f0402e808b0db1008e00b871500321e8c114862f080615bc28c803b0506025c00380f900461a5c1da80791119008e235802f115a04ca00cc62f012e005c38a80af04520a3401588a10f86005c44d8714802f0454014874a802b026c02d806e80230bcc3bd400f809a07340b98044801b01c43e1400b808e024c059886a80130ae415d8060800f15bc007800706ee00043174007800e144c293800f007a013c003c00f007a149c005800d0012001c00a8377097212cc0368519008202f41a0831f006e09740d98038800f002c006800f007a149c00a83770972025c28c84e70682001a005c00b001e149c01e801706ee12e404b806d00ce01042738007063a0c7c0838036800f131400c800f0a4e0cb400382f701b20374008400d8032003c293832d007a001c0118027005a00341bb84b9012e0ba427384c500720bdc008c03304a60042019c26300c61eb2008c00f0a4e0cb40268019007a001c12e806504a20aac0a5801101a20c8401f80f1112a189c066402d805a0ddc006402d807a001c293804d001a12e4174804109da139c0f880dd04ba0aac18e4027801e149c196804d003200f400380d9001a0ddc25c809705d2139c18f8041017a00fc02581610366094c3e180650022052c14784fc8047003c293832d0bcd0066293801901020bc4293809104ba019412980f90045006626d8154801f136c0a88527001e006400080890a31008e2c587688033006400086588033000402687c3000200cc000801900be09ea00cc001001e0e2c26d82bf005a1b640138086801f000400c862f009a0004011800f0f85010603f88aa801f003c00385270972025c04e84db09fa18a430f862704da1f9c2f6826900ca0254052814b01520122011c5270972025c003800f013a013426d808f09fa187c31387e704d2019415780a50296224c10687768033000400c87a3009a149c000800709b61f0c0a8862f00d2027404b8519067e02bc1a48023009a1f0c293805700e613b40be846b0081025e00980970a3102761f383f10a32004e14e801280b7016c009409b880a004a04bc4090025019e28c8341002a003400b81fa80a3019c02840458002011204ac47f05b1024e23c87ec8123013418a405f8b8e017a047c781009a1dfa045c29d0026021e07c869700f309840d8401b814602ac00d801280ef028c0f64069850601a43d18007053a12ec009406f825a004a036c37d043d017e2ed804d0f85017623d828680230294051870e800f0134008806b009a001c3e18027809a0042003c00100da009c003846b034a136c0a886d90a32171c0f2804e805f11d436c402789b6054410e800708d60694276800103b218ba003c04d005e0694026808b000e06d4013805d0022196428c405d80ba01340de81c9039a005c00680150eca0a5c008826900ee0324125405d834a01e40e4806f0ec9009e0138079000201b2013c08b034a009c141829300ba1462013c2a5000f022c003829700be021a003c04d00221c540d2804d000e0724008808b0af6004c02f828300f2009c4468544804f09c403287f703f1001e0908765034a0874045800702f2023c1388065118618a42cc8027053a07e40094027804e18ba047c017001a00540fd813d0c5d022e26d815080eb01d4317407184ea000403540678b4e19c403340278926009a037c00100de1e8c0388033806618ba037c00100de0226201862e810f099c090408584e61b62026c4db010a0454026408580021f14000825f036101f60c2814b0526089203dc7ad01fe1a5a038c8e50e9500ce0388032808b074c022401b83a6006a03cc5a3006501de0e981a280b7016c0194075898200ca039c1e9006500ae000802a80e3130414d8527043603842d1406f909e00ca029c5f50c6611c4264836906de0d9c208841500a610ec2dd8231038101b60e4862e80d71f14034c2ad0e950196000869680c710441c085d480bb07240de86aa80af086c019403b853600ca016c74b0f821e8c35b852703ad00a6014802b856e1f12014c2530e6100961e680288037003c00d829d0059)) (q (ReplayFast.packedGroup 3 0x2c006869709fa18a431385990bda08a414583890472029c00381830f5a0024208836f0005003600b87c10e2a098436c822310fd002e01587310022003c00285230f86005c38a816b0ade003427e861d0a4e1f0415c82bb045218942ad86270af218a413685990bea0afc3b18669119a004c11e88630312060402185b90016005401084c900a60bec27181b708bd00563348763057e00142b7816b0a4e1f0429187c3001a005c38a84fd0c5209b431385790c4a156c30e82bb0572003c00982290b3208f40c4818100161dec431801f0a6a010c2dc87a30aba0bf401a87ad01ae0b1a005c863008616c4311800b113a) (q (ReplayFast.packedGroup 2 0xc00b80050a461f0c38a80f90ade1a5c00380790db1001e00285230f86000c00b85270f8205ac2b787150ec619a4466887f0c52189c31285990bda156c14682bb05720234300801f06de053410784e309ca128428d84b107e610c2001c017000a148c3e185270f8205ac2b782bf0e2a1d8c334802b0e62) (ReplayFast.packedGroup 1 0x201ac00b8715000a149c29187c10f86000c003829301f21a5c0068731044e017413886d8800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305139 : (runProg 6 (evenMask 217) (s2305139,get4 s2305139 0) p2305139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h29 h31 h44 h50 h58 h59 h64 h92 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u93 := (R u29 Z1447 29)
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1189,(R u126 Z2371 126),Z3813⟩,⟨Z360,(R (R u29 Z1472 29) u61 61),Z2674,Z3942⟩,⟨(R u92 Z584 92),Z1799,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4017⟩,⟨Z866,(R u57 Z2067 57),Z3508,Z4111⟩⟩,⟨⟨(R u1 Z45 1),Z1229,(R (R Z2434 u109 109) u127 127),Z3860⟩,⟨Z450,(R u126 Z1545 126),(R u37 Z2703 37),Z3960⟩,⟨Z678,Z1870,(R u126 Z3302 126),Z4036⟩,⟨Z911,Z2170,Z3613,Z4133⟩⟩,⟨⟨Z155,(R (R Z1314 u28 28) u58 58),(R Z2511 u50 50),Z3901⟩,⟨Z482,(R (R Z1632 u28 28) u64 64),(R u126 Z2799 126),Z3980⟩,⟨(R u71 Z749 71),(R u101 Z1936 101),Z3335,Z4068⟩,⟨(R Z995 u28 28),Z2257,Z3660,(R Z4154 u50 50)⟩⟩,⟨⟨(R u7 Z304 7),(R u92 Z1428 92),(R Z2620 u59 59),Z3922⟩,⟨Z519,(R Z1735 u50 50),(R Z2881 u64 64),(R Z3998 u127 127)⟩,⟨Z795,Z2011,Z3425,Z4090⟩,⟨Z1119,Z2275,Z3749,Z1119⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1197,(R u126 Z2375 126),Z3823⟩,⟨(R u1 Z389 1),(R u29 Z1503 29),Z2679,Z3947⟩,⟨Z594,Z1831,(R (R Z3099 u122 122) u123 123),Z4022⟩,⟨Z878,(R u57 Z2080 57),Z3531,Z4117⟩⟩,⟨⟨(R u65 Z70 65),(R u57 (R u29 Z1242 29) 57),Z2444,Z3864⟩,⟨Z455,(R u31 (R u29 Z1555 29) 31),Z2753,Z3965⟩,⟨Z702,(R u101 Z1889 101),(R u126 Z3306 126),Z4040⟩,⟨Z921,(R (R Z2194 u44 44) u59 59),Z3620,Z4137⟩⟩,⟨⟨Z164,Z1331,(R (R Z2588 u113 113) u122 122),Z3905⟩,⟨Z488,(R u92 Z1651 92),Z2811,Z3985⟩,⟨Z770,(R u101 Z1940 101),Z3351,Z4072⟩,⟨Z1023,Z2261,Z3670,Z4159⟩⟩,⟨⟨(R u71 Z321 71),(R u92 Z1432 92),(R (R Z2646 u113 113) u123 123),(R Z3927 u50 50)⟩,⟨Z535,Z1751,Z2907,Z4003⟩,⟨Z803,Z2028,Z3434,Z4094⟩,⟨Z1128,Z2330,Z3759,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1203,Z2388,Z3829⟩,⟨(R u65 Z415 65),Z1512,Z2685,Z3951⟩,⟨(R u29 Z609 29),(R Z1844 u44 44),(R u126 (R u125 Z3192 125) 126),Z4026⟩,⟨Z897,Z2135,Z3563,(R Z4121 u50 50)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 (R u29 Z1253 29) 57),(R Z2459 u64 64),Z3880⟩,⟨Z460,(R u31 Z1563 31),(R (R Z2778 u50 50) u62 62),Z3971⟩,⟨(R u31 (R u7 Z713 7) 31),(R u37 Z1906 37),Z3317,(R Z4044 u50 50)⟩,⟨Z958,(R (R Z2220 u105 105) u123 123),Z3641,Z4144⟩⟩,⟨⟨Z261,(R (R (R Z1393 u89 89) u95 95) u123 123),Z2594,Z3912⟩,⟨Z493,(R u37 (R u1 Z1666 1) 37),Z2824,Z3989⟩,⟨Z775,(R u37 (R u7 Z1962 7) 37),Z3385,Z4076⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z2265,Z3713,(R Z4166 u127 127)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u92 Z1437 92),Z2654,Z3932⟩,⟨(R Z567 u28 28),Z1758,(R u57 Z2927 57),Z4007⟩,⟨(R u1 Z823 1),Z2033,Z3443,(R Z4101 u127 127)⟩,⟨(R u71 Z1161 71),Z2342,Z3765,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1219,Z2404,Z3835⟩,⟨Z440,Z1540,Z2689,Z3955⟩,⟨Z656,Z1858,(R u126 (R Z3210 u122 122) 126),Z4030⟩,⟨Z906,(R (R Z2164 u105 105) u122 122),Z3570,Z4126⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1310 u28 28) u58 58),Z2487,Z3895⟩,⟨Z473,(R u31 (R u29 Z1568 29) 31),(R u126 Z2793 126),Z3975⟩,⟨(R u71 Z733 71),(R u37 Z1913 37),Z3327,(R Z4049 u127 127)⟩,⟨Z973,Z2252,Z3651,Z4149⟩⟩,⟨⟨Z291,(R u92 Z1424 92),(R Z2615 u59 59),Z3916⟩,⟨Z499,(R u101 (R u65 Z1692 65) 101),(R (R Z2858 u117 117) u127 127),(R Z3993 u50 50)⟩,⟨Z779,(R u101 (R u71 Z1988 71) 101),Z3397,Z4084⟩,⟨Z1101,Z2270,Z3733,Z1101⟩⟩,⟨⟨(R u7 Z341 7),(R u92 Z1441 92),Z2664,(R Z3938 u127 127)⟩,⟨(R (R Z572 u28 28) u44 44),Z1773,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4012⟩,⟨(R u65 Z843 65),Z2051,Z3479,Z4107⟩,⟨(R u71 Z1174 71),(R Z2354 u62 62),Z3787,(R u71 Z1174 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1193,(R u126 Z2372 126),Z3816⟩,⟨(R u71 Z368 71),Z1500,Z2675,Z3943⟩,⟨(R u92 Z588 92),Z1813,Z3095,Z4019⟩,⟨Z869,(R u57 Z2070 57),Z3509,(R Z4113 u127 127)⟩⟩,⟨⟨(R u65 Z67 65),Z1231,Z2435,Z3861⟩,⟨Z452,(R u126 Z1546 126),(R u37 Z2712 37),Z3961⟩,⟨Z695,(R u37 Z1876 37),(R u126 Z3303 126),Z4037⟩,⟨Z913,Z2188,Z3615,(R Z4134 u50 50)⟩⟩,⟨⟨Z158,(R u92 Z1325 92),Z2580,Z3902⟩,⟨Z484,(R u92 Z1643 92),(R Z2802 u117 117),Z3981⟩,⟨Z758,(R u101 Z1937 101),Z3337,Z4069⟩,⟨(R Z996 u28 28),Z2258,Z3663,(R Z4155 u50 50)⟩⟩,⟨⟨(R u7 Z305 7),(R u92 Z1429 92),Z2639,Z3924⟩,⟨Z523,(R Z1737 u50 50),(R Z2884 u64 64),Z3999⟩,⟨Z796,Z2022,Z3427,(R Z4091 u50 50)⟩,⟨Z1124,(R u37 Z2278 37),Z3750,Z1124⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1199,Z2382,Z3825⟩,⟨(R u1 Z398 1),(R u29 Z1505 29),Z2680,Z3948⟩,⟨Z599,(R Z1839 u44 44),(R u126 (R u125 Z3186 125) 126),Z4023⟩,⟨Z891,Z2117,Z3534,Z4118⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1244 57),Z2450,Z3866⟩,⟨Z456,(R u31 (R u29 Z1556 29) 31),Z2757,Z3967⟩,⟨Z703,(R u101 Z1890 101),Z3307,Z4041⟩,⟨Z924,(R (R Z2195 u44 44) u59 59),Z3632,(R Z4139 u127 127)⟩⟩,⟨⟨Z182,(R (R Z1339 u89 89) u122 122),(R (R Z2589 u113 113) u122 122),Z3906⟩,⟨Z489,Z1652,Z2813,Z3986⟩,⟨Z771,(R u101 Z1941 101),Z3359,(R Z4073 u50 50)⟩,⟨(R u29 Z1025 29),Z2262,Z3689,(R Z4161 u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R u92 Z1433 92),Z2647,(R Z3928 u50 50)⟩,⟨Z538,Z1752,Z2909,Z4004⟩,⟨Z811,Z2029,Z3436,Z4096⟩,⟨(R u7 Z1135 7),Z2333,Z3760,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1206,Z2389,Z3830⟩,⟨(R u65 Z418 65),Z1517,Z2686,Z3952⟩,⟨(R Z621 u5 5),Z1847,(R u126 (R u125 Z3193 125) 126),Z4027⟩,⟨Z899,(R (R Z2140 u44 44) u58 58),Z3564,Z4122⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 (R u29 Z1254 29) 57),(R (R Z2460 u44 44) u64 64),Z3881⟩,⟨Z462,(R u31 (R u29 Z1564 29) 31),(R (R Z2779 u50 50) u62 62),Z3972⟩,⟨(R u7 Z716 7),(R u37 Z1907 37),Z3319,Z4045⟩,⟨Z964,(R (R Z2222 u105 105) u123 123),Z3644,(R Z4146 u127 127)⟩⟩,⟨⟨Z264,(R u92 Z1421 92),Z2606,Z3913⟩,⟨Z494,(R u37 (R u1 Z1672 1) 37),Z2829,Z3990⟩,⟨Z776,(R u37 (R u7 Z1971 7) 37),Z3386,(R Z4078 u127 127)⟩,⟨Z1076,Z2266,Z3716,Z1076⟩⟩,⟨⟨Z334,(R u92 Z1438 92),Z2655,Z3933⟩,⟨(R (R Z569 u28 28) u44 44),Z1760,(R u57 Z2928 57),Z4008⟩,⟨(R u1 Z827 1),Z2034,Z3456,(R Z4102 u127 127)⟩,⟨(R u71 Z1165 71),Z2344,Z3767,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨Z35,Z1223,Z2408,Z3854⟩,⟨Z443,(R u126 Z1541 126),Z2690,Z3956⟩,⟨Z661,Z1861,(R u31 Z3231 31),Z4031⟩,⟨Z908,(R (R Z2166 u105 105) u122 122),Z3589,Z4127⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1311 u28 28) u58 58),(R u57 Z2499 57),Z3896⟩,⟨Z476,(R u31 (R u29 Z1569 29) 31),(R u126 Z2794 126),Z3976⟩,⟨(R u71 Z740 71),(R u101 Z1932 101),Z3328,Z4065⟩,⟨Z980,Z2253,Z3654,Z4150⟩⟩,⟨⟨Z293,(R u92 Z1425 92),(R Z2616 u59 59),Z3918⟩,⟨Z500,(R u101 (R u65 Z1698 65) 101),Z2859,Z3994⟩,⟨Z782,(R u101 (R u71 Z1997 71) 101),Z3408,Z4085⟩,⟨Z1102,Z2272,Z3742,Z1102⟩⟩,⟨⟨(R u7 Z342 7),(R u92 Z1444 92),Z2665,Z3939⟩,⟨(R u92 Z575 92),Z1787,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4013⟩,⟨(R u65 Z849 65),Z2054,Z3486,(R Z4108 u50 50)⟩,⟨Z1182,Z2366,Z3792,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1194,Z2373,Z3817⟩,⟨(R u71 Z370 71),(R u29 Z1501 29),Z2676,Z3945⟩,⟨(R u92 Z591 92),Z1814,(R u92 Z3096 92),Z4020⟩,⟨Z875,(R u57 Z2074 57),Z3512,Z4114⟩⟩,⟨⟨(R u65 Z68 65),Z1233,Z2437,Z3862⟩,⟨Z453,(R Z1547 u93 93),(R u37 Z2719 37),Z3962⟩,⟨Z700,(R u37 Z1885 37),(R u126 Z3304 126),Z4038⟩,⟨Z914,(R (R Z2191 u44 44) u59 59),Z3616,Z4135⟩⟩,⟨⟨Z160,(R u92 Z1326 92),Z2583,Z3903⟩,⟨Z485,(R u92 Z1644 92),Z2806,Z3982⟩,⟨Z765,(R u101 Z1938 101),Z3339,Z4070⟩,⟨(R u92 Z1011 92),Z2259,Z3665,(R (R Z4157 u50 50) u127 127)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u92 Z1430 92),(R (R Z2641 u113 113) u123 123),Z3925⟩,⟨Z526,Z1749,(R Z2885 u64 64),Z4000⟩,⟨Z797,Z2023,Z3430,(R Z4092 u50 50)⟩,⟨Z1126,(R Z2299 u61 61),Z3754,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1200,Z2383,Z3826⟩,⟨(R u1 Z401 1),(R u29 Z1506 29),Z2681,Z3949⟩,⟨(R u29 Z602 29),(R Z1842 u44 44),(R u126 (R u125 Z3187 125) 126),Z4024⟩,⟨Z894,Z2124,Z3545,Z4119⟩⟩,⟨⟨Z88,(R u57 Z1245 57),(R (R Z2456 u44 44) u64 64),Z3868⟩,⟨Z457,(R u31 (R u29 Z1557 29) 31),Z2769,Z3968⟩,⟨Z704,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z3308,Z4042⟩,⟨Z926,(R (R Z2217 u105 105) u123 123),Z3633,(R Z4141 u50 50)⟩⟩,⟨⟨Z188,Z1341,(R (R Z2591 u113 113) u122 122),Z3909⟩,⟨Z490,(R Z1656 u95 95),Z2815,Z3987⟩,⟨Z773,Z1957,Z3382,Z4074⟩,⟨(R u29 Z1028 29),Z2263,Z3696,Z4162⟩⟩,⟨⟨(R u71 Z331 71),(R u92 Z1434 92),Z2652,Z3929⟩,⟨Z546,Z1755,Z2911,Z4005⟩,⟨(R u1 Z814 1),Z2030,Z3437,Z4097⟩,⟨(R u31 (R u7 Z1149 7) 31),Z2336,Z3762,(R u31 (R u7 Z1149 7) 31)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1210,Z2392,Z3832⟩,⟨(R u65 Z424 65),(R Z1526 u62 62),Z2687,Z3953⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z1848,(R u126 (R u125 Z3194 125) 126),(R Z4028 u50 50)⟩,⟨Z903,(R (R Z2141 u44 44) u58 58),Z3568,Z4123⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1288,(R (R Z2461 u44 44) u64 64),Z3883⟩,⟨Z467,(R u31 (R u29 Z1565 29) 31),(R u126 Z2790 126),Z3973⟩,⟨(R u31 (R u7 Z722 7) 31),(R u37 Z1910 37),Z3321,Z4046⟩,⟨Z970,Z2250,Z3645,(R Z4147 u50 50)⟩⟩,⟨⟨Z267,(R u92 Z1422 92),Z2607,Z3914⟩,⟨Z496,(R u37 (R u1 Z1677 1) 37),Z2839,Z3991⟩,⟨Z777,(R u37 (R u7 Z1973 7) 37),Z3388,Z4080⟩,⟨Z1098,Z2267,Z3719,Z1098⟩⟩,⟨⟨(R u7 Z339 7),(R u92 Z1439 92),Z2656,Z3934⟩,⟨(R (R Z570 u28 28) u44 44),Z1761,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4010⟩,⟨Z833,Z2048,Z3469,Z4105⟩,⟨(R u71 Z1167 71),Z2347,Z3784,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1226,Z2415,Z3858⟩,⟨Z444,(R u126 Z1542 126),Z2692,Z3957⟩,⟨Z668,Z1865,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4033 u127 127)⟩,⟨Z909,(R (R Z2167 u105 105) u122 122),Z3598,(R Z4130 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1312 u28 28) u58 58),(R u57 Z2503 57),Z3899⟩,⟨Z477,(R u31 Z1571 31),(R u126 Z2796 126),Z3977⟩,⟨(R u71 Z742 71),(R u101 Z1933 101),Z3331,Z4066⟩,⟨(R Z992 u28 28),Z2255,Z3656,(R Z4152 u127 127)⟩⟩,⟨⟨(R Z296 u69 69),(R u92 Z1426 92),(R Z2618 u59 59),Z3920⟩,⟨Z503,Z1712,Z2862,Z3995⟩,⟨Z785,(R u101 (R u71 Z1999 71) 101),Z3412,Z4086⟩,⟨Z1113,Z2273,Z3743,Z1113⟩⟩,⟨⟨(R u7 Z343 7),(R u92 Z1445 92),Z2666,Z3940⟩,⟨Z576,Z1788,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4014⟩,⟨Z864,Z2056,Z3500,Z4109⟩,⟨Z1183,(R u126 Z2367 126),Z3801,Z1183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1195,(R u126 Z2374 126),Z3820⟩,⟨Z387,(R u29 Z1502 29),Z2677,Z3946⟩,⟨(R u92 Z592 92),Z1818,(R u92 Z3098 92),Z4021⟩,⟨Z876,(R u57 Z2076 57),Z3515,Z4115⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1239 57),Z2439,Z3863⟩,⟨Z454,(R u31 (R u29 Z1554 29) 31),(R Z2722 u61 61),Z3963⟩,⟨Z701,(R u37 (R Z1888 u5 5) 37),(R u126 Z3305 126),Z4039⟩,⟨Z917,(R (R Z2193 u44 44) u59 59),Z3619,Z4136⟩⟩,⟨⟨Z161,(R u92 Z1328 92),Z2586,Z3904⟩,⟨Z487,(R u92 Z1650 92),Z2808,Z3984⟩,⟨Z769,(R u101 Z1939 101),Z3341,Z4071⟩,⟨(R u92 Z1014 92),Z2260,Z3668,Z4158⟩⟩,⟨⟨(R u71 Z320 71),(R u92 Z1431 92),(R (R Z2644 u113 113) u123 123),Z3926⟩,⟨Z529,Z1750,Z2906,Z4002⟩,⟨Z800,Z2025,Z3433,Z4093⟩,⟨Z1127,Z2329,Z3756,Z1127⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1201,Z2385,Z3828⟩,⟨Z410,(R u29 Z1508 29),Z2684,Z3950⟩,⟨(R u29 Z605 29),(R Z1843 u44 44),(R u126 (R u125 Z3188 125) 126),Z4025⟩,⟨Z895,Z2126,Z3550,(R Z4120 u50 50)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 (R u29 Z1248 29) 57),(R (R Z2458 u44 44) u64 64),Z3875⟩,⟨Z459,(R u31 Z1562 31),(R (R Z2775 u50 50) u62 62),Z3970⟩,⟨(R u7 Z710 7),Z1905,(R Z3315 u127 127),Z4043⟩,⟨Z943,(R (R Z2219 u105 105) u123 123),Z3635,Z4142⟩⟩,⟨⟨Z247,(R u92 Z1375 92),(R (R Z2592 u113 113) u122 122),Z3910⟩,⟨Z492,Z1659,Z2817,Z3988⟩,⟨Z774,Z1958,Z3384,Z4075⟩,⟨(R u29 Z1032 29),Z2264,Z3708,(R Z4164 u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R u92 Z1436 92),Z2653,Z3930⟩,⟨Z557,Z1757,(R u57 Z2926 57),Z4006⟩,⟨(R u1 Z817 1),Z2031,Z3439,Z4098⟩,⟨(R u71 Z1158 71),Z2340,Z3763,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1217,Z2394,Z3833⟩,⟨(R (R Z436 u89 89) u105 105),(R u126 Z1539 126),Z2688,(R Z3954 u50 50)⟩,⟨Z652,Z1852,(R u126 Z3200 126),Z4029⟩,⟨Z905,(R (R Z2143 u44 44) u58 58),Z3569,Z4125⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1305,Z2485,Z3886⟩,⟨Z470,(R u31 (R u29 Z1566 29) 31),Z2791,(R Z3974 u50 50)⟩,⟨(R u31 (R u7 Z725 7) 31),(R u37 Z1911 37),Z3322,Z4047⟩,⟨Z971,Z2251,Z3649,Z4148⟩⟩,⟨⟨Z290,(R u92 Z1423 92),Z2610,Z3915⟩,⟨Z497,(R u37 (R u1 Z1678 1) 37),(R (R Z2856 u117 117) u127 127),Z3992⟩,⟨Z778,(R u37 (R u7 Z1974 7) 37),Z3390,Z4082⟩,⟨Z1099,Z2268,Z3724,Z1099⟩⟩,⟨⟨(R u7 Z340 7),(R u92 Z1440 92),Z2657,(R Z3937 u127 127)⟩,⟨(R (R Z571 u28 28) u44 44),Z1765,Z3052,(R Z4011 u50 50)⟩,⟨(R u65 Z840 65),Z2049,Z3472,Z4106⟩,⟨(R u71 Z1171 71),(R Z2353 u62 62),Z3786,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1228,(R (R Z2432 u109 109) u127 127),Z3859⟩,⟨Z446,(R u126 Z1544 126),Z2698,(R Z3959 u127 127)⟩,⟨Z675,Z1867,(R u126 Z3301 126),Z4035⟩,⟨Z910,(R (R Z2168 u105 105) u122 122),Z3599,(R Z4131 u127 127)⟩⟩,⟨⟨Z141,(R Z1313 u58 58),(R u57 Z2506 57),Z3900⟩,⟨Z479,Z1606,(R u126 Z2797 126),(R Z3979 u127 127)⟩,⟨(R u71 Z746 71),(R u101 Z1934 101),Z3333,Z4067⟩,⟨(R Z994 u28 28),Z2256,Z3658,(R Z4153 u50 50)⟩⟩,⟨⟨(R u7 Z303 7),(R u92 Z1427 92),(R Z2619 u59 59),Z3921⟩,⟨Z514,Z1727,(R Z2880 u64 64),Z3996⟩,⟨Z787,(R u101 (R u71 Z2000 71) 101),Z3424,Z4088⟩,⟨Z1118,Z2274,Z3745,Z1118⟩⟩,⟨⟨(R u7 Z344 7),(R u92 Z1446 92),Z2667,Z3941⟩,⟨Z579,Z1791,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R Z4016 u127 127)⟩,⟨Z865,Z2062,Z3505,Z4110⟩,⟨Z1187,(R u126 Z2369 126),Z3811,Z1187⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
