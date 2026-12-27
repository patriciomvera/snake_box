import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2469963 : Store4 := (node (node (node (node (node (lf 1204357) (lf 1802436) (lf 139653278580836) (lf 1204357)) (node (lf 12013854883) (lf 55531914428452) (lf 12013854883) (lf 12013854883)) (node (lf 106114751783081) (lf 140203907735787) (lf 106114751783081) (lf 106114751783081)) (node (lf 106115691421881) (lf 69827176415294) (lf 106115691421881) (lf 106115691421881))) (node (node (lf 1433745) (lf 16846151899) (lf 1433745) (lf 1433745)) (node (lf 774711505958748292) (lf 9076870067985174806694) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12282388643) (lf 1085498367919390896) (lf 12282388643) (lf 12282388643)) (node (lf 15369609413) (lf 3342667) (lf 15369609413) (lf 15369609413))) (node (node (lf 118209782210711) (lf 1826911) (lf 118209782210711) (lf 118209782210711)) (node (lf 128104447402149) (lf 16846282987) (lf 128104447402149) (lf 128104447402149)) (node (lf 12953526455) (lf 1859763) (lf 12953526455) (lf 12953526455)) (node (lf 1794253) (lf 2064508) (lf 1794253) (lf 1794253))) (node (node (lf 14966595743) (lf 123710025212065) (lf 14966595743) (lf 14966595743)) (node (lf 1053937981860438178) (lf 139104127639781) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 106115691405495) (lf 17114816731) (lf 106115691405495) (lf 106115691405495)) (node (lf 132505178546321) (lf 125356540198966) (lf 132505178546321) (lf 132505178546321)))) (node (node (node (lf 13221568645) (lf 5906292818) (lf 13221568645) (lf 13221568645)) (node (lf 1351717) (lf 1062975421309026468) (lf 1351717) (lf 1351717)) (node (lf 132503030833321) (lf 140203907735727) (lf 132503030833321) (lf 132503030833321)) (node (lf 869299194305118384) (lf 1148555360443547838) (lf 869299194305118384) (lf 869299194305118384))) (node (node (lf 11879456905) (lf 1810525) (lf 11879456905) (lf 11879456905)) (node (lf 127005875314855) (lf 132506789404873) (lf 127005875314855) (lf 127005875314855)) (node (lf 1499191) (lf 1007699) (lf 1499191) (lf 1499191)) (node (lf 14362935495) (lf 3252619) (lf 14362935495) (lf 14362935495))) (node (node (lf 10738647176) (lf 123710025195735) (lf 10738647176) (lf 10738647176)) (node (lf 128104447385737) (lf 68727060930667) (lf 128104447385737) (lf 128104447385737)) (node (lf 549473243359494170) (lf 17114783927) (lf 549473243359494170) (lf 549473243359494170)) (node (lf 7315628109) (lf 109962437656616) (lf 7315628109) (lf 7315628109))) (node (node (lf 1318945) (lf 123709823778976) (lf 1318945) (lf 1318945)) (node (lf 11745452199) (lf 132507057823949) (lf 11745452199) (lf 11745452199)) (node (lf 106115691372719) (lf 8389607516) (lf 106115691372719) (lf 106115691372719)) (node (lf 1728595) (lf 117660227125306) (lf 1728595) (lf 1728595)))) (node (node (node (lf 13490004101) (lf 1108003719927611542) (lf 13490004101) (lf 13490004101)) (node (lf 6778363941) (lf 843874) (lf 6778363941) (lf 6778363941)) (node (lf 106114751733905) (lf 1080995317913796782) (lf 106114751733905) (lf 106114751733905)) (node (lf 869298094524989600) (lf 3285391) (lf 869298094524989600) (lf 869298094524989600))) (node (node (lf 7674638256168252833928) (lf 8389369933) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1035923583082487970) (lf 132506789388457) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 105015642742935) (lf 679987) (lf 105015642742935) (lf 105015642742935)) (node (lf 48383880929348) (lf 1523770) (lf 48383880929348) (lf 48383880929348))) (node (node (lf 12349341832) (lf 140202699612375) (lf 12349341832) (lf 12349341832)) (node (lf 8560118009301034107016) (lf 68727060930637) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 139101174472891) (lf 8389615723) (lf 139101174472891) (lf 139101174472891)) (node (lf 15906480325) (lf 138549740404776) (lf 15906480325) (lf 15906480325))) (node (node (lf 123708011454623) (lf 15772459235) (lf 123708011454623) (lf 123708011454623)) (node (lf 1450033) (lf 139104127590605) (lf 1450033) (lf 1450033)) (node (lf 140200686117023) (lf 139105000063196) (lf 140200686117023) (lf 140200686117023)) (node (lf 1728659) (lf 138551351017536) (lf 1728659) (lf 1728659)))) (node (node (node (lf 900812294115631236) (lf 6510288969) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 95119098552453) (lf 9076870068535266394278) (lf 95119098552453) (lf 95119098552453)) (node (lf 450611) (lf 132507192074449) (lf 450611) (lf 450611)) (node (lf 125907840344261) (lf 3227973) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 12282224791) (lf 15101305037) (lf 12282224791) (lf 12282224791)) (node (lf 335908) (lf 1080992018976014504) (lf 335908) (lf 335908)) (node (lf 9076626847213796245654) (lf 2023603) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 936859236700815496) (lf 1835104) (lf 936859236700815496) (lf 936859236700815496))) (node (node (lf 270363) (lf 1843297) (lf 270363) (lf 270363)) (node (lf 129204227498147) (lf 110016382146554406048989228) (lf 129204227498147) (lf 129204227498147)) (node (lf 1564735) (lf 16980599019) (lf 1564735) (lf 1564735)) (node (lf 132506252353741) (lf 138550008840236) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 123708011454609) (lf 15772442787) (lf 123708011454609) (lf 123708011454609)) (node (lf 62126769446953) (lf 8855504637150434525356) (lf 62126769446953) (lf 62126769446953)) (node (lf 140200551866543) (lf 139104060407996) (lf 140200551866543) (lf 140200551866543)) (node (lf 14765670596) (lf 125358687682646) (lf 14765670596) (lf 14765670596))))) (node (node (node (node (lf 1335443) (lf 1761367) (lf 138554572243056) (lf 1335443)) (node (lf 15235080355) (lf 1062977070778040516) (lf 15235080355) (lf 15235080355)) (node (lf 132503030849705) (lf 132507192090799) (lf 132503030849705) (lf 132503030849705)) (node (lf 106115691421873) (lf 140203773386943) (lf 106115691421873) (lf 106115691421873))) (node (node (lf 1433759) (lf 14698569883) (lf 1433759) (lf 1433759)) (node (lf 96218610196643) (lf 132506789404901) (lf 96218610196643) (lf 96218610196643)) (node (lf 12282388627) (lf 1085498367650955440) (lf 12282388627) (lf 12282388627)) (node (lf 15369543813) (lf 3277151) (lf 15369543813) (lf 15369543813))) (node (node (lf 963870386419851410) (lf 69825498701911) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 97318121824393) (lf 16040943787) (lf 97318121824393) (lf 97318121824393)) (node (lf 12416639145) (lf 1728691) (lf 12416639145) (lf 12416639145)) (node (lf 1925325) (lf 2080894) (lf 1925325) (lf 1925325))) (node (node (lf 10671579287) (lf 123709958095008) (lf 10671579287) (lf 10671579287)) (node (lf 1417261) (lf 130307900350637) (lf 1417261) (lf 1417261)) (node (lf 106115691405487) (lf 17114816699) (lf 106115691405487) (lf 106115691405487)) (node (lf 132506252353681) (lf 131953610063926) (lf 132506252353681) (lf 132506252353681)))) (node (node (node (lf 13221798021) (lf 6308954199) (lf 13221798021) (lf 13221798021)) (node (lf 3020234789) (lf 1892455) (lf 3020234789) (lf 3020234789)) (node (lf 106114751766673) (lf 140203773485287) (lf 106114751766673) (lf 106114751766673)) (node (lf 869299194305118368) (lf 1148555359906676926) (lf 869299194305118368) (lf 869299194305118368))) (node (node (lf 14026940553) (lf 68725987057755) (lf 14026940553) (lf 14026940553)) (node (lf 100617059360931) (lf 132506789404841) (lf 100617059360931) (lf 100617059360931)) (node (lf 4161200178) (lf 1007667) (lf 4161200178) (lf 4161200178)) (node (lf 15436677319) (lf 1376296) (lf 15436677319) (lf 15436677319))) (node (node (lf 12349341846) (lf 140202833862875) (lf 12349341846) (lf 12349341846)) (node (lf 6789194545579406164104) (lf 68726792478821) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9224227824150620029098) (lf 16577781943) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832771277) (lf 117659019165736) (lf 14832771277) (lf 14832771277))) (node (node (lf 6510092321) (lf 6913040483) (lf 6510092321) (lf 6510092321)) (node (lf 12819226791) (lf 132507057823917) (lf 12819226791) (lf 12819226791)) (node (lf 106115691372703) (lf 68727664902236) (lf 106115691372703) (lf 106115691372703)) (node (lf 6107619411) (lf 125356808634426) (lf 6107619411) (lf 6107619411)))) (node (node (node (lf 11342585993) (lf 1108007568553853078) (lf 11342585993) (lf 11342585993)) (node (lf 1315106069726691365) (lf 901223) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 132504104607913) (lf 1144045712696983726) (lf 132504104607913) (lf 132504104607913)) (node (lf 1613893) (lf 3227941) (lf 1613893) (lf 1613893))) (node (node (lf 945853788618670227) (lf 15101305051) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1035927981531652258) (lf 128108474212521) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7010591510958326464662) (lf 2056439) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5906178116) (lf 1572928) (lf 5906178116) (lf 5906178116))) (node (node (lf 102265185853586) (lf 1008928926708973726) (lf 102265185853586) (lf 102265185853586)) (node (lf 96218878664867) (lf 68727060930605) (lf 96218878664867) (lf 96218878664867)) (node (lf 139100906021037) (lf 8389615707) (lf 139100906021037) (lf 139100906021037)) (node (lf 15906611405) (lf 105564659515436) (lf 15906611405) (lf 15906611405))) (node (node (lf 12953329809) (lf 15369789603) (lf 12953329809) (lf 12953329809)) (node (lf 35737416605737) (lf 139104127590573) (lf 35737416605737) (lf 35737416605737)) (node (lf 105015911309487) (lf 139105000063164) (lf 105015911309487) (lf 105015911309487)) (node (lf 14698602707) (lf 117661166649416) (lf 14698602707) (lf 14698602707)))) (node (node (node (lf 112159850864772) (lf 6376104027) (lf 112159850864772) (lf 112159850864772)) (node (lf 125905692598437) (lf 8781695141208057757862) (lf 125905692598437) (lf 125905692598437)) (node (lf 483379) (lf 1085498367919587536) (lf 483379) (lf 483379)) (node (lf 15369576645) (lf 3244363) (lf 15369576645) (lf 15369576645))) (node (node (lf 14429708439) (lf 16980386013) (lf 14429708439) (lf 14429708439)) (node (lf 393257) (lf 1925227) (lf 393257) (lf 393257)) (node (lf 9076653869361651826838) (lf 2056403) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1044945627757707400) (lf 1867876) (lf 1044945627757707400) (lf 1044945627757707400))) (node (node (lf 761889) (lf 436900847076180000) (lf 761889) (lf 761889)) (node (lf 102816082649251) (lf 132507057873125) (lf 102816082649251) (lf 102816082649251)) (node (lf 69823350956091) (lf 16980599003) (lf 69823350956091) (lf 69823350956091)) (node (lf 132505178579089) (lf 102266795671606) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 11208532131) (lf 1876069) (lf 11208532131) (lf 11208532131)) (node (lf 1369155862660481064) (lf 1957999) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 4362584112) (lf 2089087) (lf 4362584112) (lf 4362584112)) (node (lf 1802450) (lf 131955757547606) (lf 1802450) (lf 1802450))))) (node (node (node (node (lf 10872832132) (lf 51682952798290) (lf 10872832132) (lf 10872832132)) (node (lf 12013887651) (lf 1062977070778040484) (lf 12013887651) (lf 12013887651)) (node (lf 132504104607919) (lf 140203907735783) (lf 132504104607919) (lf 132504104607919)) (node (lf 106115691421857) (lf 1148555360443678942) (lf 106115691421857) (lf 106115691421857))) (node (node (lf 11678236816) (lf 16846119067) (lf 11678236816) (lf 11678236816)) (node (lf 100616656707747) (lf 128108608659657) (lf 100616656707747) (lf 100616656707747)) (node (lf 12550824099) (lf 1085497268139327664) (lf 12550824099) (lf 12550824099)) (node (lf 1026932878649892996) (lf 3318163) (lf 1026932878649892996) (lf 1026932878649892996))) (node (node (lf 10805764233) (lf 69825364451415) (lf 10805764233) (lf 10805764233)) (node (lf 97318121808009) (lf 9224444023324234498218) (lf 97318121808009) (lf 97318121808009)) (node (lf 12953526441) (lf 1126035161941164210) (lf 12953526441) (lf 12953526441)) (node (lf 1925339) (lf 100066832859176) (lf 1925339) (lf 1925339))) (node (node (lf 14966841503) (lf 1013431976714698912) (lf 14966841503) (lf 14966841503)) (node (lf 8707655931444491223180) (lf 139104127639725) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 106115691405471) (lf 16846119099) (lf 106115691405471) (lf 106115691405471)) (node (lf 1008921229187940496) (lf 138550679928886) (lf 1008921229187940496) (lf 1008921229187940496)))) (node (node (node (lf 9731907717) (lf 999917328870719638) (lf 9731907717) (lf 9731907717)) (node (lf 55528357437477) (lf 7382818914) (lf 55528357437477) (lf 55528357437477)) (node (lf 132504104607917) (lf 140203773452463) (lf 132504104607917) (lf 132504104607917)) (node (lf 869299194305052832) (lf 1148553160883421374) (lf 869299194305052832) (lf 869299194305052832))) (node (node (lf 11879587985) (lf 8389369947) (lf 11879587985) (lf 11879587985)) (node (lf 127005875298467) (lf 128108608430249) (lf 127005875298467) (lf 127005875298467)) (node (lf 4161200178) (lf 811091) (lf 4161200178) (lf 4161200178)) (node (lf 15436792007) (lf 1409068) (lf 15436792007) (lf 15436792007))) (node (node (lf 12349259912) (lf 140202833862871) (lf 12349259912) (lf 12349259912)) (node (lf 8560118009301034123428) (lf 68727060930661) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 9224227823600260169882) (lf 16577650871) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906513101) (lf 125355600674856) (lf 15906513101) (lf 15906513101))) (node (node (lf 12953329823) (lf 7181492323) (lf 12953329823) (lf 12953329823)) (node (lf 16040583343) (lf 139104396091597) (lf 16040583343) (lf 16040583343)) (node (lf 140200686117047) (lf 8389492828) (lf 140200686117047) (lf 140200686117047)) (node (lf 1761491) (lf 131953878499386) (lf 1761491) (lf 1761491)))) (node (node (node (lf 13490069641) (lf 6510288983) (lf 13490069641) (lf 13490069641)) (node (lf 125905424130211) (lf 127008828350631) (lf 125905424130211) (lf 125905424130211)) (node (lf 132504104607889) (lf 1974385) (lf 132504104607889) (lf 132504104607889)) (node (lf 178127595208773) (lf 3326257) (lf 178127595208773) (lf 178127595208773))) (node (node (lf 12282159251) (lf 139103322218715) (lf 12282159251) (lf 12282159251)) (node (lf 1384489) (lf 132506789159081) (lf 1384489) (lf 1384489)) (node (lf 9076653869361651925158) (lf 2023651) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5906235465) (lf 1638472) (lf 5906235465) (lf 5906235465))) (node (node (lf 119857371898002) (lf 1144037465621479582) (lf 119857371898002) (lf 119857371898002)) (node (lf 102816082665643) (lf 68726792429645) (lf 102816082665643) (lf 102816082665643)) (node (lf 139101174472877) (lf 8389615675) (lf 139101174472877) (lf 139101174472877)) (node (lf 1712209) (lf 125355869110316) (lf 1712209) (lf 1712209))) (node (node (lf 15100813457) (lf 15772475619) (lf 15100813457) (lf 15100813457)) (node (lf 62125695672361) (lf 130307497500845) (lf 62125695672361) (lf 62125695672361)) (node (lf 105015911309471) (lf 139104999932092) (lf 105015911309471) (lf 105015911309471)) (node (lf 14430134419) (lf 131954818023496) (lf 14430134419) (lf 14430134419)))) (node (node (node (lf 112161729912964) (lf 14967087323) (lf 112161729912964) (lf 112161729912964)) (node (lf 125905424130181) (lf 9076843046387410583718) (lf 125905424130181) (lf 125905424130181)) (node (lf 3959873587) (lf 1085498367919587504) (lf 3959873587) (lf 3959873587)) (node (lf 13490495621) (lf 3260747) (lf 13490495621) (lf 13490495621))) (node (node (lf 14429905047) (lf 139103322218701) (lf 14429905047) (lf 14429905047)) (node (lf 3221561380) (lf 7449976939) (lf 3221561380) (lf 3221561380)) (node (lf 9076653868811560468630) (lf 2056371) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1044949476249731208) (lf 1884262) (lf 1044949476249731208) (lf 1044949476249731208))) (node (node (lf 10805829783) (lf 436899747296051232) (lf 10805829783) (lf 10805829783)) (node (lf 129204361715875) (lf 139104396091627) (lf 129204361715875) (lf 129204361715875)) (node (lf 69823350956087) (lf 16980598971) (lf 69823350956087) (lf 69823350956087)) (node (lf 132506252353737) (lf 109963377180726) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 11476967587) (lf 59380406698052) (lf 11476967587) (lf 11476967587)) (node (lf 106114751783085) (lf 69826572574823) (lf 106114751783085) (lf 106114751783085)) (node (lf 4362584096) (lf 69827176546398) (lf 4362584096) (lf 4362584096)) (node (lf 1720516) (lf 138552827412566) (lf 1720516) (lf 1720516))))) (node (node (node (node (lf 11074084997) (lf 51682952798290) (lf 11074084997) (lf 11074084997)) (node (lf 8338730055520019054755) (lf 1044961022799544484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106114751766697) (lf 132507192058031) (lf 106114751766697) (lf 106114751766697)) (node (lf 7121298999747529801888) (lf 1148555360443678910) (lf 7121298999747529801888) (lf 7121298999747529801888))) (node (node (lf 10805715081) (lf 9224371956933029675162) (lf 10805715081) (lf 10805715081)) (node (lf 100617059377319) (lf 128108608659625) (lf 100617059377319) (lf 100617059377319)) (node (lf 409636) (lf 1007715) (lf 409636) (lf 409636)) (node (lf 127008023060679) (lf 3309933) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 101165808402568) (lf 1576312652513886294) (lf 101165808402568) (lf 101165808402568)) (node (lf 128104984289445) (lf 1941613) (lf 128104984289445) (lf 128104984289445)) (node (lf 105565532897448) (lf 17114783975) (lf 105565532897448) (lf 105565532897448)) (node (lf 15705260236) (lf 102265856147496) (lf 15705260236) (lf 15705260236))) (node (node (lf 8191210140627843104918) (lf 123709957996704) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16040468655) (lf 139104396091621) (lf 16040468655) (lf 16040468655)) (node (lf 140200686117051) (lf 8389607532) (lf 140200686117051) (lf 140200686117051)) (node (lf 1080987069898653840) (lf 109963645616186) (lf 1080987069898653840) (lf 1080987069898653840)))) (node (node (node (lf 11342520453) (lf 1108007568553951382) (lf 11342520453) (lf 11342520453)) (node (lf 6778331173) (lf 7382818914) (lf 6778331173) (lf 6778331173)) (node (lf 132503030833297) (lf 1144046262788374758) (lf 132503030833297) (lf 132503030833297)) (node (lf 869299194036617376) (lf 9408965512754617893054) (lf 869299194036617376) (lf 869299194036617376))) (node (node (lf 14027202705) (lf 8389402717) (lf 14027202705) (lf 14027202705)) (node (lf 127005875364007) (lf 132506789388489) (lf 127005875364007) (lf 127005875364007)) (node (lf 450610) (lf 811059) (lf 450610) (lf 450610)) (node (lf 1646665) (lf 1490998) (lf 1646665) (lf 1646665))) (node (node (lf 101165808402568) (lf 140202833862815) (lf 101165808402568) (lf 101165808402568)) (node (lf 8560118009301034123400) (lf 62129722662957) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 106115557187757) (lf 8523849851) (lf 106115557187757) (lf 106115557187757)) (node (lf 14832738501) (lf 131952670539816) (lf 14832738501) (lf 14832738501))) (node (node (lf 15100813471) (lf 15504023779) (lf 15100813471) (lf 15100813471)) (node (lf 8781505959783715651750) (lf 139104396091565) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 140200686117039) (lf 139104127525053) (lf 140200686117039) (lf 140200686117039)) (node (lf 1794259) (lf 138550948364346) (lf 1794259) (lf 1794259)))) (node (node (node (lf 13490266249) (lf 5973401673) (lf 13490266249) (lf 13490266249)) (node (lf 125905692565667) (lf 9076870068535266394310) (lf 125905692565667) (lf 125905692565667)) (node (lf 8855234388183685070992) (lf 132507192107217) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 13758963909) (lf 3350935) (lf 13758963909) (lf 13758963909))) (node (node (lf 14429642899) (lf 16980353243) (lf 14429642899) (lf 14429642899)) (node (lf 3221561380) (lf 1080992019110461640) (lf 3221561380) (lf 3221561380)) (node (lf 9076653869361651925142) (lf 2023635) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 114912455614661) (lf 1753174) (lf 114912455614661) (lf 114912455614661))) (node (node (lf 119859250946194) (lf 1144036915530088606) (lf 119859250946194) (lf 119859250946194)) (node (lf 102815948431523) (lf 68726792429613) (lf 102815948431523) (lf 102815948431523)) (node (lf 138551150198956) (lf 8523833403) (lf 138551150198956) (lf 138551150198956)) (node (lf 62128917192777) (lf 131952938975276) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 15101075617) (lf 15504007331) (lf 15101075617) (lf 15101075617)) (node (lf 62126769446957) (lf 139104127393965) (lf 62126769446957) (lf 62126769446957)) (node (lf 140200551866551) (lf 1139548160517701820) (lf 140200551866551) (lf 140200551866551)) (node (lf 14832787653) (lf 138551887888456) (lf 14832787653) (lf 14832787653)))) (node (node (node (lf 1302673) (lf 14967070931) (lf 1302673) (lf 1302673)) (node (lf 125905692565637) (lf 9076870068535266164902) (lf 125905692565637) (lf 125905692565637)) (node (lf 12550856883) (lf 8892402629997261095088) (lf 12550856883) (lf 12550856883)) (node (lf 125907571875973) (lf 3293515) (lf 125907571875973) (lf 125907571875973))) (node (node (lf 118209782145171) (lf 16980353229) (lf 118209782145171) (lf 118209782145171)) (node (lf 92919941079177) (lf 16040960235) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115288719529) (lf 1859795) (lf 106115288719529) (lf 106115288719529)) (node (lf 181426532859980) (lf 1966192) (lf 181426532859980) (lf 181426532859980))) (node (node (lf 12819112095) (lf 123710025212113) (lf 12819112095) (lf 12819112095)) (node (lf 837765199746654370) (lf 132507057873069) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 69823216705591) (lf 17114816747) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709085524113) (lf 117659958689846) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 11476983971) (lf 59380406698020) (lf 11476983971) (lf 11476983971)) (node (lf 132503030849709) (lf 132507192090855) (lf 132503030849709) (lf 132503030849709)) (node (lf 4362469408) (lf 69827176546366) (lf 4362469408) (lf 4362469408)) (node (lf 14765670596) (lf 131956697071716) (lf 14765670596) (lf 14765670596))))))
set_option maxRecDepth 524288 in
private def p2469963 : Prog := (q (q (ReplayFast.packedGroup 6 0x131a28dc2770a35148601e84c5000910b60a0841f015e10b209dc0a90275147e007801701a114760d1809f813e0a2220fc073083d134601e843e88d70aac2684439813610e201dc04b00a200ec235402f805e0c7228dc0ad05390e961d281a0873f06841cf400d801a014200ac01500491466007804c855b0a841568298800f02a400384ae850f0a1c0d0c1a1038d145e1398344833b06741004515832608a410043d9867e07dc144422184420d12177c2ef07b20bac201451382b605f2288c15306ed143e0a98372899307b41a784c885a30b44118836c8a1b03e4237450b8452123a09cc0350271119e1a684668a130d740a8837288bb023c22e4507858e111a282c08f01710e7604b82f50739140e17182f5038d14060d1829e89ff0b6c14244fd85ba071a09bc141026d13ee212828289f3066c21244d388ee08dc1b84449869a1122236c26f08d90666137819888d30d3423443d785ce134a1eac2e107ad0bbe17783d489ef01fc058405d80ba010a27ac1a303f913ce0138018896f066c0fe4063829a018c25b432d865a082219ac335050912e6054834b097113c60b0811f026912e615384b889df0244167841089c70bf427144ed84d60a420e7c009019503460fe81fb039e0692003c0cd000e033a04cc09901a1029609080a489d70e9c10444e985a6111a1d0c09d01a10e561ca83a089cf005c06844e5824202b409c4469824611a219cc095000904ce19c813289c7090c146832706f9138608c841a8277051408881010922009401c813a89bf00d402643538072012a116c22d06a5137604884db85ae0cae093832b06cd12ce1a584b289b30b3422344d782e6049a014c02900a113560a18039009d0176028805d0099134e151843a834f069c25844d182120c72264c4c906d1133e0ae812a899b0d3c24444cb866e07f2115c22b06a70d4c1b444c9845207ea251c27f024d0d460cd820085930b241a88366841b128c193828c817b022c05e4041841a08440f9834300ca0102263c275068913160fe80090099130e11b81fa898306740fe432d865a0a3225ec35b046e0dd21bcc37905ba0bb420584bd038d0e8e1bc83a3097f0b9420544bd86b60dd21bcc37306f20d6420544bb812e027c00244b984de0a721ffc47707fd0d561ed835507c912de02a814c81c303a403f80e0887f047c21f44b5868607ea259c141092204d409b80af08a112c61a6803d084512be0908123000912b60cd8425050d12ae121837c874f0cb414842d9869609dc056829882bf057c1bf41bf85b206fc1d3416582da0592097c12f075d12a61398288870309041c043ff85ce0dc21ebc2f1038d0bbe17783fe87ab0f5c17383d487ff0bcc1ff44a582aa1292253c2fd06f906660cc82a5050512960c8818b02d611f224cc08b0931128e17e837e89430bdc17281c687470dd41bc835906b60bdc0e342478746091a24fc01f022d11ae009802481af05840a781410752061c07e847d0072035a1d4c107028a061a06bc11f026604dc199834b0296035c05843a584e20d121cfc33b03f90a7e1a181fe85370a6c19a829e872f0864235422786b6089a1cac397072906fe1d281be87270ea41c941bf873e06fa21ec1430879089e0f7822681ab047c06a412d823a04b2215c13f085510660748418851f0bec147449d84e6021a13fc32f04fd0dae1a7836a821f00fc09b40ff821e03fc012449b81b2021a109c01300a101061a68041026d020e00b80508103020c0408344841b083419b82128933023c1ea449782b2063224ac1450321124e08c8416887b04dc09a8039087912460b581690049107608c841c88530444214438d807a013a018c01300610e2e1c683330715123e1a7836887330ea41cc448d85da0dc2217c13f085d07ce108821303e60952245c355091308bc1b443a1874206fa243c1ed03f9121608c812e89070cdc0fc448183da07ea113c237044d017e09c813701d6017a23fc34303f911f608580fd004911ee135828c88f303cc0bf447786b2102c23ac33b03f511ce047840e88e302a409a446f80d605fa236c2a3050911ae0eb825c88d300fc09c439b873606fa233c03d026d119602280ca814b029409a439d83420a221c8c1bf07220e72231c11b0839118601e8138880f0b4c203445f854e033222ec27f064e0d9a226c2370899116e0398111028a063a22cc2cd06cd115e0d081f888ab02740d1828688a70b7418d445180720092227c06902f911360f781f888970b6c138828281cf04540828024805b00b40738024889300f40d38210855b06b415681a8888f0d3c1b3412d82be04b20b9c32b06d1035606a8172888b066c141417382e6052a0b2c349026d058e0b181648887090c1c04441867e07ea03dc0cf00f6034221fc161026d10f60538024887709bc141443985e60a1221bc22906e110d60e881cf06e110ce1aa8368886302940908138850309ac140416582ca0092217c0a7085b10b40b48339867204ea02fc05f004910b60b481328857040405380ce88530404012442783de07ea212c33f03f9108e0f68210884307c40fd441f80da009220ec08b024d106e0488126883301fc059412b823204aa20bc08f024d1056135808d04fd104e048841184d609fa207c11b024d103608c8126881708dc11f81c6881301ac0be440786aa0d9a202c19b03f1) (q (ReplayFast.packedGroup 6 0x107a0eec077031d04fe09f80210a4601c42148188837b0e44123405f856a07740de4011871a00f4008805e8a5f08ec1b8443d849610f211ec23d06e1012610b80488a47124403c802081ff03fc19044f783c6099a24fc235047a071a143c4ff050d10160f78233080910f61a38522877308e411981c6873f103c1f440038002000c050433386660cf421e42258046127a110c35906b60e7a07ac3b901e9087e10f82208447088c1128344898f01dc02541f9843a087c0fc4445854a09bc222446584760dd2136c1c104d9113e0a28464877305042634213828a084a018c073006109660a084f6804304fc2274011804200420f2c25903c9079e12c81e684ab096412a425384b2094a133c2670771099613283b884c7098c1dc426984d20ee203ac075077101e603c83b880df01bc1dc407180e20ee2124c249077108d611a83b8846708cc1dc407780ee0ee20f1c1e30771077e0ef83b883bb07741dc426184c20ee212fc25f0771093e12783b88497092c1dc424d849a0ee20ecc1d9077108e611c83b8847b08f41dc423b84760ee2229c2ff08a514b6170844483330bc40cc40938126049a295c1b703f904460a7811088bb0b3422e4465883e029c232842e89cf0ad42734139824604e2294c0730831121e19e8136827b066c09e84870359149e1a7837e8a4b09bc1a244c7898e01b40734523856e0e1202ac03500a909d61ac827505fe0b12109c0730425143e155811305ba0bfc18e443d892210f2027c41f009d139613b831302420d12263c0f5031205a420f445582a21152238c491031d11a6163850881eb05040c58191022a124205ec0f501790f4e0ac812a857b00e4099415f85fa057a092c14308d1044623883d300da11f206dc12501b60af2018c111006107460e88200877b0bf41964205840a0ef21b2c365077912e628783bc88d311a41de42a789720ef2145c2a70779052e145814a834f069c1de44b389ca0ef2254c4c7077904ee09d83bc800f001c1de446b88d60ef2216c42d077911b625483bc889311241de445f88da0ef21ebc3d70779106625983bc833306641de42d985b20ef21a5c45f077902be05783bc815b02b41de4307860e0ef2186c30d07790c2e18583bc85ff0bfc1de427784ee0ef2054c0a907790d1e1a383bc85570aac1de431386960ef2152c2a507790aa615483bc86230a2c20c40b1851602c2187c28b062102ce14580b285430a841de429b85360ef214cc29907790a7614e83bc852f0a5c1de430585160c3a15bc305077909d613a83bc84df09bc1de41ad851606b2151c28b062506ae14582b682b70a2c0d5411b85460ef202cc15b06ae046c02c4207842e081a290c14502a20f4c0c5811102c5146e21381c689ef005c01e838d085e107a26dc21509ed0b3e0aa835d01ae035420f427f88360244167827e897f08a4163836c895b0b34250c22f06d911c60c8818b0216058a22ac14507a50e8600783a0889f06440c5816b085110ee11484748657023426d427d859a09f2108c08b05a60caa0fac1f5006e08421e9c191031201cc0b14395872a049a0cbc197038d0ce625682b308aa0ce21b3c4a107a508260f4820882bf0d5c0af41e183c20c8a102c11f08e107261b38369039208140df44358236106a1edc2b1089d017602e804c851b03cc146401180ea107c00842e985d20c921e7c153065212fc1ba410f8246043a136c1a104d90e5608c811b07b50d9621a82f108750b0e1a480a481c30b0c07040fb872a03ea15ec0a3010d0a3607b83ce84db0ba4141421b86ca0d12102c2bd04da0a320f5c21b03d6081227fc27109fd12b615984ac8a230d74288451383460802287c26f054611b414184a909a3002c00244cf83de0684100443985da13f21bbc4a106ed0a9e153843886fb025c1be439d869a0e72261c1ed0a4104ee1a5813a873b0504268427384e60e72211c34d084512a61a5851a85df09ec177443984de10e205dc3ab01f202ea238c34b026911861a6846088230b1c2084469869611c2227c2eb0649108e0fa803f041d0e9e12e8320866b0bdc1bb401180220f0a106c2fd04190ab60f784c2852b026c19a401180220eca12dc243042a096a105c2370341004600881f3899e0eba0ddc15d08110526068800b03f9004600883c2808303dc0bf40118772004402081bb076e08541218041028605240ddc0a90696050c01e846908621464002413d802e066c15981ba802300441de81f3076e012612183a6802301040a1801080830ee41d984a900820ab40248243042a082a024c06b02fa05641de83b70696047c01e813d084607b414a844e808301241dc4011869a00f40208027009a06ac00884ae804f0d3401e804d0096009c02f44f78486081a024c3b3009212a603585130761113e1ae834480930eac024803d02e9012602482ad899a0f02024c443009205d60ba81f3842a0eda0bac3b70486082a024c35d05160d341d6815301aa0ab40ac817503e606ac00a844f0091110e07980bc855b0d740a9811f055909760ea825c874f0e9c102432986ba143a0a5c11f029604d407484f6855b0ca4156437d85e612a2194c13d00fe052a156c13d029603a40584149855a0ca410340598a2601640a442ad848602a41a5844306fa056417d813506820ab223cc06b08f113961a584e4816f03c405b44c786b2) (ReplayFast.packedGroup 6 0xd9417f802e825b143c09d80a7000e0fac09683e086770244270833b02a20bca19dc33b01ea0f1219dc0a7000e0e52042c08501bd078615481e0867305dc18f433385ba05dc199433786120c7a19ac2fb08f60ada12ac37b04a90a8e1bd82a284af0dec12b4333871e0f0a194c38507850c961c483c2863f0e1c1e1431b87160f0a127c24f07850c2e18583c282f305e41e1417182e20f0a0b7c16f0785094612883c2861b0c341e1416782ce0f0a0b6c16d07850c2618483c286030c041e142b7856e0f0a188c383078505de0bb83c2860f0d1c1e1430586c20f0a17cc35f07850ba61a483c285bb0d8c1e1418383060baa049c119012500ce09180328023050400842bd80020ba2028c22100a102ae0a180aa8493025c12440a5812e029215cc2710a5909f6084827c807f09c401f4149829e052203ec14100f909d616e8274821f0d3408740cf866e033a0f8c4f903e10a9e01382a7040606a2125c24b078509b611f82bc8387070c13642a1823609c417f8298849b12141d7422382120aac007419f880a066c157844b038e09b419f819e841709341e141ff87a607fa0e9c113041500be017831a836f08dc1ff403f83a60aca019c03f03da088c01940e9820a03a418f81b70535086e08f821a80a30f54297400d8626001c004841f00e602bc20c834106860a8414e84f5060e0ae2004c141001a014420c800908fd067e11c8456813f067c04f42f78466109a17ac30706390bce20783b085d70ab417581c7093e0bb413242eb85ba0d64297420b80ee12520c3c20b072904060a28101030d0ba601a804c85cb039c0ee42e3887a0f0a16fc4e30795099623a852e83e3066c19c81f103f90896064822480370c4400d40d3825e08ec15e826503be146a055c06f00a2012c0098450814b02ac069849c8033006400f80a4859f11cc1d842cd829e117a162c07701ad05a60a080c90266107c0b480fd03110b0e06b811f0a5107660ec82e8850b053c27d425f804e0f7a067c25f03f502ce05980ce84f30ebc1d980070755036613c80d90589039615884fe8037006c07240d187220342124c249050905260a483ac821b04341d6400f801e0eb2063c0c70759011602283ac81ff03fc1d642bd866a0eb2159c51d075908961d183ac81c7038c112400381c6000a14ac2cf07590a2e23583ac85030ddc1d640a381460eb213ec3db075909ce1e783ac81c3038c07042658a220eb212ec28b075909661be83ac8493140c1d6424784e60eb2121c4bb0759082e071849883ff0ea41d641e788fa0eb206bc0d70759035606a83ac81a7034c1d640fd81fa0eb200ec0e30039036606c83ac83bf0b941d641d385c60eb20e7c0e305f1041e08383ac8143038c050411781c6045a06fc0e301bd039607283ac83970bd41d6416585ee0eb20abc0e302ad054e16f83ac82970bcc1d6412f82a60eb2084c1090759042e08583ac822305840a540dd82220eb2051c2790935021e13c80a301ba021a053c0a708a9004601383cb079207b401e81a7098a00442578164823b04a408e812e838b0e440fe41b986ba054423241ad8722048c1a241ab84860d5c253419d8492098a0c1c17f01e208a41d3415581e20974192414f85d60eb20a4c2b105290436086814f031904ee1eb820b07fd025e04b83ac827312dc1a881ef03a6071a04dc09b075902ce03d80b2813f027c1d64133894a0eb2098c10d075903be11f848c81d7053c1d640cb86520eb2064c1550759031e0a7815507dd031601380c389620f2a060c06f04d100be01781e4809b012c279804c817f0cec1ac835b032e07fa027c34d009d029e1238520814b07c40f6804281070b34041851506d902660378264810709f4193845880cb0884292404f8242145a023c2fd0525005610b83bc802300f4258834d03da056c262820f095e119c230801101d6019400a400b8016073a022c10909cd009e1db8143069a00f42188045000a048c0134045807a050c28c400f801e0262010c40f07cd001e0a18007008e008406280450a45001e003842b0286013c01c8429004a033c098845a80fb05ac15e4007800e00840a180a704b20ad40d680c309be01f40dc8083042612440f380050396120c0524083800e09640d681b900ee077c24880c880fb050c26f82b3056a008406080c703261344257807d017e020c0b682c28107050c26f8259000e0084044808300e6107c1998491085e03bc17d8305038a018c140840107f20fac1ab84aa8107050c04140bf828602fa061c1ad0016067405f82130372072c0f340bf80ee0142053c021017e030c002809d014d030e0108095014d02fe01a804e814f008405383370291029e01080c1028604e40538005014a084c24840a7804203040a18007035603d405381350922061400640a780420d0c0a4404f828610bc02740478042050c05f8013092204ca010c1430196029c02380210196050c00980c308e1029e01080a7027500860658021028614c42148183057904ee01c813108b60092065c247089d03260a1818f09aa10a2003c143015204ec00380cb0696004c20c83430a3d001e09d81430a66004c0648007083114ce0a185330a6b01cc028453388320d0c091812109a207f2298c1430196113c291c01308e101be03a806f00490e460f8800480a7098c0378052871b08ec21042478202))) (q (q (ReplayFast.packedGroup 6 0xac00483bb00520002005c02500fe008c0ba80530635000603c802b0002002c00480dd09160ec203cc00b028a0eaa015c3c1000208940054001877600ac183800b0122000426e827f08060adc17982dd032d0006015800b000205dc1dd4053867a0c142338252805b094c07083328057002c00483bb00560234029802d07a1014e00384e1005a0f92015c3bb09de00ac1dd8477001609ac029828f02e9014e1dd800b082a11a40c3402b8776002c1df847709c200ac03c83c4805700240058053077e11dc0a2811301de01f416384d3038e0c0419081e5005614d203ec413077501e603f817480a70eec277800b00a601e403e8085077e0ba401280f502f2055a042c47702ea0efc03fc309004901f60a683ae80f3002c02983bf00fa0ba403c407d877613841e2407981ea0094184817902ea11dc0ab4025828205b4174841f01ee01f40124053877601fc1dd800b002e05140038113056a139c05980890612104418e402d85ae1282005c3b300160eec13f802d077e0eec005847701da106c0ac832f0522014a016c4dd0781002e1d98079005a00241dd848500d605fc0be80f102b213b4069840b075e050c09280a9053e002c257407b89da0eea03cc3c1076600b400483bb00f201ea041c027075d01ee05a84a105960b54237822b01f501e600484ad077501d603d84d0805b00b41d54071872e0f22016c3b3005a03cc237800880a70c1c082402d805a11dc1dd8273059d00b61d583c100120eec014c22f02e6105a004c3bb0012014c0148151076210d4064402980e20024029802908ee062c016831b04c20dd2014c053010a01e4038819100a601e40148071801201d41dd8071060e0bac03fc4ef077d01c6038800900ea11dc18f82eb0a5e08ec0e882bf039d01d6004847700a60324232407180a6002423b818108c900261dd8053001201c403a808300ee063c0c5811308520efc127815709de0b7403f408380ea01c40298009020e077203ac053034a0022038c053028a0022016c18b031201c4016400980a6033c004807500aa0f9203ac009019e014c03a8055078901d6004832b077500260678053010601d41f2807705d205b40a0818f0216079c07e800900fb00e403e80b1024204da041c3c505d205b40a08077010501d60678053077601d422e8077011e045c18d8263026a050402580cb067a0be408580fd02620c3c20c413587c60c041dc411780ee093c0f3818d031e03ac0a0839480eb059c0b6835508b201d41f140e789ba0eea03ac17101ce01d2069c30705f20c2c18f40cf829a0eaa03ac07702e202140f180750416037a02ac077028205b40c7818b05d2068c0ab80e305ba047c21f813502f6015205fc307010a045a033c24f00cd020e06581e7049e00e4243804a80ff0c1c1924053877601fc0e084770a5e05940ef80d300a501fe1dd848500fe09fc1df84dd07ca0cd405f8435076101fe1e080cf0776020c1df810909da076c0f081cd02a601fa029c053038d078615b82ab064501d603a84f680a7092c113823b071a014a0edc2b705150706175817784fe0efa067c3ab07760ecc06780bb077e0bac047814d07ca0cd405f82f2829b124c1dd40d385ba034a067c3bb08ba0efc1dd82cf09260ebc17480bf02f201bc18083b9019d04d617482dd017e05dc09a814c819f09a413181e3049e033c012817985ba05e419b41ad82ee08120d2c2130109068e0a080f505ca055c01c843e833b05040ee419782ce0c7a0c2c23500ee06720bdc24b0095037e06f8268826b038409a40bf85ba02fa0bac16d05d20c7a0b7c1f7034612bc1d2415d84e2025c15981ad048504be021810480e7050400480730216032a07bc115031d002620c81210246001407b8008822f041418f818f061a045a082c2b7063d03de20c8121024600141a1842d007a13040d4800c819705b40c74059878203dc1dd810501960efc02c835d00d604b41b8823f046e071c1da821909da0bfc0c1412d855a10e2065c27f00b204bc06540f781ee0416175823b08ee0efc02c810504fe0eea082c12f055a0a0207bc3bb00d605d407b83af03da13b422440f782ba05f202cc0590761032e1ae826d019612f40ef81c681db10240bd82eb01ee0efa06fc0df04ce0c8410e8257062103a606f831c80630bac1e0401d82ae00740b181e30061023604680b881bf0bac25f83c0817f0ba419c401381da0a8c0598013010b05c40b7802480ff010c17181c680970ba40b6832480870c1417c81c6800301fc1838477056e0c7c0b880e702de00940218001097a0b9a000c07f056e0c1c23b831f02e2039c0b780250086059c19482eb0192000412981ed038e09d404284a880870bb40ed8320800301fc1838477056e0c7c0c2818102e2039c0b7802503c204ec194816d038209440218001034a1132021c043009501fe096807f01be10e405f40df83de01fc0fd40bf817e0dc203fc379025a0aa41b7807f020a0bd203fc237047e0de4064815100fe037c13a81c680ff03a40968237047e0aa413b81c705fe09d403f84cb053103a611b837906de03240a8812d0552065c0fb82ff04ea114c074852b01be01fc14d42e789fa0dca096c12d01920de2096c13b025a022c231841d04420fac1f0815101e9088625182c70a120ec2096c33b027604b41e6413b85d6088409d82e70236) (ReplayFast.packedGroup 6 0x7e07280128017002c00e8219003d007600883b48017007412683bf000605b40a080070015007e0eb81b4803b007412680030022056c2588007003e0b7c05e8295004201241db402180060fcc0d583e6803f000c008815b0962007c02480c507f604b40b485090099007e003801107ea0f2409681690a12022c010401d849a000c008815b096213341fb804907f9004600e801f08ee0934003814100460c54008822502da012c012801f00d207e40168252804b01b4012402d828211dc0f68031009e130a008c023049a007c0d78069005a00e405e8003000e00440d583c68073000c0a0800708ee00e2011c023077d00e60a884cb022100b609f8069003e04f40738042803b007c00e8477024a02c4297402380d2007c0548477025a03bc04284d30059007e00f8003004600e40b28047080500d603b8007028205b401a4023807e007e0018039012604941268077028205b401180550196035c00f4043813e071201fc50b01fd00e601c83c0806701a40194039827e01a4117836d058e01fc04484d6806702a40a44031821e108c0b5816d03f20952016c07d038d007e0f380570072019a00ec477011a08f200bc1450226050c0e981dd02160072006c03101a60432001c003049a010c028824d002e0034019801f01f600fa00fc003008603ec00b8477028201d4025825300c2007c05f400d8006093423b80430626016400080d1001a0efc114802d01f60ecc286806b00e10036126800d0686048409180ae801b00b412680750352050407d800300860c4c02c806501460af400681e901c2001404480ad09e2136c1cf405980060934021847701460dc2026c46307d1010e189847703de08dc27280650246058c002403f87660a34237401981e207ec02e8019009900f603b80a100a100b60018069020a042408b844d038d005e0018017076604e409e8129027600f200bc2250007000c126802d002e03ec1d98033007b02ec1df4033860e041c15b80fd052e00f402f81a8802f00b412680fb0006005c01983b3077e0f041d883ab01f205fc02d843280670c1c08382b701fa05c403d814d05b20a5c021813502ba00cc0024017860e041c08f801705ba0d1404b803f026a023c0e3402d849a03ec001814102da00b403b8035831e01540a08058805b000c12680fb00e600b406f8003049a01cc016816d006a03ec060406388c60fb201ac307020e03f40b8812e805b05b403a8141060e041c08f801705ba06b421f8035007200b40314073849a000c03940df81be0f42060c3bf0422101c1e340af81c60012050c24b0466098a001c24d01ee0f04050816f01f60c4c08380fd02ca00f40d4829d052e000c0578317097e0302050c16f01f6045401e81a90a0e000a01ec0fd020e05c407d8313007a07b410780e3095e087c08d81c7014202b40a94115825208bc163836a81f7052c0a740f7878209340838447058e04d4257850b012e07ea069c01f01a5037e23183ee81a7078c08a80de800703ec00180f681470234058409783de0e4406980ad012e028c0e340338626041c0948085035200cc06e40b18162071a03cc079077d05be22382d3077d00060b78000827704ec000415d82ba00020b8c1c3000101460288000807f00fc0004167836e00020b2c19f0001013e0278000813f027c00041638a0200020a9c2a10001053e153800081cb0394000414d859a00020a5c1f10001052614280008287076400040a5814a000204dc09b000104fe27c8000827b052c000413984ba000209bc149000104d61598000826709240004097812e0002032c065000104a62228000824b1014000411b850e000208bc2b90001042e1d08000812704f400040098012024a084c1990001041e1378000820b0a9400040ff86a2000207ec11b000103ee22f800081ef12e400040f580120722079c27d000103c6289800081db133c00040e784b20002071c4f5000103861ec800081bb068400040d585de0002069c247000103461eb8000819f0ffc00040c9801206fa059c2db000102c61708000812b0254000409d813a0002054c2af000102460048194811f072c000408d85e20002042c283000101fe144800080fb09c4000407b829e000203cc2b1000101a60cd800080bf000408d819b088a112c09c405986a6079a00bc1ef0435002613d80018012005c00084cd00b100261d9824d001201e40b4807b0776001c00b800100120edc26683d1059e03ac06b8069083e017c21d80d480f70eec10184b1073a056c16781af002101e612681290776002416182cf04f101d60038141034e00f415e84b30985017e00b825b0001014e17d80fe808b01dc003814102660f4200bc0170a0a0eea018c163021900ae17d8292804700d426340178756005c01583bb0046000402c83f104760994004842706cd00ae00b83bb004600241e080c9027e0932011c4d90001005e1d58017004607cc000402380460eca00bc009077e04240a1802b056a005c02284df00ea017a015c0270406050c00483bf035201ec155822308da0342011c3bf004605140048001021201dc0c78159069e0da4114838104c500a617d8526804b038c0c74009877609fc0738009004700c41df4009801213340004009801200041dd80910836103c19881190762008c1ce84db076d008e11083e48013000402c83b28003)) (q (ReplayFast.packedGroup 5 0x29409980d900de0c641344003800e051c0084001801e0bdc02883ab0006002400782f7012612141da8013047200340e383e5004e085c00a820905f20ba400081fc801b000c114800d06d1004e0018093076a003c17b842101e2120410081fb096a001412f819301ba07a404a82170362081c04381d504820262004c3ab001e0efc17b80790012022404a809d072207ec0fe822901ba103426b83e50156040c18180e880231084240801880130efc03c800f05ee0394004811a801f003c00b850d0015003e00b800b08f2000c00583bf001e00cc06a806b0022004c067802b0305005e00b800b00d601041d580170016004c001809300d604f423b83b5086e0e5a00bc3bf0016004c09680cf02ce08a411f83ab000601ac0498079005e005c10a81c7060206ec041401782aa05fa009c00f0781004610c83b4801f000c244800d864e0a42005c3b3000f002c003824d007a00d2004c0dd0849001e0058007001a000c0238009001e100c0dc8062801f0bac04580b501be10741f28161016e0672004c225080604c41128077001e0f94162819d07de0d5c004400f823a04ac0638496801b001c005800f003a007c10b800c801f003c04580b8801f08b42478231088e032415d848f045203b40fd400d89d6000a004c07b02b205ac248837f03c6014a003c00300160044009800d05fa0024007800d0022001c00b821707ee06e400183dd02be0f9a00bc3bd000500260058013001a13a4004400d80120efc175800d002e0f42006c3bf075601e4089814503ba056422382c700520c72004c00300ee0894006802100060bf40088009001f0f2410b832c801300440048217076900260018007069e0044253824505920b441cd83990726024400481b307b9003611283bf001e0f440018011077e003c1e4821700ee080c1a7800d078e10cc0f580f4801f000c098807b00f203cc00381450136003c0a181e300360332009c0030016004c18a807700460f2c12f815f07d200940b780a707f9009607581fe8047008c00184e90022056c258802d07ca00941e8402d830a0142012c003028a07b40718077023208340938159011200ec17b848103fa131c08080dd047600dc0ab807d01b60012011c00300ee08942648021808a0f441f2815f018e07fa00fc003069e129c11682c905a206f2009c00b077e004c00f80170795007e1df82eb002e13241e8401785d601e400b40138006002c1df807b026201dc00983cb00f2026c0038145063a007c0c74013800601dc1df801102b6004c061824c8027000c098807b0022056c03c81370136001c0a2831d021607d40c780cd002600140f682c10101) (ReplayFast.packedGroup 1 0xf05ee014400080b5001602ec001800d0781000e00783bf02ca000405a82f7001610840788475040212d4220800501ba000c22180b3001e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469963 : (runProg 5 (evenMask 217) (s2469963,get4 s2469963 0) p2469963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h3 h10 h14 h26 h28 h30 h52 h58 h59 h60 h64 h108 h122 h128
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u74 := (R u10 Z440 10)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u76 := (R (R u3 Z3895 3) u12 12)
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u106 := (R (R u3 Z3921 3) u42 42)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u211 := (R u212 Z3335 212)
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
  have good : Claims4 f s2469963 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),Z4157,(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R (R (R Z2565 u52 52) u58 58) u178 178),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1213,Z2834,Z1213,Z1213⟩,⟨Z1633,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1633,Z1633⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z2316 101),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z911 u90 90),Z2646,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u121 Z1276 121),(R Z2909 u128 128),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 Z1755 106),Z3670,(R u106 Z1755 106),(R u106 Z1755 106)⟩⟩,⟨⟨Z538,Z2382,Z538,Z538⟩,⟨Z1000,(R u101 Z2740 101),Z1000,Z1000⟩,⟨(R u76 Z1426 76),(R u121 Z2943 121),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u101 Z1891 101),(R u3 Z3935 3),(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u71 Z740 71),Z2465,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1072 u69 69),Z2784,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1580,(R u121 Z3143 121),Z1580,Z1580⟩,⟨Z2056,Z4044,Z2056,Z2056⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z2194 u11 11) u35 35) u59 59) u171 171),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z864,(R Z2592 u122 122),Z864,Z864⟩,⟨Z1221,Z2841,Z1221,Z1221⟩,⟨(R Z1654 u128 128),(R Z3260 u128 128),(R Z1654 u128 128),(R Z1654 u128 128)⟩⟩,⟨⟨(R u71 Z366 71),Z2329,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z952,Z2679,Z952,Z952⟩,⟨Z1341,(R u57 Z2924 57),Z1341,Z1341⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z3854,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩⟩,⟨⟨(R (R u76 (R Z594 u74 74) 76) u108 108),Z2409,(R (R u76 (R Z594 u74 74) 76) u108 108),(R (R u76 (R Z594 u74 74) 76) u108 108)⟩,⟨Z1012,Z2755,Z1012,Z1012⟩,⟨(R (R Z1470 u30 30) u157 157),(R u121 Z3038 121),(R (R Z1470 u30 30) u157 157),(R (R Z1470 u30 30) u157 157)⟩,⟨(R u37 Z1913 37),Z3987,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨Z758,(R (R Z2487 u108 108) u128 128),Z758,Z758⟩,⟨(R u71 Z1167 71),Z2791,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1584,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z1584,Z1584⟩,⟨Z2064,Z4057,Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z2220 u108 108),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u26 Z882 26),(R (R (R (R (R Z2618 u19 19) u35 35) u52 52) u59 59) u179 179),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1225,(R Z2855 u103 103),Z1225,Z1225⟩,⟨(R Z1658 u128 128),Z3324,(R Z1658 u128 128),(R Z1658 u128 128)⟩⟩,⟨⟨Z386,(R u14 Z2349 14),Z386,Z386⟩,⟨(R Z966 u67 67),Z2686,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1384,(R u57 Z2928 57),Z1384,Z1384⟩,⟨(R (R (R Z1839 u35 35) u52 52) u164 164),(R u3 Z3907 3),(R (R (R Z1839 u35 35) u52 52) u164 164),(R (R (R Z1839 u35 35) u52 52) u164 164)⟩⟩,⟨⟨(R (R u76 (R Z598 u74 74) 76) u108 108),Z2420,(R (R u76 (R Z598 u74 74) 76) u108 108),(R (R u76 (R Z598 u74 74) 76) u108 108)⟩,⟨Z1022,Z2767,Z1022,Z1022⟩,⟨Z1530,(R u57 Z3110 57),Z1530,Z1530⟩,⟨(R u101 Z1937 101),Z3997,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z794,(R u121 Z2519 121),Z794,Z794⟩,⟨Z1182,Z2796,Z1182,Z1182⟩,⟨Z1589,(R (R Z3205 u122 122) u128 128),Z1589,Z1589⟩,⟨(R u121 (R u106 Z2100 106) 121),Z4077,(R u121 (R u106 Z2100 106) 121),(R u121 (R u106 Z2100 106) 121)⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),(R u60 Z2240 60),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z902,Z2642,Z902,Z902⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2891,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z1750,Z3635,Z1750,Z1750⟩⟩,⟨⟨(R u76 Z525 76),(R u106 Z2366 106),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R (R (R Z994 u4 4) u19 19) u28 28) u52 52) u148 148),(R Z2699 u124 124),(R (R (R (R (R Z994 u4 4) u19 19) u28 28) u52 52) u148 148),(R (R (R (R (R Z994 u4 4) u19 19) u28 28) u52 52) u148 148)⟩,⟨Z1391,(R u121 Z2938 121),Z1391,Z1391⟩,⟨(R Z1866 u108 108),(R u3 Z3925 3),(R Z1866 u108 108),(R Z1866 u108 108)⟩⟩,⟨⟨(R u14 (R u10 Z653 10) 14),Z2435,(R u14 (R u10 Z653 10) 14),(R u14 (R u10 Z653 10) 14)⟩,⟨Z1056,Z2776,Z1056,Z1056⟩,⟨Z1553,(R u121 Z3136 121),Z1553,Z1553⟩,⟨Z2051,Z4015,Z2051,Z2051⟩⟩,⟨⟨Z804,(R u121 Z2532 121),Z804,Z804⟩,⟨Z1200,Z2802,Z1200,Z1200⟩,⟨Z1594,(R (R Z3210 u122 122) u128 128),Z1594,Z1594⟩,⟨(R (R (R u106 Z2164 106) u108 108) u122 122),Z4141,(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R (R u106 Z2164 106) u108 108) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2170,Z4163,(R u65 Z31 65)⟩,⟨(R u65 Z853 65),(R Z2588 u122 122),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1215,Z2836,Z1215,Z1215⟩,⟨Z1634,Z3257,Z1634,Z1634⟩⟩,⟨⟨(R u71 Z330 71),(R u101 Z2320 101),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z944,Z2674,Z944,Z944⟩,⟨(R u121 Z1277 121),(R Z2910 u128 128),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 Z1758 106),Z3754,(R u106 Z1758 106),(R u106 Z1758 106)⟩⟩,⟨⟨(R Z545 u67 67),Z2388,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1002,(R u101 Z2742 101),Z1002,Z1002⟩,⟨(R u76 Z1428 76),(R u121 Z2944 121),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u101 Z1892 101),(R u3 Z3937 3),(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z2484 u108 108) u128 128),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1076,Z2786,Z1076,Z1076⟩,⟨Z1581,(R u121 Z3144 121),Z1581,Z1581⟩,⟨Z2057,Z4046,Z2057,Z2057⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z2195 u11 11) u35 35) u59 59) u171 171),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u26 Z875 26),Z2594,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1222,Z2843,Z1222,Z1222⟩,⟨(R Z1655 u128 128),(R Z3261 u128 128),(R Z1655 u128 128),(R Z1655 u128 128)⟩⟩,⟨⟨(R u71 Z367 71),Z2332,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z954,Z2680,Z954,Z954⟩,⟨(R (R (R (R Z1363 u19 19) u28 28) u59 59) u155 155),(R u57 Z2925 57),(R (R (R (R Z1363 u19 19) u28 28) u59 59) u155 155),(R (R (R (R Z1363 u19 19) u28 28) u59 59) u155 155)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),(R u3 Z3899 3),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩⟩,⟨⟨(R (R u76 (R Z595 u74 74) 76) u108 108),Z2411,(R (R u76 (R Z595 u74 74) 76) u108 108),(R (R u76 (R Z595 u74 74) 76) u108 108)⟩,⟨Z1017,Z2758,Z1017,Z1017⟩,⟨Z1495,(R u121 Z3040 121),Z1495,Z1495⟩,⟨(R u101 Z1933 101),Z3991,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨(R u14 Z774 14),(R u57 Z2490 57),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u71 Z1172 71),Z2792,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1585,(R (R (R Z3183 u30 30) u58 58) u190 190),Z1585,Z1585⟩,⟨(R u57 Z2076 57),Z4059,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z2221 u108 108),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R (R Z887 u2 2) u17 17),(R (R (R (R (R Z2619 u19 19) u35 35) u52 52) u59 59) u179 179),(R (R Z887 u2 2) u17 17),(R (R Z887 u2 2) u17 17)⟩,⟨Z1226,(R Z2858 u103 103),Z1226,Z1226⟩,⟨Z1712,Z3491,Z1712,Z1712⟩⟩,⟨⟨(R Z436 u74 74),(R u106 Z2356 106),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z969 u67 67),Z2689,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1388,(R u121 Z2935 121),Z1388,Z1388⟩,⟨(R (R (R (R Z1842 u4 4) u35 35) u52 52) u164 164),(R u3 Z3909 3),(R (R (R (R Z1842 u4 4) u35 35) u52 52) u164 164),(R (R (R (R Z1842 u4 4) u35 35) u52 52) u164 164)⟩⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R Z2430 u103 103),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨Z1050,Z2768,Z1050,Z1050⟩,⟨Z1535,(R u57 Z3111 57),Z1535,Z1535⟩,⟨(R u101 Z1939 101),Z4002,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R u76 Z801 76),(R u121 Z2523 121),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1193,Z2797,Z1193,Z1193⟩,⟨Z1590,(R (R Z3206 u122 122) u128 128),Z1590,Z1590⟩,⟨(R u121 Z2102 121),Z4106,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),(R u37 Z2278 37),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨Z903,Z2643,Z903,Z903⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z2906 u128 128),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u106 Z1752 106),Z3665,(R u106 Z1752 106),(R u106 Z1752 106)⟩⟩,⟨⟨(R u76 Z526 76),(R u106 Z2367 106),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R (R (R (R Z995 u4 4) u19 19) u28 28) u52 52) u148 148),Z2700,(R (R (R (R (R Z995 u4 4) u19 19) u28 28) u52 52) u148 148),(R (R (R (R (R Z995 u4 4) u19 19) u28 28) u52 52) u148 148)⟩,⟨Z1392,(R u121 Z2940 121),Z1392,Z1392⟩,⟨(R Z1868 u108 108),(R u3 Z3927 3),(R Z1868 u108 108),(R Z1868 u108 108)⟩⟩,⟨⟨(R u14 (R u10 Z665 10) 14),(R (R Z2458 u64 64) u176 176),(R u14 (R u10 Z665 10) 14),(R u14 (R u10 Z665 10) 14)⟩,⟨Z1060,Z2780,Z1060,Z1060⟩,⟨Z1557,(R u121 Z3137 121),Z1557,Z1557⟩,⟨Z2053,Z4034,Z2053,Z2053⟩⟩,⟨⟨(R u65 Z840 65),Z2541,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1205 u8 8) u23 23),Z2806,(R (R Z1205 u8 8) u23 23),(R (R Z1205 u8 8) u23 23)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3211,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),Z4143,(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R Z2191 u35 35) u59 59) u171 171),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u65 Z854 65),(R Z2589 u122 122),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1217,Z2837,Z1217,Z1217⟩,⟨Z1635,(R Z3258 u128 128),Z1635,Z1635⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u101 Z2322 101),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z945,Z2676,Z945,Z945⟩,⟨(R u121 Z1279 121),(R Z2911 u128 128),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z1761 u97 97),Z3756,(R Z1761 u97 97),(R Z1761 u97 97)⟩⟩,⟨⟨(R u76 Z577 76),Z2394,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1008,Z2748,Z1008,Z1008⟩,⟨(R u76 Z1437 76),(R (R u121 Z2945 121) u122 122),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u101 Z1901 101),Z3982,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨(R u71 Z751 71),(R Z2485 u128 128),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1125,Z2788,Z1125,Z1125⟩,⟨Z1582,(R u121 Z3150 121),Z1582,Z1582⟩,⟨(R Z2059 u103 103),Z4048,(R Z2059 u103 103),(R Z2059 u103 103)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z2218 u108 108),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z877,(R (R (R (R Z2615 u35 35) u52 52) u59 59) u179 179),Z877,Z877⟩,⟨Z1223,Z2850,Z1223,Z1223⟩,⟨(R Z1656 u128 128),(R Z3262 u128 128),(R Z1656 u128 128),(R Z1656 u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R u14 Z2339 14),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z958,Z2683,Z958,Z958⟩,⟨(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),(R u57 Z2926 57),(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),(R u3 Z3901 3),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩⟩,⟨⟨(R (R u76 (R Z596 u74 74) 76) u108 108),Z2414,(R (R u76 (R Z596 u74 74) 76) u108 108),(R (R u76 (R Z596 u74 74) 76) u108 108)⟩,⟨Z1018,Z2764,Z1018,Z1018⟩,⟨Z1499,(R u121 Z3041 121),Z1499,Z1499⟩,⟨(R u101 Z1934 101),Z3993,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R u76 Z790 76),(R u57 Z2499 57),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u71 Z1175 71),Z2793,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1586,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z1586,Z1586⟩,⟨(R u121 (R u106 Z2093 106) 121),Z4061,(R u121 (R u106 Z2093 106) 121),(R u121 (R u106 Z2093 106) 121)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R u60 Z2229 60),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z894,Z2636,Z894,Z894⟩,⟨Z1228,Z2859,Z1228,Z1228⟩,⟨(R (R (R Z1737 u2 2) u33 33) u42 42),Z3551,(R (R (R Z1737 u2 2) u33 33) u42 42),(R (R (R Z1737 u2 2) u33 33) u42 42)⟩⟩,⟨⟨(R u76 Z522 76),Z2358,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z970,Z2692,Z970,Z970⟩,⟨Z1389,(R u121 Z2936 121),Z1389,Z1389⟩,⟨(R (R (R (R Z1843 u4 4) u35 35) u52 52) u164 164),(R u3 Z3915 3),(R (R (R (R Z1843 u4 4) u35 35) u52 52) u164 164),(R (R (R (R Z1843 u4 4) u35 35) u52 52) u164 164)⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R Z2432 u103 103),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨Z1051,Z2770,Z1051,Z1051⟩,⟨Z1541,(R u57 Z3112 57),Z1541,Z1541⟩,⟨Z2011,Z4011,Z2011,Z2011⟩⟩,⟨⟨(R u76 Z802 76),(R u121 Z2525 121),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1195,Z2798,Z1195,Z1195⟩,⟨Z1591,(R (R Z3207 u122 122) u128 128),Z1591,Z1591⟩,⟨(R u121 Z2106 121),Z4110,(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),(R u101 Z2304 101),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨Z906,Z2644,Z906,Z906⟩,⟨(R u57 Z1248 57),(R Z2907 u128 128),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z1753 106),Z3666,(R u106 Z1753 106),(R u106 Z1753 106)⟩⟩,⟨⟨(R u76 Z529 76),Z2369,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R (R (R Z996 u4 4) u28 28) u52 52) u148 148),(R u37 Z2703 37),(R (R (R (R Z996 u4 4) u28 28) u52 52) u148 148),(R (R (R (R Z996 u4 4) u28 28) u52 52) u148 148)⟩,⟨Z1393,(R u121 Z2941 121),Z1393,Z1393⟩,⟨(R Z1870 u108 108),(R u3 Z3929 3),(R Z1870 u108 108),(R Z1870 u108 108)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z2461 u64 64) u176 176),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1062,Z2781,Z1062,Z1062⟩,⟨Z1560,(R u121 Z3138 121),Z1560,Z1560⟩,⟨Z2054,Z4038,Z2054,Z2054⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z2562 u52 52) u58 58) u178 178),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1210,Z2811,Z1210,Z1210⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),Z4145,(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R (R Z2193 u11 11) u59 59) u171 171),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z859,(R Z2591 u122 122),Z859,Z859⟩,⟨Z1219,Z2839,Z1219,Z1219⟩,⟨Z1653,(R Z3259 u128 128),Z1653,Z1653⟩⟩,⟨⟨(R u71 Z365 71),Z2325,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z948,Z2677,Z948,Z948⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u57 Z2923 57),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1799,Z3816,Z1799,Z1799⟩⟩,⟨⟨(R u76 (R Z593 u74 74) 76),(R (R Z2404 u15 15) u39 39),(R u76 (R Z593 u74 74) 76),(R u76 (R Z593 u74 74) 76)⟩,⟨Z1009,Z2753,Z1009,Z1009⟩,⟨(R (R Z1442 u90 90) u124 124),(R u121 Z3036 121),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3983,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩⟩,⟨⟨Z754,(R (R Z2486 u108 108) u128 128),Z754,Z754⟩,⟨(R u71 Z1165 71),Z2790,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1583,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z1583,Z1583⟩,⟨(R Z2061 u103 103),Z4053,(R Z2061 u103 103),(R Z2061 u103 103)⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z2219 u108 108),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u26 Z879 26),(R (R (R (R Z2616 u19 19) u52 52) u59 59) u179 179),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1224,(R Z2853 u103 103),Z1224,Z1224⟩,⟨(R Z1657 u128 128),Z3263,(R Z1657 u128 128),(R Z1657 u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R u14 Z2345 14),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z961,Z2685,Z961,Z961⟩,⟨(R (R (R (R (R Z1365 u11 11) u19 19) u28 28) u59 59) u155 155),(R u57 Z2927 57),(R (R (R (R (R Z1365 u11 11) u19 19) u28 28) u59 59) u155 155),(R (R (R (R (R Z1365 u11 11) u19 19) u28 28) u59 59) u155 155)⟩,⟨Z1818,(R u3 Z3905 3),Z1818,Z1818⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z2418,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1021,Z2766,Z1021,Z1021⟩,⟨Z1528,(R u57 Z3106 57),Z1528,Z1528⟩,⟨(R u101 Z1936 101),Z3995,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R u76 Z791 76),(R u121 Z2516 121),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1177,Z2794,Z1177,Z1177⟩,⟨Z1588,Z3204,Z1588,Z1588⟩,⟨(R u121 (R u106 Z2096 106) 121),Z4063,(R u121 (R u106 Z2096 106) 121),(R u121 (R u106 Z2096 106) 121)⟩⟩⟩,⟨⟨⟨(R u76 Z187 76),(R u60 Z2231 60),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z897,Z2641,Z897,Z897⟩,⟨Z1231,Z2888,Z1231,Z1231⟩,⟨(R u106 Z1749 106),Z3613,(R u106 Z1749 106),(R u106 Z1749 106)⟩⟩,⟨⟨(R u76 Z523 76),(R u106 Z2361 106),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R (R (R Z992 u19 19) u28 28) u52 52) u148 148),(R Z2694 u124 124),(R (R (R (R Z992 u19 19) u28 28) u52 52) u148 148),(R (R (R (R Z992 u19 19) u28 28) u52 52) u148 148)⟩,⟨Z1390,(R u121 Z2937 121),Z1390,Z1390⟩,⟨Z1845,(R u3 Z3923 3),Z1845,Z1845⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R Z2434 u103 103),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1054,Z2771,Z1054,Z1054⟩,⟨(R (R Z1551 u78 78) u90 90),(R u57 Z3118 57),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2028,Z4013,Z2028,Z2028⟩⟩,⟨⟨(R u76 Z803 76),(R u121 Z2529 121),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1197,Z2799,Z1197,Z1197⟩,⟨Z1592,(R Z3209 u122 122),Z1592,Z1592⟩,⟨(R u106 Z2148 106),Z4112,(R u106 Z2148 106),(R u106 Z2148 106)⟩⟩⟩,⟨⟨⟨(R u71 Z320 71),(R u101 Z2313 101),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z909,Z2645,Z909,Z909⟩,⟨(R u121 Z1274 121),Z2908,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1754,Z3668,Z1754,Z1754⟩⟩,⟨⟨Z535,(R u106 Z2372 106),Z535,Z535⟩,⟨Z999,(R u101 Z2729 101),Z999,Z999⟩,⟨Z1425,(R u121 Z2942 121),Z1425,Z1425⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u3 Z3931 3),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩,⟨⟨(R u71 Z739 71),Z2463,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1070 u69 69),Z2783,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1566,(R u121 Z3142 121),Z1566,Z1566⟩,⟨Z2055,Z4042,Z2055,Z2055⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z2563 u52 52) u58 58) u178 178),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1212,Z2833,Z1212,Z1212⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R u106 (R Z2168 u74 74) 106) u122 122),Z4154,(R (R u106 (R Z2168 u74 74) 106) u122 122),(R (R u106 (R Z2168 u74 74) 106) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2469963 ok2469963)
