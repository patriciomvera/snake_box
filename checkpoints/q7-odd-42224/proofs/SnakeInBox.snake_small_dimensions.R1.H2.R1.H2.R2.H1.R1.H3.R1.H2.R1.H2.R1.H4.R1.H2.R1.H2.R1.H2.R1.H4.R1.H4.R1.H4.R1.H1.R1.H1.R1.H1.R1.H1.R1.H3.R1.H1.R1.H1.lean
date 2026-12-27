import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2482595 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 126456722931776) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 121510330785941) (lf 508967238280806448)) (node (lf 99516071190675) (lf 3557179412) (lf 139103322218715) (lf 16846119099)) (node (lf 51129505521685) (lf 106115691372719) (lf 7181492323) (lf 3227973)) (node (lf 55528894341157) (lf 8560262142083443769540) (lf 16040943843) (lf 98967321215016))) (node (node (node (lf 92918464454789) (lf 131955623329876) (lf 92918464454789) (lf 92918464454789)) (lf 11745452199) (lf 119311441649815) (lf 8892402629997261095088)) (node (lf 7822230220957683957892) (lf 100617327796375) (lf 9298167940976811344028) (lf 69826438225983)) (node (lf 10671579287) (lf 4362584096) (lf 130307497681093) (lf 3219847)) (node (lf 125906229436549) (lf 7315628109) (lf 68726792429645) (lf 105564659515436))) (node (node (node (lf 774704907479523460) (lf 138553766936676) (lf 774704907479523460) (lf 774704907479523460)) (lf 132503030849705) (lf 123709622395033) (lf 2056403)) (node (lf 262169) (lf 12953542837) (lf 140202699579551) (lf 1153061709118554302)) (node (lf 123705863954589) (lf 1459221260487196741) (lf 131407277777095) (lf 2064508)) (node (lf 819750800968704162) (lf 114912724066449) (lf 139104127590605) (lf 123157382692916))) (node (node (lf 10403094675) (lf 3959857203) (lf 16846119067) (lf 2056315)) (node (lf 87421711769747) (lf 12148121757) (lf 123710025179345) (lf 1157564759124345024)) (node (lf 8265006124671624773776) (lf 15436677319) (lf 132506789404841) (lf 92369446043676)) (node (lf 792726454291169416) (lf 14698586323) (lf 140203907735783) (lf 139650191573046)))) (node (node (node (node (lf 9463472261) (lf 116561655005256) (lf 9463472261) (lf 9463472261)) (lf 486415151055273996) (lf 990910679573217476) (lf 141303419363565)) (node (lf 117110136283283) (lf 12148170917) (lf 123709890928845) (lf 8389607516)) (node (lf 10805813403) (lf 140200686117023) (lf 15772475619) (lf 3260747)) (node (lf 99517413499043) (lf 8560262142083443769480) (lf 16846250155) (lf 109962437656616))) (node (node (node (lf 92919001391241) (lf 125358687682646) (lf 92919001391241) (lf 92919001391241)) (lf 16040452263) (lf 972895731106496662) (lf 1007735)) (node (lf 118208171548823) (lf 104465887019158) (lf 69825498701915) (lf 572024230268092478)) (node (lf 14966579351) (lf 12953575585) (lf 128108474179749) (lf 1409068)) (node (lf 8412526040113556504708) (lf 14832738501) (lf 132507057873125) (lf 123156845821996))) (node (node (node (lf 1433759) (lf 139653412798566) (lf 1433759) (lf 1433759)) (lf 132503030833321) (lf 1008925627905540248) (lf 1728691)) (node (lf 119307280507029) (lf 12550840493) (lf 1144036915530088606) (lf 1148555359906676926)) (node (lf 88521223381137) (lf 125908377215173) (lf 131407143526567) (lf 94568200896536)) (node (lf 1384489) (lf 132506252353737) (lf 9298240007368016167084) (lf 138550545711156))) (node (node (lf 12013723795) (lf 12148170915) (lf 68725718605909) (lf 8389615675)) (node (lf 120407060603027) (lf 864793395117523100) (lf 123709890896033) (lf 3187075)) (node (lf 12013838499) (lf 598084) (lf 128108474212521) (lf 102265050841116)) (node (lf 1044931881915957384) (lf 14698569875) (lf 140203773485231) (lf 117660227125306)))) (node (node (node (node (lf 10000375941) (lf 126457259802696) (lf 10000375941) (lf 10000375941)) (lf 15906250925) (lf 990910679573102740) (lf 132507192074449)) (node (lf 99516071190661) (lf 1499191) (lf 123709890863261) (lf 139105067180253)) (node (lf 10537312397) (lf 140200551866543) (lf 1876069) (lf 3195229)) (node (lf 95119098552453) (lf 1925325) (lf 68726792478821) (lf 125355600674856))) (node (node (node (lf 756688309946753156) (lf 139652339056726) (lf 756688309946753156) (lf 756688309946753156)) (lf 35737416605737) (lf 119311441764553) (lf 1007715)) (node (lf 118209782210711) (lf 1531963) (lf 140202833862875) (lf 141304358887647)) (node (lf 35736342732825) (lf 17248559281) (lf 1044961022799544484) (lf 1572928)) (node (lf 127004935774371) (lf 14832738445) (lf 130307900350637) (lf 138550008840236))) (node (node (lf 10805715081) (lf 106114751733905) (lf 14967087323) (lf 974935)) (node (lf 88520954912905) (lf 16980074669) (lf 53332622934096) (lf 141304358904033)) (node (lf 123705863938193) (lf 117111747289221) (lf 1071984270166999206) (lf 105563317338136)) (node (lf 3221561380) (lf 1080987069898653896) (lf 9298240007367613317292) (lf 109963377180726))) (node (node (lf 1220629) (lf 12282388627) (lf 68725987057741) (lf 17114833147)) (node (lf 837756402579759250) (lf 35738356244535) (lf 9445746397716005191888) (lf 3326229)) (node (lf 15235080355) (lf 119310502125765) (lf 1080992019110232232) (lf 117658213859356)) (node (lf 129204227498147) (lf 50583239802948) (lf 1144046262788374702) (lf 131953878499386)))) (node (node (node (node (lf 13221666949) (lf 117661971955796) (lf 13221666949) (lf 13221666949)) (lf 11879702699) (lf 7919558738) (lf 141303419314385)) (node (lf 117110136348821) (lf 7919296562) (lf 139103053717661) (lf 17249050845)) (node (lf 10805829787) (lf 7084410014100092207262) (lf 59380406698020) (lf 3309933)) (node (lf 125905424130181) (lf 6241787981) (lf 62129722662957) (lf 139649252048936))) (node (node (node (lf 86321394720901) (lf 138553498501216) (lf 86321394720901) (lf 86321394720901)) (lf 1369155862660481064) (lf 119311441666201) (lf 811059)) (node (lf 963870386419851410) (lf 12819325107) (lf 140202833862815) (lf 140204578824383)) (node (lf 1297089471455658008) (lf 55531042054213) (lf 64878568857698) (lf 1835104)) (node (lf 100617059360931) (lf 62128917192777) (lf 132507057823917) (lf 105565196386356))) (node (node (lf 14027071633) (lf 7084346957107568115856) (lf 14967070931) (lf 8523800631)) (node (lf 972861642219094152) (lf 16980123829) (lf 123710025212121) (lf 141304224686273)) (node (lf 123708011454617) (lf 1026932878649892996) (lf 132506789404901) (lf 123155503644696)) (node (lf 97318121824393) (lf 1728595) (lf 1648386740367253610) (lf 125356540198966))) (node (node (lf 46732801187861) (lf 1482805) (lf 68725718491165) (lf 17114816747)) (node (lf 981886983952621714) (lf 106115691405495) (lf 9445746397715736690848) (lf 3260721)) (node (lf 1351717) (lf 119311039013061) (lf 16040960235) (lf 131951865233436)) (node (lf 837765199746654370) (lf 121510599237843) (lf 62129856946257) (lf 116561118134336))))) (node (node (node (node (node (lf 1335429) (lf 131954281152576) (lf 1335429) (lf 1335429)) (lf 26941055131685) (lf 121510599237829) (lf 62129789599792)) (node (lf 117108257235091) (lf 29140413874196) (lf 123709890977949) (lf 2072701)) (node (lf 51129505521677) (lf 106115691372703) (lf 15504023779) (lf 3162443)) (node (lf 95119098552483) (lf 7969930299079227113608) (lf 16846282987) (lf 100066832859176))) (node (node (node (lf 92919001325701) (lf 138552693194836) (lf 92919001325701) (lf 92919001325701)) (lf 12819226795) (lf 122609976533143) (lf 9445818464107209818288)) (node (lf 100615582834835) (lf 105015642742935) (lf 9298154428528259072156) (lf 572024230805094494)) (node (lf 12819095707) (lf 35738289045536) (lf 125909316706469) (lf 1245208)) (node (lf 6641602578041397330052) (lf 14027432133) (lf 68726792429613) (lf 109962706092076))) (node (node (node (lf 918828892453707908) (lf 139653278580836) (lf 918828892453707908) (lf 918828892453707908)) (lf 132504104607919) (lf 1008925627905638600) (lf 2056371)) (node (lf 2147688468) (lf 12953542829) (lf 1008928926708973726) (lf 1153061709118423230)) (node (lf 106113677910169) (lf 117111747322053) (lf 131407277777063) (lf 2080894)) (node (lf 1035923583082487970) (lf 132506252353741) (lf 139104127590573) (lf 125356405981236))) (node (node (lf 12013707411) (lf 3959873587) (lf 9224371956933029675162) (lf 8523849851)) (node (lf 102815008792731) (lf 16980025517) (lf 123710025179297) (lf 1157564759124213952)) (node (lf 8265006124671490523280) (lf 15436792007) (lf 128108608430249) (lf 94568469331996)) (node (lf 1044931881915957412) (lf 14295916691) (lf 132507192058031) (lf 105565599039546)))) (node (node (node (node (lf 10000343173) (lf 117661166649416) (lf 10000343173) (lf 10000343173)) (lf 11611234469) (lf 990910679573217428) (lf 132507192107217)) (node (lf 86321931657349) (lf 99517816152213) (lf 139103322218709) (lf 68727664902236)) (node (lf 10805813397) (lf 105015911309487) (lf 15504007331) (lf 3293515)) (node (lf 125905692565667) (lf 8560262142083443753096) (lf 9224444023324234498218) (lf 116559507521576))) (node (node (node (lf 110511187435657) (lf 126458199326806) (lf 110511187435657) (lf 110511187435657)) (lf 16040583343) (lf 999917878962077846) (lf 974947)) (node (lf 118209782161559) (lf 100617260679318) (lf 69825498701911) (lf 572022031244836926)) (node (lf 14966841503) (lf 17248559295) (lf 130307497435301) (lf 1474612)) (node (lf 8412526040113757855876) (lf 15906480325) (lf 139104396091627) (lf 125355869110316))) (node (node (node (lf 11678236816) (lf 138554572243056) (lf 11678236816) (lf 11678236816)) (lf 106114751766673) (lf 1794139) (lf 137454121795762)) (node (lf 88520954929289) (lf 12550840477) (lf 1843297) (lf 141304359002353)) (node (lf 106113677893785) (lf 117111478853765) (lf 127008828350631) (lf 98966247473176)) (node (lf 3221561380) (lf 123709085524113) (lf 8855504637150434525356) (lf 139650057355316))) (node (node (lf 14161207443) (lf 12148170899) (lf 68725718605853) (lf 8523833451)) (node (lf 120409073885339) (lf 1135012671697289372) (lf 141302345474209) (lf 3285391)) (node (lf 15235063971) (lf 655433) (lf 132506789159081) (lf 105563585773596)) (node (lf 1044931881915941000) (lf 981902380739747986) (lf 140203773452463) (lf 123157785346106)))) (node (node (node (node (lf 11074117765) (lf 131954818023496) (lf 11074117765) (lf 11074117765)) (lf 11611185293) (lf 1761367) (lf 132507191877809)) (node (lf 117108257235077) (lf 4161200178) (lf 139103322218653) (lf 16980599021)) (node (lf 14832345237) (lf 140200551866527) (lf 59930162520101) (lf 3277149)) (node (lf 125905692598437) (lf 1925339) (lf 59930565189677) (lf 126455112319016))) (node (node (node (lf 900803498022609028) (lf 125359358771296) (lf 900803498022609028) (lf 900803498022609028)) (lf 62125695672361) (lf 119311441764505) (lf 1007699)) (node (lf 819742003801809042) (lf 549473243359494186) (lf 123710025195679) (lf 141304358887615)) (node (lf 53328528777241) (lf 1153027620231053472) (lf 1062975421309026468) (lf 1638472)) (node (lf 100617059377319) (lf 15906480269) (lf 139104127639725) (lf 139649520484396))) (node (node (lf 11879456905) (lf 132504104607913) (lf 14832853203) (lf 974903)) (node (lf 720660063086346376) (lf 16980074653) (lf 53332622934048) (lf 141304358904001)) (node (lf 123708011454621) (lf 125907840311429) (lf 1044962122311188646) (lf 109961363914776)) (node (lf 97318121824421) (lf 1008921229187940496) (lf 1957999) (lf 116560447045686))) (node (node (lf 29139004497941) (lf 12550824099) (lf 68725987057693) (lf 16980599019)) (node (lf 981871590655615122) (lf 69823350956091) (lf 8302034753247350751392) (lf 3211553)) (node (lf 12013887651) (lf 110514274869385) (lf 1080992018976014504) (lf 123155772080156)) (node (lf 129205167038635) (lf 50583239802900) (lf 1144046262788341934) (lf 138550948364346)))) (node (node (node (node (lf 13221798021) (lf 123159530176596) (lf 13221798021) (lf 13221798021)) (lf 11879702695) (lf 7919616087) (lf 132506789224625)) (node (lf 117110136283269) (lf 7919353911) (lf 139103053652125) (lf 16980484317)) (node (lf 10805829783) (lf 9371810785588751483038) (lf 55531914428452) (lf 3211631)) (node (lf 99517413499013) (lf 7315529805) (lf 68727060930637) (lf 98967589650476))) (node (node (node (lf 95118293082253) (lf 139653010145376) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783085) (lf 123709622493385) (lf 679987)) (node (lf 1253401) (lf 12819325099) (lf 140202699612375) (lf 140204578693311)) (node (lf 1297089473536073756) (lf 55531042086981) (lf 64878568857698) (lf 1867876)) (node (lf 127005338427555) (lf 1513271052884082760) (lf 139104396091597) (lf 109963242962996))) (node (node (lf 14027202705) (lf 8855234388183685070992) (lf 16846151899) (lf 7986798679)) (node (lf 972865490711134344) (lf 12953428125) (lf 123710025212113) (lf 141304224555201)) (node (lf 123708011454609) (lf 1026937276964839556) (lf 128108608659657) (lf 125354526933016)) (node (lf 128104984289447) (lf 5839167571) (lf 132507192090855) (lf 126456051843126))) (node (node (lf 1243039678521868309) (lf 29140480991253) (lf 105180088500219139439820828) (lf 17114816731)) (node (lf 1286173) (lf 106115691405487) (lf 9445746396616225063072) (lf 3326257)) (node (lf 29140078370853) (lf 128107132035269) (lf 15906726115) (lf 138548935098396)) (node (lf 1053937981860438178) (lf 119311307530437) (lf 62129856946225) (lf 117660629778496))))) (node (node (node (node (node (lf 1335443) (lf 138551351017536) (lf 1335443) (lf 1335443)) (lf 26941055082509) (lf 119311307415701) (lf 62129655382064)) (node (lf 99516339626131) (lf 29140413874196) (lf 139103053766869) (lf 68727664902236)) (node (lf 414348759850500116) (lf 140200686117047) (lf 15772459235) (lf 3195211)) (node (lf 99517145063587) (lf 8560226109437932765320) (lf 16040943787) (lf 102265856147496))) (node (node (node (lf 110511187370117) (lf 139652204838996) (lf 110511187370117) (lf 110511187370117)) (lf 16040452267) (lf 999917878962176198) (lf 9445818464106941382832)) (node (lf 118207768879251) (lf 855784546461073558) (lf 9298167940976408625308) (lf 572024230805094462)) (node (lf 14966579355) (lf 4362469408) (lf 130307766132933) (lf 1277980)) (node (lf 8412526040113757855906) (lf 14832771277) (lf 68726792233005) (lf 116559775957036))) (node (node (node (lf 1302673) (lf 131956831289446) (lf 1302673) (lf 1302673)) (lf 106114751766697) (lf 1008925627905638552) (lf 1859795)) (node (lf 88520954929301) (lf 12953542813) (lf 1144037465621479582) (lf 9445881521099197104318)) (node (lf 123705863954585) (lf 125907840344261) (lf 128108608413863) (lf 85772107743256)) (node (lf 1035927981531660455) (lf 123709085556881) (lf 130307497500845) (lf 126455917625396))) (node (node (lf 14161191059) (lf 12282405043) (lf 1810525) (lf 8389615723)) (node (lf 120407194837147) (lf 16980025501) (lf 123710025113761) (lf 1157564758318907584)) (node (lf 11208532131) (lf 1646665) (lf 132506789388489) (lf 98966515908636)) (node (lf 8560081976655523119240) (lf 14698602707) (lf 140203907735727) (lf 109963645616186)))) (node (node (node (node (lf 11074084997) (lf 123158724870216) (lf 11074084997) (lf 11074084997)) (lf 11879686309) (lf 972894631594852500) (lf 132507192107185)) (node (lf 99516339658901) (lf 12148056213) (lf 123709890928797) (lf 8389492828)) (node (lf 10805813389) (lf 105015911309471) (lf 15772442787) (lf 3342667)) (node (lf 125906229436579) (lf 181426532859980) (lf 1941613) (lf 117659019165736))) (node (node (node (lf 110512261177481) (lf 131955757547606) (lf 110512261177481) (lf 110512261177481)) (lf 8781505959783715651750) (lf 999917328870719638) (lf 974931)) (node (lf 100615985488019) (lf 104465886920854) (lf 1576312652513886294) (lf 141304358985951)) (node (lf 8191210140627843104918) (lf 141300197744817) (lf 1062977070778040516) (lf 1490998)) (node (lf 96218610196643) (lf 13758931085) (lf 132507057873069) (lf 126455380754476))) (node (node (node (lf 9731940489) (lf 139654083887216) (lf 9731940489) (lf 9731940489)) (lf 132504104607917) (lf 6376104027) (lf 1040503)) (node (lf 119307817394327) (lf 16980074677) (lf 53332690051105) (lf 141304359002337)) (node (lf 123705863938201) (lf 125907571875973) (lf 131407143297191) (lf 100065759117336)) (node (lf 335908) (lf 132505178546321) (lf 9298240007368015970476) (lf 102266795671606))) (node (node (lf 12013756563) (lf 12550856883) (lf 68725987057749) (lf 8523833435)) (node (lf 120407194820755) (lf 1135009372759752860) (lf 141302345441489) (lf 3350935)) (node (lf 11476983971) (lf 5369307204) (lf 1080992019110461640) (lf 109961632350236)) (node (lf 1400875) (lf 1744981) (lf 1144046262788374758) (lf 125356808634426)))) (node (node (node (node (lf 13221601413) (lf 138551887888456) (lf 13221601413) (lf 13221601413)) (lf 15906218149) (lf 64877494984786) (lf 132507057856689)) (node (lf 117110136316053) (lf 64875347238962) (lf 139103053717709) (lf 141304224653533)) (node (lf 14832345229) (lf 140200551833775) (lf 59930162274341) (lf 3211615)) (node (lf 99517145063557) (lf 15705260236) (lf 68726792478765) (lf 131952670539816))) (node (node (node (lf 900812294115631236) (lf 126458870415456) (lf 900812294115631236) (lf 900812294115631236)) (lf 62126769446957) (lf 123709622509769) (lf 1007667)) (node (lf 963857191877664914) (lf 549473243359494170) (lf 140202833862871) (lf 141304358756543)) (node (lf 53330676293661) (lf 1613893) (lf 1062977070777794724) (lf 1736788)) (node (lf 127005338443943) (lf 8707854109071898083468) (lf 139104396091621) (lf 100067638165556))) (node (node (lf 14026940553) (lf 132503030800529) (lf 16846135515) (lf 8523800679)) (node (lf 7969714099905612644488) (lf 12953493677) (lf 53332622835744) (lf 141304358772929)) (node (lf 106113677861009) (lf 125908377182341) (lf 1071984270166769830) (lf 116558433779736)) (node (lf 92919941079177) (lf 1080978823225868432) (lf 69826572574823) (lf 117659958689846))) (node (node (lf 46731190542357) (lf 12550824083) (lf 68725718556749) (lf 16980599003)) (node (lf 981886983952629915) (lf 69823350956087) (lf 9445746397716005191840) (lf 3277089)) (node (lf 15235113123) (lf 119311039013063) (lf 1925227) (lf 125354795368476)) (node (lf 102816082649251) (lf 46734747664404) (lf 1144045712696983726) (lf 139650460008506)))) (node (node (node (node (lf 7231862348606289805445) (lf 125358553464916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819243183) (lf 122610110881991) (lf 9445818464107210014928)) (node (lf 6641530511650192507012) (lf 105015642841255) (lf 9298167940976811344076) (lf 1153060609606910172)) (node (lf 12819112095) (lf 1581121) (lf 59380406452260) (lf 3285391)) (node (lf 125906229502117) (lf 6241755205) (lf 68727060930605) (lf 100067101294636))) (node (node (node (lf 112710479126669) (lf 126459138850916) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849709) (lf 123709622493337) (lf 549504032302579762)) (node (lf 2147688468) (lf 12819325083) (lf 122610245099679) (lf 140203773386943)) (node (lf 88521357631641) (lf 1459212463857270853) (lf 7919689826) (lf 1884262)) (node (lf 127005875298467) (lf 123709085556937) (lf 139104396091565) (lf 116560312827956))) (node (node (lf 7674638256168252833928) (lf 1466419) (lf 14967070875) (lf 7986798647)) (node (lf 972865490711117960) (lf 16980123821) (lf 141302345490653) (lf 141303419248833)) (node (lf 7084274890716363292816) (lf 127008023060679) (lf 128108608659625) (lf 131951596797976)) (node (lf 128104984289445) (lf 6107619411) (lf 140203907735787) (lf 131953610063926))) (node (node (lf 1243039680132481045) (lf 29140413874196) (lf 105181121531399715726917660) (lf 17114816699)) (node (lf 18143888236565) (lf 106115691405471) (lf 1859683) (lf 3350935)) (node (lf 55528357437477) (lf 119310502109321) (lf 16846266603) (lf 139648446742556)) (node (lf 1053944579064430763) (lf 119311307530389) (lf 62129789829200) (lf 123158187999296))))) (node (node (node (node (node (lf 10872832132) (lf 139650862661696) (lf 10872832132) (lf 10872832132)) (lf 59926672416805) (lf 121510330671253) (lf 132507192107241)) (node (lf 117108525670547) (lf 3557064724) (lf 121510733455517) (lf 8389607532)) (node (lf 414348759850450956) (lf 140200686117039) (lf 15369789603) (lf 3244363)) (node (lf 125905424130211) (lf 8560262138234951729288) (lf 15772442795) (lf 105564391079976))) (node (node (node (lf 110512261111941) (lf 123159664394326) (lf 110512261111941) (lf 110512261111941)) (lf 12819226791) (lf 999917878962176150) (lf 9445818463007429755056)) (node (lf 100615985504407) (lf 104465887019174) (lf 1826911) (lf 572024230804963390)) (node (lf 12819095703) (lf 12953575601) (lf 130307766132901) (lf 1376296)) (node (lf 8412490009117514285188) (lf 15906513101) (lf 110016382146554406048989228) (lf 117659287601196))) (node (node (node (lf 1433745) (lf 138553901154406) (lf 1433745) (lf 1433745)) (lf 97318390276241) (lf 977398781112287384) (lf 1859763)) (node (lf 84122774184073) (lf 16980123835) (lf 1144037465621446814) (lf 1153061708313116862)) (node (lf 123708011454623) (lf 112713432342661) (lf 131407143526599) (lf 92369177608216)) (node (lf 1035927981531652258) (lf 132505178579089) (lf 139104127393965) (lf 131953475846196))) (node (node (lf 10403111059) (lf 12550840499) (lf 68725987057755) (lf 8389615707)) (node (lf 102814874558611) (lf 16979959965) (lf 123709890961617) (lf 1157563658807279808)) (node (lf 11476967587) (lf 5369307204) (lf 132506789388457) (lf 100066027552796)) (node (lf 1044928033423917192) (lf 14430134419) (lf 140203773485287) (lf 116560715481146)))) (node (node (node (node (lf 13221568645) (lf 125357748158536) (lf 13221568645) (lf 13221568645)) (lf 11879686285) (lf 990909030104334484) (lf 141303419363561)) (node (lf 117108525703317) (lf 99517749035156) (lf 139103322218701) (lf 17249050875)) (node (lf 14832378013) (lf 140200551866551) (lf 1053968771944571042) (lf 3178833)) (node (lf 99517413531813) (lf 1794253) (lf 68727060930667) (lf 123156577386536))) (node (node (node (lf 110512261243017) (lf 138552827412566) (lf 110512261243017) (lf 110512261243017)) (lf 1450033) (lf 123709622509781) (lf 974899)) (node (lf 118209782145171) (lf 855784546461073558) (lf 123710025195735) (lf 141304358985919)) (node (lf 1318945) (lf 12953460897) (lf 1062977070778040484) (lf 1523770)) (node (lf 100616656707747) (lf 15906611405) (lf 139104127639781) (lf 131952938975276))) (node (node (node (lf 14026940557) (lf 139654889193596) (lf 14026940557) (lf 14026940557)) (lf 132503030833297) (lf 6241869907) (lf 974951)) (node (lf 119307280507017) (lf 12550774941) (lf 53332555735073) (lf 141304359002305)) (node (lf 106113677893777) (lf 125908377247941) (lf 1071984270166999238) (lf 102264782405656)) (node (lf 393257) (lf 132506252353681) (lf 9298226494919463764140) (lf 105565330604086))) (node (node (lf 7748434236364146507923) (lf 12282388643) (lf 53332555767837) (lf 8523833403)) (node (lf 120409073901723) (lf 1564735) (lf 123709622460577) (lf 3227925)) (node (lf 12013854883) (lf 114912455614661) (lf 1049465172316979368) (lf 116558702215196)) (node (lf 96218878664867) (lf 51132995510293) (lf 1080995317913796782) (lf 126456320278586)))) (node (node (node (node (lf 11074183301) (lf 139651399532616) (lf 11074183301) (lf 11074183301)) (lf 8707655931444491223180) (lf 64877494984786) (lf 141303419347121)) (node (lf 117108525670533) (lf 64875347238962) (lf 121510330736797) (lf 17249050861)) (node (lf 8117288054694580748428) (lf 140200551833759) (lf 59380406698052) (lf 3318163)) (node (lf 125906229469349) (lf 5436448837) (lf 68727060930661) (lf 138549740404776))) (node (node (node (lf 900812294652559497) (lf 131956428636256) (lf 900812294652559497) (lf 900812294652559497)) (lf 62126769446953) (lf 123709622509721) (lf 811091)) (node (lf 963870386419859607) (lf 549473243359428634) (lf 123710025162911) (lf 140204578824415)) (node (lf 53330676293657) (lf 55530505183301) (lf 1892455) (lf 1753174)) (node (lf 127005875314855) (lf 1712209) (lf 132507057823949) (lf 102266661453876))) (node (node (lf 11879587985) (lf 132504104607889) (lf 14832853147) (lf 8523800663)) (node (lf 972865490711134356) (lf 12953493661) (lf 53332488618016) (lf 141304224686305)) (node (lf 123705863905425) (lf 954875284611965060) (lf 1071983720075411622) (lf 117657945423896)) (node (lf 128104447402149) (lf 1080987069898653840) (lf 1648379043718709350) (lf 123157516910646))) (node (node (lf 46732801155093) (lf 6863008549520194945170) (lf 68725718556701) (lf 16980598971)) (node (lf 981886983818403986) (lf 69823216705591) (lf 9445746397716005126304) (lf 3326241)) (node (lf 8338730055520019054755) (lf 119310502125705) (lf 7449976939) (lf 126454307012636)) (node (lf 129205167022243) (lf 50583239688212) (lf 1974385) (lf 109964048269376)))) (node (node (node (node (lf 84122371432581) (lf 126458065109076) (lf 84122371432581) (lf 84122371432581)) (lf 16040468655) (lf 122610110881943) (lf 9445818464107210014896)) (node (lf 7822122132367603810436) (lf 105015642841239) (lf 8265136760400524181660) (lf 2089087)) (node (lf 14966595743) (lf 4362584112) (lf 130307766132963) (lf 3252619)) (node (lf 125905692565637) (lf 7315497029) (lf 62129722466349) (lf 102266124582956))) (node (node (node (lf 112710479093893) (lf 131956697071716) (lf 112710479093893) (lf 112710479093893)) (lf 106114751783081) (lf 119311307448473) (lf 2056419)) (node (lf 204820) (lf 9224227823600260169882) (lf 140202699612319) (lf 1153061709118554334)) (node (lf 106113677910173) (lf 1459221259950293061) (lf 7919747175) (lf 1966192)) (node (lf 127005875364007) (lf 132505178579145) (lf 132507057627309) (lf 117659824472116))) (node (node (lf 10134659219) (lf 3691421747) (lf 14698569883) (lf 7986667575)) (node (lf 1269787) (lf 16980123805) (lf 123710025212065) (lf 1157564759124345056)) (node (lf 8265006124671624773784) (lf 14362935495) (lf 132506789404873) (lf 138548666662936)) (node (lf 128104447385737) (lf 14430150867) (lf 132507192090799) (lf 138550679928886))) (node (node (lf 86321931657363) (lf 3557179428) (lf 123709890978005) (lf 16846250171)) (node (lf 18143888187405) (lf 140200686117051) (lf 6913040483) (lf 3178821)) (node (lf 55528894308389) (lf 128107668971721) (lf 15906726059) (lf 94569274638376)) (node (lf 1053944578930204834) (lf 121510330785989) (lf 62129789829168) (lf 125357211287616))))))
set_option maxRecDepth 524288 in
private def p2482595 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8ec0254a59846a0c9213ec17f04f9295e11a8a42949705645254a5580e20a02529c231064929461778332949f0cd41b44a4d82561322524c6411491292e320843d149313ec1d18408948f19c43a14125824a03e210cc21903f929160db82a6948704d41924a4187b60fca51fc3ad0a6528f62ac852e947701d45124a398772135a51bc0af05551f8632987e08e0f1c1c1c64a3582620c82519c0ab085128c619c851c945f04dc05e4a0f80ce283a516c079145711bc51448fb867223ea514c33907ed289e17782a6944b04cc06148498c9e2122511c0ab055128860bc8282943f15742974a1d80ee0fd250dc2530c4d032e06581e0943315ac3134a178146001a4d7c95d0ce619044d74a15868e00441da4a13835e0a9a508c34f0a651c2638986eb871a1bac3844a0f824203e2437c63f0a0a21bc34e4a0d869a14c2505c68b141318c428c4a0784c2224a4dfc5030aba26fa502c9db0332280e0f3852f0a620eac007835694030664483489f828a227a4ffc0d701b6002c4b549fd87720daa4fdc0ab055527e6281835d0ab6154a4fbc55d03c527d628c86310d0d27ce25c89ac93c712144f141ab80ee0a1a0d2c1a5000606aa22bc06108ae03ca4f8c15504a20cca4f7c5970d0d27b60cc81e693d7047c4f4c0570095279e0cf818b000d277e32089de93cb0d3c20449e387c2103a4f0c5030692156c29849df881219cc33a89dd869e0e524edc19906aa14c24ecc5e110c2153c35f84b506bd275e2f08625135a0c2425c86c693ab222c27b49d38ce2140c2f385af0aa21b042c5852f036206d417f819303f127462ee89cf8b5618724e6c5db0a12153a4e5c4af13930f9421249c7814e012a4e2c12f0641270e0bc827e93830f8420449bf830e14ba4dec241009526ee2d489b98a0a14b24dbc093081926d6012834b070d26be43a89ae936719c449849b18022005406a8423070526be1a18408935b095c121804a935716ac4d349a9879a012a4d3c5bb07291c0e02b821f00951ba6374870307192696055892c9347175425586a89343098413f499f89fe14624cec3630ac60d7a4cdc6630d0d2666130828482c70d7449686450aa5057e0af804502c5265e092845d098926561ed8416932704f4025499180ee1aae140863b07e91aa635586290d51263e31786350d4d26362f282410c49262e32c82f7052d262612f8782930f18d434449858982012a4c1c465081d26061a4852c92ff17542fe497d86ba10b24bdc0e711d125e6283852e92ef1c141c64975832e0a3a071c0e3025925ce1888313009525c6366896f896a1b0a4b6c2f7100d25ae13788b292d3023c4b3c49912cb0f7c20546ed8cee19f442742fd8dda1c3217dc2fb05f9258e25586a692c30c3c154495f8c8a102a4aec6730cea0e524adc493029a25661e4844109f5255e1838309009525560f4816503d5254e17c82a892a306bc155494f8366012a4a6c27504e6001a4a5c18703cd2526281852c928f06744a2c5c30a5d250e32786510f260d743c649418b6a14ba49fc58d08ca1a7249ec18f049207aa49dc317055124e61d583a90d3924de0db81e6926b179402549338ce21a72498c5e10d8124be33e82be925b0d74214492b8cc6168c3434929800e020c493c3e3081924960d78006924719a434449218a9a1b2248fc3490a6124760d7826f0555246e0d781e09233097c141491789fe146a48ac3050d810bf617e804a922706cc488c30105590a960d7826f0549243e10e890d823a012a485c23f036607a2484c23f0095241e0c38006920b07ac0f481650351240e1f0840a92030e241c383a306b523fe339887491fb191428388eb081923ee1ed83f491f30d742a948f788de0fda47ac08911d123ce47982450492200a479c7a104a61eba478c43f01060362477c3c9071123b61e484fa91d7020c00348e987c601ba473c6cd0ff92396220815901b5238e3e185650f8d23863c381590f1d237e2b4819703cd2376129862491b716bc45848d9824a03ca46bc2f70d4d2356390870491a70a9c155812701690fee32283fb0a612346246840a919f122c20548cd87be10a2465c089000d232623788c7826a134a462c8b7051d230e33b864a9183140c2ae8550917f0d5413588bd84d2001a45dc12100ce02ca45cc131064922de0c681a1000d22d6044809b000d22ce1388006916317041ca48af8246118a456c49109060e52455c3df084922a62c68686914f020c1f1840a914b102c20480830032001a450c531114214ba451c4770d1122861d58356913f055c025489d84a6050c199489b84c60bc414b465d8cba14ec31c82989133098c14c489782860554025489588e6134a449c17b04fd22460c0827e911f05b40e3488d8c6214ea445c14702b6012a444c4ff0a750a5612f829490cf0c24129804b0052219a443c33507e922162dc819d0a5d220e0bf827e91030984140487f89120e5243ec137064121ee1e784f6834f000400281a690f305ac287487784be0a0243ac48510e712541ca4871860a0c3c174486f8902123c1ca486d808a011c18c486b89161a72434c3930945219e0f481eb02ca071a432c6690d0d218e1e782550c49218633c867b0729217e0a88141009521760c28195000d216e2b081b703d12166040800690af105c31d829690ab0d242044853846a0c7a428c185000d) (ReplayFast.packedGroup 6 0x3ec2514af184be220a577c6690fe12bae1ae842495d30f6c1f84ad9814a109a0f6c1ed0e62119455b8ad895cb003c2984adf88ca2ada56cc4650d12248c31987f507e601e456c4add85520a9c053894e95b30b143be4ad58146034a558c3db09d129be0d982a693b3189431383af13af15e41ca48e1802e0282456c96b0555219e17785d30d492126229845108491d46326884889d312ac20b44a187520e941c0445786060c0402541ed88ca13a422b81ed09422af456b879489432b5c3ee41ed89421d4436a845709d22ac423281ed0792219c13f825f04c21d343e68159088213e425a87d5148201e456a486787921b54265817b11ca1d1c47085650882219c27c86250c4e114457241ed88ca07b445688e514ce1f642d18a6f04fd23960c0817b0f2122b636a85590a06275c1e189d883db2b64559807911ca15bc0f6825f15b907b636a8893115a19e42d485050b1607b456f86c705de0bfc3c2866905652b7e36a84db097226b43114add8f061d9c50382c50f99239636a846511ca18d412f82610d161f342c682ff0c3a136c36348e58daa224c44888ad0f2216a4472861c95b3177456c8adb80f22626143828102f6262256cc8ad02f6281c53387cd15ab0b143b348ad915a1d824f9c3af072923961e784db12ae1b1a433c1590daa11044f984f88ea3115c2748787157a1f3a22bc4a108ca1d4422b88670da22b6a433c4e909421d4422b878711ca0c3c43348e589421d4422b88e508ca1b0c36084b508a21fec56d84650bba0e542488ac50ed5239627487870cfa219e50387e288af08041f6868304f2115c100868304f22b7a22bc3050daa056419986c30d82136c26c84b9043e2ba402980dd01b6044c02f82ed10ce115c050826d057e000c0fd475189d2128455887510e8e1b5418288e50d8619f4492ca070e9d239636a820108ca1a0c13c84b508a21d5c56b875d15be1b042ee839509222b52274c4a115620804341827909d223944928751060a2b6456f86c295b3137c25c8333121309444844925924a056418289f10666094c11f8a9f09b613645744a9f8d8e1b0c3218583054e06dc2f749258402119456d892509be055c56c4925924a119454f84e709b22b6412a8ae70762218436186bf0bba0e5424180430022004c06982a303c12b6655d86c70d861794321804b014e0aa2492c029004625ac55d82a9054e028c4924abb862a0c5c0254a9f81ba036c03880ab14821fea472c4650da22392362c0ab01b513a625084650d8a13a4472c6d515b513a636284a11562119456e8ad908ca2b6c26d84e709d20804341827911ca0804232868304f22b6c55d804500522a7a55dc3a507aa255c01780dd02262baa472c4e709d2239401489f101ba0bfc08982ec91cb0e942748abb07aa08fc01788e50152012a56ec6c51562119456c86c5094208042328adb02b22b74128823f15d21364100868304f2255c3638aeb0922120c57785ef0b061b0a577c6c715db179c1ca4aeb85da19f43614ae989f22b8e25c804a95bb1a0c13c8ae88d8b128455882010d0609e436886c504a62b745718ae982b20ccc17f82ed022a2aec573c02900b92b8e56e82530da211943a6825f15ce2ba417f874f0cd22b8c313858d0d152ba63a6825f04a61b445718627075e21843614ae78da2114457186270c4a2b961d785dd07292b8e2b3827f15c306043ad4adf8cfa218424882ec95bb1b441e783c309b621844ab86c295ab1d14562c07914812aee4ab83328d8b1f3c12f86c50ed621a603c828090cf0e4443446c58942124424183950bba218412f86d111221ffc2b385a90c3a136c35f44a19562119455f8ad515ba12843c3856715822b440bc8335150a14d2250c68307da119455f84a10d8a2aec4338a9b957e1c9a433c113022a1b4c129856706660c2418283070096219c56280290a062a6c06e805d06ea0d7a55dc2c512461d3a362c6d30942053c09f814b0e8e094c0258abb060e17942db849d10c211443624add95aa11945588adf15c22b743ad4ae18da6119455f868307da12840a589230d1a168c3c887ed04a60bfc1994adf8ffe2b760c08ac095b72b5c4014ad98eba2b5e2ce868c95ab11943468ad38b3a1cfa568c689159f18cc1f84acd87b61062565c5a30b3a20fa564c02900952b1e1dc8604958b094401480d303d625540528ac38332001a560c98704fd2afe4c38892957b05ec5334abb8096179430f86230aca0e941e944a58aca14b2250c4a5071e12824f6c02713d92ae63178280956f198c3444ab58a062a6a559c46514c12ac62328aaf80ee2982556c98705012aae28185050be92aa62c281fa954f06642974aa584aa2a8e01681e89543198c35347018e3e1c0254fc0db01ba017c05c4a9d805e07a254dc5e10a9d2a66285864a952f16ec34e4a95885210ac1f284c49527014400580d100652a4603c8a6194c20a02547c40f08220f7c2244a8d8cd22a2e2398688951301cc140470d8e1a0e32543c07705012a162c6868c950707ec15f4a8184be0a6253fc499081529f61ef8431081529ee2428462921b0aac1548227121929e62b3884294ef0a3c53ac649081929ce0458a7180fe001a537c6350d1529b6017838694d711b41f94a698c660fca533c25f04fd29962c6853294c70a0c530c63b07e5297e0d788d294bb197c14b4a5b8496)) (q (ReplayFast.packedGroup 6 0x2c2a615c477156d30a62368ab6983f11b43444c0997b21cc2442c503110904ee39787230e6a304c09d87228de711cc3b7413b8e6a1f043348c1f10ca1a24613831d08da11a423a8c090b2a1c44379813b0181309e33488a2984b18dc29e4c1f8f8219a460f86889847177433c86be983f307c3988c218462073a60fc7c108ee307639482e10e49306e2368738980312d46004c198abe305e28581bd0aa13056058804a98272d24395471985ee1a922d3c6dd0e710e362d3838d0e31304639c86dd0e7d303e3d982e10ef930363bc82e10f5d1c263b982e10f5111ee384847a98170c141544c0985ae0b543b14c0785321cb2602c5030ab614ba3e0c7c10e4d300e182896e980310d427a4bff95621e325fec2350efd2fee0988a5897f30f6c328841897c3141c2994bdb84621ec23e0c7410f821cd259ac4a70d4d287611b831e8f831c8c5ed87c1166a18fc3498be10f6e01dc14081ab0c7605e40bf8a1d0fda0cd42994bf784662dba59acb350fe22f8c3f68be10f6e05fc0d54be38b6a1a725f0c2d905c60b943f1879f0ed22f4e11888b8966b2f843db807717c60a040d587e30c7605e40bf817b17a628743f6879f0fd60cd459a886f0a652f8616c82e305ca1f8c5f288b90ed11f065f087c0926322c44984bf5872a16ec4014bd7878613da498c9a7107d1f063e080bf00ea01dc3958a470d3a24c45eb4bf38f8e16d43e14bc98b7a2f225f8c65113292fbe3d785b50f552dd63bc85b50ee924c62c682e505c6291c3be8bcb0ef22ddc2da82ef12622dd23e0c7c117c32f8405f4be997be1e6a5f0c0770e5601d45f047c1948e02fc03b807517d22fac3e587c10d392fae172872497d32fa43b282df17a61ee25f4cbd317ad1f065a487c10b1a2fa43dc82dd0f3608cc30285ff076e174c27b891517d52fb609b832497d7129c3e087b5096a1c5c3df4be98b1a08dc5a486050bfe1f041db85d309ee1b0425882ef16ee2e043cd4be78ca61ed25f2c233046e1e825edcbdb0e5d2cd62c685c30fda05fc59a4be385ba06ac0bd879e97b72f6c3914bdd84c20ad2389c13506411bae38986ea97b72efc05f807517b62f745f0cbcb17ae2f7e1798b7697bb0b943b986cd0ef92f6e5ec807517ad2f6609b80c097af0b64172876a97ab1b3c3a14bd3826e2f4611b8324979f05e40e54bcd8d9e1b6c41d48e791ce201a1cbc399072e0fda5e5c2e305ca1d8a5e4c5c3107d2f1e380833e8e270fcc1ce83f48dd71bac389847c978b08bc0e54bc38d9e1b644264bc18f961b3c3dc4bbf8e562ef603b80be9777170c3944bb985e61a9a5dbc2f3172d2ed628380069767175432a86a2894b0d142524bb1868a156c2964baf81be129c2314afb85e628d2387c2ef0ba61b02374c17b15f50eee1dd86e90e1d2eb633782f317192dd63b1877716ea1dd25d5c17d0a312ea62bc85ee974f0a9c1558127174b017c05a4ba3826e04c43b94ba180be001a5cfc075173b11bc1f94b9b844e070a5ccc66f17192e5e3378b8a972b087c2f74b9385e60c7a5c8c5030c0a16342968b8f866a0d9a5c6c65712c52e2e32a85d50d492e2627f853c970f048c0958462970b11bc2694b83934e1eba5c0c5c70b660e525bfc59914611ac621584290d6219142a74b7d884e0f941ca4b7b8c8a10925bcc58d0c092dde118831e96eb05f44cf4b73846618125b8c04504b52dbe0be81d096db179c2a74b6b8c82102a5b4c3cf0da2189a5b3c5e70a12162a5b2c68108c52d8e282864a925f09b4187892e96c300ac1e6805c96bf0ebc1d5840e96bb008402e4a7b8c8210324e9c649081d26c63b0817f0ee925de2d683948e4310e44d8471f8aba274a38bc65f13291bf633a8a7a8df71bf437d46f78dfa1bda378c6fd0de10e3638b838c8ddf1c7c37747118e4225da385c7210e210e36385838c936300244d84a4b8912292a524c48914912a962b58aa494f70f8453d49b5887e26d24e8c6cb13a1262e131898a91bf00bc46f4b4b861e2d2a447c221111d2aa61128aa896b70edc3014b59860a1b4c1994b578baa22225aaca690d112d4e011896a96a300a422b4b4f8daa12d427a4b17962e2c2623b8b08962f2c5c3924b4d86ba153a536c35d14d92d2e33e86c8969301dc4404b4795021cb246ac4ad071a235438a4b45804207825a1c5d30a752d062368684967f0ce41b3490f80ae243a59ec50702ed2cee31f8550967302bc1544b3790c20e5425886c2924324841574b358a322cce31c8282964f093c11e804a8e3b07c40bb47058b8a16c41ca45d7871a175c38287210e351be622083c909e51bd637c871d0de907b60f68b270e512cc60148ae701ba0ec40088042965f04fc0254b27962e2c9c3984b2d81620aa2595c6430d852ca622a84510d852c9e23282c312462c243b44a9f953e1b0c0d98b258c860a9a591c5e50c452c86055842a963f00bc06e499d933a154258ec6450c82162a58dc6630d152c663a3817f0eb52c5e16d8730962b05fc41f4b138b7214d2588c171161f05bc3254b0d8ca60a62585c07715592c2603c8aac85fb0e3417e86f6960f1b242e985fc960b06440034b038b72064c29a4b0180f2220257fc35d08551bfe37486fe95fb248c39747e18c9a1f8257dc17f0f552a063298a8095f3194432987d495ef1fac3fa84ab0fd12bd62df862295e7157c2f086248947) (ReplayFast.packedGroup 6 0x16dc2524b8397022e0a5e6c5b519cd239e5e688e697932f245f74b678cf22d9a5b6c50916d9315e2208c569baf05b40e14dd588a213226e9c4ff0672146a6e8c0790505373e0488dcd832a0a3a6e5ccf70171372602880349b8f01540184dc5869210326e1c3b906cd3706695882898c30afc0908c609b7f04ac22c84c49913322420c4d678ad20d346b98d670a6936f60db88869b770ce41fa4db585f235b613682a6968b06445a248f98ac606dc1ae88f90aa6094411f8db491f306dc2b18d6d11f127b62b489ec9adb191c0db85631ad936e6195869c93730d242b489b898d7021c00348878aba31aa31bc4fd0c6e221c2984db78c920a842164db58c8e36c26d9c90b036608fc6d9800d03c536ce0238033121536c622b8b2d009534ce699803303cd36be13681b306160a9a6d6c409081600645d04dab8b32267a010c251004207aa695c5d51a5536a610885790b99369e28581b10aa1297e0028a5e9b4b0d642074da387ce02bc2164da19a3e32fa63ec4ab18f9367e1558127054d367633186a29b3719f418786c09b330b9c3d04d97801e07826cac5991b2706044cf4d9184e202d26c7c77105b61e9a6c6c48308c5362e1f1885d0c920a3a6bcc9db06aa35e42828d89892e121c1ca4d87881a102c1d48358810b09ac042828e9b0b04cc23984d69b0706cc18a82a69b03196c6bfc6310a7935f60f1800d03d116062c0864a94bf09bc52f4d7b832207aa509c26f142535e64ed80971aef19142074d7587c6017c2074c25984a10626b9c027069a0e126b8c1b7055535be2ce899a9a93019c6a44d6d854e07a401684569ad7009c6b4c19903d5359e1d383d68bf311b425586630d0a13442fc8c3c8c03174c3004d6580ea11dc1f94d6388de0b943b34d6187560d6a6afc7fb046a1e9a6aec7f9046a1e926adc35d070d3566465840a9aaf0edc2684d55860e17943604d538b2e267a6a7c27108ae353c0254d518af217d26a7c0ad0551353601781ea9a9700b40f5403f811600fc08b4d49824202d2467c42f119d351e258867b0d85351628485db0aad350e64280069a8309bc0de82aa9a7f00d406d4d3d81ae002c06d4d3b8a8a0d8269cc003038534de007835a9a6b11dc5204d3383c6014c0f34d3180f201cc3aa4d2f8cc62a2a51bc271146d34b64218817104a28b43e5437786ee0d7a695c657095614e431886a29a53193417a86a69a4f158c1ae855494d729ac3198c1e9a4b088c1138176947f0ecc51f406187d201842314d238f3a34860bd878291db10ec4764d1f8cca16443434d1d8302346e68b827e9a330fd431b85169a2f18e428c4d1584be2242689c641081d3446128823f08ae012c687c0a70559343605188f09a1702ac21988cc9a1311cc660c073155911ae2358cc09a0f06042d18d0584fe340e31a86869a0316643cf4cff8bd60c1c3604cfd88de2a42622c35d188933ee049800699f3029c06d4cf781ba046c06c4cf580e20a1a679c023000d33c61558649084d26ce36589b299df18e44414ced805e0e22675c27f0c72146a674c5bd05d1339e2ac8948910b15644424b2f829e2cba672c25303c5338e2ed85090aa13386319841699bf01c405f49a995e6336c4d44ab58ab22ad265dccbb0d0d312e1ae8c4a99bb12d436886be99b7178435f812b0d812b8e31186c7079e2b8a66ccc250829335e2e9853e99ab01d45204cd38492187a668c6650b2a1a1a667c79f0b461fb2666c281196e1a22665c6390a791ac61ae86b0999312ec1ca4cc7811e1042662c5d50fe1330e2338cc18cce1a2265fc6890d0e0e842338706997b04a405c4cbb8c62145a65cc073050d32de0388cb588ca102a595c11b023e2caa599c3391665163e2c786650d0d32ce208840b069632c61f18006995f002c00b81e6995b04cc44a4cab80ee2ae2654c9e70f3d329e1ef88548d6b02ac519842b0c921ad41544ca5884e0aac113812b0635328e32a8b56994311943444c9f8336001a64ec09514ed2cae59582a8993709bc0de82ae9933141c298852f0b820d5a26ac3b909a9325e21484250252017c0594c9587520d6a649c88d171532460bd81d0991f02440034c8d885610a454a864902562cb263dcc7b0a59322e1ef8408991318dc29c4c878a12192a642c093081a003c06c4c83890a102a640c34b136d31fe313861d043e17d2512c073144931f620b8633171931ee00d835698f30ee43014c778b3217fa63ac23303a131ce2d5839496df08c45b74b3380ee2cca638c11f099131be04988ea98db236c29948bf851e22fc53b4c6b8a06154a634c6490815319e5238be29283159c4a04c65887e1032631c7cd0cd21f7a630c2bf058a03ca62fc0db01b205240504c5d877e0ed262dc22102da07ea4dec2551379254e1368952966705fc599817f0a35316608d80b298af0f241c54c5580320d62629c489078613ea0b7c16f0381314623f84b109e929ee53d83a916d5313e22b82a7055206fc4e34c4d84ca0aaa625c0ab119931260fb817695eb115c199424f849e0f1c57a4c478692310c2984c45896a22aa621c6450819310616b8768987f17a43604c3d8cae12ac3514bab8b462eaa61dc229038130e62348688986f16743434c358f520b6c3b94c33815e0f9c49648b9846e22e2618c3db09d3195c2744c2f8b6e16a41ca4c2d87d209ac3254b0b88da))) (q (q (ReplayFast.packedGroup 6 0x1f5c18289150d86179c6644ec59d8a23b2766ce810eed3b2624a85c112653b1636786530c9e3b2424a84851d8a28941ca87671d97179c48a4ec98c5e24cc2e18281112601cc3b14ec78692140c2ad8bcd130220b446d83df090a3942762ca250eed3afe4f183949d73194c328864f017603ec16f88390fbe211c41783050a06371c1ef864b102a05bc138826f1096001c1dc8355012e103c2328e390bce1b2425384d09d6711945474e678c56399a74ac5070c9505be62486d30a0617842ac864b0aa224540b74e5f869e171429a4de18da60d742f0855f1bc1393612b83cd13b130262f08cdc91db23b46048cab0f1530264768c091d3619443c6842f04f202ec653879707be39f2476cc091d3623b4726496184da2582726ce950ca21fec25a864f100210bc455835d0fee02fc03880730ed6123472f8368994f1b347594aeb886a2baa579cc2f1d7123b66558c091d3602ec75e88ed15e6329c75f8e4c9d83220c40e4ebf896a1b44329864f188a207c3e985e119ba1b1c74386790cf62aec3d2824f07293936328864f0c5e381c74f4ca78ca220b44108c4587be10bc73e4af38ca2193c3148af30da20f2462284b5086a32842784c458c9e194457986d104f218bc7608e9e95e720b44108c45108923b675e86530ca2193c6048e9b017609e475f8ca711da2bcc4118847105e212c42083df085e17840bf8cdd197219e471c8e5295e7193c05d82790ce22bcc3288e4d105a21ac2de8ec39d0e1e9a476cebf0ca2193c4768823108e20bc622c43b188923b6327867111da2bce25a8ec291db1944327881915f220ac416843b091626cc1e488ed062a2bcc4f584f0994f3afc6538e07096a3b1441187df108e212c1ef842f0a0615642f084270d8e0a8c2a84ec5896a19c4761c6bf1d66207c2f088209d6712d41ef842f0916233c2138e5b09ea017c085809c9c0f0d7c4158ab51059329e75f8ec1086a3acc7038ca710953ace759881e994f10d42458ca69d832064416843b1c0d3afe36686d110953af611b81ce9c0f0d241e4856507160e04703836307be12d4737840d084e002c75dc05f0139381e4f08af3001a381a75cc5e10ab218741b5c3b706d53ade0de88d29d6b05fc4d04eb3903220841ae8ab49d63220c4194eaf886239f2755c34b0821302660487389bf719f47554dc787be0d242ad843106ba0e1c1c08dfb1b8d3ab63e8876d04de09c40038355012e103a755c26d0c953aa67288ea7881a11940388aac9d4b18a42ad8503115226025fac8030b562fd2751c2ef06413a862dd83bf0c393a7e44188289d3b0d0c1ca4e9b8c9a1d0a49acabb0d861b0426089349d3318bc73b4e978f2e20544208b3310453a5665587f89d2732ac4124e9182fe18bc13f4e8f8a06064c2984e7582f239d2746c06d08c53a2e0b281c09d1308bc1db86269d0f05ec742c23103953a0e2f085509d0318bc5444e7f8cf20e5273ec6290c5e333273dc07301851ba647286e90efd39e632283ff0a6539de54388229ceb16342974e738c5e09fc0bf873a9ce318fc0c9852f0b1a37e22c4c58902ed39be2468e6d87be3942735c3e1072939a628185b91301356e316846d1c49009e01383471ab5399e0bf8e658b2e1462731c7830fb21f4c730c0771c9d397e19a841093ef28044fb4d338aba34ca72ec3470701396e204801908153966484832d01620ab262ac409081624e462a4d338a0628044f68d329caf015402d81e89cab116c3254e538c5e394c2054ddd8a1219fc6ee4e5380e20a0a728c43110a9393e317827c9c9b202c40c8b331051391e41f8e471025392e02880309c930d340034e4796662082722c393090a38e2721c40b1c8300644b54bc997921ec42dc884a9c7f1f7c3e984990ecd38f631489ee9c770d242084e39904636243bd4e3785e60c8271ac26d055538ce178831e9c6304dc52c4e2f84da288a716c59b0d1938ae19a851c88f3166c23c868c9c5304bc0604e27831a06846584e2586720fc2711c16d0381388609787c09c3f065c4a04e1d84ca0a3a70dc0a3055538660bd82869c2f0bc43894bed84622fb270ac46d1c270ce45684e1182fe0732707c567032e33926e0c83d1b8220ca14dc81d00ee1d6a149c29b0c5e0a4a706c1bd054d382e3c581ed0f01382632b87be9c0f014c0184e0589ee1ce258ac795162a1f1a701c7c7046e1e02508c18b0b8a2842700c663171937fe24b83949bfb165c28e4dfb8696025c2064df98c521a1a6fbc2a90c86099434e87c89beb190c6244df386aa274a6f8c625074e187a68cc3391a3137be2d1868a9bdb16a42974deb84ea001a6f4c4b515b30f9c56c4de78b423796238868c9bc7367c153817704460c6a6f0c5550a9e18fc285891519fe07026efc4b5086e13d264fc189193d25de2df89769bbb07cc2d685db0b152d9633f857f057d03ae0758b649bb719142964dd9988614b26d6c981069210fc6214da9948e35ce242869c97df00a406948cf87be233a2e8c50d17dd17262e483910ba12b8e3688ae298fb195c63e48578cbe215a644c65b1911359e0cc8d66993319146d64a05800632624f6c9ed1409269621c89a496570c5c5954c398cce30e25a2c26115111c7e367871e848f091c5a24d6b8c1a36a26aac5691ae5339e2b48d6a98931b4c6aa4a3d8a0628f25f7c27318912ec62818bb0894b) (ReplayFast.packedGroup 6 0xa04038892307fb11945c78a8e82df00f4476879705be1d8416380b3968a1cba01ec8ed063a05bc407803d1d361b54059864f0ca607b41fe830515f21f6c3e984b508fe2c5643f86790bce1afa1fec31d03da193c36a86291a8e2bb425a896f0d8e19e443f881d103e17844f78820816723b40b78e9b0daa00f40598305060e194c57c84b5111613d42178e62816723b40b78e9b0daa00f440780bb0c52193c0598b15096a25bc363867d07fa300c03b881f13de3002601c0bb11da05bc01e8e9b0c9e02cc36a8b15096a1b1c4b7867d1c9e0ff2600c16f11da3a6c36a803d01662c5425a86c70bd61784723888b18010ff61fe883c962b19444148e61103102ce36a8d4715da12d44b786c70cf202cc1ca4aed8ca21cda059c641096a1b542178a49016617ac44549d58cf23b2a01ec80f02de23b418e8e9b0daa194c01e86790cf6275435d830506120c1c57c83950096222c52483c50fa607b427b49d59d3600f433d86790cfa203c0b788ed063a27540f6887f0fce0e542488b450edd2756476816f1d361b5457684b50d8e00f433d86790cfa190c329864f01762ccc4ea8077162a0ff62f583fc962b22043f749d596661b5425a86c7103e1f4c1ca85eb162a2752599c42f13ba322a576ce9b007a19ec33c8651101e05bc476831d072a2bb40f68b3295db194474d803d0cf619e4320862f15da2cde655881895db2774034ca55081d00f632988ed02de3a6c36a880f063a02ec01e81ed15da25bc182806895db19445768b33891220621fec88b027500f6476816f1d3632ac32980bb007a0c1457c80698fa60f7c034403d8ca2193c36a896f1a8e1b0c360882b15da206425c85eb069e0ff427180bf00e201cc207803d0ee10ff64458aea8167109427883bd06c101a621784b5084e1b544b7830506120c1c059888b00d22d3c6288b6310fd00f61f183fd009600f408b82c501f12bae24484fb078a012a4d8c64d0ca220c43a885030fc20f7c217864b04e209bc00383551d4e396a407c16f11da203c4d886d50c9e19443298b330fbe211c4178305096a25bc6a386c70c8219e42f58395111629245758e96949310bc5244b338ca61b5405d82790ce22cdc25a8ca712de0c1418483070fb21f4c599888b00961f441e5843509f12cde328882902fe18bc16f877100e60a0a4d8c8ed02de203c326862f109e210c328817f106226c44128077050526c624583df085e394a407c0bb04f218bc4078a8713612c561e283a70746012c4a480b10a860aba579c06d01e12bb636a86510c9e2be44158305122a351c57649b18ca226c432086710cf219ec411882f072a27742178489081126c636a86530ca226c43ef8c03105d26c636a86531362329c4b783050fa526c636a865110322be4764886b060a16bc59b480f8ca219343f087511062213c2818a471d26122c1ef842f0c96390c645416f995623b474d816f0ce219f4407881b104634243b787e7140e0b6c3d2480f9d3605bc338864f0c5e203c6648af3162a26c46848738936326c413f4b159d3605bc338880f162933266f0884695e73a6c0b7880f0cfa19c458a8af30ee62d143f54b159d021dea407ce9b02de193c664880f1cce20f2407ccc91d3605bc3178ead1d6219044768b151cce39344074e678c8218ac0bf8e4f0a3601c419a840f092e2182407c67d0c521fb441f880f1306281c36985e10d0e0cd43d5858d06da09341db8622962b3a7c7338b149d3f19443178e9e9ccf19447338eaf10513ab674d816f0ce21d02664ce9b02de19ec33c867d0ce2193c4ee8cc9108e260c3f74cc99d3605bc33c867b13ba19f433886410c7e332457989830fd52bce75286790cf6277433e88ed1c9a260c3f887e50da62bca4c1c6411102248c03889829c9b27f43994cc993ba03ec3f983951c72103c04b8087000e284450387b082df3a6c317816f10363324544876e999318bc76088ed0c9e207c32987d31d222084328881901760b7c4118cc913fa2022664c9f9037e2cbc16287e71d7204ea13ec35d0ab6140c1f283e7000e0e541a68bb1074e14c4006838482df193c13e816f1992378641a8d090eed05be0b7827d0c9e23b4664883d1a0e3aca664ce9b0ca6332439688ed1d221cfa58ac8ed04f218bc6f08b1504fd37fe3288af91d2220b2664c27d02de399c39d416f84fa3a6c32986510c9e23b40b78cc9106a209c3eb87730a060f7c0398dfb11021faa664c6530c9e34243bb87670a063a443bc8ea5199105be13e8e9b0ca6194432780bb02de20d441387d70a060f7c6e3864b1bf609c413787eb000e0d5404b8eb9151d05be13e8e9b0ca6194432788ed01763ab40b787db1056211418286d3122a1b0c2ee84bb1c9a3b1403889dd1bfe2a3a762c62f050605ec759c2db0f59393618286d30d8612ec1ef8e510aca393449a416f8ca6194432788ed017618a42818ea51c0e0f7c0b7864b0fba09c4137800706aa025c75986889d5b09f4328864f1d5a20ac1ef89fd1d5e2042756c27d01f63a6c32985031d4a33244fe87d09993194c3288cc907be27f43258dfb1d5a1f9475cc465124533264fe880a84fb332413e87409d231b4c2f0891484fb23b431782df1d221dcc419807304f93a4647682df144a3a443ba4cc99d3623b43178eb919922a243bd4cc98ca6194432788ed1d8a1b3c7648835104e)) (q (ReplayFast.packedGroup 6 0x210c6558825085e0f7c467884f13de21342b08ce31b66222c49a8c53095e0e5249ac8f90ac236cc44581b7084e02c4484885b1afa00cc02a84f891cf06dc51b88f91a651b763f08751036e19444188a37063a132c31486dd11ce3964426884f13ee27bc42148d19b0636c42f7888b04a22d62435c1b7060a05bc15682a70972364229ac42f02a612345a7416f836e0c1459286c282c718bc0b1864f0a6a058c32786530fb6009c3a88de1096a00f421783df1156109c1b080b102de1b442b583c9137a13c423f89d882df058c01387511bc2193c13c80bb194e211c0b7883d1c7a21120b7c1630c9e194c3ed80270ea2378425a803d017609e4317816f0a6b2a1c40f416f885e0f7c455842706c202bc1a48e6f0ad23944206848908fe02741ca850513b5058e317816302de194c1feca870fa50a6e33886cd0d7d05be0b187e104f202ec013865315f2329c3ef8c4515f1058e435816302de00f40db80270c5e26a425a8ab907fa178473b829b007a157431788d104fe37e40bc858d149e14d2468c62f150e20221fec03d004e26a431788c107fa3a6414dc29b0c5218bc14089ef00ee20821fec56107f90a6e05d829b050121fe4ce855682df058c435803d036e009c0b7842f07be39f4013862f05020f7c217807100e623443bd416f8ca218a44178d79105205bc1af886393de20b42b085e10aa905be3288d79105205bc2f08e3d105905be2b186511af220a42a8863f1c7a20b4368816e87fb2cec66e416f8792336c431898d0095058e435864d0c5e213c1fe864d0ca220c401e81b7004e10bc1ef8163102e24d42ae8503136205bc2a88583084e12bc43f8b32926b18bc421827f1c8637e20b1c42f0ac60d740b1855313961424285839509123262435c027119e19c4366886b05de24d44d484b50d7e1784655862f0ff2208414080730ede214c17387a4957310d42b1835d16f6154a4d4c651166d24d643582ef0ca2009c341803d017609e43178ca70ff626a4416828100e61dc442988ec90d7194401386cd0ce218bc4d9896f0d82351c41685d30bce0e5449a886b150e206249ac58d0b8e357c2ff48cf8c9a18bc1fe864d0ca220c401388cf00e22ae21feca871049009e3178a870e6a18bc49a80270c9e0ff441e8b2f19920b6c6004b2f8c9e394a1fec0270c9e00f449a86530fb6378474d80bb1ca6211c6648d8907fa21141298b590ace36cc59743fd804e193c49a88351ca6211c6f08d89102202ec314862f07720a0403883fd0d11394e31782df15121dda723c5af0a65378632786511055009e3298de1126a3a6c0138e470e59393e314862f04fe39d43434e47807a18a431781b7060a0ab415380b112120a0413f868900e205e423281e113a6003c4b540278ca624d431780270fbe0b7c6fdca890ecd009e01e8e9b126a3784329871f0e8206dc18282ad054e190c01383df0d9e275436184bb083e21cc62a4af3836e35f44b5471f87be157428189db1bf61f7c367867105be1c7c764864b072a12ec37e894d15e537ee0db830512d60a9a579c6c302462bca6f0c9351d3600f405d86290ca22be40db8305054e0ab4321864904e22a3c6ff80b5105204a436186cf13de20ba49ac7310c9e24d439e4d8987be10c41a48ea8926b194c3968e9b1bc2178401e85611b1224d4314862f036e009c2a885550c8e140c6fd880d106609fc3438e438a2a0da26fdc3df026e39f42108ea3055d3786329872d007a3a6c6c481b707be24d43148bd9106e27bc419855d0a06221c54785510c861ae473e8421055d009e0db83df086230cc1ae8563084a154c5b684bb0a16001c01383949b1324d43288e9b007a18a457c8827036e34243b88d79105227bc4168ab90ac217840388ce30aaa15441af86451b12371e2058371081d35e6752835f110d24d649a8730951f157428189db1b8d24d63278e9b0c9a18bc5478935108e1b2c6bc8c67126620f42de8c009af3193c24c8ecc980322443d649359d36194c49a87d70fbe26cc177887c926b00f474d89a907be15842f081b719c615442aa863f126a20e409b8ab900e201cc600832108160bbc20e86c8926b1b2c49a86bf04aa12ec6f88394935315842f0865115f220bc0db86710d9626cc2aa8cdb062a0d7c4de89a8951f193c5478d7917b220d26bcc3df0ca63a6c01e862f17b21f5c41c8671050201cc3b9827f1af220cc0c082e70f5135e62ae85031af2371e4b5864a98070e741b34c0187da21d471c4a8f8ca218bc413882f105a04dc140832500e6357c173877091db0b9c3d3480f8a060d244c089e311b51bee38686fb04711e4e4ee8530844b0f9c325416f8c9a194441883df0ea2140c3f0803d036e15744ed896b0c96291c42785510b0602bc7388007140205dc298822513ba1a040fe403d8c9a18bc476803d0f32193c32886530f261e343c1830502de1b5425a8d4712de275436383950bd6222c524828100ee1e2a0b7c64d007a1e6447686530f060c14328878d0c9e1e4c0b78cab0f16203c3c88e3d0f2a1b4c2f08e9113aa1b1c33e867b09821e141ca89ad13060eac1d18622901f00f4476864d0f32193c3c986510f1a194c3c18a8f0f2a140c3c7816f1a121d8405d83df1b8e37ec4078784951f0c1436985e10ab23a444ea86c70cf613041ca89ad1be1203e0b7803d0f121e3c05d862f0772) (q (ReplayFast.packedGroup 6 0xbbc3738007004626a439f46e790a61b9c4d0831f02f208bc003802303c11b9e3cf804b048e001a356c0ab0866350a1fec647036e0ff44b54367807e1c9a13eccdd15da02ac01f8e9b19a626cc3c387950f1e09f43c886ad0f120ee41b3833506721e2c2198a988d5b02ac64d8cd3007e3a6c4a18439134a342c6198aff0c921e2c00384a709820abc01281bf00961b9c464876084fb00fc74d89b30156334c3ca86710c5e140c356878b04fa1e241dc828104fe0d9c0bc833507de14cc268858d094e2c1a4d8c02f0ac624dc445c17913410a6e328803f0f1a06dc74d862b19a60a9c50980a3014e191c003899d07fa091c41487a700b716640c08518807f222c14d805b1d3600fc36a831d0ca6009c57c874d0fbe12d421b8159169e07b43e98c511629222e14d805b1d3600fc36a8651004e0c146a3888b13aa02ac4b784371361275602d8e9b060a009c328803f05361b546a3888b13aa18bc1ca89ff103221a44498d8e93ff056436a8305087a292c67f86c309722baa445c6d513aa0c1418e81c90eae1d7c1ca84b512de1b1c33e85eb111629243aa81ed027500fe01f89118ca61cb201fcb190536016c74d8629060a00fc05582a919362444323864304e227fc7488b291046208453289ef10392ca6314862f050201e44498c35183e1ec416d877a94cb18a43178823000e20841408c3700e21e94069819f0d0e003c532403f9d36016c1828b1905360c74328882f1652190c33e86790cf60aa462782a7072a028c5078155037a001c01f881906a2302201fc6510c5e07b4434803f0ee130263288e9b0cfa260c3f44be5983e2062594c651053620bc314805b1d3637fc4138c370d1211cc6c749ff815610cc4ff46ad88661ab258cc29b0392009c317875f1652248458c827e9243009c3ac86291242009c74d867d0e9e19ec33c89dd13052ca60138e9b00b6194c3a6829b0ebe1d643148e910eba27bc3ad87491243307c3aa47498a06009c329874d0ca21d5c314862f07be192c138826f0502001c03883551942103a14dc29b0e92248402d81c90ca618bc13f82dd1a45248674d805b0d9e19c467f862f060a02ac44b8ca714aa034a3a4c05b004e18bc16e88930e910a6e02d86510c5e0b7444987a680b7009c02d8aed053610dc391429b8e621ce402d829b19ba2bb42198b290e690a6e73985030a221a0c576805b0c5e0a6c2198439050209fc449817912422f2451e88210f5e01e41738778924318bc13f81790e721ccc1dc8be5171e14ca14dc0270c5e1d6413f889302f21d242e18a3d0eba08dc1738a430e89016e74d86530ca218bc66e805b18121fec3e784b51bd202ac213842b0c9219041ef83e51afa24843fc889f062e0c3c55d80f9053620140f68869050213cc3b58071009e045a14dc4b50536179c6bc4c098ca6337402d872d1d362bb425a80ab084e10ac3248641181224841778a1d0e7d35f62f583150d9135e625a86cd113e377c2478b7c953319c41ef840d0126020c003896b1531016e02d8e728dcf022c37348ed87be109c253840b08ca134a02dc62900b623b43fe8d79183e20126bcc05b11da18bc14080790ed6224c6cc4be58b1a170c5f2860491db016c39c88ed1653272c3a048ed8d0614443178ebd050201e413f889302f22f2451e877905ce1eba373c14901a9016e66e8e9b0ca6194402d87fb0f9e1ab43fc405b99ba3a6c32986e711da1f4c40d805b1046194c3e985031d3609f440489fd1c9e1564410405b903619c413e880913fa016c410427d86ba26942ad89f916da06f413e48ed99ba194c74d86ad07be23b473e87de91db194c74d86ad0fae19c44b487670d761c3e3ee805b8bc21b2c2da805a8d7708dc52146ad87be26dc28180ab084e25ac32586790d5a1aec5948c9b11d51b9e74d86510c9e20643738e071d8e3a9441746e78ca23a6c41385f7046e23b441786e71d4a202c73e8a1d0c821c3c63c48ed846e19444138a4303961dc40bd88ec99c716c42994cdd804e1c8a488c897037e2442456c1b70a6a22b2669c1b7055926de1aa89b69277029c49d4cc9836e3442655c55b06ba0d141c3403d8cf600f2594c40d08162ca44ee4ca786661b0c029898498a7095c3134c45836e34440f44c0186aa2dee0cf853286db0edc1b64b3b801e361a59bc0ab12a52cce01580dc965f15846694ac98cf612ec35f405b8a0615645e68b4d0c3a187c49c805b07a525160c989448d63157421c835d005e27e43588387036202947244ab9868a14c24fbc0d701ba02a456449ed8292012a4e5c629183d26c6321864105521aec21349a9937a216a4cec1b711a2012c323898d8bd621fa4a5c499198d24d602d861e839708dc0e542fd85fa04e247cc1bd0aa5234655d8adc919f06bc4a5486b833200e400e4161808e05823f0cb6313b9007e00f80dc8dbb00ac36e47db8056012a36ec14901b914d601181b7055a0aac5798caf121e034a1fec55d13d905be0118d3d01b2243c00b81e082c715dc2eb403d89761b0a013c03d004e058c32786530dba1b540b78de10fb612d418286c30d8e190c33c88d082df058c01386dd0daa194c01e80bb0c5e1f8425a816f07fa194c01e81630dba009c36a80bb0fc212d40b7862f0a6a37ea3f0c6d510d62be236ec65102c6009c01e864d017618a43f08751106206dc47c86dd11ce) (ReplayFast.packedGroup 6 0xbbc64d8cab864204d4583876e994f1e5c69787609937099415482cd063628a44a1c943051d28a60408c8e91f31cc439c8807011a099447c8799051e0b840bc8e850f6523e64038a2911f210fc17282cb14922f941798af70fd2321e5f887e697cb198c7008be4935312ac20d48f9945226a40de81bf100e0b941328863011a0a3c16582e111f2028c00381a1171b29244ff892b10522eb43f648f9811a099415488f901a528a64d481bf100e0b941328863011a02ac21c82a901a60b2c18d82e1008a048c01a8009022e119455b87970fe62f7c3d849a9900e26a441d878f01f60b2c3848bdf0fd526a64038265054e0bbc4d48a290f312db63348c1e94530b845bb87b29353201c13282a7189a02ac172853705de0b2c1708a4913fe198c4cd8aa1156e334435283a10b3a12a42eb480793522db43dc88070ffa2e343b58a2918a12b162378ac498a331cc3fd4a29836e02ac219843905561fe43fb83fd08de01e451487fe971b2db43fe88071352321c3fd8c510fc619bc5c64c5196da201c4d48c87036e09b415382ef0ff61ff41698c50990f06dc0558433087228dc66982ab1a821fe43fb800707fa022c01185350ffe034c2b0890f100607840bc819116fe1e82628ce0110092db639c89a916da1f2c62887bf18e712ac5f44c51836e02ac2198439146e0aac6a087bd0f76001c1fe85350f86158419c8c359b861f1a5f4cce117192db64d4874316da2fa4619c73718132eb43974b8d895606dc5c686a305de174c153864710fd2fa60db826d1c6a0a9c06782ef063e08bc0f0817904fe18d45c68736944f06dc0178563126e07a40bc822f04fe0c7c12e8a2696db06dc0558a3719a60aac6a082ef04ba0c84140812f00e22d3e67980d293531cc44d48738965310e4575cacd0e6d26a64d48aeb0e861c9458ccd2f0e812c5667e8b0798521dea575c9a915d61f2c3c08765026a290c118879b06420b4417987b695d726a457582d10e4e1ca41188325026a1c92576c13514a52bae4d887430e6a10cc564ca65153304d471b872e94cb1dc45d6876893ab0bcc38949b3875225423acc485092a0fe43ac49b199fa1c924d4c9b3135229943958743059e14dc54c843313621e5c3c6877f0cc62adc4cd8cd10956119c23889d493630b3c29b87290462224c19286350e822adc4d8899a95331e2c41187a50cc62adc4cd8a53136333442ce846708e226c2532c7430e6a10cc525ca49156e1cbc1798e37099a2a82524c82f175a1fca4eac59d110d272e377807a9363133444349a993660b9c16989b113521f2a4d8c9b113aa1e624d8c9b10e6a10cc4e589ff8f4e2eb43cf49d58f161e142198bad0f19272e503872e939333bc28c49b3856625ec3a142b385ce0b4c15987cb0f3226c63d98a070fe90ace15989a98f022fa43db42b393521e143bf82610cde0bcc4d082b304060c7a4d4c72f05e626765bb8728932f131421649859a82001a4bdcc290e8125465e685b506ae006c51e4943808a04740698921801a00d247cc08d05960a3c18d800d11f1245661488c90ef5244604080910192001c0de8c4c91f3011401a48e7836e15842a986470556367c06789a8910f175c3514863819a1c3a3acc62b07291d2613680a312f51c7e0df830b055d1c3e0a4890c8dcf0f9c057806f132e368a358c28f032a361a317c1b704ca142c0c28de28c5719cc64343678a1623e214dc00d00360e12123c0051d6d016e0138e090f95009e013864f0e7900fe47880d9012600f64b58951000d009e48880271d360d9c0db8aed096a3374055843719e1009e329872d007e00f474d80270c520d9c0db805b060a0ab415380ab11ce190c3af875b1d2227bc3ae405b86ce06dc01f803d00b602ac6698a370556192413783fd134a1ab437387fd100a1ffc3fb8d5b0ff1016e1b381b7007e00f474d80270c5218bc3af805b0eb627bc3ae85e10ac215542a8863f0c8e091c55d825504fe05e40f142478d92108c157405b807a009c3af875912421d244e58754807f194401f878d036e00f441780270eae3a6c314805b061e1fa44d8835f110e218c414405b804e19443ab803f0f1a3a6c14d8cd3105a029c4ce8029135100f632982471d362be4013874d007e1e0c48a87dd0ce21a0c315803d0f9e1b3c67f827d0612255c484802905ba0b7c3ce87670d62016c3ec46b18ca600fc3c18e9b15f218bc2ae871f03d61f4c0bc8dd084fb27c44c286c2807b091c3298e9b15f200fc3c189150fba009c3a6827d0fa21f5c01e86b105de1c3c3ec49158ce217842b086cb19b626f46f88ac918e6187a358c0270ca61d3457c862f0d611c3e33885030aba25143ce88530e1d00f63298e9b15f2009c3a6803f0f0609f43e8862f136600f43ee87d90d630ee43588b3f0fa51ac621983df12d21d9c09a8281196e28e213ec43906ba00bc2b18a6d16da0e241d183950976272201ec9b30fba140c2ae89450f3a08d401e87d107722e4201ec55d08720d7401786b119562db401e8394848f3a6c338803f0ca2337412386cf060a3a4448a8cff0ba60b7444b8333045e332412d80530f1a1e3c3ca80ab01b610e463c8788848f337474d862b15da02ac13e831706ce06dc51b82ab0c9209bc4d283fd0d5a1b9c3fc80070fee1ffc0118339157626a412388030f42166428b46e7836e3a6c18a830f062e))))) (q (q (q (ReplayFast.packedGroup 6 0xb946fc82e31c121e143c6866f05e6258a704cd8914c91dce29b803d0f6e2eb465387730f7d381e16687bd04da37e455887be900f201c488c73504f214dc01e89110ee6380655887368ee702ac3b98df901b237fe012896a900f201c6fdccfd0e69201e4038bff85a61dba403c03d04da37e45ff826d1bf209e45588807059e3b0a6fcc0ab1bbf036406b8051121936b62b28dac9b8322043c24ac98156370241cc8390e6a2b244ffce8713fd370646683df06c2109c205840d08a20dcc262811f01a927fe4b482e713fd36fe66582809acf023c1678e870f4934e65508321026a1dea662c2d10e5131f60388b4f91021cba57bce190f3d2a561678728922b0edc26b491187da329a435c2d10ec5218e3cb8a070fe520f64d081cd0f091dce055836114662a5421586490092011409e8dbf01aa0abc69c8034807b00f43a14749909a164e6ca87b282c304740b0831a8647370441f42b38cde1a9201ec03d0e7101f61a6886b1ace26f4673403d856600f4132807d0146032447c407d80fa1dcc400803d05660c8c3fd8749087e1fe41ed859300e202345ce876a8b2710fc3fc802f0956034c0978593170a1daa2c9c02f0b251d261328443012a0a3c0cb870f97121ffa191c77304ca0acc219843905521fe41b087f705de1d243b5846f17b60fcc1f88071067225d43ff407d807a0acc03e80a301922442082cbad0fcd01f601e82b30ee6218c03e843f005e0c8c41584ab02090c8e159802f087e1dcc43183630e1e12ac40c883d15ee0bcc66285930ee204d423782f30cde2edc352832309ae20b42e9822f076e07ac3108385032a065c6b0483d887e2064165877108de0b3455b882e8e1f00bc21f81048b270994046870f01a504162c9883d020a29945d688c90fcd20f604682e51bd2034c524813d15420bbc4a7459385960b3448a8cfe866f34bc3b74105903223243b8407d807a218c132827905661dcc05d844307da02541478179030a063c0ca819718fa20f46ef84a90956202c3d3800710521dc41f188e9026a037c48b899f066a0cdc2c9840f0e1a1194378807d020920f641587ad107a2eb44958b4e9bbf00f44318df898fb0b941658b8c90c70994159877308722474154836110c6129c6d1885d000e0244147486385de218a5a7c847059a1fba431c6a70cde218c4c9c2cd0e5d218e55087408e9309940468862807b00f439846e78046022c6f4899301a500f63738dff1c0e00f437382b30ee60d8463e84431bf212ac700882f011e2adc2668e3706421fa417787491bd20a944a7813d169d31f663e8dfb094e377a01ec03d1c0f02ac670403d8dce00f46ffc43f0e6900f6373803d1bfe38062558c7d0e6d37fe01e84ab094e1dcc1b082b30e6e37ee216891d0c9229cc431403d8dce00f463e8df988361cda63ec4330ede04d471b83210fce0bbc717403d8ee60d8437382b31bbe110c0478de905a600f413888e901c2253c17786a70cde31f43f4403d811e37a401e80d3025e04f471b894f0fd20bbc63e403d804600f26f4c0290292034a6efc433123a29cc431826d17721f9a6ebcc29108d2ca65588c29105d27b609e89ec8dcf2ca43734d7999ce001a662c56b198a12ac57b8bb71059253e4a782ac998b15ac35386a90cde3312373c3ed088602ac3b982b31af21b9c0388ddf04da375c17987b719fa1da26efc3ed0ee60acc6bc86e700e2110c05582a905de375e1b08bdb07e611bc3b28281064213344c74bdb87b218cc59a842c8dcf1dcc1598d7907da110c05583610dce1924138826f04da10b42538bdb08de001c3b4802305e63742373c2b307da110c05582a9055606bc177877306c21b9c00380231ba327140694d998f8a33f43bb4d7987da110c0558d7900fe3646045803c9af30fb422180ab06c2218c138826f000e008c069812f029204f402581b31d460ab25dcc66f17712f6e269812f169d218e05582ab10c61b9c0d78b4e85671d0c159873097372e6c62642b38e721c9c4d482b317b635e439b82b304ca02ac21982a910460bbc55b8aa1099a0c826bccd79082635f417182cd1b13290c11889fe9ab702546ad4d7d85ca0b345324d7985ca0b346bc82e508661dbc6adc2e3148608c43d24bdb9562356c1f682b304ca30a441780ab05520bbc655831f05c22f6a6adc2b315620b941668d5b1af31dc44ea87e89ab7099405582a905de0c8418f813504622f2a6a1c26d1c6a2e6c1544d238442375a159c2b30e7133fe3b78d2f10450ace3a18ce108661cd43a1897b05661cc2679c9a9100d33c61698c3285671ce43a182b319c326a439b49b195d61cd2403c7bf0ee233f440c42b38e4e10cc1598ca705a2201c09a8a530f4a26c43cd48078866201a66ec2f30e5d336e2e18be0994f201c38982f30f6e26c43f348078eca26c43b74773900e1dcc0db8c4d014621740db8c4d0192387264dc1b7189a028c488c26511f3217414747738e621ce43a1877311f2201c4888ca7193629946978a4899370b2464d8cb7956e11cc3924c9b8ef62bb43d846f399362adc61486f2993720bc558882292230b8c166883b93fe299409a8a5310731e345d687848ee723e4403826501560aa4177877310761c4c3be4773900e02ac62681bf1a8210e421988f9193624443b9881b196e30ac41c4cb784ca0aa416689430635326e13280ab0552) (ReplayFast.packedGroup 6 0x211a0b0c82b09fe0582403c265032e0a3c0488007035e284c2838de3057605da045c70f04ca022c28d885d03d51c3e04080a301b1146e4de8255014e243467c408b811620ac558881e8117159c5c4808a82c3099440c880b0672146c0bc81610ee228ac038828e82c3099404689d511f1022e4ca882880fb1ce43988105007a299403e808b02c226a4403416180fa022c082803d12c605840538a4b00521c3a525c161014e023c06e81490e1f012c6d78c3282c3023c06c80d71bd2008c4b5890c8117041401e80ab06e61bcc045891d06c200bc38781610eca34bc3e44161962a33fa03ec105007a01f40b08a4b18a10586082816111e326a43fd470f91e233ea0b0c801007a0dcc379808b06c200f40b0870e80fb29fc03e4ac98aba280449b4a7f807a0414532ca4b0e6e12ac01e810517d2292e0db80ab146e334c48e816f000d27fe40e87c319fa1dd2045c37300fe022a4c2c02f070f0d242b483868fdf2a9c1ab852c8a47023c53f407d80fa148a36ec56b0fdd148e39e89950e6d01f608286dd01562614017807d123a148c5c489fe8dbb04144c2802f00fa00f44ea808b1496023c24c894b0dba33dc2058b6b12be0d2c1a1804b0c920f8400381b31b5e2b741ca8de3044608ac0bc858b0b1a38ac4a54a4b8e6e12ac5d682d3190d26562558cd880fb041401e807d130a26541b1873b149300bc2b488cf07120e1c1a6800712d6028c06d805912192656017803d01560dcc48e81610eea148c3e18cfd1039148e05583df11e21ab20b0c02f0156036c4ca8161121e148c67388f11755265601780ab01b60aa4156864912d606cc21389eb19cd148e2b4802f0156036c13686771c5e2434487805919ce07ac1c580a10a4601943254985807a0d843798ce080fb041401e898500fa1cea045c0ab1b220dca03ec02f13aa15a44678007132a022c1b18cf700f92756051807f01b126565398372930b00f41b086f319e125a6282858a912b11bc26847ef879a0e22379c0ab1919041639c81050e61152e13280ab1bf2350451441058e4e2254082854b0102023404880950fde26144b486f2930b375c40f47ef859a1fbc4b48b2909562eb44ca87e692d302ac4c247ef8eee27543f7454b912a152c58c897b0e4a023c39a454b8a9625a444a8071169e317a2a5c969112a041401e8a49011e024c041873d0a9609b43b28007026a3a8c706454b811e26a42a58770949325a41698cf293ff366440f4969912a041401e841312d2023c049808307be25ac00389ff14921c4c3924a4985de0bcc70687ee93ff230c28587c50a961dda4b4c89500e225a46538d39194e22041738af692d3104c082803d12d21ef42a58bfe92d302ac082803d05a636644b48ac90ec925a6209803d0a961c9244ac8950e4d20e60d0818d1071203e2ad880e912b225401e896904ca37e44ff8a49149634bc5324a4b949209946148ab708ca292c208828f08160b8400d83e3171a2bfe0c6800694972f9417987e693ff0b9453282e31b1125a644a8a99112a1c944b48a4b112a25a462f803d13fe26c24b4c03d12d225ec39a83df196a2adc3a04969807a25a444a8ca715fe34e63db8bdf194b0b9c3cd4aff912a329c74388ed85ce1ca244ac03d11da09b46fc82cd15fe04d465284ab112a294c677c2c90f61329607d880695ff09b46fc89a912cb0b2c3b848ed820a259401e8b19135204d42a587c50f7e02ac56488ed0f792b2609a88c908de129c2138aff07b21eec1f88a39066a0ce43e38bcd0f85152e09a8cfd06420bbc39e87350e6e09b405582af119a0f7c2a588c292cb26a4392872b05a61cdc01e8e87107630a455b846512ca2b225ceccef0a352b2616787a490770b3c3d84105820a1ce241cc927000d0dce0558c8d1bf203646ff8360820b1cc41b98105007a20e40388095012620ec5648dbf17392b263f488810f7d20ee05583df12d63294154483986e6041429b803d10722b24525483986e604141f68537007a2b2441c82e505c620ea655c2310f3d20e641c8c5f973a1efa1b9c10506e600f462f8ce1011e09b405583df0552109c17784a71a71317e1b98105011e024c0418bab13521e343b8813514a60b443d34bab84da02ac1ef8e35000e05c4461491189fe2eaa471c3490aca0e02403c82f0ee734bc3b8437384da00f46fc8ce0820b1dcc40381051c0e0dcc3f3891105e602346554373807a02ac646837304ca023415482ef064204d45834105900e1dcc4718e0102092e765d687b691c7238c3c5891105ca356c3b7491198fa1ef2471c03d01563234038837304ca0b940408091189a0aa400381b905de0b8c18d812b084e0f644718b9d0ec1238e19081350ed22f7c3b143738a6e0d840558ca7011601fc003896b18fa0aa415587b7044e05c40b28bb7063614f409e84ff01b6238c3e183730a61201e403803d12c609b429b80ab191a38d41548d4306c206e4177830d0fb6271406d4807807a14dc403877312221e2c62f87bd1ab635f262fc78b1bf6359c3b74b298ee204d41718a530f4d244601e853715d6201e13680ab191a350c71a82a906c2001400181b9061a012c3ed82cd18bd1dce01e88071652244401e877304ca37e4703ce07020b041440c4e0798522922488c03d100e2444594c73504da37e4594496396521cd2403c03d100e381c01e877304ca)) (q (ReplayFast.packedGroup 6 0x292a167c2cf0ecd31460bf8c511739396639482cf0e49394e017893c99cf1cec6738734973b05fc5ce4ce78e82193428784cb0cc6347c55b8c8f08d21c4438a8bfd19ce221a728c92b102a1f2419c8e4f830233aa4b2c9650fd139261328a229c8f15dc1c64e4588ea0e3271fc3ed0ece38fc20a4e43846a1e52461c66313dd20ce41988c29bd7098c52e48c39bd6230a71ec42d1176118a0b1c99b156e0e8422681629c6b266c55b8cd11c470e8423d4e0d8b4a16543864e098b6e14b2703c6810c95380e34089dc8a7315dc2808538882b10542054c6b9cb6356220ace5b18d50f7622683dd082937b62828dec9c030d242b48937923e24dc6234dff8ad626f44aa4de3828a33e26ebc1b9055936fe0498eaa9b5f1b5c5f14d9986aa024c2084d918a06156451e852d06ce20aa5f4c441005e38bc5228be898af1594012834d18ad038e05380e29b13009c5664d7d8c8219fc34089dd0811359e3bb8116803f024c00f41f783ee17442c582290389356e01780231b0d336e3938b830e6d32d604881a1051d201e165872485931c8c164864d14961c9c5c1864d15d50b265e582c9100e1c94170899c900f09941798769011a0b8414788070f3d0b2616482cb18421d8a5fec64d17112f2e5e586630e812f2e45187408c5f20bc055875e8a1f18bc5de850f0e5519b609888b917fa0c92287c66d0a1e32d466d88531795336e17982e50ed1143e166866c82eb161c0ba850e996b18bc41ac131018119b62fb864d0dd518be326862f0bee19b465a462f8c5e19b4149462f8c5e17dc33686eb063e08d43ce883500f218bc43b872c928b15744a2462f8bee19b43178cb590a61bac64dc72910d70b9c3924859836e18fc32189fb10fd1dfe169886a8c5f1c8c3bf85f7196a19b418f862f0f5b01e45a7462f846a17dc375862f05c61caa317c69f063a1e7c3cd8bb704ca1eb46e7862f10b2326a3bfc5f7196a19b418f85f70dd617dc11b82350f0a1dfc1718b011c0529b62b18a6c97b7062c66d466b8cc619aa4a1c127128518b63168bda89a3195426846ad87be1ab2456c55d115904ee0e4813a852b009c14a424784de091a536c43914d9038613880e0908b140c4224c81887e320236ec02d0db9352e32d8b88989710c46254d438aba3a3a69cc26f1c1933fe2ac8e6897df05545f74a118a0e284238fc26d0e3d2f262888bc899e70fb47224777875a1dda678c2211c4525162818944996b1bac336831f046a3312375c7410e7e1bac65a8bbd0cdb0bd439682ef05e619b2677c71519cf2b342564cb5996a1baa670c18f0e5132d61798c2b1ade32d43db876905c21e7a66ccacd0f7d32d63958d6f18bf0b2439446eb8cc61a9462f86868cdb1c8c5758e2f0e5d19ae335866d0c661baa653c73f19273af43934c8f88ea16843424c8d8b8621bc4a24c878e0a14ba641c57b0a1d31de12f8a8698e7124c7104c5f8bf60c7a628c3ef050d038605680e100dd30ce2b589bd1a96012a5ffc197162923be220802f11de0364055836297d30d8c4774b158dae2c525f2c9bd113e02a406d4bcf805203725d6c23518ed2eae06d81b3113d2e3636b85670b6a21bc2964b8384ca10dc0558df9123a28a2477c56b11dd2ca621b8b20962b16d443789408d43005c003453f88361a8429f4af79426001a558cab10fe60b8c3cf4ab1859a33ba4bcc18d12f1292e525873894ff00541ab4a4b8d3e0c745254a698b72189a532c3e7015e109a48ac9150c451bae3758a6894972f644d94a2b8aca18824d9c03d0e4526560bf817b0719258e5f189b317991a9e282852e895319b425486a6928f0d2441c89e0807b00f43a14937812623f2480c647051d23e62ea8c9283cb060c0d881e48fdf09ac040828e89372f8c2da849b0fdd23c6553835690a31414723484787c2320a422c55d0a611ac604a816107c60a3c0cb86b0906f121446d483585c61ed2419c50b04e6230a415c01b000d207e24289dc903702a4215481185ca3292406c5ab1705201e1188bce9003156c2818946807b00f439847fd80f221da01ec5f9007a1cb23bbc01506b11c3e2a9854f02ca30ea379c267118517e617a82928a970bd417987cc8647361c00d840c820b374c421408b959a20c201ec03d0e8501f613285f90e1e058201ec08b0ffa041403e803d0646152c628432381161ff4082803d10020c8c0178361132a1bcc3fd4323807a041403e870f01161ff419188f08bf300bc0118095051e06140cb851b9962361a1b9c13508de28e2045c105011600a403e8265007a0dcc04080a3121a035a1b9c105011601f40118265000e247406388f8811701f41328105007a1c3c0b0808b06e6158c42e893686e709940db82a70e1e2b242a5816106e6206c406882710ba20cc0f0890f01ba01c447d437384ca06dc2a582a70e1e2b240b08c731032202c42e882903c2243c06e8071011a28ac3b84161812a0a3c6e788508117022c01e810500fa1c3c191836314920dcc0b08833106e2d5c41a41618e6e12ac0b084ab0a3630c45ab88208a3720fc268c5d50a7618c45d94373949209942b5851b120206540f5432381560dcc48e8c8e82c3207c42285f911921dda045c361007a1bcc045881b159a209a045c03d020a0d84379807d0e1e022c403832302c212ac4ca881f102221141dc84d108de11b43bbc77705ca) (q (ReplayFast.packedGroup 6 0x1f144ac476390c2256c18687688e2f126c38b87f105e21f7238bc86b09360bbc3b18716938b2c9c311499d8cf219ec1ca895b061a1d9a38bc6d10cc21f3443088a30ed2256c3f48717094e25624adc6d1096a25661e1849111f71b1c27b85e510bd23c642f849110f521ae43588ef83a21d0a435c2ef0ec221ac46cc66918361a22435c0c1026221ac334873f119f1a1c2ce8c1c913f0994437ca450e7921ae368896f0d8217846f08aea907704ec3c247c5894e2fc23b1c2f10e591d8624d872e847326f411c46f988ba236233ec67d0e851bae23a86ea8def161462d46eb8b4a1a322bbc6d10d810c3645186331ac90b3e23a8e2c83a30c345df864d0df20c84097831f0dee0b3c375850f07da02ec3318ab713362a84352846508d211d42c684a70ba615dc09d86fb12561cec393864d149608bc0e88567032e187c310852f147a13b43228361084a2baa37cccdd0def2efc24dc835100d0c363a082cf8c9a292c28782cf061a126c41a8c130deb1fc43b487b705ce06ac3cf817903022c543f6449b906a2faa186c2cd177d0b3e3268a4b07da0b3c24d820105c620d41868b4905ce1da224dc6830176126c37a87610f0a124c17989c50f811bd634186f505e62f7c1908c730ec51bd634187690f3e124c7108a52893704c457d832519561e12167c8351cd108e6016805c835b06b40bb41d1879228aa09cc3ad14fd038e287873f01c604e417182cf133a074209cc13904721eb439542cf99ba08e6730803b01c604e433b8daf08ca0b34548872a841b31ec29741d18a1e1cfc0e8813901f6038c01d8e61063a083439386d717fe159c64682e8841b19dc6d78465091e0b341068a910f0108362da86d710de08e20e8c13901c61c8c287803b1cc21cfc22080fb063a16d436b83c90aca21bc30e86270a5e14b410f820d066a07441748bff051a096444f8b3283a305e436b84410cee0b3434e846515d220343c087bf005e2f9209cc0e3193604e40718231059e2f7c3b482cd03a205ec73342cf827208c407182d319ba0c7a09cc0e30a1e00ec7308139059e1cfc18f822f0076398432685b50dae1c942498daf0cc21a942e987270ace187a167c69f05de0bcc17a849b0fba0b3c2a5449b89361de416987f0893716d436b886f059e1e143b48b8d0ace2a9c24d83570c8619cc1e18a4518fd0b3e36b85b510de19dc1698be30ec2123c11ccb8d0ace23c209cc0e30e46143c01d8e61088208e418f8293045e0b3c09c87790f2a15a401788cf13aa35e211cc2f305ea0b3c09c82390fe10b3e3ee895b0ecd08e609c82d30ef104e64ad87c50ec1038e3a08c2b0472038c37c8ab681c70bd411c81390c9a1bac391803b1cc22adc232846908ea266c37a80e3059e152a071c58d0c9a198c17982ef0a1e1444071879f0fd20e3421b85770d46129c5328b2113ce28f41b040e38c9a198c287851104da1cdc05582af01c634ec37b8b2881c709b405582af086e163428886f714ca2c8421380e306c20f946ed87631bba06f4003835307291bde2538e470d45038e0a680ab086e038c59084f306c20f3c38f804a847308e461087268273193437587231cc204e437b46f988ea11a4331864d0a1e00ec28886a51c8e266a37bc64d156e11945508321094e04bc37c4139985604e22bacb130e5104e617981390e46398401d864d0dd6159422086630a1e144455b846908ea266c37a86f70a9615d43f446f785ea1104331850f0e6e1bdc167c2cf0f391bde32685110aeb02ac1c6858d0aea15dc35184a7084e2df41a28dda8deb1934566413993362adc2348c2b047239842658e0d0e4e1bdc09c8a5284731d0441d86f503923984265850f185608e241dc7410dea39842658c2b156e11a423a832119a20bf23e2c5670882315c0178de3119e26f400381e901462eaa37ac72305e60bd4177864d0e5a1cbc1368e2f148a1cdc29f873c8d5715ac729403b80761cd2186cca50ec90b463e2835d0f7d00ee01d82d1052500ee396873b0e4600ec1688e6117d21bd441d86ab10d6143c477830d12b123be0c0828700e21c9c3998a2711dd21ae19c886b19d6060439446ab8a1e01e440686ab03020c34399483b9d6a05fc406883b11f525663b682e70f4523ee5bb850f061a39bc3f2483b86722e72406c079050d1bd637a880d0e561934172876117062baa406c6f50e561b5c18f8321045e04bc406873312b20f2424089d90ad61c9a406c80d19b51bd637a872a901b0ce447d810115d11bd65bb86a985c61ca2186c3c908821b5c18f8321045e04bc4ac84f90902129c35485d3101a188a164c56b0c4900ee39d8bcb05a23984265803b05920c3437a8740861b3ad462887f280772f2c39182d11cc2132c164883b0dea1dec18f822f0f2e053413c864d0dd6339c185830d00960f3c0148ae7007600e43d889050ad63942673ce2f1b1220ba37ac50f125608e618f832104721bd409c483b96ee314441d877a98a3314455b42c985921caa4c9cc2b0f910b4639a82f50e5a0bcc397873b1cc20bcc67387231326398c1688e6892b71b5c4ad4e6985a61c925f4c50f0e7d0b46136850f05de39a403c873f17d20a1c16886e89cd30bcc4c9872a9cc7398c7338e6903021dfa734ce6919d539be5ce8e6986720b4c3b64e6785a61d92731c72b00f21ccc355c3390d55339e6738e618c9a) (ReplayFast.packedGroup 6 0x1cf22b8c5370ae1333e2d4861c997f094c2b38626820304040604cab833a14146714ca5894e2a82646c669186d31ee11585f498e700bc05586c51226225a633c22f039d100e201840701b9316e2368c598b2e1a3248dc1871235033644b80cd1225261621f89848d8b10e43624c57879a011c2b586251aa213da0d4c213002606a2628c2530da62d644f888971bea234261fc0231ad1209e0d7882695571b6412985b50ace187c0518913112e2d6419985f51556115c1c88bef09ee020c1064c1b87be10cc2054937869210fc49b4c138fae294a606c6cb12652ffe2b2898091eb09ac47a46858cce119c3424bf98b3a2dca46bc66f11ad21865af886097e3244c44b80d297d3168c65d4ad581022b525f2ca5f11692f5e2c68e2a9737099400280a317360aa25e5c6e7000d038e03580e28faf16742c786870d1a181433384cf0fad2efe3828be0975705f44ea4ba38e0a14ca5c6c17b0b3a341250fc02f0ac6079a227c687074211ec289844f0c791bae2818a1e807f00bc21980ab007d0eb666886eb18721c1a092c45d0249005600a83ad06b52e0e01382610cde18f2010c199004129162b08af3148910a61f380a508512df62398ad696eb0d540d089010a652da669e8d3e8b0319e42c086c096cf031402f8c5896ab1c2413f4b498cf230fa483ce010ad2276c4834b39804e19443df41a5834a059443f4b33869214cc0bc8286965708d430247198cde1c62594c4770d092c56334863c85970b2c3b54b138cfe380a571c6650b221a12553c47716a929fe1e686248bf70bcc0b1c6630c9a2a84352831f133617ec0b145398d0e1a241d08539071929a65ad8384949709844484a2f90f2001a515cd770a6525d61328974944f0aec11181f89433159c53449d58b4627d24cecdcb01b12646147825d180d26363ff87a102fa1e1a4b8c1b5131925be6a4811692cb08c4721495b84ca37324acc6890d1a19a4667493f916e278249cc11b016924c648b87ec91f7065c2b381ea91e305940b482a6807b055c44b803c91df099415348cf84c60bc452e48a395f2301a43ec5b70c4d21ee0fd892e8d4f16c4353487984e22ce242fc9dd1c11209e0c381e28fd71c1c3338cbe8faf0e6423d47a98b46364a3cec1310e49074619c899080d7074403587428f1f116c264477f861e1cba381c65115d51bd63278b888dd318d460346b980ea34d227bc3cd143101ae03581310d71057e2d58b6680d701ac0af86cd0e05057e392815f09ee01ac1698b4910be1faa0afc4f700d61ba437a807702be0a0418f8261046a1dfc3b446f58dd213dc03b806b14c211940d58b4912661da43bf818116e91ba627b806b05a60b9c3748b4902be214c3cf46e980d60b9c169849309ee09e40e881ab16921fc437a8c670dd11d8e0c08a308e13097c13087cc8d73057c19044f789ee1caa2bbc8db126216ac41f4501823a0c6227bcbeb00d50fde19c8d19127e0fda170c02d070901ae0358bbe810b30e431884ff0a021a24722868680d71ae43a0872500d62fe40af82e1010a2ddc3d3408582be287442f80850e12303436884b50f52228c361408582be2dda035cbf905c201ac394815f10a61cfa035c7630cd201ac42f873880d71b4403583170fae2aec25a86bd079e1e344de88a90c4501ae368826501761e3c3c684f7148a15dc36182a90bba12e405a806b010a192c0cb88788f1f1b4446747638596217c3f589650da212d43eb87630d851d862db85650c391ae63a0872517f20b2c38182e10ec21cdc36886b88ec3057c3b0879d10a61f7235cc4b510f61e3c330867b0cf21ae41ca88a9104d1e3e43d84b5063a1e3a43dc96f0ec2267242fc15f10f91ea618a8abb10be23c443d84831cfe1ea23ebc3151576217c43d846509061ea433086888f1f1afc11585dd0632217c091878f0fae0e52467c96f1a8e256c73f48278f1e0f0c48786228faf0f946c6429784c60a5a3e2c2350e7d1ea635f85dd072a1e3e2488bd68ec30a4c0afc15f11dd1c5e49c85c11291057e0af8027159a074438b8a4702be01dc17780c102621c0c4b887710502098416987e889370bc43ef415f97f20bbc18e871702be1efc24d882d05ca1dc4098832505c6357a24dc1d1148e1b2c36186c1094e1774172877109362324413449b8d96351c1ca85bb091e24ca0afc7170ec21cac17781d1148e25c4178815f0f8a0bbc24d88fb17a21c9a24dc1d1148e25c43eb82e50ece01d4517415f85de0744523897102be0b945d1415f85de0bc446788fb03a2291c4b882b109360fb418e80bb05ca057c3e0846505c61a6436184a709a61e3c52987a891f709941548a13015e001c0ca828f11b301c405e48cf83a2291c4b887dd0fae1b2c09b86c31ac621ae25384d28f8b04dc39c47618e5e1cac166871789361d02381cbd90e711ade3df82cd0fd1126e5de872b11de126c4358661061a233a24dc49b11b21d8224dc7170e7e21ac17786790cf6126c1ca87c511461adc61387248d6f0f0c27b86d10cc20fb405d849112b2129c35b8bf10f1a04ec09786870b1a188c117832489ef190c33c867b0cc20fb418e80bb1b061a2434384650b1a275427b83c3072913de36886c711f613dc2788b2b02ba1c0c223856b16d1275625c86b7137a2b8a451c6790cf60e54186895b0e491f16368866110c21d8c3f488a30ed2)))) (q (q (ReplayFast.packedGroup 6 0x12d435f4e9789e213ec08f815b1d27012c4d685e30c49390e220815909f514fe32a853e8cbf195420d44178cbe105a6dfc31d162d26a62cc8d1c90bf0e3c42f4985887e261232bc65713511d8e2cc87628473011411c4a9d8ad62a726bbc4391c85315e0aa8d768e33196438c48d78cb2235a3b0c3bf0ec126be21d89ae96071b4c62b403d808e00f24d9c56716051ce621f8dbe8dbf1b644d944cb89961b7a371c4cb0dc5110e2658442888b132c222449f8996127a24ec4cb0939112626584488dcb132c37243d389960f4a1ebc4cb07ad0f4626583d0898b132c26244c38996130a263c4cb098d13e627c873889e713cc39c44f589ea1ce2278c4f10e7113ee27d873882af055c39c415b82b61ce20a0c1410e7105160a28738828f051c39c44af895e1ce2241c4830e711206240873889d713ac39c447f88fe1ce20acc1590e71138e2718738885f10bc39c4437886e1ce221ac4350e711106220873889c3138439c44e789ce1ce2277c4ef0e710f161e28738879f0f3c39c44e589ca1ce2276c4ed0e710f2e1e5873887930f2439c44df89be1ce226dc4db0e7112de25b8738897312e439c44b389661ce2258c4b10e7112d625a873889bb137439c43c387861ce2244c4890e7112462488738891f123c39c43bd877a1ce2368c6d10e7112362468738829b053439c415182a21ce2249c4930e71136626c8738887b10f439c448b89161ce236bc6d70e711b3636687388dab1b5439c415382a61ce236dc6db0e7110ee21d8738939f176c4e749c982fe27224d9c6cb0dae26ca748c5af1301272634e858d13913a3e2e08bb09d070d742a94a9d84a62a726aecd5d104126ce398873917b2009c4d94e81869210fc47e4e7f800a000c04e4e7d8b2e05fc68d40cb912e06cc065891296a32d4442d4c9786ba325a73bc0a312c139d62b58d4c9c3709c470d4e7383860a9a672c185036215846724e7184d206141474c13846601ac6094e6f837a05da733c56914192c561318b14979f05545e74947887e251a731c21b1d151ac621986b09cc309945f78e0188ae0aa2622c563005e3112552c643055129160db8253154a115c5224c4982960cca4c2c3491c0226140c3819906c6001c1ef80830819311e624804a87f70d2462383fb081d394e281864a9ca3029c5b44def88ee37ba722c93f0112251a721c35d085138b632285329c4316d451e4cb584ca32d2706c4331bf138262f086be925b10c44964e038ce614242ed858a9beb158436c82530b56176c30f4de38052036a200c69906650fe632483f90802376c06e8de18052377622b8adc9bb7192444b815506022b72483c43f120d37360d78a131a220c0422b8955112e013402a8ae69b97225c06d4a978db22a5a6dec50b04de192a6d7c07113c500fe01f83611a152d465a88a4498a30c146284da78b5e24ca648c23319210cb61968d0f121118de31c828502f218da6c8c5d5004e1c6250fc1b7143d36361db8bf890cf219c1534d89812a306a6bcc65b159906b613981f5035935de1288ae68b9308042e44d7187be192a6b4c46d0d193596239868c9ac705f45184d5f92d602ac69e4d51836215526a3c431084928ce11985fe932f28cc0558437132d0b862b583cd05c132262ea8c889a8b15840db855298f701cc43b4c578bca0c1c36345378a6e31ea5cdc53718ad2aae29b8aaa972b14dc5ca49718a6e2e6a0bac53702e91cf64b8873c834b069439e46eb8dd61cf250fca1f0e792916522873c927f24fc39e4d439d061cf25d4c5371751057e0af873c8e2f1c5c39e483390661cf24e6c9cd0e7907de29b81f69a83364439e4d3f9b4e1cf242cc8590e79320e29b8c829a7335c439e4d359b7a1cf24a2c9450e79251e4a3873c908b211439e41e583ca1cf24b1c9630e79239e473873c8eb31d6439e4ac995921cf2387c70f0e792006400873c92a3254439e4c4b98961cf238fc71f0e7934ce6a0873c8c5718ac39e4cc999921cf2123c2470e79349e29b8de09183230439e43fd87fa1cf2579caf30e792cbe597873c8ea314dc3a84cd399a61cf24a4c9490e792a3e547873c9a47350c39e436786ce1cf2536ca6d0e7914d629a873c988b311439e48ad915a1cf243fc87f0e79203e407873c9a3334e439e4d058a6e348a67fccff0e7933ae699873c99cf377439e497d92fa1cf24d2c9a50e79338e693873c99b7351439e4885910a1cf263fc53718fd2d365a6873c947b28f439e4bcd979a1cf255acab50e79313e627873c97632ec439e4c05980a1cf260ccc190e79305e60b873c97232e4439e49bf937e1cf24f0c9e10e7927e64fc873c925b24b439e41bb83761cf20dfc1bf0e7906d60da873c8a9b153439e45458a8a1cf20d8c1b10e7906f60de873c86bb0d7439e45e38bc61cf22a1c5430e7917ae2f5873c8bcf179c39e45db8bb61cf22a3c5470e79142e285873c836f06dc39e45418a821cf22b0c5610e7915762ae873c8ac7158c39e456f8a6e15ba2adc55b0e79157e2af873c911f14dc44741c58a6e07120e1c537038517be29b85ee838f14dc0e345578aae1cf22aac5550e7915462a8873c8aa7154c39e454f8a9e1cf22f6c5370bd917862f0873c8be714dc2f945498a921cf2284c5090e79140e281873c86c714dc1b145f58a6e17d22b6c5370ad90d8629b836090b7216c39e45598ab2) (ReplayFast.packedGroup 6 0x10f424588a69df3159c3bc4b1f88822c7a0b1c2f502c531061e4861c8597310416082ca988331043f14ef7847e225a6a8c5030aba276c6a880069deb12ac329841a9ccf06647334ef38a0614ba3cac55d0ab21e52778c2c70f713bbe16682d90fc53bb6017843f01b93bae36c8a029dd3169c0ac8332998f0cd419c8825087a12346634225836e36d2027c26b04490136027804d07093b9e44b80dc9dcb10cc4db4db18ad2247a635c001000a0224635840f08760d62537c45714de36c2277c5a709dd3b8e2d1868c9cc3086c0e34de98ad60f241c5403d8d8a02ac01e890c83cf065c0018023187e32d40f38241038d038604080a31cc101fe051807f1bd203840254cf789161a72564c8ad01462b220a8c151009527a6281855d032e14c40078019187e237c06e8cf7043627a21d1c52d0746187259ac6630d122a2c23283cf166a3812770c4b11c113b7e0a384b709f124ee132893a969308745a449d98ad6094c4ec4edd89ea0e9427c48c7894e231c25a4edb891e1a7232fc4ab0cbd3b6617988529daf178c2f0831a831f063c0db85610492078a76ac4b50849146628c84fd18d93b4e1ae8848954319345504ed1828e056c0254ecf8b2e282a501c28317c5237e28181970aba237c5014ecd87920e22765c3cf09f13b1e02383d289df0f3c2778af49d3715ac74d4e478742391a762c481091e0e52673c5030bb637b44dd85a90cfe162c673874502ce20aa756c441015627e41ae842b037e3ab2728c0451ca13a4e055815901b6357c0158457144537de04a80d69677025419180dd167629da6eec45d098935762d3815b028e3a4a3c9cded0f25351e1f0847f10a934ee1a48e6d13762dc2667c6690fe931b6132864a976f176c6674ba193161e125c9c3df1a8d0cf637f833c96e3122451fc47f072928be258839491ff028c6264283850623fc39849df808e17d431148b182ca070a3c7c2ef05ee0a9c3da476b878613ea3a2c001000a068a141c2d905061caa171cd35036e28dc1af428385be0b8c0bc82830cee1a3e13f826111620a1a1a2c1b711810b9e0cb872685c70b8c39586750ce60e5431f85c10a660cd4141867705ce0a0431d826107ea1f9a173c2e7050619dc1a2826105be22c21a2c63f0b8214cc1d18a3f05ce0a0c5238677068a0b7c458874518ae277c1a9c6431bb90d163b5863f0b8214cc1a983450a5e0b9c1418a470ce219d433986770d1e0b7c3c787459a621d123c7c8b107461934321878f007a0ca4197889713161d9c62782a70ae208a4311478f916201c41d483a30f1e277e4c587678ece01e43e9478f8c8618fc4ef80a70156028c3c780071c0a110c06e8a2f006a05dc02381fc945f06f41518571144326b419949df8c82190c15482ab01ae0c0c69d89970f1e110c70248b18fce01e43b447458ede2a1c3a247a180922dc23b5c2dd05cf0a0c1718677116223fc3c387b90ff21f8c1308a070f420a0403c82e70ed523fe1418a4711d7038c39a48b191d618fc4a08a470cea19cc33b8661072a200c2e085330dd60d4c4588b8b05de32245098a2f0ff523ae31f89410506291c33a86730cee038c1ca87e7104217045db86ea85c7190c171828e91631f8c40187cf05ee2e2a408c7e313161f3a38cc07501850b8e38c863f0506291c33b82e305b220443f3878b0ff225046ae8b9290230b6434787190c7e25742e0853300320ea413c8283148e19dc330868301c61e1c3f189410dd6200c5c582ef05ee1f3c5098ba11bed1c6652382830cee0b8c16c87190fce1fe45ef87a48e330b64348c0e30e610a0e33a86730c7e277463682830ce619d44ee86411162257424a840f10221c6434887809023063446547198ce619d44ee864112ba125420780710e32149c0bc8a470cee1984347828d0c9a23ac39882870f6e0bcc5ef8a1d06421a9418f88110f8e174c11787650c4604d41e148eb8ce619d44ee864112ba1254207828d13be22c41418a470cee190c34882df05ba3b1c3db81a302ca39fc21980c90f7e0aac25588d70f6922c633a86730c82005c1ca8495081d1c66339867513ba3b12141c6730cea277431f82831d95027607d809c850719cc33a89dd0c7e0a0c45885328507159c2ae8199030e075c0cb828311fe23aa141c67310ea19cc33a89dd148e19dc3208643081e0a0c3db87c7000e175402f82ab0e321ed2141c17900e219dc3218a2101f6027402f82ab0e120a0a475c6730cea277432088eb081d2886339867513ba18fc6368a210ce619d44ee864110ea103c04780710cee05e41418261017e1d3a510c6730cea27743208875081e01c433b863f12ba1da42e08261144214ca765c8db0a593b1e2458ec7087a277a348c6770e5e0984339867513ba190431f888104fe01c40bc840f0d2214ca763c6730cea2774320863f0916103c1ca8e7f0b8214cc00b82dd03453b1631f88b10a5939561e5838288c3116472a445f88be11843254ec380d61c8a60fcc63183d3b062368ad69d7b11b44ac4eb9886e2c8275bc3cb02b613e2759c43508493ac6132855d032e21bc0db832703c53abe0cb87ee9d5b10e425b804b0fb60f2c1c44eab82b2035a754c9ad13b13a9e228845908113a961e1848909e13a7e1e789569c8b10ec72249818ab6140c4c04d4786ba351a02cc4f500b213c2611c4b518453a6e1e486269d33)) (q (ReplayFast.packedGroup 6 0x13460558de314dd10060388c0b0daa1b3c35a80a3105e001c535809310310fe619b805a850b016c14283378c9e3092142c69f050a00e419681b30662225c0d780e100b60cdc06d8cf9014602ac02583631016001c36e8a49012600641c181a907950cde017802914de202a142c039065a06cc44b80e1050a378406d428580b60d943278039065a06cc1988071112e06bc05d80a3014e02ac06389090096001c53981eb01260064008877110322d7430c856d105a2a9c2ea82850a761a5c27e85328663225c5e789c701ad0cb6070832d1bc2078213ec82d10622e5c3f4408b8dce29c201cc05b019a0384198832b1446022c017843f088235341bf8e750ad207840d781a911a2302c3678ae70146032401c833704fa20b44148c5b105d00e601c800684fb0cdc147827c866f208440e876f10460a7e2cb8d6484fb09f43bd877918b61dd213ec46f158a1f1c3e18c590f9106a618e84cb05b20b7c0d48bc11062209411fcac50ef906a60d4882d194620a20d4c4ab09a22084067c779158a1f1a045c0e10656288c19880cf07da110c36a8ee90db6288c02d864f04fa022c4cd8ab708ee06a4416859d1b1d06a66bc805a819f03841958a230662016c06680bb035208fc05180a7019e07840f581b3035e0acc2b6804b16b21b6430c8ae7000e00e4142829f1a96197c421429f8ee620c211fc32b01c20aa20d4c32b066203840d481eb00522b720d4c0e106560aa411f856701c20cac5118331019a016c05180a7019e03240f0891b03660a7c410844310321b546c081a910490a7e21e829f080614cc15084010c7e141426585ef0d910a8622884c2853f3c4c00342858c9e3094317423f8ace03841958a230662016c2c686970a3e08fc05380cf019207840d98ba9050a10f4265829f0c82218214fc64b0d920f842614285904620646c08686847f288c60584cb087a209441188211032198c0d4c53f1715038602d86470c8609c4136826f16a606a40f081eb019606cc150829d0666036c0698e4101c215a42b385330b1a2ea434b823f066e1a1c3348cfb0fcd08fe34b858d047e10dc36a807104fa266c5538a730ef909f6425884f191220ba11fc69700e2132c36484a714d6212c40a8a73077222543bd40e180b60acc132826d04de08fc038825d01c229ac13e856b0db221043e4881514e628b43bd427d80b615b426582dd05be0a7c13e87c719461f0a13ec05b050a069465181810f5d06960d2877481c3099402d826d04de08fc3a8827104fa0cdc16e86d90ada0a7c21f882101c2207219bccfb10450ace77484410ad909f6539800701260cdc412423f80b61b4c36a86cf0ada31cc21f823f0fce29cc3b78a8d104508fe0388a6b14e620bc3e48ac50ef506a65a9826f04da09c413286430c8e016c4848d1102860c0c05381db19f2034c0d48e410a6229cc63780a100321cac11f8909048a094c117873f0566207413e86d50d9e3af442042b39b2a1e94159827d84fa1b0c36083630972174c534844285671b543678c5b0f6106a6484814316a6029c06980711a22076c122825304ca191c02d896b003214c414f865503510a7e42687cb0b26210a0d4c2650e56094c12e831d035223cc41f8181050906a6070873a834b31cc2208ac5105103865ab805b836e332402d81e1004600a44b58c4e80b7332402d802903be2bcc627405b80b6038442e405b8e7a011c564817919922d440db81a910de27ec1778305053e060c28581a50ba617c42bc858305660fe402d42258f8626643f6405b80b62b246648b51044a3c5c56585cb1186333c4f745cb8c7a213a1fcc86f0c560fe46dc42b3844a311478b805b0566172c31ec6a5141219bc680429f836e06a44fd886f060a016c15580a305de1cf40aa8047159205e46648b51044a31144158007002e004c0c88b5d01ba0edc14f85d30be20e441e8843d0e7e17f431e82b390860acc3f6463d80b6172c2cc86a50cde1e7a2e5c817104a2dfc3d9429f82aa03745648cc916a206dc622885910fe13f4284829f0b960f4421e84ed09ce1a7402d8ac9044a02ec78b83c510821fb464687aa878b3994427862f10461f243f9866f07b6098431e429f8c8a0e941e2840f088506a639e815504e209bc0d480ab0ec506a613782710e7a05540d4829f0ec71a8406941a984e209bc415873d02aa2b246648b51188a334c4f881a915ce3c6406484ed08860f441d289d28e7b2b246648b51044a311462784570c8e1924132827104de334c41580a70156012c39e8c491a5a3c5c41581790d42037400381911e36132c176843d15961d8c3d187e5191a20523b1c763198e37f44274acb90821fb43d58acb10c91d8e46187c90f621d8c4114f1b8db610044e984429e331a8406e4f1799922d4439f4d2d81562b246228159029634b2624ccd301562b246648c45066631240ac8d2d818a03342068f171a5a1df278bc73518621efc3b8880b145a20a278ac1e1019600a457a4ed5885e0f7c76a43fb8ad20fea789c19906aa28aa20accb108293c460ab814500953c3e03583ed148e0a0c01d4f0d87da038a174c20105d13c2e1e5804a9577042c0ae49738d7e1b0c55d897304561402784c157079613e2783c3cb09f52f5e5eb869c9e0b142c0d88e829e07097c52e4f018992381277fc43b1dfb0f2427d4a4d871e0f0c5268e049df7) (q (ReplayFast.packedGroup 6 0x13603e83ed0072074c03280ab054606bc051882b0366029c025805b06c6033c06488970666075c16282df03aa1b542218385009a0f040ec83930cf617bc36481250542045a0ecc0f9093a045a0eac3330072132c27680070027004c5ae40cf9dd20b8422140cb860a1d0a032c1d505f20c14181845705de06cc44b80db00722fc400b81d3035e01f41f6805b06560a340ec87cb000e29cc3db80650eca19bc5c587c701962e6c1b084430f76368c4cb8a8b08b611440678be30f91084e762869c83b3075417c8bf100e201f401c817903b2084c16e89990fe5084e5f88039051a01f41f681af03aa29cc47082f9060a0bbc00b807103a6075c02d8179120a0bb4555821306a726643fa42138c9e084c47c87f0842719bc5c5873e83b300e414682f9035e1a0c6df8a7305d907565f882a90072005c0d788b282cb2c1c3be411188de2adc562882e80fb01f40888734819710dc065411182ca242c44b803900b600fc08881d91056084c0ca8199002e004c0c88bf103aa029c484804b03d22d7415189f106a631441e8838f07220e9426185ef1a261b221a9c3370f7e20c441487a71256365441786d91059059601c81651a222552128c3031a1d084e088800683b3016c01f83630222242c44b843f136a33e4003890912a901f602d803903b231cc2b5856906c6084c128843f1a1a0d4c1c183b706f610040038bcf00e201f401c817900b6060c50982ef05f213cc28f85930b3214fc3d94593807205e43e389990fe114fe32785d50c79147e421883f172e1fb2279c99f108625fc41f440188ae2bda1bdc30515ed0d4e686843f0ad215ac639803903ae077419a882b12d60dec1a18167030610041a9830514250d4e6868c7300b600e40bc84f302aa225c1a98457122608b42e985ed0726318448b884310521fb427ec66f187913ce21f807d00b600e40bc8eed00e2023c0218c5708ae0a142658403858e100a268cd950f4d100e48b893113321f0a200c05b02b2075467c8403011e13ec27980430daa132462b839308ae012c2f6822c84a307642b585691042094440e43f9899213ca128c03902f2016c4cf8d530b32208c16e87a484270d8c0ca801b002e06441098821103a1ef46ca87a4842710fc39c81d5179e0e0c1d283d683b300e40eb81dd00b6076410982510332005c009856d17e2314405588251032197c0ac8ee901ba115c2778ae684a300e40eb81dd00b6001c0b48183030e27ec3d2881d0ada206462888250cbe24ac0ac8ee90b4e208c22b82df079e134462b421380b609c40518a3712260ab46058819112e0bbc17c882501b61f9c32f866f01962e2c41041d9822207641098251000d0cb61828c51153e0ccc261815884a3016c01c81870ada31443a1421383b2016c1b08d0b0e6e0444109843d03aa023c1288006854b056477485a71d96115a128c1590072077402d8183030e15b477485a708ae0f3c59884fa8427197c02d41d980b60d846858733007206540cc80170ada31440ea81d90f7e197c3e541d980b600e40cc856d18a217dc0c8801703b2210c3d982510426376c066832284a32f0c3d4884e842700e400981dd0666115c1b58b5c83b3016c1b08d0b0cbe1cda0eac159087a0372088c0a301062fc2070c9131b95032e22b82510072244c44b808b01a6005c2d384ef15ce084c08884d0811700e40ea802908ae0ab201cc03901c2016c327832d0196022c6398a2310260bbc47c408b865a016c327803901160a9407081d881970cb402d864f0072022c15280e10196076641688f905de0aa2065c05b065a00e406582a503b2034c03880db07f206bc070803f086e288c177873514e60d941b0864f11f210043bc432d865a1d0a01cc32d0e86016c01c80cb07f206bc15281d901b6034c1298e75066607ac2b3836105de01c427e8c6f019e110c4048a7308021db227ec05b065a00e406583f9035e0a940ec80db01a6022c129833308ae1d44177843709de29cc573877100220ec459a804305ba20ba067c36100e231bc22180cf103a29cc3ba840188de18b41f940cf8c5a36ec39a408b854a076419680e100b60aa419381eb0802022c4268d4b14f1022e06780cb07f20a940ec80d3035e06cc04540cf80b60a940ec8d4b08020384154832703d6033c77c8774819f016c6a584010e7e076401c80cb00b6038419682a501a6036c06782a9064e07ac22b82ef0cb6104c2778567166a2b9c420801105ba134602183b187622932200c2a500b6038419682a905de196c47c874283b30fe406580390052076457a423f805e110406d40cf80b60a941fc81af0072032c196823f080200bc06d80d3087e13441998253109a2084614884b14e60b6406744d185de115c17c8327173621345cc87f08803104c15280cb0802134422b80290886036a268c2a507f2032c01c89f10666253c0ec844319f1100620082a587f206cc01c82a488030fe40d780cb00721004199845718de2fba200c1d918de034a1fcc0391a223c52152c0a7054627c4025423f81960cb401c805b054a3c5419981af08ae0a8c11f8bee854b032c196805b12120c9c05382a5055a0764069823f98de34ac5148a73104a08fc3e540cb9dee032a142c28506650cb601c80e111a20c144f8428599f2242201cc05b01c200e419681b3112e13441b18331035e0a141fc84011061) (ReplayFast.packedGroup 6 0x111a0d2c4b31c09064600d8d9683070c0c22b8909154505be284858a82d7117c231407f8ad601fa0b2c2491ce9045625884811c0903f66a185e10abe03d61af855681c3099421b8df8819f09946ef40cd814e099415480cf019a025447540cd823a033c06680a704ca02ec147894301a6035c012843f15fe00ea067c93b0e85033649d80a7008a09940008081019a034c06b8035088210fc15482ef11d61e645bb8713181d0336022890c80ff00bc2208ecc80cb0b8400d8c3280b702ec39b80ab123a033401f82ef01c210e4219805b06c206dc4568a3713f6313401d800704ba008c03287cb0e6e02ac070843900b60d840db8c4d123a28dc00385350ac2033401f82ef019e10cc4fd825d004601943e387bb0f7a0c5437383730ec9019614080711ba1016e39b80e1086603d401f8271146e06cc03f808100e202ac07e842d094e0bbc0668065020a016c4c78280820b1ef407187ca80cb03d439b803f04e228dc0d9807f010201940708433019a1a7c02d8735020a1d9207ac7370156247400387370156038421980cf019a008c0b286e7022a04bc09a80d30ede01c404880e301ea1d920b2c73700460384219803f019a02ec0d98315043a07840cc803b0e8504560668ea3007d04461328d38820b033c23780cd0e6e038421980e3015603f421688c70e8503f639b80e1086619241f380ab123a001c6e789fb03661b9c01180cf007e0bbc0668321025e04d4069876f0eca01c407180f58e8622044b0876881c300fc070812f1d460332070c03f0e6e02ac06d8d3d005e00a44b589fb036606dc07a804a819f00fc39b80ab086e033c4b589fb036606dc070890d009608fc07ac12b06c22c82070c02902ae036a067c737086e00fc0558d3d02de055c14e890c807f1cdc0558a230c9200fc21b896b084e34f425b8157129d00fe39b80ab19a61bd406787370156334c01f82ad0366288c3238e49005e1b144f6896b1cce27fa067c0cd0e6e02ac6698e49007e0ab40d98a2304ba191c7178879123a1ccc1b08db7094e033c00387bd0dce37ec3b740cf979623243b28769000e1dd45b6802303320a043bd80711282034c39f812f09a90336009873080ff37e421b80ab07ce01fc0378da3024611746ee896101e9022e733800680fb38dc02680fd1101016e138805b11a21d0a032c27113f60f9c0d9807e80b700a43a18e7718fa028c13882a905de3742026c66f05e62f7201cc0231af5004e0098039009a077c6e6404d8072004c04580a3001a001a009c039009a004c0558a3717e2247435040138072004c07080a300ca1a84032801301c2028c01c8ac3002603740a5806500fa033407080a3009a016c01c8179019e2a746288007032a0412067c013179e03740a5812f066200e407080a300ca20ac03e80cd00b60d8c0268251121207a42b68383076e0f5c1c78391000e0644067832d0d9e135c237846d0ef5033e18085ed045a07fc26b82c708de0592032c0cd0026016c1b1804d04a224240f4807d07da00e4001816702d2061c067856b00ca0cc45e783011b0608b42f6839106b60f5c1c14065809a094448481e9019e15ac01c8185030e060c03e80cd0026038405183ed00b605e44708a13058a0bbc182851f00ca14fc618882c819f0134128890903d200e40c3805b0ada31440c2807d019a004c07080a302f2033c06e814b020b04143df88310ee220a4405807902220ce42014105822a197c08241158f762b143b640cf830a061c1f6817900e2238453582df1082374c40a40cd80260134128890903d200e402d8159019a061c067856d18a20a9477485a7022713242288457079e13ea067c04d04a2242401c801302b2037407080a300fa0fb4066818511c20b140c3818300e207a40bc805b0ad6044c06782250f7e1344416411382b20374142845702263c1a067c07d07b60134128890903d215ac01c815901ba038405183ed030a23841628187030601c402d864f02f202ec36d86d5044a13fc03283c50f8e2e0c3f840cd8072004c0ac80dd002e285c0704013809a033470d8012819b03340268251121207a403e83ed0072016c00181690306061c0b580cf153a314422182b309de169c22b8ae70762010c08a8e0508c21322067c039030a061c0c1804d04a224240f4805b0ada110450982ef060a0be428f827d00ca2e644d187f080cb1d243e54013819a0134128890903d201f41f6805b007205e4032800703320644009845705660ccc221856b019e06bc16f81a9034a30c426841af9b6a3af45658d950f6106a636782c705be1df403c8352819f1ebc416883f13aa30c45e1884a80270664009837f08860f3c2b64065800e013403e805b007205e40ca8199002e06443e18bf10f36029c6e989090f7607a42b58dab0f8d013603e83ed007205e402d81b3035e074c03280a3014e02ac151882b00960d8c0d480cf009a001c0ca819903221f1c3e18dab0f3506a601c81b300ca06bc05186a10661013601c81d30366225c03282a30666016c0558363014e012c0d780a3105601f41f680cf009a06a436a86db03a906a61f6803903a606bc41581b30096016c1b180cf112e0ccc0eb8007033206a20ebc2790072074c0d98897066606bc02d86cf03ae130c07981d9160a0bb20ecc2c3125e1bdc5a541d7872619ec00385ef0d92064437c887b05d9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c9a0f8c50d03e2162a203c5671bd900662038019192924ce2e0848f1265283662f88f90fc528263e787d300d61d32394c72910391d6e0cd818919611ca63ad87fe875f062441542d587560ebc20441a7834e1fba0cec19d0e51088616a8728807300e4394420184020882196c2010659280664f87288edf1dbc394416582ca1ca24e2c9c50e5127fe6008728831f063c39447a184021e823a2c2010e8927ce691872883cb07943944885910a1ca2400c8010e5127b667f872893cf2cbc39449d58402289a0d3c201034d256610089588e3b1c7439449c794321ca24c6c20113191a9e3538728936726cc39446f784021bda355c6ab0e5119b6100866c9383321c3944945928a1ca24dacbdb0e51268e72f872892ef25dc394499f97021ca2382c7050e5126665088728932f279c394498f94b61ca24bfcb170e5125b659387288433080410c493d927a1ca2482c201120907be0f78728841f083c394423d847a1ca211dc23b0e51010e100804283e707cc39441f183e21ca22e6c2010b99084610887288b6716cc39445b18b621ca22e7c2010b9d09161228728834708040d140418402010212cc20104b1096e100825a83f708040fd41f9840207e20fec20103f9085e10b87288b8b171439445c78b8e1ca20ffc20103fd21c6100887085d7080417542ed84020bb22d6c5ad0e5116fe2df87288b7b16f43944215842a1ca20c4c1890e51066e0cd8728833f067c394420b84161ca2124c2490e51092e125872885b70b6c3944967839a073c103868692c70f5427c4961832e22fa4aec43709e9253e131886883a70fac0e9471d8a1a1c724a5cdbf0e5125060cb8267051d24ee024814313ed229621983df11491bc6378807a807b016c3c5878d0f120f7c0558c4b190a00f44b58c0a926b175432e493180e221da0cec19d012a0d244708cab0f6614ca497c26316192476402867117ea33da48dc0950ac52456178896c9217036c02f80dc85bb1ca441782dd0ff50b5648582d50f79242e1a48535174523e616a872891e70f242b2862691c319146408e8091af3c443b548d38792110436b848b012a3bfc2788847028a1322468cbbf0e51232604a88b714ed170e2c685c30bfe08cc39448c7996222ee138864a916716645b943fd895e13d2075c4b101d5060e0c183fc8c0308d452c8853025e0bbc70286c7076e1802456c56704192106192822f108122560cb8ab8911b328409d487b8ab20e8e2db83a2849f093c39448678da212d470448618abe2d3242ec58d0b3a14cc42cc19d0e51213e0d0855b14190cee19d8acf191d213621d88549087113423d42a387be0f8c658835f14020a8a420c4650d3224522dcc5b90e5120a641487bf0faa2bc43c6483f8876122c6d247a787921e9a418c395092a3032412c43702b20f7c59d481f89120e5240bc06304ed204e1e484411aba1fd422884f88f472f34501881f0f451fd61e48e428f97169c6ae86271c0a12cc4d6418b83161ca23d9cdc51c760f844f9475b80d61d6a3d8c50b000d064e0c9872887a70f4c72b804700aa071e4aa81c68f5f16742ff47ab897213e23d4c64f11190ff61fe886e868b0d140db83fd10cd0b0e39482c30f6d1df6220843b0ef91e9e78884f88f4b122c64584b50d9a22ac1b784f08f470a0c4b1479f96f61ca2171c2e3036e33aa3cdc3b71c091e6646d8cf68efb1ef43bdc06b0e95093612687288ef3125454b477585861ca23b9c045028604a45b4421d843a1b02110caa903f208842a8477185ba1ca23b7c2c305ba1fca37fcef10f6d0d0637f83408edb257467b4769885e22aa3b2c78d0e8e342c3c547638eaa10bc3ab415180b6342c3c64141828205423a8cf1109f51d2602788bc8e7b24d41e946f981ae372406c44ed84ca19141ef83e307c222dc297853313ba0d241aa800706be15c40de84ed16791b9e28581bd183203d236ec6410ce619d474e840e8d9f061c15145fd9dea1cda27ec5d509f9167e2cf85fc844b1ed477a87be824b023c24c8225029a10f477d81251ace252a35ac42f12cd1a8616f87308c7b05e463a462d881e18b4208462f91261c9a28ec1810a3918b61ef84488c33098c17b866f056a2ebc46b45ed826628e22e5c3e307be02e22c9c09500563b9a2c4ced109ea13ec25c8f0a8b0b38b4034456d8b2e32ea2b1c3df085e102a29fc6d1184514d621d8d468a43025420842bb8bba162c15d86c08a3f025477641df805e077a07cc00101f113ce035803a82c331a40b044ed8b0a155a1adc66911520d6a268c6cd1d91127628382730c95116e45d8426885b1b7c50144038cca199c383440182f207321ebc2831ca50f1644b83c18fb61b121d8c11b0095060e0db856303050dfe2d38e9a86f709bc74a43738da62c0c7688e0486b72684440892302f201c42328a2a86a71b342498932866310bc645432d816a35240248a82860b0f7c1f1826510ba0a3c04a8be482e30994325848b0d9a33dc0b888b519061484207417184ca00140b888d28567158c78242a38a0e36c2142c4850cea0f8462a427d890a2702113c22f14a100f605584331a160f7c1b08c85084e25ac51189fb007a089c09587da847310f47554225829a10f424684f483bf15a40f541d98b4e3b4419941d7879a08e20eace5b1d76102a0e9c50d0b12192a0d7c12108c506a670284f90916) (ReplayFast.packedGroup 6 0x29a41b989510bb6380c16380050e86273c3118243054a07e421b86e70bbf14dc2c385898e12239413f43738dae0dca15ec15902e20b7c3b882c70b5619cc53483910dae0af421b858907923b7c27c89ad0c46177c0258b610e42010a2c4c72505b20d842c487350ce21ed43b3870905b20a043da467185b21ff43954589815610a406b8d3d01410af60b88771058e16ac33982d914d20af400985890ce21ca63de8719940e1f9a338c17105b20b7c3928771057a0b1c00985890e5601e470c458985be1c942d5867314d20b643c0878b16021e1215ec2c705be1c942d5867314d20b6415e85818f6a16243e942bd800a1d0c2d5867314d20b6416f8725058e1dc42c082bd0b1235e43df458980f2111e3848280857b1b5c2d5867305b229a43de878b057a111c68a881c8b0314fc2c08abd0f7916062c0858793161eda2c0c07902f6246229fc1c90a6f1ed43848d2104fd13de2d58e0319e2336a223c5ab0722141445643738792157c4e742bd84a63a6a0b8c21d0ee205c415dc2c70e5d05c65038170843b0b64395417185b205c439541d38c861a720b8c6d7072a123c50189ab05be1c941638771078605c43c288e5134105c636b800504a6189c31185610a6e3ba40afc0b30e45006616f81ef10ed001600281710b7628bc15e80190dae0dcc74f815e82e30aec0028ec50dae006410e81710ce22f8c1b987f5097226b402586230c4e178435e89f10add05c600c82d90ce2296c36b872302e20aec10e8ed1057a0dcc0e984b9058e0b7c4d6872506fe1e041facb450f090af60028ec4857700641e789570ce21b5c15d4171803219c436b8171079e255c15dc15f0972311a0b8c171003219c452d80050dae08747688ec503a70dcc27d84b5088d05c61e486d70032087476881c90ce2296c341817103a6136416387c083a700640028ec506e505c636b8019079208740b881d2843b090c59141d380963b443d5417180321b5c00280471d8a162200cc6710dae006415d8a5b03a6123c49983c30ed605c459a821d096a174c2f08f110e5213fc693853a843b179410e862282e3006433886d702e10aee2dd81d38032001433886d7072a12c4240817189ea01644b94019800a006425889a70032136460640198ce21b5c00c84e70d7e182c606415f8ce21b0a00cc6710dae0064361411582f632e206ac2cd18d603c200cc6710dae382400286830bee006402381151d8a38140978157028205c43fc84f7123a057c06a41718e4a1c64391411580321b5c002811500d605c439141158032001436b811502e3055c7628e04822b001436b811510621cd208ac019008e19c436b8e09000a16ec2de8395022a050406a873502bf0af437e40d58ce221b439a87a507c205c41744019800a3b1433886d712e63812002c6710dae177435f86710b56296c2ee853f0dae12e459e89d10c4627145a489bd0096014c5a584d9092600140af858b163a0d8c32385050b0215bc1c18019192a006c06a8e1d10e103f603a83f481ab2d2c2d586710bba00142c5850514b614fc0af83630dae2cf431184b91692012c02984d913a226f42b78383192a000400c84930e4a11944f580b901aa2cea002c58709721b5c2ee85ab167a188c4de89ad0ce22d244e28a5b0a7e0e4c36080fd1a0a0aec4ea8319000a09bc0b381d281fb03f467881bd1b3607e259dc7230e6a335459d4b4b8b56303259ec5ab09b6303259dc6710dae3a6439b4b358dae16ec24786230ed608744f54ae58cba1f7a20fc0dd01a6107c65e400d8c8e00345724b31804e19643da4b2f9a0e1caa593c02717cd2c863a18b1780761cc204cc0990e4924de04a8dc51c4e24da586c33d0a2d2c1e05186f8960b0f7c2188dc496070d2429a88d086ef035c1bb80d295ff26b47744ae79a66001a56eca4b0f012b2e36b8ce919ed2b0e770874295733bd43c64aab8a222aa63a183ed154713cc3984a9f9a0e1d020a6c14d0e492a5e27d8dd509f12a3e23284730822023e0478724882b10543924a838b36379216dc2db0e490ff624083fc94db0d3453649078692241c04183e318c90a8e69a855d0a062a3c4ed82a294f3123439241ef80e61c920dcc1b903de2cf22e5c3b917f100d601a80450b95054e0a9872494ef20bc6f587f294e73ad43974a7182e62752534c6db19ed249e1348e948bb3176432e48c9869210fc04a8927119120e641c8e1c8b27011c2c947a59daa10bc3d2836087bb0e7423d439987ba11ec1cc8c0294b71b3467b492d8b7228f217ec3df12590b3e2ce823518720b3c2c783251ad20bf2528c2b31aee001a048c09100460372524c64d0cc6174c2f186a505de076251bc653113518062588600945b169c3fa4a2b84563c42310cec70c41282e0be85a3141523460c588d0944f10bc19884fb06db0cd41b640e581ca04b243ec3c310f923f612985671b660762471c43b079215941a488e30a6a34ec4dd839506c616dc5d847738812396c1ac838f07863a9463884fa8c3736846f384028aeb16e42ba852d1bb2005c47e45bf8b7e0e52152c159135a186c3b984f88227056472889ad1dd2044c1524a1980b61f52418c69f1b5220c2404c75f00d6208a27bc6710b7a33da0f4c75300d620220e3c1c703d10b8600282711ce5019602284f705c201946b04a118e461cb439880130e4d00fe391872d007e)) (q (ReplayFast.packedGroup 6 0x442408a0301aa0e3c3b6858d0b7a03140028743007610f439180110cea1b5c1c7876d0b7a16341f084811406035432680b7020a0bcc3378bb9063e129c23180df056e013415a82031a2e1f0a05bc0b700221b5c2408a0301de00ec08480e502160aa2084c43d07c20e3c6a4810909661bf2085c03b087a1c8c36b8011090203bc21d835f071e1db42de82ef06420c7c097813104621c9416987270ac206dc2aa860b034a3b5a072c01107c219d46de80ef007610ec1af86d7071e1db42de843d01aa1204501864704da09c41748007012e103c3bb810b01ca0a742a986070aad042e49c896e81cb0ab40df804b028212cc07240b7807600143a1843d0e461b5c008848114060354077843b06be19d41c7876d0b7a16341f0864d008a0f3c7148e05094e2ee4082810902160aa4323826d1a8a02da085c045008e0bbc18d832105a61e72084c43d174a02d4000883e820b0304098872505a61edc6c987ec80771b5c00884811406035433a8393071e00ec05d805707c21db414289031cb616342de83c91dfe25ac278812f021612cc22e82e91cfe057402381fb057e0bbc19080c58ffe34743dc403b800a1b5c008848114061c8c08284590076148c590403b8022041422c84b30e4603bc06a80050dae1204501867500760f2454b8f111642229c56589031cb60c2c0628dd7000d00ee3a18a030075041600287430dae00442408a0309e20f2401dc285007503be00884af07ca03bc39180ab086e109a077c0110902035400286d7140603bc084842f020904260088481095e19d41f284630dae042427a4105886a1d0c0b881050e6a13cc0e887f681df02ec0088481095e19d41f2846301aa001436b8a030d3a16342de82e901de044c27a805902b9044e3a1842f02e23474082c1050f71035600287430dae00442408a030226046c24084af0cea0f9423182e50e4a0e3c06a83fd085e10d40b8873509e601d408e40d581761c9408c80d502ba05c439a805909e601d421a811d87ee1fda08dc05702261b5c00884810cea1a742c682e50e4a0b34354800514060e3c1f08c6b0e86046c3ff8afb0fd9046e3a1811b02620c94118872706420bbc2a582650dea21ba08dc0bb07c219d477787fb09ce1f3c28c8179131a387404d8a5f000d044e36b80110902280c002872302260f8421e891b11a61dca089c0110dae1204002874314062c5a086c4f30e6902de3db878513921fb202bc6d70022120450181da807705c401d8aab0ff1004636b8113021a26ac15e848b0eda33dc1e1863f0c8219dc08d822f023a04bc02b8373024a1c8c05b81a900220c94350401180ae04bc117839103a61c940ae80490232004420788e906a2001c0c286a9064a1ee43848a88830b0ba410c8259030a083e0d88176802310141da820f002201020d4c4f116d6047c55d4125823a046c08989ab0dae0af467b8677091606a4152843d024a3c445b5823d012a0ba21b9c11b023a015c48789ab057a122c36b81d3021a075615382a9037e0ec208ec005022626ac36b82bd19ee19dc330848b0eda0f0c0e984fb1c0a10bc25384c9149a04a41548743023a34a4396411d8ce21f8a08dc6d7000a1d0c08989ab057a122c67b86770cc219043b683c303a60a94086864d0c4e188c2b085d30a8615042f183730e46046c0ea811d1c0a129c351411d8bc6050408e8725054e02cc3da88290f72233c3db411b821a1b5c4d582bd0eda0f0c24586230bc60dcc3918e290d1d02de08d8b670ac602da08ec11d1dad1a3e36b8005022626ac15e848b05ca1c94086876d0786189c2b087270d52188c2f183730e46150c0e984fb1c0a10bc52684c902520abc5e98eef0ce31fec3e784e7922a37aa1b9c43d11ad0af608982a503b5043608682a58dae044c00287431406122c14bc6910e6907765518734821b04342d586d702260e443b681da821b043408986d7072a16ec0d481db800a1d0c0b88aab0e6906a64d78cf6821b00143a181130dae0d8414b83951d8a16ec1e181d318fe15bc15e873519ee1904330867703ba07543b9843d054a1a8408685f50282188c526822f03b60c7c153854a821b00143a186d711da16ec1e1864d0092090426486230352174c08686a5076a0bcc19a87b71c9e1fb2152c6d706c2044c0028297072a3b142dd82bd0e6a33dc32081dd03aa19dc1e18c7f0ade0ba412486230bea011c024837283ab10bc2b188cd0ed6042c06281d483bb044c0028297072a16ec36b82bd0e6a33dc33b86410c7e0f0c63f856f1d8a074c35482e503ba188c2fa804700920dcc6c4842f05490dce08980050dae1dcc21e815d1e0107760ee81db04320a3c0bb88b4857b044c0028aa8854b0f0c2dd80051d8a1b5c3b584f1023e26f44ef815c852f1b5c1c885ab0eda1cd436b85ab07221db40028aa30e8505c63ff84f31039044e16f8725058e044c39180b30439044e0b882df0ee20b1c00287430c9a16ac3398a690dae0b641c88159057a380c6fa837312a20a941e78113086e139c67886710a6e1a3c3db878f052d1b9e38488928ce310dc0b981d304ee136c56c44e79abe313a089c2a5079e0dcc6fa80050dae0d7c33884e702260dcc1c885ab0ce629a44a88df50ee20b1c16f82d9000a1d0c29b85870d1f239434746719bea16ac0e98c4f09ed0a966fa87710dae16ac33982d90722) (q (ReplayFast.packedGroup 6 0x1a7c26345f38d3e17ca2fac69f0be917c634f85f089931a7c26446c98d921d0a35fc6bf0e851b0e36187428d831b043a146c78d8e1d0a25cc4b90e851b4e36a87428bcf179c3a144bf897e1d0a2f4c5e90e850c46188874286270c4c3a1430986121d0a183c3070e850c5618a8742862f0c5c3a144bb89761d0a260c4c10e8517ae2f5874285ff0bfc3a145e58bca1d0a2eec5dd0e8517862f087428d671acc3a146bd8d7a1d0a187c30f0e851b2e36987428d5f1abc3a1467b8d961d0a33cc67b0e85196633c874284ab2104008406584aa01921d8c3b109f50b4e13882d28a1b1934351432b8cb20a620fbc50d03ed041e000810686170cac185465b802623f223ac5a710250cee23a833a85c7044c171453b8cb614ea368c55919cd1b36327853a8d6b0a0c3cc419d887e0672350c50310f51a4622087a68d1f062c4e041e78ace079a33fc55b1d5919c633186a482df19fc0b7463b887e24da0dcc18b03711886281884e83bf065c0ef437f84a60dfa30cc4411d25181e2208f088c0315645db459b8a0a3a422c2c09b16e915de12489c68ae732c46ac4541802636ca1a9c67306a50ade28882b68a43026c4ad45198b56380a268c205100912362b4889488f72dac53d8a3e88bb1194346444b916a2d7a1fcc5031c8a03d21a9c5af12d109ee21e8520840b004439f41ef8ff60b643df414191c2241a089c05b1a6a104c1af410781062c1a075c1410e490016075874102261cfc13d806b0e6a0c74002803b085a04dc2328499064a1c940398107040a0a1a089c1ef01d6214c08941ef818204c439281ef07f239a41a98cdd0e850d4e5ec806b0e6a123413d86cd09a20d4c6d383950b1a18021fcc0eb0e8107be075811380761d02075cbd900d61cd413d811300d61464291845d08f609fc0bc827b0e6a07bc07583f90e0a293c2c243f980d615ca075c5230e4a01ac39a81ef089615042c783f901d61cba2b9c2350fae296223dc58f0c6a261c343859b08f5150613d806b0e6a044e08980be8a4701cc05f43f987f2248a075c3e101d62a546b787428a33146439944b189621d0a28cc06b0e6a07bc13d843b10aa38ec3228071166613ce140858d1a0507be232848d03de2ab213dc27b0e760c744d4873f17b21462058c0b1096e109a13dc4f30e4a1cec476827a8a33001413d44f3826239ea13dc27b0e8100ee4768cc50075057e66288ed02be1c92273cec30e6912d6366874287230e4442f445b8ab214142ed85508837133401f87350e5633f4392845b11da1cd40358723004e106c02d84879d0e1c9a01fc03f0e81116e01f8741007e1cac22d84a70e6a3c3c25a84cd090e1cfc36f877f0d85121e39a806b0e5613343918027090d13365a3872a896b3c343a1448781c6324a22dc7350e82009c1308cfd0e4a01ac4768a070e46301c39380e3959a016a01fc03f004e1caa01fc73501c61d0c236806b16da1a246618d6915a218d4332839f05321cac391872f180e2b3413f830f00b600fc6498994889f223c10b40398492158401c41f3899a210a0b7c1f302dd0e76368874282271cfc089839d004e1cdc20c83370c76270c496439d8e7e238c089835f00e601ac1ce8ab50e8638d455b844d08b50e760898027184a1cda13dcbd904f60a041ce81ee84f7098413d828700e61c946838a950e5d09ee13d80be873b009c68f80fb00d609fc22786610c6218cc33186670e86121c346847b073a145a243c0270b2e1cfc29e886708321cda227cd1f089e1a2222ec66700d6330c344844d017e116e01387350836044c39b43fd896a1d0a1fcce2310c90fde2368ad10b1e2a0c5e387ea879b39c400343c380e61a8439243b18d9a0fe21d7c73d0c390dce1f0843d08fe102a1a8c4410056055c06e4015802a0e12185c457064e0f3c31342f7879a314a172c507031a247a16fc48508590b5e16b872485a702bc1ef845f08c201bc2028a64815b169c4a483551de6140c2f185db1da227741f0847f0f960f3c02584b309ea10bc202835f0e1e25ac6a080ad08be01ba162ce630c423a2a15eccf10b150ade2bb8c2f10950ad604a843d117d0a964548a3c853b16344cd4259858a1c9211ec46f045b0b7c392421985ae32da101c3af0eb610320ffc3e10cea31b20edc26d1c0d06a63318c3c834b121c392401f86ba35dc4d283e5185e3502007c013001e225c0aa81bf189e191c32485570aa626dc2f18572801f024c00f80dd189e003c53a4185896e012a0b8c4af08b6118a092c48913c904760df855082370ef41ca4119869a1e7a089c07100e629e42b1410b90122012084c4af12b904162f1861e81df07fc11640df81a202cc06f87c3167e1eea072c0d10179037e3de88770fa5035605f80d180ea01cc3de40c58f7a347440e4011800a0b7c008872480af12cc4574011800a0b6439580050ee200440c082c713421cba008c0110902001436b80571406207458082c70fd9015e00286d70022120450180570fea10f41424057800a0b6439180570e5502de17b8dea80af0014026c2c705be00ee0598724800b0354395873100221b5c02b838f0eda16f41f0848114060014391843d114e0a144818e5b000e3bfc068812f028a294c6ff8726800b00143a187310022015c01d872d0cea0f84240825f05ea28d478182810e4a01c416986b50c321fa201dc0570dae) (ReplayFast.packedGroup 6 0x12ec41488570a6d006e3a389250e95000600486d9148e1784360832905b21dc418489ad060e012c3e187a301960bbc35f861f1be218942d58055072a116425d835f0aaa1e440e0890503d6000400d8017083e278c01882950e5500c63e887b50fa61f640e8874c80131b6410e855f01ca0024750803113560e54339869c806300240728eeb05b208b43b882c7043a157c36c8393006226b43e186250096010403280ed0aaa06d40dd805105fa10c464c886080cb00442ef81b519c61602030c7b700bb262c3da4041837e306418080ee806319d40728eeb05b208b43b882c700221b6401881290242005437e83e50d3a16342c080a7018900c602282d9045a0b1c008804107c20f9401884570b01010633a80e5043a2e1c02e803100ca01840208dc681db0dbc1ba827c80cb1b6444e806480c3087433a80e5170e017401880ed001208742af854f0c8e0184020806e80a3162402840ed81da0186004821d0abe153c3d8834b13c6010603880e51dd60b643b8872b11ca0a1a018c00905b208b4163821d0abe0044018804080bb12f44be40418b02153c32382a880630b6402480e51dd608b43b8821d00221b641ae803104ba074c2c680c5112e0ddc03882d905021fe43df403180220b1c16c822d05521602004c0e50db20024305821d077e176c1ca86750d39005609481ae8013176c0728eeb05b208b43b882c7043a157c00886d9001216ec349860d002a01040b681ef08620a6c197803100ba0d9c658840f1d3a25ac3d5864b0a920aaa018c431080a02741c2839500c200c402284c6865f0d2c1ca83850016278a14dc21d002a1b64008822d05b203942ed80090b761a4c306816d03de0e542a3837107c2278c325807104ba0a0439541ef872a211c13e83e106960274030805f05fa131c5c3811f066505b600a80090c1a1a4c2dd85e30bb603941168771043a1b6439c889700860e545b083e100962e1c1994041802a002434985bb01ca0b6411682c7043a157c0208065087e33b2032c21d148a004403280d188621cf2032c21d148a039477582d9045a1dc4163805d80a21c241408b5500e62b82028c2250021010652285db072a15342a383e1153a371c3258063013a000c13b401585b208b4163821d00220054522804106ba1602020c21d002a002430686930b76178c2ed80e51dd60b643b8855f00221b643f6806500823534017829b120901060208394802b0b64004860d0d2616ec2c685e30bb6174c0728eeb045a1dc4163821d0abe004436c8683072a0344022816d0fda005422283e50f8201441c28d61000203c423184a700ba1edc337850c80bb34c45a74015808a225c3ed801500b905b636c8011043a1dc411682d901ca3bac2f180090b1a18341ae80c5112e0ccc17782d90d263bac11682c700221b6439d81050e5e272413088690f1504163db8b990f7d0346025810506ba15342c08251018b1c8c06880c508de290453087be820b1fb4020889708722bd42c04041809611141f284bd0fd638f2004c5e30bb6039477582d9045a1dc4163821d0abe004436c868305ee074c31387cb00960cbc082800902da1fb43e08c4f08721602004c6d9043a157c3b8822d01ca176c17b87cb020a189c19785e30096074c16c82c700221a0c0b681ef0012010462e8347071210e43e0434786fa00c421480a90142035a004c347076a00241c241ef8b02313c6a78367088a3974003416d86ba15343fa41058d3a19d436e8e9d072a0ed450a804081cb08742af86d90d360394121810481cb03943b882c702da07e428c887482db08740728485092a157c28583950bb614640b6855081cb1cd411682c70f5a08740f780110abe08b41ae87ff08720b64072874a8fff2124250849e81cb004416c822d026603920f7c465045a0c743fc8819152207ba3fcc735186200423facd9f0b031fd477a85808feb20643ea87e9129e1efa3f6c3811a6e0e223f5cc1512f91e462858b0e8e432cc435242bb85fa1c845c9421d843a1dc43c88a0705751e463f586d90f461fb43c847a380220a0c3d185b50ab21c5c2ed83ae8fdb1b646fa87a30e751fae1168d15058e02cc18e8a108faf12145eb89e28f97158450d423d847a2a44116417382e607e23e1c55f14fd1eae6a486fd0252131a3d3c0050e551e961538d9f1a4a0c6a3cfc3df085e0ff4213479d8abe31023cccbbd0e691e3e0478c1a8eff11fc4814773810e025c003476d834a240a3b3c30f0d811d6e0478a7908211d0e33e830f0d911cf61ef82fd1726325c0948725908e1312390c12909891c3e28485e70d7e155c1fe835e8dcb0f2c02e409f8006027a371c4b900951b862488394859326f4164456f8b5a2712270c5e50d810ba621d84e10c460ba4313453b8ba6178427f853a85d315bc2f040fb81f60ba2175c0fb05d5127e07d849e82bb03ec0ae42ed81f60bb204fc0fb013d028607d80a0808703ec021404181f60102079c0fb01e503c607d80f081ef03ec07b4117822e1c92249c4930e49124624887248907120c392413d827a1c9209fc13f0e49043e0878724812f025c392414f829e1c920a4c1490e49052e0a58724893312643924087810e1c92046c08d0e49125e24b872481d303a439240e781ce1c9234fc69f0dc9132e34f84ca8daf1a7c371431b8d3e0c6a36ac69f0dc1131634f84c4898f)))) (q (q (ReplayFast.packedGroup 6 0x19e432c831702550ba625c84b112da25dc17447c18c820bf234dc0490d351ec625a8a4707fa0bf427a8a2b0d850c8e2f483228f5b110477e40f98e4e1cec07c817d1d0a1cc23d5cbf7109503e607c8731183a0e222dfc39d09f613d41e784b90622012a095c5bf138903e639d80f90f5604ac3cb80110e7e2fac4d48780825703e410e873b0f5605f43d6812b0e7e1cd42cc877d887a38ac3ad412b948e12d42498beb0e7605f40a6873f0b321ec44d48bad0ba60bf436086bf116604ac25883b714620ec43be87ba8f632fac1e387b88f5b1eac07c880510961cec0be81ca8f5703e43b4cc9b0e811d9e2f3858a8e1f17ac02543ef8cb21c3a19cc33917d103e639d80f917561c9a07cc73b07de1cd421e875b066a03e42b6873e81f310f43ad808f14f205341ce8eff0ed613d43bb8359097212c472c80f9022d1a5659c8695164d12461ce83c909f213ec25c84b10922071c1ca85dd13890fbe3938c1d07dd1cf63298aea89c3093c1ca43ef8e761384395827f050e2e741f789868abf19f43b344e182fe1caa189c22b0626012a188c67d062213820a3c6cb0abe1f0c6f884c6816b032c3698013028e3b440d98913054e2c94138804107fa02d239cc30f1ad913c60e384f08dbb17ac78846bd95fe0bb405389528d3712e4348469581561e7a349c6d302a6032c1998253121212e436186c70c8619645ca886e8cef094c2b085818da616020a2c4f5028a03c22bdc57b0af22d3233ac2ff0d8119ce2e984f6821312040ac81088cdb0484361462b85fe1b0a314c6751ae5164e258804080a7014c4904347868e13ea25bc43f0b2502a621b84b701521a445b445e38d7a38122efc6cb0d8e12e457f45c99c0a071c31145898ba619742f045818bc218946f883cf098d053e0a7804a8aab0c3c154454d862a0a9a2a4c6f7054d151e70d8ad5037e1f6a0eac14900960c540ea40918122043c634416f8e6204140b7873a852b0bd414a416f933616342ed892b02de17ec39742218f7a0d2447085350442062c38289ff125114660ac85a709f1142e32c86c289ef032c36043ff87fe0d544b587e089a714140c589ff118e265a264c13309a5131e09084bd80620f9a1bac4370972206a193c4b91211088e0e385c883f30ff436141378f4e099c13284bd08ca0c9c263813717b2256424d84c8826f0c9c25e813700d61cd43d3826908ca099c32186470d06122c24a848509320dd41ca84f70a16162c0fc822310d61b22285c5dd17f61cfa27bc6430d2a15e475186c0898f12f43d3826904d6001c03587350c8e0d540d08533106e1e9c0358735064e12f409b8a59063a09a413580070342191c1aa8533098e0694617873e864f1e9c35484bd0f4e1194132825d064e301a24dc49b0fe50c9e31486530d121f7a09bc06b0e6a04dc19344c980d61cd451a8a78898f099c17544bd8f4e09ac134806b0e6a001c3248e5b04ca0974035873517b210bc45144638bc21b0222cc7fb000a1efa222ca770fe60bc440244318bce196415e85568847140c77985cd0bce196420fc54f05fa0d7a20ec2570d960cca202c3e70d820ccc2f5825a87cf178436586c087cb032c3698332877f28943af4003800632bc7308c3e876b0afc02280f281170f9c045428594da2942082c74106ea0414395873b07ca0efc39f82851cd2043436f8cc5030219dc09a83b50d3a125424283950dea176c12a43b58b1a346a142c3e5153204341df873f076a060436f80050e4612640478c1b06be10144e4869d0b1a26ac6c9828516aa239c56e8784880b0014391810d0c822dac207833516aa245c47389a1173a1e121f2c0110e7e1cec1dfc9a9198a0ed2082c375020a004439f83bf0e560f1c66243bf80221cfc1df83c71db21eda1e3c9a90e750efe39583b5993601f4397410586ea04141c4c7a70e45041608681050e7639a409a864d070a0e2439683df171226921c4c2f506410e1632b8736820b0dd439d810d070a1cbc179843f0712041438983df0932023c205438985e601f424c808f17323ad453e878c870b0e14604805a870b1cb41c28ef50712023c53e87368713152c38943858a961c4c24c43758e822fac1ba87410d520df6389831f00221f121bac741059a33721b8c66d0e7d0aee76982ba86df2bb4393434b843a212a1a3c1c709f2188c22884c90d790cbe2c68b1a85f70bb402182fb079e315a195c25d14dd0c9e0988a7886470c5436040c59da20c1c062430182fa073217ec3fd0d7d071e00881c70e810a6e1fe8768818b169c26f80c51da10876008874083df2e843c141d384ba0caa0e8c075017d071e2328a84838323ac40241bb8cd21a2a0d7c8890bc105ce39a8af915d500a611585f5038e00a4090416d812a362c1918c9c82430c24183804a81df15ac1e485a711b903b61ce80e580622b0c1ca40df873a1afa06dc5a701960ccc0ec84df018b179436340658a0631b2028c45706020c9c1e785f50c49010606586c2806319e432c839480031b6400485e1148e1b0418489ad060e012c02080cb05fe1afc0088771045a0b6419480010ac200c4261805107be0e5428c81730c55014602087c30f460e542d584f70c46107421183b700aa036c06f801a808316ec1e38622806300042b080090db2291c2f086c105b21dc418489ad060e012c3e187a30d7e129c06582ff05de) (ReplayFast.packedGroup 6 0x88e39d8173002a088c10482d70e95088e00a81530e7605f42d182d70efa1cec2d180150da6082439a8d630f760afc3e385890d360f244d687ad0446188a15fc17d1d9e093e2328d8d1c8508260be8a6682eb19642f386c082e7005447c81730e4d055e0ac86d30612055c090417384121cea0b0c6c709ea174c244847f0cba179c1ca4157879e055c1fe834682bb0f2c721412d89620e5208bc6d302b2032c19986bd05da1e8433e826d12a613842c980a301e504460ac843d1bee011425b882501710406090840481ff025421e865908f503ae25c812c817f040405f40e587ca263c25c80a7154a010203fc67d0c55019e16d80158e760054398807f00ce004439f80e501d603fc5fd872281ff004439f89a909163bec21e872b012a0582075c6a901d603e60af872a81d7291c25a8cf70b8e16cc66280fe81cb004439f8c9b17d603764d4872a80cf01fc398801501ba001409b817302ba1f243ef8521060a03e4072813101d60bac33e830f0aaa192c44f8a1302ea001c03382be81d7338446c8e1c81cb0c14290873b14f20264072880701d6158c207843b105e1ddc1ac8d4b022e0e3c507811082bb057406e8237906a1cc20aec07f07da1cec11b873102ba03720b9c73101ba20d4398807f01ba05cc00287c914f202642b18807088905ce06e87310e7605cc2d186e8846f168c34386671dc633441ee8be882e720d40aec005028b307439540e594f2026420540dd8e46005439d80dd024e1cac07289a90e7e0e7468387df00b614ec2af8a4b0e5d039606e872b00fe1a543a0807f087a005439d81450e7e0e741248b8901be093c1d385ad01c905162b689ef18b20cd431a846514aa104206ec07f087a005404a8d8b1ab6102c06e8b711e2213ac26f86590bd21afa093ca810e5503fe1ca84b101fe1bf203fc73100fe291c25a80110e7e049c0a283fd0d860bbc4294145802a1cc439a806b0e461cf43818a18824f0054398873500d61c8c164801500fe1cc439a806b0e4605cc25a83fd148e05743038145024d0576662815c80ff1cc427382370e6a1d0400a807f086e0ff439d833905fa1cfc1ce873305d2090434842fd8e760ce400a8b2f0e660bf423b8ad685fb05340468b1e80ff01fc3a042c980b61944071407f8e76005417e873f073a01fc16442fd93521cac3cf814d011a2c7c164c3390e6501fe1e4869b00fe0b241b185e0849f17842b08624846f08dc11fc4e70e6108de39d80150e621d0411f841300b61cd411b839d05fa1cfa11bc43707fa1cd411b873f04920ba43e283fd086e053412784f508ca384a0abc1571d950ba61e484f11d35093e39f824f0e6508de39a85970826016c0d98236847f1cd4035823f073a1cfc39182e90e820bf63cf8236847f1cd403587230e6a08fc174c70300b508fe11f8740849f05342208490847f08dc23b8e13047e1e7c39f86ab0e6508fe11b847718b21cfc1248e13168e1a343dd858d1d3508de60e84cc836711dc34641af862e2cb20aec011096a291c1fe84370f620bf4361848f045614044368962828b0ff433e82fd06261b0a095c4771bde18cc712412787fa0bf4361822b0a020c64093823e81ff122c21e8efb028903e60d9854c81bf17844f340158e4e1cc40d7823702561c8c39880f9002a12d41ce88b91095005639d823702561c8c39880ff01f20e2435488b910960054417853b025603e4398823707121aa4391815d1172037c425415d81f21cc411b812b071205740d7cb6f0e750576391813118be1aa424d832082571cc411b80f9025605741ce873e82bb03e4398823702ba294c098872282bb1cec07c8731046e04ac2df873f035e193c2f080df81be05720d7c731046e1cec07c812b0e4604c439f832105de06bc0aec23701fe03e436086c7006212e417484890ed6093c0ae45bf871216fc5d58c5e8b7f1c8c51a872d05e21cba095c8b90e45037e18a831700960f3c09584b101bd06be2e981ae820702541b9843d10961f7c1ce8102846f1cec39880ff0f3a16fc11b82050e6203fc3ce85bf0e760d2c11bc09506e617dc11b87ab148e12d467b8bf7133d1eae04a843d0fbe033c70e80a30f56280211bc23717ee38cc558479d81fe1cc407c873b0b7e1f641ce873f012a10f43ce80cf1c3a028c5fb82028fb302541b98683087a040c3968bab18be1f2e51b872e8f3b1e743e54103812a033c0818e1d0146080a3e5c9ef17ee1a0c62f8c628f3b165c374c2910ca61ba434345bf8e6203fc649873f073a1cec2b7843d04121cb42af83111e2217745b885be8adf29cc395420995e21caa081c09504ca033406780a305d603cc27040ff8e621cd403587230e761cd407c80ff096a0e7439f879f0e8103fe2b787350e6203e43ce80ff043a1cfa07fc23701fe0ff40818a470d860bbc18f410387fa28741778e490d8619f424d40ff846e1cec3e5817d0b322eb42e98b7717a20824177810301fe1b045208a47105d1f2e35487408f3b1cec39a80f908ee1e7c39f87c507921a6c3ce864f09fe1a342c685a3168627123cec5e1150a1e723e2c4771c261cca3cfc47718b115be39d80f90e561cd40bf880c8a931afc36186070bd60c5c02544e18cfa157c1878549057d00561fe879f07be10bc75284e1072a19e423f801509ea01640ae44e18cb2177417e412b8ade138206fc0df0d8e)) (q (ReplayFast.packedGroup 6 0xfc013846305de0df206bc5a30e8102a626086c2807f1cc401f8beb01521cec01f80271cd21cac002818113421d3a054c731007e2fac013873b0152037439f40a9807e005420d8499011e1cec52380270cf61a742c685bb0b563afc19a851d0e5500fe01380150e761cc401f8741071202a41b284e707da168c343868d0cce1994238833d17d102a6054809901523b8c5f48465066a18b2054c735067207a2048c74d000a1ed201fc74101521cec00a802701be023407c87351b160244054873b002a009c06b873f01be023407c87351b16168c01f86f506be27d42b085e10a9e05e448040f988da3b8a06fca9f0e55035e013801501ae1cc4718872281af0054013873b0b3202a406b89a9046a1cac06f808d1b160244563873281bf1d042cc822281af1cec4028d070f72055c16540918a3e10fc087840a807f023421986b10122361a013c0a90e7600fc013873f0b7a19ec37a80de804f1cc401f80a9002a1cec0a2813d0d5203e435481350e56106c1928321045e0bbc662872f110201c401380d710ea1cb443781b713a606444b540d7948e0e4c2d985090bce05d40f886c90d32229425384c310fe047c09481b701ae135421f87d0804f009c5c441458e62005401f813d026a331439782f1064104f664d803e81df052409e804a807f1cc400a8bd90e821cc405480150e76051401f872301de09442d0859103920a7c12883ed183a1cac03dc0270c361bbc03d81790a262d1c399853d143d01ee03d828684a30fb4346868708e2119c3188665161903be0e480ef0b22168414f8c1d04a10a7e5218cc30df5094607783ed0e5606ee30d86ef06d201ec28a828681df359460e886507da1a340778d1f0d0e18d414084710d0a272c38340ef9cb21eda01fc735007e088c2c885a11c2a3074236813501de135a0a2c0150e7606ec14f8144844735a439a41bb8b2e316c62c868708e211cc31a840313960a020c4c955105505f651c878881531c9c0c480150e6206ec1188a4301522fac39881bb04620054521873b037605f439880a9148e005420d849917ee1cfc33d89c90d3a1d2c4d5808f0fad06ee05486a901521cec662856e835f31bc632419b80f211bc53140a9815206263988bd9002902a639380a90e8103d632283df01e905ce04a8e1d04ca30740cd81890e260bbc50b82a8815302a400a873b1756317c0b981a788e62bf20b9c73b17563072054c0a9002a1cec1f6872b02b705fc68d85910b42220c1438cc3130e1c3423986f0825702ac69e896b144606bc18a83c08223261c60340a98e7600540548731018a1c9c3a0873508da2eac19d8ae3183a04d426b8e1301df330c1dd40c599261cc2054c015007e1cc2033c6d300820c9c1f24015802a019c16c872b0e76019c00a82c70e5e0984448877080cf1d04054801500ce02d41f2824504a6056c39f406780ce02a400a86d30e7604ac39f82530cee04440ec8ee9066617940a980c50d8e0ff427184e50c46163439d84ff0c9e145c19a817301de1ae439a84090c821b02077c517066a1f543f48b150cd20f6420480ee82e7352c3ab412b802a1cec088812a82b7019c05480150da60ccc117890909721b1c2e987ae82230b04597877480cf1cec00a86d305fe04840ad81a70222168c033873f079e381423281bb0e5d019e03381110e76168c0d380150242032c17f82ef0da605cc128842f036706cc39a417382e61cea088c067034e0054090815b01520c2448482ff0da6088c1e785c91c0a177447c8b710221088e00a82ff0445094622e805884471cfc104c12b0e75019e00a873b00ce0b5c59741a7802a032c17f82ef07fa1cdc3978deb0e5905ce4f786350cd2318c52e87e88257055c397411182221edc61387348223252c39a40ef96522062072c5e501dd02a639380a906021cea05cc67d0e5d02a6393801511f21cac39d801501520b6c0bf8cb881531d0407280b9002a1cec05487470e9a032c5fb875d1a0e1d2c47781111da224440df41118da60ccc4d684b90d8e24442f040a98e4e005407280b90e7604440548bf70256045c13282a9014e2bfc39f412b8fba04ac7748aff0bbe12e430985188153044439d80e5002a05643698173034e0ccc16b87c715fe10742ef8243015217846a587be834f341c39d41738e76039400a8b8d04b20b5c3db81578cd227ba088c0b902220052095c43d08821cd409587d081cb02e400a80e502ae1d020b0c0a704a2070c13782a881cb1b4c3c1874701960564072415781721c8c00a873b11f2019c0ab8161034e05cc3e341a782c20564369817f034e10f410486c709ea088c02083e50c861964125823b049a17bc62742238fba17745b8420982b21b4c25c898f0665069e406882102e7093477441618b2e23e473e877510ca1eda0abc2ff01961f3475a87b48223032c39640b98e821c9c39d8173002a1b4c111811101720afc3aa8bf70eba162436384b9096226b40ab84e309ca188c488817507ce0e5432082d482af005436986c70972288205cc73b002a055c5fb8d07017216242ef40b9887a00540ac82910da61f1c0b081a71bee12e41fe80b882af00540ac873b02fa168c369873508ee358c1998ecf0e661cfc34d89ac8223088c0b987230e760054090820905220b2421e8bf702ae1f1c0d3811082af0c244d6815685931cd415fc4771415) (q (ReplayFast.packedGroup 6 0x80e00485030aba065c37585310a9e0d3c2f085e70b9905ce3938009032e1bac2c6880710ca1cba05fc0390e560ce40b980bf100e20440f5c54b16ed07865f6873082e700243318173032e22a437541738f0e058c3c1403980721cac16b8173058223e40ddcc8d0e5d05ce0e480bf020a1cfa0a7c0090a06099c33e8d70817f02fc55b41058012140c2ac83910bc21b2c26380310aa2153c35f804704ae1f0c745835f09761e4a01cc0390bee04140a781730da61cac47c859d03760b040e8c6870cd21e120ddc0091c8a140c2ae81970a620d3c211417382e62df447c4173801211cc3c085ed0f760d245be89f2829f1cac086cd6f11f1041601c82db191a0b5c12c87b6818f0024281842f1afa35c203dc0090a6a1c144c0403980121cfc2818795072200e403d85e10d96131c12b85810c4a0edc6c2407b80121cfc4cd858d147a0b9c395403985ae1caa00ac5110013002401c801500f634bc0824009821a1cd439880c7029e0c4414880bb0e7600243ba8a731421056e0098433189602ac0838d330d59053e5a380c70072005418887b90f9e3bd43fd8d8908ca00540048ab705f9031e06387230072289403d40c78e620024182807b0072030609980c080f7031c00a807b0d06053a03dc0c7002a080c4cd80c7040605cc104873b00720434002815b0e4606ec03d872682e708240e88039021a1cd400481e10e4605cc39541d18012326c39d81eb002a031c10181d1133507865ec803883a300e406381d10e62080c39d810d001207840ad8237183a1ed211bc5f90029078606382030e7616842c88597002a193401c87310cc600240028c1d0f6a0bd4128872083a3074406381e104050826063873083a3031c101801500721b5c39d859703a21cfa101c015020a20120e8c58d168e07443938009049215841b5862683a3163439380150c9a043439a80390012279c2e981a91b3a129c60e81d083e70b1c3f441e593fa1f920e8c7bf17261eea086c01507da043439881d100121dc20eec155121907463a08301007105fe1ea8e0482db186466c403982fe031c01c873502da0744391416d82fe002447c816c831f174c4e24189840a1f220b6c16d0e561cec0c4817e82db05b40bf80090eea0606613872e82db05fc004816d001205fc5a380130ee21e5a0bfc01503ba00e60c7803907da002400a873b030205fc0f2843d0eb6307419a8e5913362e7455b8d1f0b420bcc18b81f3154107960bf8009183a0e24104417f831e05fc21e82370e4505fe00a81810072063c0bf8adf0e760794708872a83cb00540048095114e080c62f8e1d03ca1cb42a58292842f15cc04d8cb282ff00e400a87230e7605fc395800918be082457d872e8413063c39841e5802a00243e7898b141906060c0818f831e0c420f0c99b002905fe0bf828700e61c8a0c7c73b00720626004877514e5043e04180a3047100e601c80150e76043c4618104821f043c398800902df1dc43a0416d8ee21f220b2cc691c82322a087c73100121dd4104803980721c9a063c00905b500e639f8315031e00e421e802f1bd20d0c2b58009002a092408781e502de31bc3bf8394807300e40c7843d00121cfc1248327018e0254670816d0592362c2058777127a07840e38217111e1582063c0150e560a543964039831e10f4004873f049200e42b5802f02ca34340c48de88073063c02d8413001210f439f824906be0cec2b0885b036e00e41b38af30556031c28d433b80b6352c39d4327862a1cc20c7c015062a1c8c004818f064e0ce662f832118390c9e00a83270bf20242193c7b915021f3a190c8110a9628d2179c7b705e61ee20c7c73f062a063c39180050e61063e0878009031e1c8c3d387b8862f1ee471b87b6862b0c5400a80090eea1cbc009898b0e590c561888723001202ce3ba80b305b50c4e43c8da305de3292188c00911f21caa182c8f90e950c06614801485fb201435487b8845f129c2864009845e0022070c26501c227ec0de8a2880131d0400482d903010ba63d0833280131cac1e3800885ab2d342bd8e83045217c2164c0951b16356a15fc92f0fe50a7e4c587e284c70b643a042518952175a004c009045f0054495873a8013043c39f8015030200243a0422387b62e0a0f5cbfd0029060600a814f820a1cc20a4c6bd05f20bb209ec263180d035e24b8394809319e425d86c2804f00fc06b804909ee04f43634015829e060400a802702921dd40d341e98bca187a0cac0cb1425064628485e70aa106063a0802702921dc20a7c02705b605260a4873b17ee053a0a4c73f002a06440a4810f004e1b2c2f0818105ae11cc4ac41918e7e043c01380010e81053e393814f032a1cfc0c881e9002906560a48027021e1b2c67285e10ac2094c0a3861f1be218942e784c7006201544e6850903d60d7c0ca804f000d07a65be87408323009c16b8148829f052416c8026827f04fc0a7414982921caa0c0c67d0ce905260a48a9f0e7505863218c4e82af1e2c00987d282931cec0878027000226a439f41458d9617842af82ec827b190c33c8a23098504a626186f70e85043e37a873a81f3090c19940df8d9600fc18882ec81bb2f5452384f70e7e035e2f2803f8196225c20e81610095009e398803f004e005452b8015007e009c39d80dd01ae35943a040dd8e761bd439f867b148e) (ReplayFast.packedGroup 6 0x17e413288cb051d0826104844b8b7615442ab82e50b7e17e46588065089615f42e640bd817a04cc4cd858d080214aa22ac72303c30784099c2e30e4d02f62818531017a0e4413282e705ca15ec658839500ca117c00384551aea23d2004c0090e8102f619d81a1071d002601c872b04ca23e400480cb11de0aa40de86a7017a15dc50b40bd819623bc0de8265055204c42b5872705ae02f4369818302ea12a445a83951c3a12246ba84fe817b23e405e87530b961d7205ec133017a01c42008e1c8d4f099409885bb0b7e32c4032844b0cb21732004c03900121caa350c5030aa6153c0df85830be100262b587270cc6259c47c4003800600221ffc3ff00111a663d180088d2b2ed4004408b81160022142c28500110886110800880cb0194004468f9dd60022269c4d300110a961528008856b0ad4004439187220022092c12500111a1635a800885bf0b7c004467f91c600221bdc37b001100360068008815b02b400441198232002215bc2b700110d4e1a9800888b737cc00443f988b6002200fc01f00110fde1fc8008802b00541fb411382260022172c2e5001119de65f8008880f101c0044675925a002232dc8c500110a8e15180088283050400445758aea0022328c87d0011190e41c80088c772c14004463791920022319cb03001118c632d80088c57249c00441b9837200220cfc19f001118864b080088327064c004461b91c200220cec19d0011170e2e180088c2720040044601977600222fcc859001117be4a280088bdb23cc00445e993fe00222efc6a10011123624680088baf250400445cf8d1e00220c5c18b001117263d980088b8f217400445c5909a00222e0cdc500110b8e17180088b7f18840044345868a0022216c42d0011127624e80088b7b1b3c00441df83be00221ebc3d7001116ee4c08008868300541a044ed89da00221adc35b001116e64f4800885070a0c00443a3874600220f3c1e7001116de3ca80088a6b14d400445b58cfe00222d9cdb1001116c66a880088b5f005472345ad8f2600222d5c60100110fee1fd80088b533abc00445a38da200222d0cac90011166e46f80088b33166c00445979cce00222c8cc3f0011161631b80088b032614004457b937600222bbccb5001115be5ff80088adb3a3c004456b9d6200222b4ce21001115762ae80088acf230400445658dd60022281c503001115864df80088abf1c5c004455b980a00222acc8850011155e2ad80088aa32784004454d9c76002229dc9f9001114e64f680088a67209c00445318ab20022297c8d1001114b642280088a5728f400445299a820022293c585001114964ba80088a432c4c004451f8e0a002228ec0150a71146e47d80088a2f24fc00445158aee0022010c0210011144e3b080088a232f84004450993660022106c20d0011141e6cc80088a0b25e40044387870e002227fc8b7001113c66d6800889d7228400444e190a2002226ac9b5001113064db8008896f39e400444a993ba0022252c80f0011126e7368008892f2f2400444919c1e0022247c9b9001111ee617800888e3266400444679aaa0022231ce1f001111765028008888b32a40044423979a0022209c4a500110e3600a838c880b236c0044403802a2fca1eecb9100110f365b18008878f276c00443c18b5200221ddc5b100110e9e2d78008871f14c4004437d8a4a00221b5c5270011061e0c380088333066400441a1834200220c6c18d00110d662b28008869b0d34004433f802a0cfa1aac5b700110d3e2e28008869317040044347869e00221a1c52b00110cf6294800886770d5400443398a5a0022193c52f00110c5e2998008862b141c00443118a0a0022182c5b900110c062b3800885fb16d40044197832e0022173c34900110b262b48008858b00242ac8349130210fc4dd87b2855739444c742958e3a17c42ab41db8012140c2ac839113da16e41af89ff1a8225ac4e68083014623a422f839483071b4c33c859282c70f840ed41058012060c171403980721d0207fc0090a0614cc21889dc807300e439580ff0e4604140b181730513329c3984203801202544a341638012140c2ac85e1026218ec2a7864904d609a41af8ee5000d041607f872d02c61cc207fc0090e5600e428182030e4605cc0828251056a03fc0d0818d19620a24325425185ae086623988f905822a34346859d0fe1080e004872b00721c8c10182b5087a06840c68adf0ae5080e10c872a82e7002404a85030aba276c75783cc82d7002428185590b7217844968391058a154201cc0390e8104c600485030ab217841c880310a9e35c4325835f07c624fa05fc679096211fc1f0816a807300e439580bf02e604c41018bd3052a10040048503055609442ac83911bda03b2155c26719be0a3a14ac0090a062f642398a8d15161f8c33082670c962df434683e31006163445b8a3c84070a5439380091c8a080c1af814f05d50a560048bd908e61e1c0cb8a850dd504c6004888510b209243938c5f04a204c45e8873e84a300244f085030fee200c3f186690d0e293c42e420997b20824401424980122164281855d13b6268c35383950cf20f846168927000d08265ec813308e628e43fb41738012026460e8173100e078453c8e450ac60d7c104823718261cfa11bc7e3191a200a104c0090a0615641c889cd01d9))))) (q (q (q (ReplayFast.packedGroup 6 0x36f2043c5030c0217a4658800704e20f5a031c72300c6002401d80870e82001405687308167140c2dd8339017e0d7a056c29d0cc635bc39f85bb020a09e42818531015a0a9419c8c170e8a20aa043c009000a02cc39840638e46002400287310012018c13c803b07da140c0828087016e1e5c6488a0710961fcc298839102c6168c1ca40b793361ccc2ca85a519860d041b440878e8200ec00480631a1202dc2c68305069e0eec58d84650e7e025c063844906be0e5448183e1010e1024003837d06cd031e04b803b0a060f7c063816b0a3d025e19d80970c59031e2c688650a3e031c0f240b780123424031803b0a0617a405b844906be039c0fa83e3010e2b7c20541f592d607d40b4c503000e06e40de829481cf140c2988391139a14a41ca80870ed902de281803b001217a44b58d0900c60f7c05b812302d205e44d081f5010e02bc03780e70fca27f43f8416b800e069404382d30c5905a62818317066a1cfc6e187328247140c29883910cea0ebc19c818b0bb620ac05fc2d3095102de28185e912d635c408284cb0a6219d419c81790a4220f2048c88b0889018e2dd858d13361d0201dc0910492140c05e828300761c8c25a8cf706920e9c03180050e620b1c1168395096202fc36186fd024607ea031c283096a33dc300850300c60c84036c283096a33dc20284b1017e1b0c37e81370572048c03687b901e208b2031c283096a33dc2818275056e134409b80be80771c8c01d816b00c602dc0b48988816f02dc0b48877050e1f440bc80f3877203ca0b4c005078502de281855d078e15442de8179196209fc12e83d680c705ac01d850302be018c0b480b702f231d439340b7816e0b643c3830f0fed05a614185030aba0f1c0cb85650a5a0e9c25483e1185a0072031c15f02d617dc01d85030f760ee403187810c7a0dc2031c2830a0615741e380f3030e0f746588007046a0f5c5e0894d00c6157c1008169171e278c20241698506140c6d487670729057e2ab815f0b7e0b9465883d704d6145a0afc5510b760b9c20283e113c60f5c00b816902bd05ae124816b0e7e0a2e33d869884eb000416c87c682d70b9c2dd8551056e0f844f183d7002e05a4145815f929a205a01dc03b0c0216ec2f7816b0d521cfc4fe87ba81e7157428180f281a3140c42586cb0bc214c42ef8031075e1afc2a782b709760d7a048c0bd01a202440af872300220c8439f40b797f62faa048c15f0e4602440bc80b70661074e2dd85350ada05c61d38394812300443918091016e1ed4690878318ea1f7205bc72b000a09d2048c72309160a0c2968565074e12a40b880b70f6a02441e187cf05020b1c38440b783a60a4c05b82f50dfe09d612f83c30501074e3df801908b105c61f0842f02e1034605e82750766074c0d0818d196203440af8249076a1e0c196844905b238fc57687ce876b06840c68ef5065a11243c6857309322bb416c87fa865b0a0c281804f09fd074e05e83b30e5a3bd40bc82830a06074c6b88a670f7d0346068818d116a1292068c0d10b760e9c2b682e702f20e546d7832d050e1ed21d9c2750aa202f42b4815f0a060ecc1da87830fa20c3c3ee43b58aa23bd472683b4861f0ee46e18233066a0c3a1dac5690506140c41683df1ae2013c3158007116a0cec22d84e110e90ece13a8551017a15a40af8503168e0dc615d87bb0f8e1e0419a823307720c3e5bc831684eb02f41878723032e05e413a83318f6a02441e1828684eb05e477a8a67030e065c281855d078e0a0c00387bf1ae209d42c3432d9dea129449887be861f1c8c05e852d0ad21cfc2a8832d168e0c3a196c5690e7e057c190c2d917d62fec398430f8f760ee45c7415f861e17e40bc85ef02be07343c0430f8c020a0c1878723193629a46628320861f140c30083170ad218042dd83350d52057c15dcc350f75092634180bc848f0c0439f42378e7e08265c6872683f701b407841f58316001a0f0c31707760e520c2c78f0e6d053e15d849a82672b4c4cd41319a5e0b6a079cb8f071d035e2d385311d2e13d41e78184818f1a0424e40bd968e002202cc29d062d00e63b9862c806f17f4396401d8c56001a004c0390e5600243a08059006e007404a85771c3a17e40c68cb100ca078433e865905d6035a00ec059003a1c8c2818265006e06340de80bd026204cc06386590bce35c41fb40c7806e0e5425484890662091a05ec71d017900de281867907c231b200ec0590e4622d413281310a06031c09980bf003a0684658806503c2196440f401d83ea140c13280bf0262112c29282eb0cfa053c1878c6d07c613b4658833b003a179c5b28743097203ca00ec395065a0ecc38f801d03f60ed401b41f58a06099405f809914f207841f184ff04ca026414741e180ca103c32c84a88267112c0f040c784ca04c428185f9183a092410480bf017a0eec32c84ed079902f62548395069e0c5a02cc265017a112c02c80950aee383470e835f031a32c403286a1067a2b7c2074059817a112c1328503026606340de817700b2115455b823708ca17440fa80c70be20fda02cc1bd031a1c8c22586d504ca140c60e847103721c7410485f1072a0fdc07a847f08c210bc0588059009504ce39180bd0896117c09981c9046e201c1b88d6f100508de11b85fb1ade1fc222fc6630a06117c45485e888bf) (ReplayFast.packedGroup 6 0x14004848b00fa0a0c2818d711b121e3c452827301f500de01b800905060014281843307be35c4260874900ba140c00482831ae2097401c806100f901760048039000a10cc0a7800100fa0a0c0b9855d0e5602f434f855f00ba0e541d3869d01f6126202ec48501f61e3a000c009000a01745ea8001087a056403dc0910d09000600482d9001201740418001058e2f54141850301661c2405c835f010e0d241d3839507c21214034837d0aa61e4403d408780120a0c28180868173002400282e7087e155c2b6859904fa0e52059c05d010600040048bd500fa0a0c281827502be1eec3c0835f077208cc302858d010f1a746d4843110e500060048bd5000201f414180050a0605042ae83c7045a0d7c2af85530086153c1e8822918ae179c090804b072a12fc3614083801201745ea8283000a140c2198d710166020c1a483a7072a121425d8049114e1e3c37e830901e1020e03e80090506140c34e8da9092a0e542f3817514e2162a02ec009063a00140598083087a1b6c16c86850efe01c4223805d0dfd020e059800900fa020c05c808705b21b9c11240b981060024059807d0506140c6b8825d05b20186030889303dd020e059800901720e9c01b855d000a05cc00082830a0635c40418277030e04c205cc1230aca05e45aa4083800a020c21980b8824715740028173000208942198123074e1014242827d114a0d0c098cd3f036204a62f8821f03c5048e00284330aba140c2b28561067220ac63780b995b224ec39240b3858e0022043cab90f0500e6002843307be130401c407d8012021c00486010b7602cc03e828b01721aa42f7873f168e1ee43da87810f6e0bc450e407d816602e400486a900c21cbc398807d193502f636f86988173331400440b38ee2002201cc5031065002601c80bd024602cc004806d0e6209e40568ca681631cfc05c8862815b01b400285030bc214c460b854f01620d7c2a880ad058902c60028433016102ce0918039017a02cc062c73f00da0312059c5030bc214c41c883050cea305c2a780310bd2134c0598006824702f40368039000a032c094843d03061b4c0ac8175066612a43ad8123022e02543214123800a01b409182aa82531d0401c80bd026204a400480cb026e01b40b1c0b90e7d04de2818531072212f2094c0cb000a056c281826d02c619f439c89530146029c0948c6082631d043ba81a705b5048e2dd82150aa103460da8566818f0fbc2ab819081732e342ce81d0815b005c0d14091896211fc27a407b8a06154c61d854e807302f401c8741001201b413c807b046e001421e806d0a0614c433f80b106be154c2a7804d037e182c30481c70ea101ee004813300da09e403d80ad012202c62988503072201b400280ab07be109c260896b08c216b41ca81a3037a0fe2056c06d04f20014219809193360d7c2c6804c80f70014173843f0b762a3c197406d800a05040894039800a02f401c806d01221cfc03d80ac8123001421e853103b60c1433a80ab07be02c40c5842712da229426e84db0c4d01b601c8005017a1b5c036873f012202b608980c481230024002843f0aa205e40c5819f196233d42e0406d800a076c1828539024500ee04a85f91c3900e63a080bd001200e4056829d0cc609e4326800502b6004c2dd835f00762e34026882d133612ac2ca85a51986221a026c52b0e8a14a201dc5030f1a06a42e98d6f0b6e153a01cc29d017a00140ad81db0b760d7c28185e90eea00244b58131021e02440b440058076013401c872300da001439880b9000a1cc45ea828319ee164c20240b98076013401c872300da0a0c1518503019600045ea877102ea1b0436185d3094e02e42c683490e7e28cc0b540b9850608b434e8465099101b601d804d00721c8c05c82830a0612d40368cf703fe101205cc03b009a00e439185030172031c1a483a7026d031e01d804d007202e414182a30a0616ec073828b05761e043dc87c7066a02fc0e540b9810e0a0c15182d917aa09d43c084f70466174c63c85c30b761eea01cc72300120014398803b020a00e40048063839a1c9a01cc009000a1cc4004804d0076032c01c81830da605d428f80090a0612a418b81790a5e17a465889a112d602e4325403980760134031834f077607d406380d1102a0e545128dc307c219e467983351b7a00e2063c04d1a12031c735803b0a0636f43258271072a001c0d2809683eb0eec1a785030aa2062c0cf8cb1072a001c33c88ba818f19e41ca4063820a018c28185e912d6031c32586590cf212a4200831680c7140c3cb80630bd225ac063864b0cb219e433e84a913061e12063c3e1196211c40de818b0e3a0e52031c58d069e0eec432839502c61e12026c0630e46013406341e5822a0fd2026c005009a1cc20e6c17b039905ae00283950786058c6e040c78076018c39180870a06031c0b58349074e079409bc39507c207fc1eb81370f7107960f282d9080608cc0e7416b80220a0c151808701ce29a43c087b90f8e2fec50e8e6905e5031e01d80630a06031c1a483a702d61caa0f2c3a706920a0c15185030f0205ae0ff8394818f00ec391808705060a8c2dd80c701ce1e045f687b881cf0a0c151806507c613b427f8568818f140c16c80010f020aec3e3833518ea02fe0bc8316810f0a0c043847104de06f40c5871d1cd6)) (q (ReplayFast.packedGroup 6 0x3cc25a815f00221cfc141808b09261a741d38731072a139c2588441029a13d2079c4b505061804079821281e3015c00080110e7e1cd425a815f050633147348adb0f021ee40968a1c8117000439a8adb00021cd43da87810f7202cc119816501e1015e25a815f00220a0c28180870116056c18c886d0a0212e435f85e7072a120402b8e0509ea0fa41ea859706f2001c0c3852c811712d4043855d0bde0004008873f0e6a057c281808b041a2d1c2c684b50f7202cc2028f11090212c43cd8b2a811712d42f780110e7e057c141808b0f9e08d418f812d85de04b2045c08b096a39a4158800100221cfc39a87fd0bde000439a82830f721adc11a816587b60c7c17786c3094e105a09bc02300d603b43b88137058e14dc116872b0ffa1dc438481370002224c3c5415f85060d2476d4137845a1dc425a82830002140c2ae80870abe3b440ad8309024224240af8137041a0e9c1ca84810962008400383e91d1a0f5a0afc597008600b4372415b896a0a0c096c6c302ea04b2045c2b3011503b6000802300d600440768060827b00440304137830e1172076c02300d603b4000813702ca08b4593815b058e04f40af41658f060b1c29f415b8f7a053e55e878a826f008c035822d0db6000414185030aba157c09b8159058e053c10683a702b61f4c3da83950f9a01e4084858504461f520adc22d02b6262c0afc7fd0f6d056e000898b0fcd053e00085030b2e11040178b1f028f242c050413780d61c8c00080d5045903b600880010ee20182035c7410002008c07680310e7e1cd4035847715ae133403580010e6a317c0c0406b899a201c00084cd004603b4018873f00d604dc60e859d0e6a02ec43282cf0fc501ae266802301da00c403580010e6a11dc39f85030d1a2b4419a85c680d70004266802301da00c439f8c1d0b3a01ac39a4137800200c439f873505ae04c623b812995ae23e2091c2590e5d01ae4328807059601ac3a740ed81da1d0208fc001021503b600080ed021730ac39a40ed8e5a133416b8001100e23ac14f40318bc214c41ce80310792144c2d580ec820f2c2400741018b4e094c3288ee90b220bea07fcb8d0e7d03d63c58b8d104103ce28185e70cb20eec15e80c681e3155c28187bf05a20ff45a683750c0e1c3a077c72d04be18ba073c4830dc1034e2ab85a7145a0f2423a85ab0dc103463a0831d12fe003a062c5a70792093418286268063031428185e1073a0e8c01840c58a0617841ce841e81671dec3dc408b8a060ff41ae808b1d6502b65438722808b114c24f402380461334056804501661aa41b787308167000439a846f0a06118c0cb873f0a5a0cd457480b314121f3c3ea8135050a28e43e840b3832e14b419a80010a06118c39f873508de0a0c07983f107b218ac1eb86f304d6001c2df87f71c2e1f92022c02317d61332011c045004600040568735018a02cc3cb8aed100903160568045004613342ac873f19262014049ca8d18be1f8a022c4cd00021cd402287df100e307a022c0ad0e621334329889b100e1cba011c4cd015a01142ae8197010e024c2ae8197006e00042cd85a90362001c2df85b90046164422180c51b9e099c1758210818b140c1c783ab011a03bc0698d6b0842153a049c0010e6a140c049810a817323dc0bc8335062d02b626682d9099a02b400788f90e8202ce23785031ad22b442c6859d066a1cfc2988338815b0b5c2664093871e0c9c19a858d08da2b3c5a040918bc21b2c0a3851304ae131a043c5eb01a101f6380833e808b0114036c001052d018639a873f0a1e1cc2026c41b0e61011600e82d90999007600e8740806f065c2b2401d9852003e00087348013140c2ab82d4800b2c6416d400180fa00241418005000201b401b801d008a02e4007848b087a3bec00886850a0e1b6c39f873112ca001c13781bd1b7a03d42e98325025e0c7c30182ef076e0abc05383b0808b002401b840501cd0076002850308660f7c6b884c112d5003e000807d001e02b40628009006e01b403e8283000a056c5ea80410986047c0228100801f00240008283006e00741ff8423001e1cfc24c8465017201b439886bb026a05f2007c00100120a0c01b801d07fe1254007825d072a13840bc827f0e55003e05c80050002056c1af806d001200dc00e875907ae1014083800f07b212dc0038179037a36d439584e913421fa200ec001000a0134137801c809b0024000803700fa01b405c828300c20d7c02683d7058e0f64002835f09d21efc0a88083940e1fa2026c283080a1a74026869e80c30014281843302ca35c201bc283000a0f842428dbd07ae0076138801d000d000601b8009000a0004266820302e60d7c02e8875000a05cc02e8061095202542078ebf07c613fc1a480fe80c3001404a82830a060f842428c2d07ae18ac22d800680bb140c1d38430803b024c22d400180120a0c002850308660f7c2608001009e0072000c005001200e4281843307be13041418d71000201f44a680fa807312643c74037800201f4004803703a600e41af805d00c21cc416681eb0e4d0186004803703a60044000803906be017439f8731168e018201ac5070816267401a86f880c31ed43c082f514390176002848b087a141c0088efb0a06157402e84050aca1584415833880bb15741c980070b6206c40c381288073) (q (ReplayFast.packedGroup 6 0x263c004c0f7014e03aa000c0230002140c004803105b20074026804f0aee0b3400784b502be0d5c0228053096a0a0c27f828d06d623fc036869d0a86136435f405381c20a0c03280011c3a1fbc51483eb1a660324079400f84ca003c02984ff051a23fc05181bf0552250c18d405384ca140c70e808b1451013e018800900020b6411f404d804600240188beb00021cd4141806507b211bc026807107e501360008023001200c4141806507b200745f5804d0a06387403684ff009e110a026c0530e690076011803100120a0c03283d904ca0b6400085030aae16fc026801d008a0cd403084410b6a01b404083eb09fe001c07982cd011706f43d2406d9c3a033c05184fe80c3000439a80fd0e45011619c838f01e213fa00ec04d006200242df856d0c26155c011828300ca099416c80010a060114030829701160b34036869d074e03c400e406d859a16fc2b686130aae099414185030d2e14141008007014630b415483950d660d4a030c0010e6a0a0c03283d900a72e7c391404d80622fac004401d800e07f427f8e6e801f003c00e4031806201340118053001e002439580bd051100c6030804d0046014c0078009050600042ab80310e62106c47584410b6a12d404580f30a920fac25c8dbd0fb6012c00383cb069a0e2a030c001009a1cd4011805300120a0c300806d0166031c03c80b900c212d4559869c80c302f400080608173000439a80790a0602e40cd40c78c02000439a800f05061ee43c0841b040a143c25a815f0d3a120450e839505de05d2059c60100020a0c281856d0ab604640c5896b000e0f5c1f483950e6223ac2f3820b0b1501b664d8008809b008c029800f00020024148804d058e1dc4395801f00da0984317406d80f238643c2406b99fa007a029c001047e013400080d50e4501361168008806309c43a283d70ab60fa4202400980460024018804d001e014c03587270166201403685590bf21cfc70e8a29018e3462036c57700da001c0de873905d502ce0358053019a01b42bb80b300e2001c0c68e1c819b17e470e807101670004048caa70e6901b613280a30aaa0baa035c0530002047c0e040538aee09943a0811f019623bc05982a8809b1d0401880010e6a0c34391403180460024026800f011a387416b8c1d0e4e05e40188e85100900c60048023009a023470e8179001e1c9c035805300621cfc0e58c1d191a0b2a029c0010012008c026808d05ae1cd470e818d001e30742bb806b04ca140c39880cd03aa3b0439f85e10a62022c2a7804b000e028c2a38ad505520ddc0298055009e1abc312406b8012000416b8296809b002400084e705ae1cc200ec265036e0b8c292853b174d002600e802300d60004004804d00621cfc398800f19250076004806c801f044c01785a0801301ac0118009003a1d0408380130f921e0404887bb001e045c0a285cb0f8d024600087bd08ee02443e38c2701631edc56b8774803b0024011806b0026000400e80b101a205243a08c2b01e902c600089930f79003e00087bd0eea021a004c02300d6004c0a58009001e096416d80b101a5035e50387f081a71f2401bc7c7191a1eda007c0cb07ce10740b04009801201ac011872b001e1d0416d813302960c7414880010a0614c412c801f03da00dc1af854f149214c428185530a9e08a412b860d1a9e14a201bc013015610dc01b804716d1007e38c8156801f1d04395806b05b6008c009800f08da2a6a007c023052200040ab889301ae098459b87e6801301ac01180090e82155c04580910196052c009800f0da60f9416d817504b6039c0ae400f8122003c00f873f1d820b6a059c1bd142d007e009800101ea0b6a007c14b003e2ce404880010f7a0b6c007816c803f10e4095400f9d821f1a004c74100d602cc00480d3001e1cfc6b7894a801302cc0358c290046004c000850301ae007c0558d77001203d408c8ae681af000432b881881671934035802300021ef40b6806b004600043de866301662d042ce82da816700043de873f003e30c43df406b80d6000439a80b30e4600043cc406b80d61d02045c5030bd60472035c06b0e56003c23b80011a622ab2043cc270f6d01ae011806b00020414395808b00620b6c04380f481171cac000873516161c8a043c31d03da054c00080ad04c2096441d406b80d6047c3a0406b8002139c398801d0002008c0a982590e5601ac4118bbd0e4501ae043806b1295021e331864d00022adc232813b068a1e2a035cd6f0cc619344cd8ab707421654234871119de221a02ec6d30cf212c4303866c80af12c424184f4806f3b4421b80d68047008c0358057040a0b6401b808b096a057c02e8087072a12d4102828309621b0c39380c785de287202ec4b500ba031c2a280ec81e712d41418481096213d436e86be810f12d40af8787010e0e52076c5e7032233c41a94087896a0a0c24084b10d3a1afc2e985c2806f008c035805705b2004414185030bde00dc1a483a7011612d404382cd03fa03b407880070b7e0e5424084b10d8621b4280817e81e30a0c616840481db065c2818269041d022e03580570002008c16c813c80af008c035801101da12d40af813700ae03c40ad886d01e6022c1ea80fb004612d40af82830002124c34e83a70e620e5427384b1029a3812045c02300d603b4000813700ae) (ReplayFast.packedGroup 6 0x1cac021877119fa003c3c582c70e5100b6016873e80c31dc40074049801e0b64024405d8f6e04543c2404980921c8c007822d00ae035202cc3970b3d015e00786db02be0a0c29a817114d1012639180c1008708b4007402f80ea0002016c2e7001e0d6400b40238eae2d143f4401785061b6417e8779067218a4022400f801e1d0200ac0b500cd003e00b800f002a000447c863700920d8c02b873f0b3a06cc0114015802e003c08680010c6e00b2007c017005e003a004c1590026032c08b818307ca1dd411d824b131e353c004400f801e005401180430026045c04040438086008c39a847716122b5c3ba804c80070b240014049802a1b4c0ac844100460ff427a8edd00ba128a021c00100920182007c001002a008c2c0853500860564065810f022e0f943ba800e80870054220867f0e7e0fb4369804300b22d1c1104059802a093c56b404380021604393402f802e008c0218059010d000e0178b1f0006051a043cd6f01031dd439a8b09010d01d649a87b480b3186c1738043002a35bc3198059156e067c2328cb10b89010e0008015008600b6016806186c61cfc02bc0150882008c51683c906b2128428c8451094500b600a84410e7e28b41e485a70059010e33f873e802f005c03080570e6a010c09880228087000439f804906c6010c1ac80150792008c369873508ee01d43ab874714822ba403883350af602043a680cb030638744778395116208a428940818b12319c31240758092008c39a847700ea290439b4043802a0dfc0e38042805b3b7c0e3802c80fb08a42fa4061802a015c00b80230e6a014e23b86d31612248c3a587b70d720bfc33e81f90f7d010e00a83c901461b4c01180e506fe119c7688355008638140eb86e280930054369843507fa3adc090804903f219641ca80530e7d015e55b8017004611dc39a404f8eea1f9a016c9ad0bd9005e00080150a6a19fc21d804f06c6005c016805708ca1224030846505ce020404d80890d2a01f2040c2e7188601f62e3868c80c30b9c1ca831100c2022427f83170b1a0b04577868a80c30b9c32187dd058224bc3f840578da6015c21d853505ce17142a682170c8a192432083e309fe026c288806102360e0c72584fa80c300042bf857902ee13dc3608307038900b63318ca1002a10ec00b85c50a9a191403e40178002013c1b18015087619fc29a82e7004600b4030801708ca1224040808b171a2ab4560807102f2310c0f0408b8eba0e540398311022a0a1c28f80be81031f1c49180b0802f0054369843b0a6a0b9c01185c50a9a191432083e3013a002c00b8e5507060c5c09083bd13ae1b02016c001009e0d8c00a802300c20204232872b005a33043a3402d802a1224369843b0a6a0b9c1648387070200b426d81210d8e0e542bc848e810310ec17385c50a9a19141f18071013a165c00b878109e60c5a030c0150046198c650866308760b9c2e2854d0c8a0f8c04e801711520c5a027c01500c2013a03ec08905ce13fc02c406195be126a027c43b07be049429a86d307fa3adc1ca81210a15005600a8740804b10fc1738060802b008c0408365002a18dc239868d11f2169439a8ad100fa0eb200ac08100460d94012804f08e62adc6fd8001002611cc3de8a8b0d1a2b4400a86650cce0e7c39f80df0719013e30d82e708e62a2c34686690b1a0c5c0bc8ac1009e0b0a012c00100460094693847302210096012874080c30d642ba40258102008c045802308e6009455b80610431009621c8023015200ac0558155121a25ac01280d900e20242054c0010c9e11cc4c382990f6a33f43e940618d960d6434686890b1a198417b812101520182045c4390c6e0f7c260808b005602ac4b581dc811718ec03883df08e634bc5568c6f009a19f424e40818e4603040114057832e16f402b8647116a0a3a02bc1970b65012e038872b08e62ab2018c87914ca0c0c0658ea70989008e16b87410062008c2208153063a02b416d808101161b4c02b80b30e562e340f68e4302ba13d41de84b9072a012c32c8323157a1f72059c6d3145a0f241ac869b1d51022e056808b01fe35bc3e3408b8cc6110451683c90b4e0d6428c81c70c3a129c2e9850c810302b40e480b301160202059c441011e29e42a6408b811602b616d80ad0e7e09640dd40ad863a19fc51683c90b4e120c4ec8e0a80470b5c01140a7887629e404c854c80471d04018802303920b6c3958b8d02f6029c3ae81ab01ea10ec53c8cf50a99029e0bd808b03561c8a045c67f04b21ca2011c0310e56008c16d872702a61a4c045813281470d64062402385b6008c053873f01461d1c63b8782814f167434386350159028e18e81ed02a60dfc1e485a70b1a028a011c0230f161e0c173843b14f224c4208402382a6029c39f859d0d0e1a3412c86350cd2119414087e700e2008a053c37f0792169c2c681c701470f041aa8e05072a266c258408b80020b241bf85a704a60f040288332807f00040658013007e1b2c07c402b81561b1421c802b1abe3802032c35900c9020607a87bc80cb0b9c21f808f09e215ec2e44061935a07a4025403184b200c43a0846d15f9014e31f841280631cd416b8030809f16342ce856f0f8d01363da892f0f6d0116188839480631d04173872b06b6048a011c5bd05ce0fec2078199196100762bc820c801f)))) (q (q (ReplayFast.packedGroup 6 0x6600c801f866e000200cc005003200846b782da8033003c39581cd0e56003c002801f0e7e000400186630c9e0d842d3877505b630ac23580231336006455b85af0ec61d5435184a71155006633180731982030c232812f0031009e18285a705de0c0c22b86a5079e063a00cca271119003e00780190e7e1c9c00282470062133200ccc890001003e00080050e56003c2fb8019004e1e3450c8d910fd21dd409982c7105d009e0138727002600b46b7802b007a055c3ef8079058e22043e6403d800236443fe87e7058e208a016c0011ade00ac00183611a1600f43ef802d0f2d00f636d81090d0900b621b83df0982056412f887704fe01c40bc89f706e6158c20682390952122c05282ed062206b4003402b800208b43cb80130fbe364401440278ee21d0416d80218002198c5d9846b0b1e11e446a40198e6e000400785d50e56001400c80210e4601cc14086390d9900861168021000217546b7875f104601dc3358059155e143422684ad08fa1c2c38a4021845a10bc1ef8a79081601c46b7802a80330b6c3b8872b00321d04331868908ee1d545a2804e80330b6c3b8800f0e820004002800306c2000433183df085e17542868689094e119421585631cb6017c04e400f8e56001439f80110b4e003c00c802700021cfc008800306c210dc010802d0f2e00f4615878a807b198c68583df007a1e0a016c011048e0402010c43702b21cfc2d3801100060c74016879700421e2c0f680ef09f602ac1e78b68805b091c129802d0439006600780050e7e169c0088019004f20bc3c6824704a6009a00cc00f0e7e1cac00c8727000a091c1298031000a0044021875f18f61f7a021c005005900c62d38003006218c201ec25f199900b62d380268033003c002873f0e561c9c0a985a7048e00640164031800201441e0830a805b094c12385a70022009c3af882300ee00ae440802984b21fca013c6630d12266c66883a10b1a187c2e9850d089a2352007c001000a1cfc2d3872b060a0934013815900521e3412381930026187c0078332805300040ac80bb0e7e169c008800306c20c7421b80290f2e25fc3b28b4680530004126830500060d8412381930026187c2c8842900560ccc0f18029000e0f7c2c18b10804f1cac39f80050006009c405802d0f19009e00082db000a1cfc008800306c2009c01687970cc62c2455b899b08d61e2c2d7842f045e22aa016c5a70a120db428a40278b4e000c3a9878900e6145443b8281079e0cac3e8402194f21e3a00cc42f07be29e472d84f5082a12bc18a8017830e16b2007c407005100160108001004e001400b800f00260372007c027001e1cac16387090c5e1dc200bc027000a2f54116877105061cfc34782c700321c8c27b80410bba114401680310d1e0bf411680170cee0e9424f402d8d1e0e5424a8a3b0f79006601380050ee21cfc163872b0e1200b413f817b1a4200643a3402d97aa0bf4163868f045a091c129861f0bba00b43a68b450f9900b663d88750ffa1d52013c005005a00f439f80010196004c3658026807b00145a38001007a1f243da8473151a1edc3ba8cc319a21a342d287110e36176201ecb4704b20132016c00500861334024873f007a0efc365847315162afc3468661005a16340208677094e355a024c4cd00861cac39f800501961b2c0318003048e094c1998541027d010e16d8005007a2894391403d8f921f1c3a586cb151a32b43db84a700fd00b63cb8d090e8d006e10683a906710016002801b047a1caa015c00100061cfc12382530326142418281e30272113a00dc97b000b1cd400284cd00361cac000800306c2342c32f81510ee20b1c041401b800a1334015872b004200b43b882c7003600c65a2805c805b1264347873e80571cac010801785061cfc123868f05be0ffc00b401f80061cca002c72b000a007c00180b7039a1e5a00fc021003e1cd2010c0031c99007e58c8001099a000c009801f0e7e091c129865f0a66096439b872f04c2220413f807102f2101c0108465124638e2010c3df012e01a41a3896b000e02bc1ca80e900dd007e00082470e7e094c299865500060d843e4865f0f7e0c4c0038021078e191c537400f8002000c39f82470db20bf434782530c4e0e941e94003801e0b64015805700920564220800f0db608b43b880030522004c1638205006200f400f80791c3200043c2866f005a089c5c5403d8f021edc119802c80630004024802b0c320d8c00981590882015c00786db045a1dc40088283019613dc1f2803d043e0b8412d87db06a239541a680a0805b000433785d51766129c5ad84f8800700ac02b800f045a1dc43958003058e00b43fe8536805b053c3e940038002012401581590882015c0078003045900ae01582d9001d00ae0008049001e0a0c2668013005a17dc0158bd50ee2032c27b80410ba6129c01e80310086130c15083930d3a2e54116858d066628cc0978b850f15010e05583c504520ab2018c00f05ce10fc7538031098500f60a182e880630a0c1ef803106f61ab2015c02d009213340098291001e00f4395802b00c23244035878b05622cdc56281f28057000401e864f029600ac4d8403d801e0d941f6843f0e56010c1638c910002004c327803d09fa1e12021c00f0c360b9c30084d5023232c40d7402d809213340168013001e) (ReplayFast.packedGroup 6 0x24005873f0cfe00540e48373000a10f4453850716d61044634895f000e12a400b800f1d0e00241e0800b087a06e42e781f11e22183c30884fa802f0004004800b087a102c1ec85630c9e10643df400f8012002c21e88a70ac600d2005c0170042003c3548005046a290c0054021802e003c354800b000a04d452980090032005a00ec2bf0fbd002e005874117d6005e00e8017004d0076013800500422bb400e40218002001439f864f0016125c01081350e56003c2168cd704a9009e3938027001200042c08e4c804f009c39f8005001e0bf4395842d0dbe11943938135048e0c9474484d6804f0024047801d001e00e424c8025024e009c4fe8788804f002400f8a18804b002421f854c8043002c3b4401d8e7e003c24c842d0e55003e3a0800b8016003c00e80210d76002c007802108e62b5c001800b001e024c010c003004a1cc200ec00f00160074013802100120074005800f004e04d40ce8c5f08e62a3451c87e4804f002400180950f0e175c54687e2803b003c005801d004b3074010c2350b3a1a3419284cf165500760048003012a1e1c2eb8c1d191a1f8a007c0010c9e002c00e8005001e0082011cd7f0d1100866108c1c803b00240058019812a1c9c006c00100121cfc2d481e7117a196a005c009001a002c00a80178392324c00240158e56007c0008009002a0d840a88b46802b002431d81410f19002e004800b001b012c047400b8016008c000864f001a003e6bf8a8a801b007c39f800f001a1cda007c009156e11940c2400b800a002c007872b1516290c31a827f040e3592007c7270e7e091c0178001001201941b083df08661304214876d0d2a005c003400b800a002c239813519862a2c19284d70cca35941cd86fa8017002c39f802f001b0004004802506c20c141ef8433098210a43b6840d000e12a42ee865903e1002e0048d2f156e11943c78384801300142738723000a20d40048beb0e820014004800d001e29e440380a70132158c1f68cd1002a3084000864f0016248c3c2401580122fac006800f14f2201c0538cd10132158c1f685250e66004c000864f18c61f541cc868880271f2c002400f8e462f64002400d983a0022005c78907321e32004c389000b1cc4001c02b00020054002801904ca000c005857700260564006800901960f9401f82a712e2086c2b88695116213aa004c00b001a042c004400d802a001400c8095056a10f40878643031a20aa005c00b000a003416b800f0e6a11dc094873e801f002c0078001002a000c1b0829b001a0064002826501960aa447c801d01122e9449c87a107c9007600080050032099406582a7002a1b4c70e818d034222c4658821b04520f9436384df09c6102a007c00b003200142928195116900360008005002a006406582d704ca0a9c2fb800d001e007445881c305c2027c70e401d8032032c00a81830da6090c2f283e509ee1b1c32c84e500420e52007c0010bee00540068019000a099406582a90da6060c001836105360074007828d01122e9434a8939097216b41f28615004d0076002847b0a4d003e00080050032099406582a7002a1b4c70e818d116232c412180db0032001470e80150816103c277833d0686189a005c00f0e7e007400288f900161c9c3318966803b003c6088015805600040028019002a007436582d71516198433987a8803b09440024015800a0054131400b800a00640018197080e124412983010a361494014800b0c4a015401940198e5a00043278899003a1cba006c6cb000a000c0cb824704a6146c00c81d90666011c5498033001a0a3a00cc329003100ae1318004801f198c61b800e805301f4000401d8582001200acd2f0011003e47c800480130b5c002c001000a000c007801502b21334009803f0ae200ac0188009000205641f2803f03061b4c001828302be00a427b8045003a2e52004c02b0026002416d825910c500ae0ac803f00261a0c00482db04b2058c01b4029887a01ea00dc0010cba174c00f801b07fa10dc3e08424803720bc008882c802b003c002802d0e461334018801b002a00ac014822d058e0792014c0290f2d00ae3b882db168a1dd43f94015802a1a4c01582830dda0bb2018c001000a060c36980030f920a0c008815f080a00540228a690ae20832016c00100060014007802d06c2014c39a829b005f007c39b402d8e56133400d800f000a1a4c10482da8057032c3698245016a0cca00dc72b0036148c391402781961b1c02085dd0c7e12a418b401b8e56006c16d8a07024500861aa862280371c9c39f800f000a133400180cb0c61006612986d302420f3c33b8625038e178a007c005001e006400d802100563244000802100060d843e4802f058e1edc337800119122ecc01387be8057000401085d50c9e000c1b0831d0ee22b943ba87f30cde322435182dd004f129c75c4021831205bc010884b058e035a010c01102f607244318abd0fbe0be45e28ee8803700640078005003635bc00d82db00023224010401b8036008e0e6872a80371cac39f80010cc6193c1268b47004e3ba200cc001001e072400280030032008c2fb85d50ae205bc11985ff0b1a00a414186db14d21a7400d815f09020112014cc910f91008e0028723004600a408a81888053008c11687c9140e00a2011c2db0ee21f243918b450edd)) (q (ReplayFast.packedGroup 4 0x1d0400580010c9e021429e400f8022106c3dc842d08ca2a4464d400b8e6a001e002800f0016324c003400b80120254005843d0c41001e00480010016003c04a8373087a005c0e4800700223bec245840509fe00944af8571064d001e00c80071842005a003c00100060024003801700320724007800b033a30741b080150206212c1ce801a802b002400080070016003c0ce83610536307462f803b0c9e11ac00e8c6300290076497801f0fd1001e00b8019001600741a5800900022f7c11881c90016003c04a8373087a2b7c18f827b114e141c5b5800705ea266c254806d09fe1f342c681f6803b002400c800f0076317c2a5801d0002003c3278c1d0ce2266c55b846b0b5d006600180170016134440180010006002c33f836100320a6c00f87fa8033000c005867f0fee0024000800300320724005800f012a0dcc327843d07da266c55b8cd10b1a11946c4827b114e141c5b587fb095213fc003806d073207dc17540198012000c007803b18be1f3c49787e2802f002400c800e802b1474000400f8002003c39580710502193c665400f80020024005843d06e600540e480170506004477d848b0d0a0094283841112be003c25a8571000e12a4202832702ce162c2f9822b11e1005e00a81c9000a324c00b8741000211943278022802f) (q (ReplayFast.packedGroup 3 0x5c0cb8e1d1321000e0008011001e000c2ce8c8d000d002e00a8ad6800f0b2c00a868c800300140088c210e4e1cfc007801b032e091c2038001001a1a540388463000e0c9c3a0801d091a185c0058241137a0e54259801e8023003c3548011001e317c3a0801515f9006600c8af680233074007c005001e00446494009811a002200fc691001100760ef8008800300240f38000803716a400440198aee0022003c00709d5002e535800a802f193c000401588ee002a001c0031009004600580010c9e2b34004872b00b62d1a007c00f099a001400884870e550046000800b0012193c071400f800e000c005873f001e) (ReplayFast.packedGroup 1 0x440008005046a073c0088001000a08d418f82ef001e1c9c00d80190006003c16680130e59000e00180110002002c3a040038002000c649800f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482595 : (runProg 6 (evenMask 217) (s2482595,get4 s2482595 0) p2482595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h28 h44 h52 h58 h64 h92 h94 h122 h123 h124
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u60 := (R (R u3 Z3933 3) u124 124)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2482595 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4074,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1076,Z2150,(R (R Z2883 u64 64) u184 184)⟩,⟨Z469,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2358,(R u121 Z3150 121)⟩,⟨Z665,Z1584,(R u57 Z2499 57),Z3635⟩,⟨Z882,Z1865,(R u101 Z2738 101),Z3981⟩⟩,⟨⟨⟨Z179,Z4136,Z179,Z179⟩,(R u71 Z1167 71),Z2205,Z2908⟩,⟨Z491,Z1381,Z2378,Z3231⟩,⟨(R u71 Z742 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2573,Z3868⟩,⟨Z910,(R u37 Z1913 37),Z2770,Z4002⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4156,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1215,Z2267,(R u121 Z2940 121)⟩,⟨(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140),(R u94 Z1527 94),Z2427,(R Z3259 u123 123)⟩,⟨Z788,(R (R Z1737 u2 2) u33 33),Z2626,(R u3 Z3935 3)⟩,⟨(R Z964 u67 67),Z2050,Z2796,Z4027⟩⟩,⟨⟨(R u65 Z418 65),(R u57 Z1242 57),(R u101 Z2322 101),Z3105⟩,⟨Z626,(R u94 Z1543 94),Z2466,(R Z3312 u124 124)⟩,⟨Z808,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2680,Z3960⟩,⟨(R Z1017 u92 92),(R u121 Z2096 121),Z2837,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4105,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1102 u30 30) u150 150),(R Z2164 u122 122),Z2887⟩,⟨Z476,(R u94 Z1319 94),Z2366,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u94 Z681 94),Z1589,(R u121 Z2525 121),Z3666⟩,⟨Z895,Z1869,(R u101 Z2746 101),Z3987⟩⟩,⟨⟨⟨Z184,Z4141,Z184,Z184⟩,(R u71 Z1174 71),(R Z2220 u123 123),(R u57 Z2919 57)⟩,⟨Z526,(R (R Z1390 u92 92) u123 123),Z2385,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u71 Z749 71),(R u94 Z1635 94),Z2583,(R u3 Z3901 3)⟩,⟨Z915,(R u101 Z1936 101),Z2780,Z4010⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4161,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1221,(R Z2274 u124 124),(R u121 Z2944 121)⟩,⟨Z576,(R u94 Z1531 94),(R Z2434 u103 103),(R Z3263 u123 123)⟩,⟨Z795,Z1752,Z2633,Z3941⟩,⟨Z970,Z2054,Z2801,Z4032⟩⟩,⟨⟨(R u65 Z427 65),(R u121 Z1270 121),Z2335,(R u57 Z3112 57)⟩,⟨Z632,(R u94 Z1547 94),Z2476,Z3318⟩,⟨(R u65 Z845 65),(R (R (R (R (R Z1842 u4 4) u35 35) u44 44) u52 52) u164 164),Z2689,Z3964⟩,⟨(R Z1021 u92 92),(R u121 Z2109 121),Z2847,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4109,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u94 Z1117 94),(R Z2169 u122 122),Z2891⟩,⟨Z480,Z1341,Z2370,Z3192⟩,⟨(R u94 Z695 94),Z1594,Z2541,Z3743⟩,⟨Z902,(R u101 Z1892 101),Z2758,Z3993⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4146,(R Z188 u67 67),(R Z188 u67 67)⟩,Z1193,Z2251,(R u57 Z2923 57)⟩,⟨Z538,Z1447,Z2411,Z3245⟩,⟨Z770,(R u94 Z1647 94),(R Z2591 u122 122),(R u3 Z3909 3)⟩,⟨Z947,(R u101 Z1940 101),Z2786,Z4015⟩⟩,⟨⟨(R u71 Z365 71),Z1225,(R u101 Z2304 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z583,(R u94 Z1535 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3298⟩,⟨Z799,Z1756,(R Z2642 u123 123),Z3945⟩,⟨(R (R (R (R Z996 u4 4) u28 28) u52 52) u148 148),(R Z2058 u103 103),Z2805,Z4038⟩⟩,⟨⟨Z440,(R u121 Z1277 121),Z2343,(R u121 Z3132 121)⟩,⟨(R Z646 u69 69),Z1554,Z2482,Z3420⟩,⟨(R u65 Z853 65),Z1846,(R Z2698 u124 124),Z3972⟩,⟨Z1056,(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z2856 u103 103),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4132,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1158 71),(R (R (R (R Z2194 u11 11) u35 35) u44 44) u171 171),Z2902⟩,⟨Z485,(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155),Z2374,(R u94 Z3200 94)⟩,⟨(R u71 Z733 71),Z1600,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3816⟩,⟨Z906,(R u37 Z1907 37),Z2766,Z3998⟩⟩,⟨⟨⟨Z284,Z4151,Z284,Z284⟩,(R (R Z1205 u8 8) u23 23),Z2258,(R u57 Z2927 57)⟩,⟨(R Z545 u67 67),(R u94 Z1474 94),Z2418,Z3252⟩,⟨(R (R Z780 u8 8) u15 15),Z1726,(R (R (R Z2615 u35 35) u52 52) u179 179),(R u3 Z3925 3)⟩,⟨Z954,Z2028,Z2792,Z4019⟩⟩,⟨⟨(R u71 Z369 71),Z1229,(R u101 Z2313 101),(R u57 Z3012 57)⟩,⟨(R Z596 u92 92),(R u94 Z1539 94),Z2462,Z3305⟩,⟨Z803,(R Z1761 u97 97),Z2674,Z3953⟩,⟨Z1002,Z2064,(R (R Z2830 u23 23) u39 39),Z4044⟩⟩,⟨⟨Z459,Z1288,Z2349,(R u121 Z3142 121)⟩,⟨(R Z651 u69 69),Z1580,Z2486,Z3548⟩,⟨Z864,Z1855,(R u101 Z2729 101),Z3976⟩,⟨(R Z1070 u69 69),Z2144,Z2862,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4075,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1077,Z2154,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z470,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2359,Z3158⟩,⟨Z667,Z1585,(R u121 Z2516 121),Z3661⟩,⟨Z891,Z1866,(R u101 Z2740 101),Z3982⟩⟩,⟨⟨⟨Z181,Z4138,Z181,Z181⟩,(R u71 Z1169 71),Z2214,Z2909⟩,⟨Z522,Z1384,Z2380,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u71 Z745 71),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2577,(R u3 Z3895 3)⟩,⟨Z911,(R u101 Z1932 101),Z2771,Z4005⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4157,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1217,(R Z2270 u124 124),(R u121 Z2941 121)⟩,⟨(R (R (R (R Z572 u4 4) u28 28) u44 44) u140 140),(R u94 Z1528 94),(R Z2430 u103 103),(R Z3260 u123 123)⟩,⟨Z790,Z1749,Z2627,(R u3 Z3937 3)⟩,⟨(R Z966 u67 67),Z2051,Z2797,Z4028⟩⟩,⟨⟨(R u65 Z421 65),(R u57 Z1248 57),Z2325,(R u57 Z3106 57)⟩,⟨Z628,(R u94 Z1544 94),Z2468,(R Z3313 u124 124)⟩,⟨Z810,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2683,Z3961⟩,⟨(R Z1018 u92 92),(R u121 Z2100 121),Z2839,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4106,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u94 Z1107 94),(R Z2166 u122 122),Z2888⟩,⟨Z477,Z1322,Z2367,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u94 Z690 94),Z1590,(R u121 Z2529 121),Z3668⟩,⟨Z897,Z1870,Z2748,Z3990⟩⟩,⟨⟨⟨Z185,Z4142,Z185,Z185⟩,(R u71 Z1175 71),(R Z2221 u123 123),(R u57 Z2920 57)⟩,⟨Z529,(R (R Z1391 u92 92) u123 123),Z2388,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u71 Z751 71),(R u94 Z1636 94),Z2586,(R u3 Z3903 3)⟩,⟨Z916,(R u101 Z1937 101),Z2781,Z4011⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4163,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1222,Z2276,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z577,(R u94 Z1532 94),Z2435,Z3292⟩,⟨Z796,Z1753,Z2636,Z3942⟩,⟨(R (R (R (R Z992 u19 19) u28 28) u52 52) u148 148),Z2055,Z2802,Z4033⟩⟩,⟨⟨(R u65 Z428 65),(R u121 Z1271 121),Z2339,(R u57 Z3116 57)⟩,⟨Z635,(R u94 Z1550 94),Z2477,Z3324⟩,⟨(R u65 Z847 65),(R (R (R (R (R Z1843 u4 4) u35 35) u44 44) u52 52) u164 164),Z2692,Z3965⟩,⟨(R Z1022 u92 92),(R Z2112 u97 97),Z2850,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4110,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u94 Z1119 94),Z2170,Z2895⟩,⟨Z481,(R (R (R (R Z1362 u11 11) u19 19) u28 28) u155 155),Z2371,(R u94 Z3193 94)⟩,⟨(R u94 Z697 94),Z1595,Z2548,Z3746⟩,⟨Z903,(R u101 Z1901 101),Z2760,Z3994⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4147,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1195,Z2253,(R u57 Z2924 57)⟩,⟨(R Z540 u67 67),(R (R Z1469 u30 30) u157 157),Z2412,Z3246⟩,⟨Z771,(R Z1657 u92 92),(R Z2592 u122 122),(R u3 Z3915 3)⟩,⟨Z948,(R u101 Z1941 101),Z2788,Z4016⟩⟩,⟨⟨(R u71 Z366 71),Z1226,(R u101 Z2307 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R Z593 u92 92),(R u94 Z1536 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3299⟩,⟨Z800,Z1757,(R Z2644 u123 123),Z3948⟩,⟨Z997,(R Z2059 u103 103),Z2806,Z4041⟩⟩,⟨⟨Z452,(R u121 Z1279 121),Z2345,(R u121 Z3136 121)⟩,⟨(R Z647 u69 69),Z1557,Z2483,Z3470⟩,⟨(R u65 Z854 65),Z1848,(R Z2699 u124 124),Z3973⟩,⟨Z1058,(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z2857 u103 103),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4133,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1161 71),(R (R (R (R Z2195 u11 11) u35 35) u44 44) u171 171),Z2904⟩,⟨Z486,(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155),Z2375,(R u94 Z3204 94)⟩,⟨(R u71 Z736 71),Z1603,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3820⟩,⟨Z907,(R u37 Z1908 37),Z2767,Z3999⟩⟩,⟨⟨⟨Z287,Z4152,Z287,Z287⟩,Z1210,Z2260,(R u57 Z2928 57)⟩,⟨Z546,(R u94 Z1475 94),Z2420,Z3253⟩,⟨(R (R Z782 u8 8) u15 15),Z1729,(R (R (R Z2616 u19 19) u52 52) u179 179),(R u3 Z3927 3)⟩,⟨Z956,(R (R Z2034 u8 8) u39 39),Z2793,Z4022⟩⟩,⟨⟨(R u71 Z370 71),Z1231,(R u101 Z2316 101),(R u57 Z3013 57)⟩,⟨(R Z597 u92 92),(R u94 Z1540 94),Z2463,Z3306⟩,⟨Z804,(R Z1763 u97 97),Z2676,Z3954⟩,⟨Z1003,(R u57 Z2067 57),Z2833,Z4045⟩⟩,⟨⟨(R (R Z462 u2 2) u9 9),Z1296,Z2351,(R u121 Z3143 121)⟩,⟨Z652,Z1581,Z2487,Z3551⟩,⟨Z875,Z1856,(R u101 Z2732 101),Z3978⟩,⟨(R Z1072 u69 69),Z2145,Z2863,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4077,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1088,Z2158,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z472,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2361,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R Z675 u30 30) u142 142),Z1586,(R u121 Z2519 121),Z3663⟩,⟨Z892,Z1867,(R u101 Z2742 101),Z3983⟩⟩,⟨⟨⟨Z182,Z4139,Z182,Z182⟩,(R u71 Z1171 71),(R Z2217 u123 123),Z2910⟩,⟨Z523,(R Z1388 u92 92),Z2381,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u71 Z746 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2579,(R u3 Z3897 3)⟩,⟨Z912,(R u101 Z1933 101),Z2773,Z4008⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4158,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1219,(R Z2272 u124 124),(R u121 Z2942 121)⟩,⟨Z573,(R u94 Z1529 94),(R Z2432 u103 103),Z3261⟩,⟨Z791,Z1750,Z2630,Z3939⟩,⟨(R Z968 u67 67),Z2052,Z2798,Z4029⟩⟩,⟨⟨(R u65 Z422 65),(R u121 Z1265 121),Z2329,(R u57 Z3110 57)⟩,⟨Z629,(R u94 Z1545 94),Z2470,(R Z3315 u124 124)⟩,⟨(R u65 Z840 65),Z1818,Z2685,Z3962⟩,⟨Z1019,(R u121 Z2102 121),Z2841,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4107,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u94 Z1113 94),(R Z2167 u122 122),Z2889⟩,⟨Z478,(R u94 Z1331 94),Z2368,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u94 Z692 94),Z1591,(R u121 Z2532 121),Z3670⟩,⟨Z899,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2753,Z3991⟩⟩,⟨⟨⟨Z186,Z4143,Z186,Z186⟩,Z1177,(R Z2222 u123 123),(R u57 Z2921 57)⟩,⟨Z531,(R (R Z1392 u92 92) u123 123),(R (R Z2404 u15 15) u39 39),Z3240⟩,⟨Z754,Z1641,(R Z2588 u122 122),(R u3 Z3905 3)⟩,⟨Z944,(R u101 Z1938 101),Z2783,Z4012⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4164,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1223,(R u37 Z2278 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z579,(R u94 Z1533 94),Z2439,Z3293⟩,⟨Z797,Z1754,Z2639,Z3943⟩,⟨(R (R (R (R (R Z994 u4 4) u19 19) u28 28) u52 52) u148 148),Z2056,Z2803,Z4034⟩⟩,⟨⟨(R u65 Z430 65),(R u121 Z1274 121),Z2341,(R u57 Z3117 57)⟩,⟨Z638,(R u94 Z1551 94),Z2478,Z3328⟩,⟨(R u65 Z849 65),(R (R (R (R Z1844 u4 4) u44 44) u52 52) u164 164),(R Z2694 u124 124),Z3968⟩,⟨Z1023,Z2117,(R Z2853 u103 103),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4112,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u94 Z1120 94),(R (R (R Z2191 u35 35) u44 44) u171 171),Z2898⟩,⟨Z482,(R (R (R Z1363 u19 19) u28 28) u155 155),Z2372,Z3198⟩,⟨(R u94 Z698 94),Z1597,Z2560,Z3752⟩,⟨Z904,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2762,Z3995⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4148,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1197,Z2254,(R u57 Z2925 57)⟩,⟨(R Z541 u67 67),(R (R Z1470 u30 30) u157 157),Z2414,Z3247⟩,⟨Z774,Z1712,(R Z2593 u122 122),(R u3 Z3921 3)⟩,⟨Z950,Z1957,Z2790,Z4017⟩⟩,⟨⟨(R u71 Z367 71),Z1227,(R u101 Z2310 101),(R u57 Z3010 57)⟩,⟨Z594,(R u94 Z1537 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3300⟩,⟨Z801,Z1758,(R Z2645 u123 123),Z3951⟩,⟨Z999,(R Z2060 u103 103),Z2811,Z4042⟩⟩,⟨⟨Z453,(R u121 Z1280 121),Z2346,(R u121 Z3137 121)⟩,⟨(R Z649 u69 69),Z1560,Z2484,Z3472⟩,⟨(R u65 Z856 65),Z1849,Z2700,Z3974⟩,⟨Z1060,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z2858 u103 103),Z4064⟩⟩⟩,⟨⟨⟨⟨Z87,Z4134,Z87,Z87⟩,(R u71 Z1163 71),Z2201,Z2906⟩,⟨Z487,Z1378,Z2376,(R Z3205 u122 122)⟩,⟨(R u71 Z739 71),Z1606,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3823⟩,⟨Z908,(R u37 Z1910 37),Z2768,Z4000⟩⟩,⟨⟨⟨Z288,Z4153,Z288,Z288⟩,Z1212,Z2262,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),(R u94 Z1476 94),Z2421,Z3257⟩,⟨Z785,(R (R Z1734 u2 2) u33 33),(R (R (R (R Z2618 u19 19) u35 35) u52 52) u179 179),(R u3 Z3929 3)⟩,⟨Z958,Z2048,Z2794,Z4025⟩⟩,⟨⟨Z386,Z1235,(R u101 Z2317 101),(R u57 Z3014 57)⟩,⟨(R Z598 u92 92),(R u94 Z1541 94),Z2464,Z3310⟩,⟨Z805,Z1799,Z2677,Z3956⟩,⟨Z1009,(R u57 Z2076 57),Z2834,Z4046⟩⟩,⟨⟨(R (R Z464 u2 2) u9 9),(R (R (R Z1309 u28 28) u30 30) u154 154),Z2353,(R u121 Z3144 121)⟩,⟨Z653,Z1582,Z2488,Z3613⟩,⟨Z877,Z1859,(R u101 Z2734 101),Z3979⟩,⟨(R Z1073 u69 69),Z2147,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4078,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1089,Z2161,Z2886⟩,⟨Z473,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2362,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R Z678 u30 30) u142 142),Z1588,(R u121 Z2523 121),Z3665⟩,⟨Z894,Z1868,(R u101 Z2745 101),Z3984⟩⟩,⟨⟨⟨Z183,Z4140,Z183,Z183⟩,(R u71 Z1172 71),(R Z2219 u123 123),Z2911⟩,⟨Z525,(R (R Z1389 u92 92) u123 123),Z2382,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u71 Z748 71),(R u94 Z1634 94),Z2580,(R u3 Z3899 3)⟩,⟨Z913,(R u101 Z1934 101),Z2776,Z4009⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4160,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1220,(R Z2273 u124 124),(R u121 Z2943 121)⟩,⟨Z574,(R u94 Z1530 94),(R Z2433 u103 103),(R Z3262 u123 123)⟩,⟨Z794,Z1751,Z2632,Z3940⟩,⟨(R Z969 u67 67),Z2053,Z2799,Z4030⟩⟩,⟨⟨(R u65 Z424 65),(R u121 Z1268 121),Z2332,(R u57 Z3111 57)⟩,⟨Z631,(R u94 Z1546 94),Z2472,(R Z3316 u124 124)⟩,⟨(R u65 Z843 65),(R (R (R (R Z1839 u35 35) u44 44) u52 52) u164 164),Z2686,Z3963⟩,⟨(R Z1020 u92 92),(R u121 Z2106 121),Z2843,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4108,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u94 Z1116 94),(R Z2168 u122 122),Z2890⟩,⟨Z479,(R (R Z1338 u92 92) u122 122),Z2369,(R u94 Z3188 94)⟩,⟨(R u94 Z694 94),Z1592,(R Z2537 u97 97),Z3689⟩,⟨Z901,(R u101 Z1891 101),Z2755,Z3992⟩⟩,⟨⟨⟨Z187,Z4145,Z187,Z187⟩,Z1182,Z2250,(R u57 Z2922 57)⟩,⟨Z535,(R Z1393 u123 123),Z2409,Z3241⟩,⟨Z758,(R u94 Z1646 94),(R Z2589 u122 122),(R u3 Z3907 3)⟩,⟨Z945,(R u101 Z1939 101),Z2784,Z4013⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4167,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1224,(R u37 Z2281 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z581,(R u94 Z1534 94),Z2450,Z3294⟩,⟨Z798,Z1755,(R Z2641 u123 123),Z3944⟩,⟨(R (R (R (R (R Z995 u4 4) u19 19) u28 28) u52 52) u148 148),Z2057,Z2804,Z4035⟩⟩,⟨⟨Z436,(R u121 Z1276 121),Z2342,(R u57 Z3118 57)⟩,⟨Z641,Z1553,Z2479,Z3415⟩,⟨(R u65 Z851 65),Z1845,(R Z2697 u124 124),Z3971⟩,⟨Z1050,Z2135,(R Z2855 u103 103),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4113,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1125,(R (R (R Z2193 u11 11) u44 44) u171 171),Z2900⟩,⟨Z484,(R (R (R Z1364 u11 11) u28 28) u155 155),Z2373,(R u94 Z3199 94)⟩,⟨Z700,Z1598,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3756⟩,⟨Z905,(R u37 Z1906 37),Z2764,Z3997⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4149,(R Z192 u67 67),(R Z192 u67 67)⟩,Z1200,Z2256,(R u57 Z2926 57)⟩,⟨(R Z544 u67 67),(R (R Z1471 u30 30) u157 157),Z2415,Z3251⟩,⟨Z777,Z1724,Z2594,(R u3 Z3923 3)⟩,⟨Z952,Z2011,Z2791,Z4018⟩⟩,⟨⟨(R u71 Z368 71),Z1228,(R u101 Z2311 101),(R u57 Z3011 57)⟩,⟨(R Z595 u92 92),(R u94 Z1538 94),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3304⟩,⟨Z802,(R Z1760 u97 97),(R Z2646 u123 123),Z3952⟩,⟨Z1000,(R Z2061 u103 103),(R (R Z2829 u23 23) u39 39),Z4043⟩⟩,⟨⟨Z456,Z1282,Z2348,(R u121 Z3138 121)⟩,⟨(R Z650 u69 69),Z1566,Z2485,Z3475⟩,⟨Z859,Z1853,(R u37 Z2703 37),Z3975⟩,⟨Z1067,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2859,Z4067⟩⟩⟩,⟨⟨⟨⟨Z178,Z4135,Z178,Z178⟩,(R u71 Z1165 71),Z2203,Z2907⟩,⟨Z488,Z1379,Z2377,Z3211⟩,⟨(R u71 Z740 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2568,Z3854⟩,⟨Z909,(R u37 Z1911 37),Z2769,Z4001⟩⟩,⟨⟨⟨Z291,Z4154,Z291,Z291⟩,Z1213,Z2264,(R u121 Z2939 121)⟩,⟨(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140),Z1499,Z2424,(R Z3258 u123 123)⟩,⟨Z787,(R (R Z1735 u2 2) u33 33),(R (R (R (R Z2619 u19 19) u35 35) u52 52) u179 179),(R u3 Z3931 3)⟩,⟨Z961,Z2049,Z2795,Z4026⟩⟩,⟨⟨(R u65 Z415 65),(R u57 Z1239 57),(R u101 Z2320 101),(R u57 Z3015 57)⟩,⟨Z599,(R u94 Z1542 94),Z2465,(R Z3311 u124 124)⟩,⟨Z807,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2679,Z3958⟩,⟨Z1012,(R u121 Z2093 121),Z2836,Z4048⟩⟩,⟨⟨Z467,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2356,(R u121 Z3149 121)⟩,⟨Z663,Z1583,(R u57 Z2490 57),Z3632⟩,⟨Z879,Z1861,(R u101 Z2736 101),Z3980⟩,⟨(R Z1074 u69 69),Z2148,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4073⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482595 ok2482595)
