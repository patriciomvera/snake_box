import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2479771 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13893058618) (lf 286725) (lf 286725)) (lf 129205167022243) (lf 12396644407632502292496) (lf 141304224555201)) (node (node (lf 11879587985) (lf 123159664394326) (lf 11879587985) (lf 11879587985)) (lf 3691421747) (lf 139103322218653) (lf 3506485)) (node (lf 981871590655615122) (lf 69823350956091) (lf 61029942616103) (lf 3457393)) (node (lf 8265006124671624773776) (lf 15369609413) (lf 1076488969238724782) (lf 100066027552796))) (node (node (node (lf 2483200005) (lf 125357211287616) (lf 2483200005) (lf 2483200005)) (lf 95119232770189) (lf 12544200348022960848916) (lf 3482023)) (node (node (lf 29139004465157) (lf 138553901154406) (lf 29139004465157) (lf 29139004465157)) (lf 1396149973036711974) (lf 140202833862875) (lf 3522881)) (node (lf 8117288054694580748428) (lf 106115691372719) (lf 15638257893) (lf 3375485)) (node (lf 55528357404677) (lf 127557309087940) (lf 679987) (lf 100067101294636))) (node (node (node (lf 1155085) (lf 15302418532) (lf 1155085) (lf 1155085)) (lf 7449468971) (lf 794711) (lf 3195163)) (node (lf 99516339626117) (lf 105015911211163) (lf 6510223393) (lf 3342673)) (node (lf 10805829783) (lf 9371810785588483047582) (lf 68726792478765) (lf 11543830572)) (node (lf 125905692565637) (lf 1925315) (lf 8523833403) (lf 102266661453876))) (node (node (node (lf 9961593105864873607174) (lf 15302516836) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62125695688749) (lf 68725987057749) (lf 3309863)) (node (lf 10738647188) (lf 106115557138605) (lf 106993846205060452603936802) (lf 3424613)) (node (lf 10625756950164884652048) (lf 9445602264933595480224) (lf 1067481769849749676) (lf 14362001415)) (node (lf 11812520100) (lf 15906611405) (lf 69826438225983) (lf 12214362166)))) (node (node (node (node (lf 1204357) (lf 125356808634426) (lf 1204357) (lf 1204357)) (lf 59926672416811) (lf 1008921229322190992) (lf 141304157438144)) (node (node (lf 1204243) (lf 138552827412566) (lf 1204243) (lf 1204243)) (lf 3959873587) (lf 9298167940976811344028) (lf 3424567)) (node (lf 18143888236565) (lf 69823350956079) (lf 130857454854342) (lf 3391859)) (node (lf 6644080675) (lf 15369543813) (lf 62129856913489) (lf 13087506460))) (node (node (node (lf 13221601413) (lf 139650862661696) (lf 13221601413) (lf 13221601413)) (lf 6936768500368374268044) (lf 1761367) (lf 3162383)) (node (node (lf 10182981046450943836164) (lf 139654889193596) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 11437260579116744491030) (lf 140202699612375) (lf 3342661)) (node (lf 8117414157133615890572) (lf 140200686117023) (lf 8255283307) (lf 3473789)) (node (lf 12148056227) (lf 647245) (lf 2072757) (lf 13087637548))) (node (node (node (lf 95118293082253) (lf 1597552) (lf 95118293082253) (lf 95118293082253)) (lf 11879702695) (lf 6241869907) (lf 3391773)) (node (lf 1237015) (lf 103366643761306) (lf 141302345474257) (lf 3277149)) (node (lf 14966579355) (lf 175926223028272) (lf 68727060930637) (lf 12214919222)) (node (lf 56628540203047) (lf 7315529805) (lf 208915598884972) (lf 12080242740))) (node (node (node (lf 1302663) (lf 1695856) (lf 1302663) (lf 1302663)) (lf 62125695672337) (lf 68725718556701) (lf 3244331)) (node (lf 1310870) (lf 139101174472877) (lf 59930162520133) (lf 3424615)) (node (lf 15100813471) (lf 581699) (lf 69826572574827) (lf 15301640199)) (node (lf 15570698406) (lf 663631) (lf 1720444884026638398) (lf 116560447045686)))) (node (node (node (node (lf 1335431) (lf 139650460008506) (lf 1335431) (lf 1335431)) (lf 11068262641749675245580) (lf 102157552558725185994768402) (lf 3252619)) (node (node (lf 1812127763) (lf 15033303136) (lf 1812127763) (lf 1812127763)) (lf 169328347856932) (lf 1826911) (lf 3391803)) (node (lf 51129505521685) (lf 69823216705567) (lf 130857387475110) (lf 3375481)) (node (lf 11476983971) (lf 1630279) (lf 13577312605488510992432) (lf 117658213859356))) (node (node (node (lf 882795696851353733) (lf 1695939) (lf 882795696851353733) (lf 882795696851353733)) (lf 8707709974640019669132) (lf 122609976533143) (lf 3293455)) (node (lf 99516339626131) (lf 12752183446) (lf 9371950412022486253726) (lf 3195211)) (node (lf 4228128799) (lf 140200551866543) (lf 15906726059) (lf 3383707)) (node (lf 125906229436579) (lf 12175328519692063703106) (lf 138553767657652) (lf 117659287601196))) (node (node (node (lf 112711552966797) (lf 17047249022) (lf 112711552966797) (lf 112711552966797)) (lf 12819226795) (lf 14967087323) (lf 3277089)) (node (lf 12282159251) (lf 106115557187741) (lf 1153045214564941984) (lf 3277151)) (node (lf 8191210140627843104918) (lf 106115691421873) (lf 68726792429613) (lf 12886007872)) (node (lf 12282290339) (lf 6241755149) (lf 17249050845) (lf 123157382692916))) (node (node (node (lf 927837191354318982) (lf 17047347326) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702701) (lf 139103322218715) (lf 3457325)) (node (lf 32437539397651) (lf 139100905971869) (lf 13134568226422340206660) (lf 3309933)) (node (lf 15100813469) (lf 1630403) (lf 69826438291503) (lf 917511)) (node (lf 58827831877675) (lf 1712335) (lf 140754603065566) (lf 126456051843126)))) (node (node (node (node (lf 873787397950718084) (lf 13893107776) (lf 873787397950718084) (lf 873787397950718084)) (lf 11068532859376786243596) (lf 51132995624981) (lf 3326211)) (node (node (lf 84672462880915) (lf 15301738596) (lf 84672462880915) (lf 84672462880915)) (lf 169328347742228) (lf 69825364451415) (lf 3350935)) (node (lf 121506572230797) (lf 106115691405495) (lf 7584161895) (lf 3473785)) (node (lf 55528357404707) (lf 14027382981) (lf 1007715) (lf 10469900316))) (node (node (node (lf 581639) (lf 14362894422) (lf 581639) (lf 581639)) (lf 3288719399) (lf 14430027926) (lf 3211543)) (node (lf 14295474325) (lf 11585104751532957909034) (lf 6510338129) (lf 3342667)) (node (lf 4228112407) (lf 7084410014100092207262) (lf 62129722712165) (lf 3539327)) (node (lf 12148056197) (lf 1925325) (lf 8389615707) (lf 11543642156))) (node (node (node (lf 647185) (lf 14362992726) (lf 647185) (lf 647185)) (lf 16040583343) (lf 1810525) (lf 3227941)) (node (lf 14429905047) (lf 139100906021045) (lf 6913040483) (lf 3514795)) (node (lf 53330676293663) (lf 141300197630113) (lf 130307900350637) (lf 1105999)) (node (lf 15503646887) (lf 15906513101) (lf 16980353213) (lf 138550545711156))) (node (node (node (lf 5436088337) (lf 126458065109076) (lf 5436088337) (lf 5436088337)) (lf 11879686289) (lf 139103322218709) (lf 3375413)) (node (lf 102814874558611) (lf 1564735) (lf 13134568226422339960868) (lf 3309935)) (node (lf 12953329809) (lf 55531042021381) (lf 131407411994799) (lf 17046683655)) (node (lf 102815948431523) (lf 1712209) (lf 140203706269886) (lf 105565599039546))))) (node (node (node (node (node (lf 286739) (lf 116560715481146) (lf 286739) (lf 286739)) (lf 1053937981860438178) (lf 15101206733) (lf 141304291885280)) (node (node (lf 14027071633) (lf 125358687682646) (lf 14027071633) (lf 14027071633)) (lf 3959857203) (lf 121510330736797) (lf 3522869)) (node (lf 981886983952629915) (lf 35738356211759) (lf 13208364209916567371846) (lf 3482023)) (node (lf 1335331) (lf 13758931077) (lf 62129856946281) (lf 102265050841116))) (node (node (node (lf 4630683653) (lf 126456722931776) (lf 4630683653) (lf 4630683653)) (lf 130303739125925) (lf 14832804037) (lf 3514795)) (node (node (lf 46731190509573) (lf 139653412798566) (lf 46731190509573) (lf 46731190509573)) (lf 1396149973036711958) (lf 140202833862871) (lf 3547567)) (node (lf 8117414157133615939732) (lf 106115691372703) (lf 1908967) (lf 3391869)) (node (lf 55528894275589) (lf 15570878660) (lf 1666398938913718322) (lf 102266124582956))) (node (node (node (lf 42333143965709) (lf 15435874371) (lf 42333143965709) (lf 42333143965709)) (lf 4228243495) (lf 794709) (lf 3244315)) (node (lf 117108525670533) (lf 104466222637226) (lf 12986944728738600452128) (lf 3342675)) (node (lf 12819112095) (lf 9371806279240076607646) (lf 68727060930661) (lf 12080021511)) (node (lf 125906229436549) (lf 1925339) (lf 2072701) (lf 105565196386356))) (node (node (node (lf 1187975) (lf 15435874383) (lf 1187975) (lf 1187975)) (lf 62126769446959) (lf 68725987057741) (lf 3326247)) (node (lf 10738647188) (lf 106115557138589) (lf 1876069) (lf 3457381)) (node (lf 10805829789) (lf 1153027620231053472) (lf 1135037413930401964) (lf 14362402902)) (node (lf 127555161342116) (lf 14832738445) (lf 1720444884832075870) (lf 13087719478)))) (node (node (node (node (lf 1335429) (lf 126456320278586) (lf 1335429) (lf 1335429)) (lf 59926403964965) (lf 5839167571) (lf 3162371)) (node (node (lf 1543675923) (lf 139652339056726) (lf 1543675923) (lf 1543675923)) (lf 3691405331) (lf 9298167940976811278492) (lf 3473719)) (node (lf 51129505521691) (lf 69823350956063) (lf 130857454854310) (lf 3424627)) (node (lf 2886000675) (lf 117111747289221) (lf 62129856913457) (lf 10469629980))) (node (node (node (lf 11074183301) (lf 647235) (lf 11074183301) (lf 11074183301)) (lf 8707709976289488486564) (lf 6376054855) (lf 3211535)) (node (lf 10537312403) (lf 105015642742935) (lf 140202699579551) (lf 3227975)) (node (lf 1302559) (lf 105015911309487) (lf 7315742763) (lf 3506557)) (node (lf 15369281699) (lf 745549) (lf 1876181) (lf 11543371820))) (node (node (node (lf 112711552868493) (lf 16912449603) (lf 112711552868493) (lf 112711552868493)) (lf 12819243183) (lf 6241869851) (lf 3522845)) (node (lf 47832447049751) (lf 104466155389082) (lf 123709890896033) (lf 3293533)) (node (lf 12819095703) (lf 175926223028256) (lf 68727060930605) (lf 12482723847)) (node (lf 10846928735012479320070) (lf 6241755205) (lf 208915598884956) (lf 13893009460))) (node (node (node (lf 1433759) (lf 16912449615) (lf 1433759) (lf 1433759)) (lf 62126769446929) (lf 68725718491165) (lf 3309867)) (node (lf 1310868) (lf 139101174472861) (lf 59930162520101) (lf 3457383)) (node (lf 123708011454623) (lf 680003) (lf 69826572574823) (lf 15301927012)) (node (lf 15570698404) (lf 647239) (lf 141304358887647) (lf 117659958689846)))) (node (node (node (node (lf 1335443) (lf 12885450816) (lf 1335443) (lf 1335443)) (lf 11068532859376786292772) (lf 1744981) (lf 3285391)) (node (node (lf 10134659219) (lf 138553498501216) (lf 10134659219) (lf 10134659219)) (lf 169328347856916) (lf 69825498701915) (lf 3440955)) (node (lf 10478164982626875768844) (lf 69823216672799) (lf 1908841) (lf 3408249)) (node (lf 93469629776035) (lf 12027664488512300269574) (lf 13577312605488510795824) (lf 123155772080156))) (node (node (node (lf 1105927) (lf 14227767363) (lf 1105927) (lf 1105927)) (lf 8707709976289488437388) (lf 14899929286) (lf 3326223)) (node (lf 117108525670547) (lf 12282282134) (lf 1843297) (lf 3244363)) (node (lf 6375612447) (lf 140200551866527) (lf 16040943787) (lf 3408255)) (node (lf 12148121765) (lf 1695949) (lf 3080296) (lf 123156845821996))) (node (node (node (lf 918820095555379332) (lf 14227767375) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040452267) (lf 14832853147) (lf 3326241)) (node (lf 14429642899) (lf 139101174472891) (lf 9445746397716005126304) (lf 3318163)) (node (lf 1318945) (lf 106115691421857) (lf 68726792233005) (lf 1105987)) (node (lf 15503515811) (lf 100344827939109294114897932) (lf 17249050813) (lf 125356405981236))) (node (node (node (lf 1187857) (lf 117661971955796) (lf 1187857) (lf 1187857)) (lf 106114751783085) (lf 123709890977949) (lf 3522861)) (node (lf 50031738724379) (lf 139100905906333) (lf 13134568226422340206628) (lf 3211631)) (node (lf 106113677893777) (lf 1613893) (lf 110620845065368920025317422) (lf 1106032)) (node (lf 10994736874783114616866) (lf 1695943) (lf 140754603065534) (lf 12214730806)))) (node (node (node (node (lf 1089541) (lf 116561118134336) (lf 1089541) (lf 1089541)) (lf 103915728511147) (lf 6241820741) (lf 3350935)) (node (node (lf 1220629) (lf 138553766936676) (lf 1220629) (lf 1220629)) (lf 103915996881045) (lf 69825364418591) (lf 3375425)) (node (lf 121508719730837) (lf 106115691405487) (lf 7584161893) (lf 3539321)) (node (lf 55528894275619) (lf 15638077637) (lf 1007699) (lf 138548935098396))) (node (node (node (lf 1237127) (lf 15033172035) (lf 1237127) (lf 1237127)) (lf 4228259887) (lf 122060220711062) (lf 3227927)) (node (lf 12147925125) (lf 11585104751532957909018) (lf 6510338081) (lf 3457357)) (node (lf 6375596055) (lf 9371810785588751548590) (lf 68727060930667) (lf 10469212167)) (node (lf 15369412773) (lf 1794255) (lf 8389615675) (lf 138550008840236))) (node (node (node (lf 385055) (lf 15033172047) (lf 385055) (lf 385055)) (lf 8781505959783715651750) (lf 68725987057755) (lf 3309861)) (node (lf 118209782145171) (lf 103916399599773) (lf 7181475939) (lf 3309923)) (node (lf 35736342732817) (lf 869299194305052832) (lf 139104127639725) (lf 1695879)) (node (lf 8486322024707295297670) (lf 14832738501) (lf 1153060608667254972) (lf 139650057355316))) (node (node (node (lf 5436219409) (lf 14227996756) (lf 5436219409) (lf 5436219409)) (lf 106114751766673) (lf 123709890928797) (lf 3391797)) (node (lf 120409073885339) (lf 35738356244535) (lf 1062977070777794724) (lf 3375473)) (node (lf 15100813457) (lf 11953868503918561476612) (lf 140203773485231) (lf 17046757502)) (node (lf 129205167038635) (lf 62128917192781) (lf 141304359002337) (lf 12482797626))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117660227125306) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053944579064422562) (lf 123709085556881) (lf 141304291885248)) (node (node (lf 14027202705) (lf 126458199326806) (lf 14027202705) (lf 14027202705)) (lf 3557187619) (lf 139103053652125) (lf 3359031)) (node (lf 981886983952621714) (lf 35738356211743) (lf 13208364209916567371814) (lf 3539313)) (node (lf 2617548835) (lf 15369674949) (lf 62129856946257) (lf 105563585773596))) (node (node (node (lf 4630814725) (lf 12885819456) (lf 4630814725) (lf 4630814725)) (lf 130303739125901) (lf 121510330671253) (lf 3547567)) (node (node (lf 46732801187861) (lf 16912449648) (lf 46732801187861) (lf 46732801187861)) (lf 1396146124410372118) (lf 123710025162911) (lf 3178821)) (node (lf 8117414157133615939724) (lf 140200686117047) (lf 1908965) (lf 3416479)) (node (lf 10773348923200854310916) (lf 15570960582) (lf 2072805) (lf 105564659515436))) (node (node (node (lf 24740957888517) (lf 15436636262) (lf 24740957888517) (lf 24740957888517)) (lf 7449468967) (lf 1794139) (lf 3293467)) (node (lf 117110136348821) (lf 104466222637210) (lf 123710025212113) (lf 3424597)) (node (lf 10671579287) (lf 1581121) (lf 62129722662989) (lf 12080701492)) (node (lf 1368103) (lf 1053962173398220994) (lf 68727732019293) (lf 12080144436))) (node (node (node (lf 1302673) (lf 15436734566) (lf 1302673) (lf 1302673)) (lf 35737416605713) (lf 68725987057693) (lf 3162411)) (node (lf 10738647188) (lf 139101174472885) (lf 59930430972003) (lf 3539301)) (node (lf 123705863954589) (lf 1153027620096835744) (lf 1957999) (lf 15033171975)) (node (lf 127555161342116) (lf 15906480269) (lf 1720444884832075838) (lf 12214460470)))) (node (node (node (node (lf 1597573) (lf 12483166266) (lf 1597573) (lf 1597573)) (lf 26941055082509) (lf 6107603027) (lf 3195139)) (node (node (lf 1812111379) (lf 125359358771296) (lf 1812111379) (lf 1812111379)) (lf 3959840803) (lf 9298154428528259072156) (lf 3522871)) (node (lf 51129237069845) (lf 69823216705591) (lf 127558852591782) (lf 3539315)) (node (lf 11208532131) (lf 125908377182341) (lf 62129722695729) (lf 13892812828))) (node (node (node (lf 13221666949) (lf 1695811) (lf 13221666949) (lf 13221666949)) (lf 8707655931444491223180) (lf 6376054807) (lf 3244303)) (node (lf 12147925139) (lf 104465886920854) (lf 8265145767599913156766) (lf 3293511)) (node (lf 2214846491) (lf 105015911309471) (lf 7449960491) (lf 3539325)) (node (lf 99517413499043) (lf 745551) (lf 1876149) (lf 13892943916))) (node (node (node (lf 95118293049477) (lf 16913031292) (lf 95118293049477) (lf 95118293049477)) (lf 16040468655) (lf 6376087579) (lf 3178785)) (node (lf 10256777031044682629126) (lf 106115557187765) (lf 141302345474209) (lf 3211615)) (node (lf 14966579351) (lf 1441187619047604256) (lf 62129722466349) (lf 12483354682)) (node (lf 10847144907794593103878) (lf 7315497029) (lf 1711436586065690716) (lf 116560312827956))) (node (node (node (lf 1695903) (lf 16913129596) (lf 1695903) (lf 1695903)) (lf 11215908654132681342992) (lf 105180088500219139439820828) (lf 3326251)) (node (lf 1269787) (lf 103915996946589) (lf 59930430971973) (lf 3228009)) (node (lf 10805813393) (lf 811075) (lf 62129856897071) (lf 15435874311)) (node (lf 1400875) (lf 778319) (lf 141304358887615) (lf 123157516910646)))) (node (node (node (node (lf 1597587) (lf 13087801408) (lf 1597587) (lf 1597587)) (lf 11068532859376786292748) (lf 6241820755) (lf 3293443)) (node (node (lf 10403094675) (lf 139653010145376) (lf 10403094675) (lf 10403094675)) (lf 1387137825643986964) (lf 69825498701911) (lf 3522875)) (node (lf 103914386186389) (lf 96111964126363120197550110) (lf 62129454243941) (lf 3424633)) (node (lf 1351717) (lf 15503909063) (lf 13577312605488242360368) (lf 125354795368476))) (node (node (node (lf 188423) (lf 14228676692) (lf 188423) (lf 188423)) (lf 1433647) (lf 122060220711062) (lf 3178773)) (node (lf 10537312389) (lf 104465886920854) (lf 6510338141) (lf 3260747)) (node (lf 2080595991) (lf 140200551833775) (lf 130857723322538) (lf 3441023)) (node (lf 11611185285) (lf 1679555) (lf 8523849851) (lf 125355869110316))) (node (node (node (lf 918828892453707908) (lf 14228774996) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226791) (lf 14967070875) (lf 3178789)) (node (lf 12282224791) (lf 103916399665325) (lf 1153045214564843680) (lf 3342687)) (node (lf 35736342749213) (lf 141300197744817) (lf 110016382146554406048989228) (lf 647175)) (node (lf 12282355879) (lf 14027432133) (lf 16980484317) (lf 126455917625396))) (node (node (node (lf 2214731789) (lf 123159530176596) (lf 2214731789) (lf 2214731789)) (lf 12953460911) (lf 121510733455517) (lf 3178801)) (node (lf 10404368998033204142098) (lf 9298023808194401697948) (lf 13134550210374361710628) (lf 3244399)) (node (lf 123705863938193) (lf 55531042086981) (lf 110621361574202983892762670) (lf 16912449543)) (node (lf 10994736881380318601250) (lf 1827023) (lf 140754602934462) (lf 138550679928886)))) (node (node (node (node (lf 2483134469) (lf 117660629778496) (lf 2483134469) (lf 2483134469)) (lf 97318390292621) (lf 6241820693) (lf 3416479)) (node (node (lf 29139004465171) (lf 139653278580836) (lf 29139004465171) (lf 29139004465171)) (lf 103366241058964) (lf 105784551419033653416149022) (lf 3408193)) (node (lf 121508719730829) (lf 106115691405471) (lf 1621357445551800420) (lf 3187075)) (node (lf 29140078338053) (lf 127557309087940) (lf 1007667) (lf 139648446742556))) (node (node (node (lf 1368199) (lf 15033983072) (lf 1368199) (lf 1368199)) (lf 7449485359) (lf 122060220711062) (lf 3277079)) (node (lf 14295408773) (lf 11585104749883086422042) (lf 6510321697) (lf 3490125)) (node (lf 6375858207) (lf 9371810785588751548574) (lf 62129722712109) (lf 10470088732)) (node (lf 15369281669) (lf 1925327) (lf 8523833451) (lf 139649520484396))) (node (node (node (lf 647199) (lf 15034081376) (lf 647199) (lf 647199)) (lf 1450033) (lf 68725718605909) (lf 3211559)) (node (lf 7896026205551422750854) (lf 139100906021037) (lf 6778806307) (lf 3375461)) (node (lf 53330676293661) (lf 1153027620231151792) (lf 139104127393965) (lf 14227767303)) (node (lf 15637733541) (lf 15906480325) (lf 2089087) (lf 102266795671606))) (node (node (node (lf 10805715085) (lf 138552693194836) (lf 10805715085) (lf 10805715085)) (lf 12953460881) (lf 139103322218701) (lf 3424565)) (node (lf 102815008776339) (lf 35738356244527) (lf 1892455) (lf 3408241)) (node (lf 15101075617) (lf 11953940565910645915652) (lf 140203773452463) (lf 94568469331996)) (node (lf 102816082649251) (lf 62127843418129) (lf 141304359002305) (lf 13087752250))))) (node (node (node (node (node (lf 1106053) (lf 123157785346106) (lf 1106053) (lf 1106053)) (lf 1417261) (lf 15101206673) (lf 1157564759124213952)) (node (node (lf 936845490254913676) (lf 14362214486) (lf 936845490254913676) (lf 936845490254913676)) (lf 3557187603) (lf 9298167940976811344076) (lf 3408183)) (node (lf 1286173) (lf 69823350956087) (lf 13208337187768711561254) (lf 3359091)) (node (lf 2885984291) (lf 14295801989) (lf 62129856946225) (lf 10469531676))) (node (node (node (lf 10000375941) (lf 138551351017536) (lf 10000375941) (lf 10000375941)) (lf 130303739076749) (lf 120960574849172) (lf 3383707)) (node (node (lf 46732801122309) (lf 17046683760) (lf 46732801122309) (lf 46732801122309)) (lf 1396149973036613654) (lf 140202833862815) (lf 3227973)) (node (lf 8117414155484147122316) (lf 140200686117039) (lf 7449976939) (lf 3441021)) (node (lf 11611185315) (lf 15570960580) (lf 2072789) (lf 11543273516))) (node (node (node (lf 95117487743109) (lf 917571) (lf 95117487743109) (lf 95117487743109)) (lf 7449600047) (lf 6376104027) (lf 3326235)) (node (lf 7822230220957683957892) (lf 855787295844155546) (lf 141302345490593) (lf 3490133)) (node (lf 12819095707) (lf 35738356162593) (lf 62129722662957) (lf 12214255623)) (node (lf 56628540137507) (lf 6241787981) (lf 1711436586065690716) (lf 13087703092))) (node (node (node (lf 1433745) (lf 917583) (lf 1433745) (lf 1433745)) (lf 62126769446957) (lf 68725718556749) (lf 3195179)) (node (lf 1228948) (lf 106115557073053) (lf 57731139264549) (lf 3359079)) (node (lf 12953329823) (lf 565315) (lf 62129856929895) (lf 15033491552)) (node (lf 15570616484) (lf 1695823) (lf 1720444884831944766) (lf 13893025846)))) (node (node (node (node (lf 1204359) (lf 138550948364346) (lf 1204359) (lf 1204359)) (lf 59926672416805) (lf 5704933395) (lf 3227907)) (node (node (lf 5570207763) (lf 126458870415456) (lf 5570207763) (lf 5570207763)) (lf 1482805) (lf 9298167940976408625308) (lf 3359035)) (node (lf 18143888187405) (lf 69823216705583) (lf 1071984270166769830) (lf 3252619)) (node (lf 11476967587) (lf 8412670172895966150788) (lf 13577312605488510992464) (lf 116558702215196))) (node (node (node (lf 13221798021) (lf 1597519) (lf 13221798021) (lf 13221798021)) (lf 8707709976289488486540) (lf 52232641372183) (lf 3260687)) (node (lf 14295408787) (lf 12752183462) (lf 9371954918371161129118) (lf 3342663)) (node (lf 2214846487) (lf 140200551866551) (lf 16040960235) (lf 3359103)) (node (lf 125905692565667) (lf 876623) (lf 1745077) (lf 116559775957036))) (node (node (node (lf 112710479093893) (lf 17046683715) (lf 112710479093893) (lf 112710479093893)) (lf 11745452199) (lf 6107586587) (lf 3211553)) (node (lf 10671546515) (lf 106115557187757) (lf 1013431976714698912) (lf 3244383)) (node (lf 14966841503) (lf 175926222913568) (lf 68726792429645) (lf 12885426183)) (node (lf 11745419427) (lf 7315628109) (lf 208915598770268) (lf 117659824472116))) (node (node (node (lf 1695919) (lf 17046683727) (lf 1695919) (lf 1695919)) (lf 11216124826914795126800) (lf 123709890978005) (lf 3391789)) (node (lf 32437673631771) (lf 139100905971885) (lf 59930430971941) (lf 3244397)) (node (lf 12953329821) (lf 1614019) (lf 69826572574767) (lf 15436144742)) (node (lf 32438613270563) (lf 909391) (lf 141304358756543) (lf 125356540198966)))) (node (node (node (node (lf 1597603) (lf 12885549120) (lf 1597603) (lf 1597603)) (lf 11068532857727317475340) (lf 5704933397) (lf 3318163)) (node (node (lf 10403111059) (lf 126459138850916) (lf 10403111059) (lf 10403111059)) (lf 1387137825643986964) (lf 69825498701855) (lf 3277119)) (node (lf 121506572230805) (lf 96114251522628260181950494) (lf 7047274597) (lf 3449251)) (node (lf 29140078338083) (lf 8486466157489704943750) (lf 13577312604388730732592) (lf 126454307012636))) (node (node (node (lf 319495) (lf 14362001475) (lf 319495) (lf 319495)) (lf 3288719403) (lf 14899929238) (lf 3227925)) (node (lf 12147990677) (lf 1531963) (lf 53332690051105) (lf 3293515)) (node (lf 6375596059) (lf 140200551833759) (lf 1941613) (lf 3473791)) (node (lf 15369347237) (lf 1794253) (lf 8389615723) (lf 126455380754476))) (node (node (node (lf 385041) (lf 14362001487) (lf 385041) (lf 385041)) (lf 16040452263) (lf 122060556427418) (lf 3195173)) (node (lf 14429708439) (lf 103916399665309) (lf 1153045214430625952) (lf 3490145)) (node (lf 53328528793629) (lf 141300197744801) (lf 110016824868412175078228012) (lf 1695751)) (node (lf 15503581351) (lf 14832771277) (lf 16980484285) (lf 12080513076))) (node (node (node (lf 3288604689) (lf 125358553464916) (lf 3288604689) (lf 3288604689)) (lf 12953460909) (lf 139103053766813) (lf 3326257)) (node (lf 102815008792731) (lf 9298010295745849426076) (lf 13134568224772871192612) (lf 3285391)) (node (lf 123708011454621) (lf 46734412128261) (lf 140203773485287) (lf 16912539772)) (node (lf 102816082665643) (lf 1958095) (lf 1153061708313116862) (lf 139650191573046)))) (node (node (node (node (lf 4630618117) (lf 123158187999296) (lf 4630618117) (lf 4630618117)) (lf 103915460059301) (lf 51132995510293) (lf 3449251)) (node (node (lf 46732801122323) (lf 15435956326) (lf 46732801122323) (lf 46732801122323)) (lf 1499191) (lf 123710025195735) (lf 3440961)) (node (lf 6936696433977169445004) (lf 140200686117051) (lf 15638257893) (lf 3219847)) (node (lf 55528894341157) (lf 13960265924) (lf 811059) (lf 98967589650476))) (node (node (node (lf 1630343) (lf 15301640259) (lf 1630343) (lf 1630343)) (lf 3154468903) (lf 712789) (lf 3293463)) (node (lf 14295670933) (lf 94905178124557991190806554) (lf 53332555735073) (lf 3260753)) (node (lf 10805829787) (lf 9371810785588751483038) (lf 68726792478821) (lf 11543085063)) (node (lf 99517413499013) (lf 1794243) (lf 8523833435) (lf 100067638165556))) (node (node (node (lf 647215) (lf 15301640271) (lf 647215) (lf 647215)) (lf 35737416622125) (lf 68725718605853) (lf 3227943)) (node (lf 10805764245) (lf 139100906021021) (lf 6913024035) (lf 3391845)) (node (lf 53330676293649) (lf 1153027620231151776) (lf 1135037413930598604) (lf 14228185172)) (node (lf 15637815461) (lf 13758931085) (lf 69827243663455) (lf 105565330604086))) (node (node (node (lf 14026940557) (lf 139652204838996) (lf 14026940557) (lf 14026940557)) (lf 864788446912544912) (lf 123709890863261) (lf 3473717)) (node (lf 120409073901723) (lf 35738356244511) (lf 61029942616163) (lf 3441009)) (node (lf 123708011454609) (lf 14295867589) (lf 1144045712696983758) (lf 98966515908636)) (node (lf 129205167055019) (lf 62128917192721) (lf 141304358772929) (lf 12482895930))))))
set_option maxRecDepth 524288 in
private def p2479771 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x182313c6850c4e1a6c1a54a6d89b2140a535c8e3052d29a617c836294cf052408240db81b60aca359c6b30761299606c84388c43025c3104a6385f20aba530c44311290f961f28a1694bf036415846c983a20aba35ac6c90c270ec430986b494bb228c064892e94b707142834205849e06441024621828a041230fc67d0cfe187c31087270dc617342cc84f294b30b740fd8230921f05a44874a5781b20aca52ac39514a7147c2864a5184ce152c52749cb8b760c344e585c8949f16ec17d85c9149b23c41a44a4b806a00dc1524a49887e2212523c4f3148b16642e44a43944a231e463829094830c641624a3f87c214c41e24a3d812a28ee2298100947305e413e8362862f018418b862f0dee1a5a51ac08100e118d600280a90c161c7431a41af838206bc00c4a298b561e3a513c0d7086d28962d98a250f2628a45138a350f2128de24f8432946b0e54289878d0e7a14340eb83a5080e28ce0388a31894a10ca513c43f0f1e1e6428d8a26945f054c1a54a2d832a0a42515c3070691245648a868e94531e5c28c8798944b16cc22184410f1e1e4451287970a2e289e2d58794944b144c3c4873d072a24bc0698a230032074c2864a23870e0e8a218c431073d28862518a1f81b210da50ec3950865286e040824d00e1286606c892e942f0a0c1484a1589b213ca509c3ff0b2d28462918396941f16d42e44a0d85060a5c505c8f90b91282638b8726895f052422a84ae940f170415c4a058b3a179a363c8e305211a060b78171103d188e12b824d03d1166e33e86810c3e188c39386c70b35278613b89e094070c3415149a382fa268a500c59d0b9527fe4f7807113fb03dc19682c493df07dc4f749e383ee278a4fdc27506b609540f449f98ad6163a21ec395087927de0e7819293eb03e404c49f38d620ec24f8c28905f60aea4f7c32b058527b625385f4935f20c44d7415181ee05424f5c331066601c24f4c443103d279e2fd89e5894617d24f1c0f700e127860d381e093bf07e416449dd82e2038a4d7c9870a4a26ba30dc61b0d71265618d899493b7110c42e49d9827e26ea4ebc5130b6526ee16282c9028626ea4eac27100e1045616181150595274e19782b093a3075419582ac939f084410c852b03e9273605c80e09397179c4e4c92b0e41271e193832900e127160f4818d03d5270e18c82b0938307e411549bf836e07aa4dec17101d126ee1288070937306ac0f346498e4a19224dbc337056126d60ec81e693671694452461d8532187433d49b1930e0e8c1d28381081126be1d983f107e60e3c1cf421f8596087c16249ad887e1f3a497c3950871187630e892e935716d42a885c892e725cc4cc49a98d420d3a4d3c5bb0b95166e210859b0b9526963818728934718041b249a1887e20724cfc1d10565267614089090529266e14082949333136428b84f4932f25e400c43e591c613d2029c22904560f940294995863a01c24c5c1d51315264e00c899183a20ab24c7c24b131b050c038498b86420ab24c4c27503aa07a24c3c3f107e60e92325c5a9104d1896312864a930b110c3b346718e0619c2465c8cb0dbd260e22185ab0f5d260613a807092ff1bf44bec7250dbd25ee22187cc92f30dbc1b883a292ef0c7c162463f888621da30bc6170c7d25d61d283a307aa0e3a4b9c6df0c3a1c4c4ad4971872a0e9247ec61f0e2a16ca350c6a111fa16ca4b7c51b0b6525b61ca850c92d718e438f86408cdf1c9433749698f7209dc4124907920e1b7a4b3c277036607824b2c1b70a4a07924b1c8c50d39258605780e692bf1c7c333495d8b561f324adc5170b6520d641a801892b314642d949578ebe215403849559136254e2d3887692a30e1429283a28dc31c5c370494f8ffa1d3400c494d8bf6207a4a5c7d91293169c3e64947904205f4446494582fa03a24a1c5010bc925062d4893f8b5e21f249ec5250376079a49dc72f0bc924e60a48100926f0c342f349358ada159c499c061076218ac38f86b092630f0c24546d78db21b5a497c69d069d24b647786fc8df724ac37d491d923a1cba374c7170dd11a36312868c92571cc439749298e2e1c52493c5210a1524963738710924712442f149218e6a1a2638b8688923f0764286491d8e621a6a48dc47f08e60f1248cc6250d05245e2d185cb0e0e24563988720922711a42e54911832a07aa487c17b00e1243638385a29217018430d8632921319ec483c61d0e2616ca482c1c503c1240e0cf8290920306440ed48ff838a079247ec6250e3523ee15c85c904120d2247cc8d50e4d23de141829291eb08cc117818f040923ce1a588f18d3a23be392872291db23a438846e78e621b9a475c69b11d31cc434248e78e2a1c5c34f48e5800a0184306871f0c551846002860f8c22183a471c67f11c31c0c37148df85020a4a46ec6250d41236e06482a291b300141d8860f0e1e1aca46bc3c30919235630f867c91a716ec2e44619800a186c30c48d18b92233e2d988cd8e46232e392871291931a1415148c78e262316392867a84df018413786758c521c7433a48c385b60b0411748c182ea059403848bf83b207a245ec3c1003122ee0e4856d0a0922e6439844110e922de3f885190fe522d64478519112122ce3f584410fd922c645788970a322262457c51b0a2e227a456c7ef0a361fca455c2670691) (q (ReplayFast.packedGroup 6 0x2894052829311ee0a043ee47fd88b2269c40885798b6a172a1d5c697087e0a3c2e18413130a0be422c89af07561f9c3f587dd138e16ec4d387f70e421c8c39887250e5e1c4c2f285b30aca144c53a88b6875710fc17c84590826170c140857915a21c84391872d0e621c9435186850d1e1c4c34182a1149616cc289851b0a320eac2dd82b911ee0a440c3823f014e07340d2865d0caf1c7c32b43ab90021ff440283ab10152b464d388010ffa271c40885b50b8e150c404852514f115e6140843f08b2170c4068ad1110e16ec4d388a70e421c8c39687310e4a1a8c342872f0e261a0c15185e70af20324248843c935f0a3c2e189850c6626bc4ca4ae387660eec2464adb819203924c2c633080e021c0248047128a03ac04980c680c7098403184430f65018e56482771592170c209806309120b9c317c63306b50ed637b862e80c709dc03185c30826122417389850b86104c3198adb138e180c1b240638b86104c24482e70c660ed4031806704f6012404383d7090e114c08f80ab016a0064570c1a7138a2784114852312012b7e0ca81e4891f110c2474a099412269a56ec9e3045d2b6e1d983bb090d2b66024811e95af16d41408a9c871f0dbc1c74ad5887e1ec2569c43f0fd52b463b98869082610fc443863315592b263ef8ac308b216cc38a87170e4e269c3fc87110e621a1413087a513d22b3c052878508fe2b22567c5b3159b1c6c351868311bd2b2e08c82c895930a0440c8815013602943c2847305b627741e280c903f60a8c17c82c2958f034c21b4ac58b661c5438b87270b9d10ee0db84fa87570eac21d4ac38a2609843d2875110322054221843f103e20741d588230a32145c4b489bf104113fe2f385e5092213fc2d1840b143e2072560c3f707e6143a558c1d5055d2a6e2da8a9a916b0c6417b463382de05f424443158056031a130c8b508b2098441288a70b6a172c391872d0e4a1a8c3898683062a15e6221843f1122221c0be85b301d203ac06c809b11be22da18ac443087e224444385b30ee6212443485130755098621f8459116a0c542e1841304c2110c440852308770e54560848708a210ca130c54b0b9e1c8c39286fd0e421cc4397843f0886152c3b2885b112a223c2da8260862b11642a585cf0e461c9437e87210e621cbc45a84b3062a1d3c40b88290b6a10ec411843f04c110ee18a87511032205429189a107570e5451b8ac1074a29d41e284c5080e15e4558843a84c315ac28c85e30bca163c2c8813d00f6098403086330d321b54360849d07561002560c3db07ae0e72491c3950a1210ec2b1c56512450c5645a8413062a10fc2b149a5813603aa2b1c4590a96173c0be89af0d2e1cb43518683040e170c147888b107216d407580e901262b0446b80c7005a00ac54383f909920f5c203856313020bdc4ca836304ba2694289851b09f6220a4c0c35f06ca052c4c04ac182fa03a40758093013620e423f84730236045c05a83c5003223dc4028201059126be2e183b3077612344d78ab9816a03aa34bc03b12890c560be84590a96173c39686a30d061c8c39286fd0e421cc439788b5051e03ac04d88df128a03640be80eb0a96170c3fb87470fca16d455c85e30bca04f418a85910b26144c45b83f912e10c5617c820704ba09a4130835b00c2046c31782f70dee0adc34b8314957315942b587f10a4629d2557c323064201c2556c5ff09462ab426a4aa7887e220a30fc61f052122d645a8aa715722aba55fc27d13012abe55d817d064a28e41b182750bea13145574337866a0cdc0384abd880e135255dc43f1442207255cc5ff099a2ade21f881d155703640744aa9903a28644114aa7916a116455385ff09922aaa553caa9116a13141f8843f154e20743b18aac954f131426583f1040e11642e1828f154e1d4441287df0a960a0420385f50be2173c12c872d00e21a8c06b8683156b038c559c09b05252a9e2658aa704fa28e41b280eb063e046c17b4aa789960fc45538275128a00ec558c0d700e12ab620389c70be92aa645a820708b22aac0be8aa904fa09d45564aaf89aa0fd42538071007603a2556c43f09aa0fd425184a70ec601c2555c8250a96173c39187250e2616cc21f85130a3220744b888229553170c147817d06c60d9418f82f7023a021c55383f509a92a9e1b18365063e0c9c19482f700e2046c55348d78772235a45ac44311692a9e01d80e0954b0c7c1b14aa38aa2152c44c43b5876a0efc2434aa183ae15f428548b5916a207a247c43f1101122624783b7091126c615781d500e2035415848b588b222442a585cf0e461c943898767107a104c2e1843f110216cc28988b50a360e5444683a513620f5c13e8a79091d2a7e0ec8a54953b0a4c54dc67d1412172a54cc0c9092210da54bc533040510160248a95003206d40438229080a07ec1e24a95834e07e41144a93834e074c0fc819295230a0c14b4a8f8b6a179a546c04902da04a2545c71d0c160012353c70f0d4d2a2617c82a0950f0e7c50883a6950b09dc1ae4a838b762a0623285ca8d731ae41d84a7f8e4e269a53ec2810549263615982b104aa263253dc2e3053929e60b780eb138a02d4055801894ef1b8c2794a75872a1422539c281052126962e4892d0b2d09ce13d827300e119d6136867500c11b8e4d286e294e3150c2e44a6f8c56) (ReplayFast.packedGroup 6 0x146404d88211046277452a8641819207141524257887e2074221881f0b760a043a88819083a105447b86790cf619f439887250e2e1c1c38987270b4616cc2e484e50a261464410882314ea29541ca8257146518ce2218681103e183e0248407010d0886110857388861a02110c2db0ea2206440a801b0442181c5468129044e15ca303c2db015602d400c833b83f20b0a110c2db0676181c30782210585183e16d8add0249181e16d8049151a08bc05580b515cd15ce16d833b0ae60894161457385b604944f1822886770b6c119804905b608cc115804d03ee07e4038801901ee02ac067809880c7018c125801b0676118619c8143067b052c074433b84961d4440c833b04f201c219dc2db0286051c092821d0591053e07a80050c1e190a031c7df00c6053c23087f90676269c2f68723087e1c9440e87130b6620942898519067911863ef80630ea220642e1846102e205b44f5860688c30b6c3ef80630ea2206440a801b08c227ac4128049151a101404d80ab032a06bc4ce851b104111862e18604829f1f7c03182f9102e204c103845d08ce11843fc833b0bda20940a785b3087e144c28c881d067b29d4411414f85021c4438a814f0e350cee19e806b067511862308681103e1f7c03187511032006c2e186050bde27ac266c407099d09861d885730d621c7c379414f8e621c5c35186850d1e1c9c341814f05410476495871080c7006c13089e9096605c408e871500c61c5c53f87f8880b0b6c09282f5858208a2130c2f90502205c40982070036118422e8467103e1a0408e87110e2a1c6c39887170d461a1434787270d060a840a780630ff1053e2dd82b9052217240c3823f0a5607cc1d8861b0cd904763a888190b66134426b814f080e2094038851b04aa2594410406385b61a0440f82f90ea2206440a87110e621cbc2688491029e2a3c4148331094201c420280ab1519006e130806300361e9408e82f50f4a1eb43a0827d13610bd63d6874104fa2aba08ec11d0b86104c24487ad0e820bd426484cd0c562abc4d8462b810e03ac1f1802700a90bd608e84130b860a3c3198363116a0d9208ec62b0c820d6422c8107023a1eb43a087a904fa09d417a8071015602d406a89928ccf1244219464188b2041c08e84130b8618cc1ad811b01ca036456a462b88b2041c08e84130b8618cc1b1835f02361d043d685c3082618cc17ac27d04ea01c406a80e0823b1eb43a087ab0e7e0be41928319155e1ef43d180730b6a0a0c4d387210e621a3c3978a0705761794547852d048204dc22680610c561c7c320866701ea000c0f9401b80c6047400d827705e913fe22885f485eb170c2098ae3091218cc17a836309920a3c2098ad1087e251407580d901a220e4543802d018d0cfe06880c685eb0a3c20985c30c662b445718aaf0b86104c48d84888037018c08e801b0ea2170c2098ae309120bd40bd89b085eb2adc031401b89fe006a029c1d90565006e4c287f90b760a0c2e1811d051e0bd417c8785014a1d44409874f08262b8c031826108b20cfc19b8829134e1c8439687310d461a3c397868305720aec2f28a9103da061c296824101e206540f980530cd2006c308433f80c6170c209811d09122614033806515760cfa4c2c063065e20a422c85b50b961c8c3928713158616ca08ec06315d2047413b898495df036421a4aed80e22b2e01d803d05592616173817706b605dc22c89851553269c39686a30d0628fe4d288f6930b0c64400874d155e104c2e1891b851e261208ecae91032205448d8a3f023a13fe125827905f21d4440c806308b20cdc0388829065a053c0a585b50ff2269c14187210e4610fc3988725103a1c1c3978713086a16cc27f8aca823b2ba440c88151236047451fc825147e1fe454ec2db141128fe22c89a70e461c9438980630b66146421f8aa8941307ec161461f941219f208ecae91032205448d806308b20be4412861f05b604743fc82830b76269c39087230e5a1cc439286a30d1e1c4c34182b9052207b40ca822d0ab225bc410461f904a0be440c881512361d442398459153a14dc51f85591042146c5758829065e0cdc3fc8049050608a40ca861e95d716d42d988cd0b8d2a7640c881508b22a743fc82830b76269c390872d0e621a8c347868305720a440f6819504552ba60318443091e036434080e893ff0b6c4ff4ae783f20062565c39510451b7e39286df09f12b2628d84f2955b126c24c8932953b246c0fd822f05b62b2a329c3b10c36194a1d5c3ab00c129e604d80e28c9b159428843ab8c521c74326406384c22b241d580629193019c03283428757116420985c30c660eac3a087ad0f420a04464877d13da10fc2da87b1155a1ef2464c8c90f5a1d0413a827d00e2251406b8ad491930a043a087a90b86104c3198a7901d62514289811b019216cc1ad871105f21cc446443ab84ee0eaa4f6c0a5153926be2b285948ffb17fc4f6462f87ea0fc426a43ab88260eac4d7862f059e1ff2572c9a70e461cb439286a30e261a0c51289d7814a23da3fec5c30c660a3c1b180eb128a17fc04987fd018e1c8c0da872503d61c4c4eb462f8b86104c31749af8b86104c31983ab05ce0d6a1d5c5c3082618cc1478985075626bc568c00f0076001c06380e2935f170c2098ae3138e26543fe87230e5a1c9435187130d06))) (q (q (ReplayFast.packedGroup 6 0x1c4438d8713125623744778a8f06960d242e58133088e0e4c03b88c392161b5245cc5770a6922d614087110e3623a448c87410526032453c485184f209c4576484d83f2069c0e88192909302bc06880e0908b0c64420c2cf107b09dc1ad438d871a00bc2af82329073282400a4815902a217241ac095058920c6140874105262314343482f912a11044454815888221623f1c32f05951f1e21884ce844b089411180308f530a14143861081fb033c07e80988f13265403880f7058d1d7e2e785c908be11ac2db86b28eb7114c164474185020a8a39ec28105411c9642a81f903f60034391c0150e011c7e54586110caa1acc2a781a48e3b20640fd800d103207e40fd80150e111c5e2dd8a0c80d301a439140198ee60062387c7670e1d1c363bb870c8e171d2438547098ea21c22381c7450e051c063af88348def1d8c38046ed8ede1bda375c73d0dd91b7e3b586ea8db71dec36d46d98e821b62369c3f30dbd1a663ac869886e300fc1b84581807a16021cbc3f3072d0f163ad86d280730fac1b48038802f005c1e2400d801a0f1200ac0150789006642480188e1f20f400c470d909a0062385c7e300311c2640a80188e071f1c00c47019072006237bc84500311bb63c480188dd7210400c46db90a2006236cc7a900311b4e41880188d3320bc00c437186e200621b7c36f003119de34c86768cdb1a6433646478d32191a1d8c6d3076101863698060800b1b4c00246cb8da61b2a322c6d30c891ab636986ac8d7f1bdc35f46c38e1e1bb232fc70f0cbd196638786588c771c3c31d46378e1e18da355c70f0d551a8e38f89f28c1b1c7c30646298e3a18a2332c71d0cc919ce35186728d6f1c5c35b46318e4a18c2348c7250d2118b636c862c87a71c0c1e946bd8e061c0235dc7030dd5168e38685a28d6f1c2c2d146318e12168a270c6db09c11046361841087a71aec1e9462d8d7a0f4a1d8c6b70761018631880608c5318a403046158c5a0182002c61500091ff628f89228e630c7c3fe472f80762602130c3ef04c11c8e03689d88e2b25e44ba443b8a4210ea383c55b14b11bce28b8a148dbf0dc450845758512280a0e5c0370395073601b81cc88230dac20844e186da138224ec3ef0ae90e4e1f6849c86f70d9c1bd437d86ce0df201cc039072510061f48400819b00d406646c5865e17e230dc3f7143510261f8840881bb00ec06e4581849e24022bfc3f70b01076e01e81da891f123c45c44b187ee15fa257c3f5096112b61fa84ac872f0dc41cb43bf84a62a5a08bc117147906be1fa84ae80c70fd41f8861a804f018c00d81af004e0efa358c40700e11a0e2b584d90a09168619284218bfe0d8a1dfc443087e0efc2348ae5100e201421088110b6a0cf41408aab0fb910862ff841f894613421dfca250f061c6c57286a3083a1a0c47b402780360efc03182cf0d6206bc03180270b6a10fc20f87810fd611a4052833d0b96168439187270e4a1c5c38986c50b66108428988b706e61a161ca83a2883f16d41678281067a289438887310d0a0a041ad82f905420a8c0e280c903d207840708513083d0ed61da8060867b11a44f6402780c60b3c0d784130b860a3c21f835b067a265418f888b01d203ac20380d3018e009c04346b186320d6a34ac1d704b5183630680048d1f1cc42c1893a8cfb07dc161467b80f619d2331c6910e4a1cca321c1ed0a6e08aa319c09b024506be00d83bf035d186e267885c877f0fd41f884cf13b50cf61b2835b06430c7c30141af80c60b9c00d85c3067a0d6c18c832106462abc0248a8d024a02ac05a8105076e0f0c1df88f50032157c0d782290322278219ec06305ce0cf41ad441f813606544ce433d80c6006c19e4405934e03b439682bb07831a8c34a433d880a271c1e082f905ce186c19e809b024603b40a3834304a208ac0ca81b7083e0a0c2dd82bb0c660a4220fc811101a20242a1851b0b662bac389841f0dbd0cf617383c1080a271c30d833d04a208ac0ca81b70c8623dc33d87250e2616cc28989fa8c871f7440688090a36267230dc5c30c860be429b82270c36026c09180ed028e0d0c12a81e30a2616cc38887150e621c5c34787270cc60a0c2dd82ba8cc7283c408461b8c360cf619e80708c370be411a825503c6144c2d987110e361cc435186850e5e1a0c47b87dd10221fec3a587ff101a0a044ce82a10b6a179457581850ad215ac22e8467039a0ec430d86628c8704940948643028e02541a1810504a20edc1e183bf045206bc2af4643824a08bc0a38251068510161e082e700ca01245468125015602d408283bf080a0062319c6790c171cc4347440580ce2b821e0c2e70b8626540248a8d080a049405580b51186021c54a81b707b200641e0855e8ae702044c744ed84f2275212bc59f09e5088600281a50c161c7432a40638442018c3a88819088610fc40f881d02f603644c64221956e018e3ef80630f0a029414082930cfa1c5c393867b0e4a1c4c23485cf0b3616cc29b84ed06e6144c21d8820843b03e416240638fbe018c110821d0ff215cc4128aa904f2095a303c7311219087640c875104420874303808102c6275210ec2db043a0b0a303c751102a0b6c00d86070251088614082210ff2110c40f8633104a10fc40e8257134e1c84391872d0e621c9435186850e261a0c2d988f70a36) (ReplayFast.packedGroup 6 0x8ec3fc871b12321d343d1819f09ce0a623a6c2e904ee268a352ca8b0d4a0dea37ac8cd141d126e46584f2867f15f419385f2847708ec401833f1016145c052849b0e961fec3ff85b30e36246414c82930336068c14086f50fba13d617c843f14be201226ec395123d0cfe291823b10060294083828f09ea0a0426e87dd03b20acc5aa833e89eb2e2c149423b8e961fec27a81950336068c11d880b0a4626d43ee828117160a4c04e86110e9a201c0ae894f136a1f743a587ff0e362374596834b069e0c0c5c8474d89ea066c0d181950476202c29189b50fba067c3d18b8b168616cc38d88dd0e9a28bc45a494f968616ca11dc4f5033e1e8c0d1819b032a126c3a587fb0ffe145c11d88070b661c6c46e89190e9a1bd62d9871b11ba1bd41a4474d90021d3417c894f0fba2cc40f0827110a2243c5b34b3190021d340ea81d1121e2cc4075494f8e961fec3ff8281060a0c0c149809d0c2218540ad8b8f069d08ee27a81a303361d2c3fd87ff02ba256c38d88dd12320d2c1a782f904761104402894f0fba0a045968293013a18445c8c615171f09ac406494f81b2039c4b08991017a253a27ac4f517172d0c4844b8383ae14325b3c0d501d10506075814101cd1376400874d050213743ee81d903d215cc07544f589361d2c3fd829105320a1414380a115161a9427a8b438a36203227ac4130b661c4c4be84f509e60f341bd49718cbe185237ac5b30e221c6c37388dd12320d2c0aa815b09d2185430887a9171513a611e82390a09139638d85b289bb0a043ee84db83b20aba24dc4d91016148c40684e509b2202c26d859f0e961fec3ff851b0b661c4438d871911d224ac48c86bd09ba0a4437a819509d6163c2cb8565047a09741358a750c2a12740f2880509362d0a272c3f909ca203c26c880b09d2144c4b88805087e2e0a274c4e5101e167c2d9871b12320a4c273c0a5170513962cc84e70b9213942748b6689cf167c3968727123224a414884e70b652d9e2cf85b30e361c4c48c897d11de0a442758b66971b066c0d187a90c1a2e2e04e829289bb167c26e8293013a02843084b898522167c27a4b8783361842588c1d916212e1652a88049707169c4014b118a362c4259bc16f06c9114622884ff166e17c25b3cb670b9127264e485e4970316dc2a085c896ff150c5074b7d8dc6283a486c26b0a922432519ca330bc92dee399897d09e1264e2868509038a15944c9873c96f302e42134b7788b62dd62dc85ca96e7118c5b8c5490b9d2dbe2e585c9079e116c3594b6d8b6a1a1c34488ef0e6a2dae2e584b7151d2da61a4834f165a0c0c0af8932968f25f45a34b678b3213c25b2c25705212d8e2cc85c696c314fc3594b5f81060e7a5aec309061624ca5acc53b16b12d6e131890d12662d662db85c896af15bc2b4893296ab00ac0f34b53805e079a5a8c69d169f23bc2e74b4d91de283a536c5150ad629b2341c5150d052d2e507830711e52d261cf8b4786e613c25a2c9db0b32140a59fc5bd167d2d0e0e281d90fba0c1c50282a0950f0c24131834c8a7314e45434b41819203a24ecc56b13b617a42de89d8967f16fc4994b3d819210d259dc5bf0bc526161ff89849673151c2c84b37864e15fa59ac2590afd2cce0cf8298966302f4057894e965f1adc3934b2d860a093e0ac834a8323093c0c8429583460a52595c0a5165506460c8820296570c1c4184b2985020c1c1514b2780721aac3594b2592120a4a358c4d109ae129c3584b238402064a590c4a308652c7e1718782963b178c37d858e963715ec2f9492d941e24b42c84b198b9224b42c74b1785760244323c2b9057614ac07a86470d712c563bf82e70f3d070e0e186d8926b165c2c883ff07f624d2584c85b16112c4e1ca8880962329544044b0d85fe2c341a540b1818202c43804b0f8b76244a586c12d05752c2e11e82608de30c342f245558aaa0ec43784b098eca20ec49946b58d6a11b2583c2e305c21df2582c13505752c0e3c980b101821c3a580c4670a92171a525ca4b0e8d2bfe1f483ef0b1d2bf642f883f0ed224ca57dc8e70691159e2b3850295f300e42834af7809a00c22a2c5450d452bd619282ae95e712441fc84ce8e4721543914af190d2005c006801500312bb614182ba95d305741a542f185ca0bc43c24ae78bfa180444a494d929a20a2572c8a70bf62242570c3e907de165256ec60111212b6e17c89da947b170409d8a3c958704c409985e695770fbc1f685e2956f0dac1b686069553170424b8a3c952f1704187856f0bc92a460df829c950f15143594a7f860227a248ec91d069529e62b585e294b315a429c8590947b0c442f34a338df6164250dc96305211c8e0068722942b15942f94a11820a04824cec8191339283647b8301141924ee006893a941b258c1a54a038d3624ac2f449fb8d7619fa4f9c309061618524eac7cb13a927b6297857e92ff25fc2c849e98b82276a4f1c24d0afd276e2b585e493b3124c24b893292f300344bc49d5802e00540068702933b005c00a800d0e11264e49085e48c6703b4319498f819215d24c2c3fb12652606296866b800a19ac0f94979802a005c36c4975812225ae07a896b019924ee00b80150dd51c8e00b8722924715dc2844145828a025c06e491b85b60124114490d84c614ec4994901838a2b6c15248f58b6a)) (q (ReplayFast.packedGroup 6 0x30421d9c7cb0222018e1d987e710e216d443484b70a86018c43085790e4224ac4ed886503b21b162908ac0896f16d44348a0f0e4224ac4ed886503b22b04289853480c711640a9887110d220b43ab83e70a92018c0ac815f096e116c4868b2714060d221d9c15310e216d41d986c50b96116403146c58b6a21a4390872d11d224ac46e89190e7a17945158a7311be09141358c26878b170c1f883f50c0a13521d9c8710b6a2db439e81c518021c44389892b11de2daa088c3f707ea1b143f38beb0222237c33c88c511d21c4c610411190d20fdc1fa86c50fce308c1e28beb0696307c13387ad04c609ac08883b30e421cb44748919184e29ca1d9c8690fce308c1a58c1f04c609ac416875707ce172c2e785b9121a056460e89868223026c0a983bb077a0ecc22c81110f1a03e416d8122930f16cc2898986878b21a41fb83f50d8a1f9c6118c1f04ce1eb4131826b078a1c4438d88e9123229cc46f8beb184f0084416875707ce0d2c3a0873d011604bc612c18511c90f1643483f307e216cc289851910ca146c1ce8a9310c20e241e24c1d8e221c6c38988e9123223bc3a088df025e3072611c7e70d361a7c474892917d6308639e81c5180321a42d985130a32300260fcbeb069130764348b59105a1d5c1f3890b076a19440b0845f02222dc435c40c18182306e026812698330dd42784c178a92305623585ce982710fc42a4c118a8614d2607c54b0b912f7e1fa83f705f20c345ef8870981b05bc1ad4bd397a60a62605c2890541302602680b502512bbe1f983f515dd301e05d829c94f702dc53d4bf997f22162602c3f307ea10cc40a4beb87ea0fdc5f54c0381a20aca600cac110c92ffe17c834897fb057c4854bcb836a2f2a5fdc1b305392f5e1448bd697f30fcc1fa843297eb0fcc1fa8bf496432c8442c4bf78c5e20525facaef102918be0be862e97e716ec4684a8995120b0a5f8c26512652fbe2d58854920f145c4834bed85020c1c1504beb85f217e25f4c38507392f3e5e7867e8d8f1b1c2794be78a2e067c483c9070de52f962d487ca97c70fd41fb85f891e328ac4788a0e97c310cc42c467b8cf621925efc5fd0bed19ee33d85a510c119ee2d487cb0cf62f443d64b618bfa2d825e8c519120e2e9a33dc4d90a3220643ab83e705be081c0fc81a7067609dc5e882f9063208ac43887e70a6e15ac2d487cb050216cc388871911d21b9c49586bd054622ec2f485910b1e04ec33d4bdd97462ea4038497f92fe2e3a5edc96311bd13b600d881a844f0b6c0fc822709da03dc1644a958b3e0a824efca990bcd231e2a18aea844f0b6c113833a8deb16cc14088c68a6b1bd42d944ed802213b454a422f845e08a429b819509e5089e0fc801113be0b6c0288049002e26544f582c9028e27fc1a0825504b2089c29a4bd98fae276c3ea4bd7861a0a825eac8c511de28041494931877224c25e9c0a10f51277e16d80fb13bd2f4618f82c292ff15ac4bf4bcf91c21bca5e6c19d0f512e4e46a8b92852f0a0c14b4bcb809a08ca5e4c5ab0fdd2f1e22187e8978b07dc1144bc381f60b125e0c53105852efe2518ac6977b227418387ee9757118c2e74ae395c6018a1d5c3ab02c12d6e07d812688af03ec22b438d87160e3258ac36916292d5e1358b5a926b2b8449a438d80520e32228c3c308a12c9e1f78b56930b0fa44c24aad87da2ab2358c62f0d612c561f68b268d4b0d9c352478985a21e224c6c03d131924ee290893a960f09e45d543a18a4a0e82573c525173101a60328068818b2c1c58a40b1818a02c24a6cae7129925e63d6897881fb02bc07e46d3807e1b4a1cbc03f072d2eee16d81290246013407c86da97630d241a782fd02be18522b3c871001a2ec2206c40d081e186435786b90072159a5dcc1fb05912ede17d88308c4f189c39e4bb591f2173a5d9c06501ba03a25d8c871002e005436d4baf80f201dc2c94bad86320aba5d5c1b503c125b6291896c964f12542498b268dd31ba439a89e89753075419582ae974f067c2a38b8e950b0ba45424ba585b603e40934b6f923e2dba5d1c2b302960aba5d0c32f0be529ae2a3819f14d62e3a14bc19f052d00f601d803d05650cd60ea8335055d2e7e13c8b9d836a07aa1d0c38907412e6e2a58a0e8ac70e5453a8563086515c618485710bc92e660de81ea925b14542a1892c972f207413387b0972b206c13387ae9723208c13387b696fb150c5be8b9097271c9c4d54b918a862e3e26c851509e52e2e2a185b51662171a5bac2ed05392d861fb83f50be12cc62b587210dce2cc25a1c289061a0aa2598c4d90a2a14121a3c15f068e0ae40c3823711c92a0625085f489731ca435e8721125614542b589f90972178a51ac5b5150124ee0de81ab06e214323c6c78d127504fe09f8a348a1f148c1ca850e84ab094412a8192923f16dc29f85c8847708ec48f8802847708ec2218806923f247c2d3880e94ef15ac28249a384fa09d45578071056b035415a494f81a2258248fc23b100e2d0c232880d0a862b12466c19b0346027438f48b594ee26aa11dc94f0e961fec3ff871b0e262464477823b101e232c0cd81a3116a0a4c04e86110ebe153c29f86b308bf117c5ba48b58b3a28043d488b491970a64148809d014216741428a010c2222d62e4845f08d62d82273c19f0aa20a442ce85c88477) (ReplayFast.packedGroup 6 0xe244cb80d101d2020c3f34c3b8882220a61cc0d9185a29944cf80b506e130de06880ab01cd1b1e2ce85990d8d30d616e879e98670d2c34d869d125623145028290986302b4617c0bb06e1064e0f68192868f1c6c48c88f7068e285a5fbc0f717ed30b606c80e6921f0f343524649870e00c2298c531121d125e2d28808803b057417c832d06560d2c038869b0d3a01cc4958649118a044c1498299003a167450287a90ae2125c30a4c2b8e221c6c49588dd0bce30a625d834a96c32d840364b4f8e26150c5a74c27830a141a611c1a703c209c4610c27900e1307e0ea81e0983b0d2c1a4807704be0eaa609c0b501561c3a603c1a903721c02602c1a903721bda5fcc0b517f10d1e010828306021704388871b0c16237415d806d068e0d22600c2f914bd2fe607089ff82c627fa2efc5990bbe14125fbc163023d2fd6221887297df003c07c8ad900e12fae03180d1160e1c0a5f4c0b50e052f960ec82b301a224ec3eb8be38a361f4a5f0c08b0c692f7e0ec852303d20974531834897bb05540ad86148d5b1ab43304bd397a60a425b6c04d0e012dae05c8b20809f1214027812896c3258c50b4b4b807a1d5a59ec0ab016a1bda590c0ab016a1c0258bc0d113e92c165828b169617110c43c4abf957e17d21a3c08d068d2bbe16182c503ee03dc0384ae3816a2b060b680e2820b01240824abf895601c2557c1d910aa07a254dc3db090d0ab60ec82ac94f705e40b3807094a703644e14a1b816a2bda1f3c521072a295449783a303a6034c1f34a038606098c1a449ff82da01c200bc00d002a005c36f48b983f622e2329c65302c127ae01e8337100126e60e889b8868f05641a349c782da03aa4ddc0e901ce15cc01581e09363149c58549a38bf617c24cac5110da6142a4c6c5511415261e1b88432921f003400a80170ded239600a800d002e1c3a460c015002e21c600686ec8c5f120c317486d870e109a434c87509021e3a432c89509021e7242ec37310b921862d2887c90bb11642134667872a199a031c06317b921660318abe844f018c113413f80c604fa42ac06313450036031800c802b018c00a483980c620e2139c06304e5214603188508f13018c3c4401780c6005a416c063155d15ce0318572866f018c19b481980c627aa40ac063138d1cbe031872e9003018c4d847e780c626323e5c063121d1eb603189ba8eaf018c4ff474d80c62652038c06300e119ee03188c08caf0e0c3424105823e04a422981048c5f030c1c5842687eb02140f443f395360a421f8c47308ad0f9e1c4836e877b286c1a743bb870a109a101c5a510ed01b6180834a80c7261c031886d00da2f920c8c2fb069101b6031886d0b4e01b2088c65f13e501b603688191826216408882f917c621c41838a5f0fcd0446609885902222bbc3f3411190d201b440c871b11ba0d24131826b12321c444748a73184e237a037c15f04d60d3a036c06310da01b45b0887080db0644037806d0bba080c42c811115de0d0a088c1910406216408887cb05f21c4447483f307ea0c643f38b3d0e81080e101806307ce21b2101c42910290646031886d03220fc440082d3058a018c43682d30586080c2918ac08407018c436834510d20eec037806d077a18bc10180130cf60402317c06310da1d3460243f180c621b41f887e717be1c6c48c871111d204443e587410192237c04d80e502fa30121fbc16f107906461f887e70e2223a40e2819107ee200224ac1b9180d064638888e907e212543f381110f960a040e283f307ea0a94064843503211256031886d05a60b0a0c8c06310da0ef40c8874d10290fde031886d05122f7c15043f190d22f8c43884db10ca15ac28c871112561b9c15781c50a0a166453c806310da2f8c4388a5f10b2125442e83e78c0218ba031c3f110e2018c40c83f3180a17fc1f38b2087e3018c40c85c307e20fd42ee83f70c0605f441687cb0cae1eb43ab482d8eae2fbc03188190eae06ec53d85dd0b860fdc301817d0966104c57147ad87e60fc42928be88eaf21a443086c58a86146c29a465790aa006c267450984ee009a1fbcbf907cf10a40318bf710310f162c683488767182c46e88ef05760d2458685cb08962d5a031c06302230fcc1fa85af10aa10fc5f0406387e60fdc031886502221f9c0ec851082231f2c4348111100216ec1d988610a861724396891911ba1c843058283105a1d5c1f382fb149e237c5398b0d057609ac13180210336023447243b380c621941f983f70a421422031c3b300c61f2c0888801050616ec43483450b860fd41fb851911a216cc388871b0e26182c46e891911de2c3447b82910b9600841e282f905fa195c1a786c50c1217da362c15308b20fc41fa84ce8caf21a42a5882d0eae0f9c135890d14de112432b84b78c62137c0d243c58f96044440082830b7621a4586882d0eae0f9c15d8349089624321d9c111100216ec43485430a2a2342031c11110021f2c4348871060229fc031891c82231f2c088887107660c1c18587e710e212dc4328869078a283c393892912b10f164388869078a25642da8869105a1d5c1f387110e361c4c49588dd11de29e41a785cb088e24321e2c34502a60f145fa43b38f96044443885b510d20ecc48e89db10ca12dc3f38b4b0c4e150c0e286c510c112de43483f303b2294c56088610a26)))) (q (q (q (ReplayFast.packedGroup 6 0x1b9c4958b44841b069c0e981e48407020410185a90fa1080e0408875103e00743f68203100e083462e843f0b66170418385a5111a145c4478b131325083628985230b66223c4488711125629fa101c081003a1fb41408875103e169444682030f26029459582930192123c46287130b66145c497888e8407020440f801d0fda0c1c3b2885b020e080c3d9819f14e619e446a88e90d3e1d041a5812f1839080e16f8015044e304c38781b5009a1c1c018838311ca03ec23b812682bf02941d5408182be16bc00e80810fbe057c3e1863908822b5c41385b505022074106830d0ff216ac41084bb041e1e1451a87210e4e24ac49485b30a26145c10144bb904e1e945c98902841f083c208c1b506fb0e1c57b420d903a209c2da85ab13be208438885b30a26145c41183951325057630c84108103057c2d7863902be00740408c3d11660c1c2208889041a16ac4414081803a18e404087d909761efa040c15f003a18e40ae830708520df4629884b0eea02021bec3070c4e16d41be46278826189c35485ab113625bc45246a9860e1c4438d88e911ba2ca41a586678192054c4e6415d8fea1aa43c0846502ba28d4629872d0e4e1cac185830911ba246449486d7069e2f240ae87e50fc21d1c260895b00f61fc433384c28d5316d405c85ab0fde1aa45bc8387041a28344fa870b044e1e844d5819f0aa21c8446889071256144c2b187f0841b16d4615820d0b66283c2bc84ef097a12d461946a988b215e43938929115a16ca31cc5a702bd189e140873b0f0e289452187110e3623a448c8bed1652237c0458a1a898329bc30a8b8d17a5057e00e815f08861fa440d887d097716d4183837d841a172c25a84bd123a2a3a1a0c0b7138e0504038420f988e089c384420d8e421cb449588dd18522a3a101c56310450606140833c82bf170c22189410886110440d8bc7060e214c419875d0f9a02043c7815f05be080a040c307020e057457486270d361a7434f81c511d223144948b2914e6237c2d980c90116065401081850136144c071860d03ca18e404080cd025606020afc4430f9a110440d8bc7060e214c419875d0f1e057c101c80312d60d1c33c869b0b66285c03681910a26065425d825d11fe0d020afc4430f9a123c40d8bc7060e214c419875d188e080c06487410d0e1a2c4748689118a1a6c39a8b210f5e057c5398b2d06960d240ce819f041e083425d84bd0982097c2f3890b167e1aa41be83d29643089c3808b21036a0134018870707061c8c571c0fb08ee306a101cc4710360c1c497887915c61ebc5e2895b04052f16183871b11ba22ac43d4ae395c61a7c2d2892912b621da571c2270e022c8400381b5009a2b8c071815302c60d34038825d178925ae2e08281060e23a4305892b16520aec55485e7012211344b54295814e0a52630c227002a1c0a62fc3ef07da17a262ec3070e221c6c47488dd12322fb41a48a73038a097456f4bc7803a2f1a62dc5a90f7d31661388bc498af0c1c34d892b151e12446254ad7904e02e456b84650f092b5e04d8ad693bf23a449589df0e81313e1618c4f059131562d287b4953323a449582a315322a3a629c15d08ca3102326c92f072a1932628c38909f52c9e2f485e70b7e2c9a627c14702012a4605d8a909243035c21a43418b822f5c49085e6802b0b7c05580f9043a0b240fd81f70682047c091805108ee00524e0c0f9177200520d6c1ad13812f6e0528bdb0695057e0af82650699313638a802f0745312e49588e9072a10f4326c0c90c99312612282a08c9b0a9c15181c50b3a19342f24c1b816a306a623c0ab13e9310e05288de97fb05645fe4c4191e615e261cc035006e0a9a24dc599093527d606989f48683050c1a04c2f80f20eaa54dc04d0252047c01884531535283618383010fb9007600e8a0d105e2d8606c8a65185a267c6214a1b8042061431a4a0d803a21fc00e8a6083830e240e08a1a803b00742d7801d1276123c06c8c2d14ca267c617493b815a018e06880e6803b007403181d9127616cc15980d10a42224428d888c9277207c492c71b11ba2f7a031c01d0fa2207c4478063112616d44928a0d072e254444685171275283606c8c2d133e02bc05e870e927731144484925891e249461c879280c700743e8881f00c61e4c2d389258ece21d424780a501b203a40a98a5f05f215cc1a5869d0d3e231449482990c3b16cc06dc1950a2607aa031cc390b4e123a00ec01d1882036449d8924803b007401e80db00c6123c05c8a0d01aa11043e78523138e26d40758071032a054c5d48b611009007630e801d072e11042478889110a25442da88830a2e221c622c54311a1283605c80e515821f9a00ec0d9185a299461c803d133e026c074815318862c2c22187cd0eba20cc429878f10fa11945068803003a297a621c961017a0dc2620c441103924ee4cf80e712c202f438449258886206a30ec9250b4e3102290c1d90a4224ec4da4063888207643c887cf02ba310c2d98513136a07a40ca825d16c21874402809b00c602040754c438e362374531834a988300f424780db83b2036453280db055a267c4dd8370924b16942d3863f091e036453282b3072207144924c39985a02ac61c4c3f912e14941d189b907121bb2492cb0b09b2145c2d989250a0d30f622087ce810714944dc83a50746) (ReplayFast.packedGroup 6 0x1c4449580a50e362464149859d15760a143738309060e27cc32f81cb153e0294149859f087e29dc4424aef8b662a7e21f85191109297610782f914be28ee2d489ac946309ac492c15b069d0f1606880e8847b0b744f782c50f9629745b38095020201c451d84550999083e11e88a5041e1f641e2886b10961dd4459815f114224943fa8a5b087e28c44444a5b8e221c6c47488dd12322ca41a588df167229ca518c7770b6625bc289889b12d729541ca83a503ae28c447f49258eea21ac1e2815f114224942d9843f0a36222454f889a82bf22cc259856b0a3216cc388871b1256237448c85e50bd20d241a5859d026609ac131815f0525083e11e88a5078a1ddc43587751166296c3fa843f11122c843cd820f1142148c1ca83a51462101c5c18070841f14642d987110e36083c46e80390696280c3558bdc885f17a4107859d0b7e0a8c217839291eb02ec056870c878b0be4183896b0fe908f61e28aef0fae08f42bc84590b6a244c3cc88670ee217741a28605116605c45ae88f50b66144c20e84d109222a3c39c88dd12320d2414c825d12212d761e28b5d183508f61e28aef0fae211c43387710b6a22cc25987210e5a24ac46e8919087e221c5ae85e506920d2c11e807715860eac30a826f067a2f345e94b5d85f20c1c52f87f291eb16d4388892b0bca1c6c46e88b3096610fc1a4823d11e92bbe45983c50b6a2bbc4898b210f312bbe57783c50e421cb4393892b11ba24a454785b30922144c21f8887158e199c0f5825d06912bbe1e283070fe61ff650d8c1a878b16d41e2830706020be42da8b7b0fba1f943f087470e921ff44898b9b16022d642bc87810f42117416d8b5d00e62bba3fec30716f616d43908727125624a42d9843f0a2622b445b87eb0d0a29543fe838903a6034c3854b7b86160be45bd8c250af211745ac85b5160222cc259856b0a3216cc38886e71256273455d8a790d461b34618c43f07252dee39389290b661464612458393b613645bd43c5972630c42e48583078930c6390872d12562374615c5e50b160d22526c267149a2e6a5c9c5b50b661c4449585e50b661c6c46e8b9311a130a65658800984b10fc52f82af03b222122c1c69b0d3e24ac49485e50b0616ca5dac2271769306e21f888697e316345074b7d816a1b7a58cc6a30cba073225dc8dd12320d241a5826b04c612ea088c5150ad6150c2da8a0f16fa24b458c872104d6098c1f486e712561a0c2f28037030a0c1c0884be98cbe072a5e4c48105e6176a5e3c2c1023d2f1609983aa976b048c09480f9009a006256bc2db15ad2e4e2c38348971b0ae45bac18b03992d4e1b3836d09e12d2e11381290246013407c8702967f03e459f8122968b01340904b3f88e611fc4e04b39825e080a088c11103952c860b880b701d50bbe29183950d0a0e9438a8c4d080e02ec5a981eb053a075c177827e95ef035c0744ae984ce2ce256bca8d16952a660558be894cb286c5244a6187f20e7a52ec7cb01d5296e50d895a948706a43864a1b81b230b4532899f186128361c88a5a93eb16b43ca87b5010306cc04049cd86d20db428149c788ba172a496c56b1259264e0b880ea92d7297c4adc43f111123fe2038070919b06cc0d481b90db122ce2ee8345003920be0c486308ccf06e40d480188487090c28246398aba2672313cb8117e1103e20786068acf1a9c1bd41af844e1d9c47289c1035e06d445e41af844e1d9c47289c10e0e013445e4081816e2dd200ec081116600742d787da803b22cc0408829003a1fdc44a8627115221bc4278779050206bc2b3846508c6116c3ce882f097a16ac44e866706060bec40882db0f7a240c46a869f0e4e23fa2b3c1af050221bc4278779105e16ac44e891d12d61ef431c82fb10220b6c3ce85670b66256c28988a315261a1449780d3070e1b6a2b3c281123a1c6c389891911de2f5453985cf123e117c46641af912a16ac44e81af08b211943ce80b9105e12f4213837f070e199c17c82fb10220b141618c4701f61b6c10085668ccf0d2c34d869f11d224a43a0895b14b906be2d5889d0502247441787bd12d606bc31cc7410c72032434f892f1252256c45141af8ef60be417d8811058a0b0c19d81af03ee2b1c21b86db01ae02f40da838700e2011c01846398c720d2c3a086670f3925ae34388e9118a23bc3888a730b9e13bc2d9494381121b6a48ec9030aa22ed247fcb2d17022fc45b4420380421d0404582029167020444a86a9888621fa31cc89515d21a6c34f882f11d224a43a080c9125e16ac451895b1139189e04086270b4e21fa313c08114c10a9e1c1803084070d241a5873d00ee08e4612408181020a9c10185af0fa1080e15380810406224c40f801d0fda189c33c87110e4229cc2d98a0f09de0d02313c281060e23a44958741151e2a642168880868316ac44642a78102080c40f801d0fda224c43a8307087e123c31387d1054e1e4c2348c410af2054c396872701d6237449480ad017628ac2d9870f04ba144c4e242a78b6a0c1c3b3876510b602dc1a080eb01ce08d40a980c911ea0d2c2d9869b18ae23a4495888f12860a9a313c43f0b6a0c1c3b2885b0c7223a44958bed151e17941228491189623d444786270b6518e633c872111be10742bc4627860e23a4495894317d9080e2d3820289770554260420f8ad6)) (q (ReplayFast.packedGroup 6 0x98c0e28a250e2224ac39d878b00c204ec06585e90f2215942b5850f0f2d018649580608b7f1934459820f09ea0cac512871111d216a43bf8bed038a1c6435e892b0f0e1e2c259834d0bbe16943ca8a590b7e12cc51287190d7a1c44373892b02661e5c47485df0e762f4c2ca85650c7b14441ca899482bf16a43bf406180c2242c1da86610daa18f40af81cd000610fc06645bf80ae15bc0b085e50b22193c2a2c5bf0a8919362ee88b3041e13d407a832b068a1e04215817109020b7c38d88dd11561e8400a82271001191600a82270b4a302436f46178efe1e7c2408c61016a2d2a2efc12f15861674151444d851217042ba8a97089a28f433086170576024406644998cc2185c066444d851217045c68bd6865713d4107832b0d361a7434f88e912562314494843f0b66146421585a9188610be3e7864d0fa910ae07a88b6865703d427a832b014a0d241a5815508561ce439a89191252237c45b442b84c609ac05280f5116612cc27a8c5f0856162c2f485e50b3a16fc1498679087e23a41c98a4b118510ae05280f509ea083c2d9871b1232237c3f08747097616943f7432b81ea13d41078349069605541958735125216cc2d487568657083c131826b1166316c2d487570f8a16cc388871311d225f461c85a50fa60cac2f385e9164e16642c38c188657124425985b30e22317c4748c3912161b540af87d50656126462587ce8657317c48586d51861057e474856b085e276a07ac4f5065610ac0af869b0d3a1a7c305892b118a24a42ef892915de29dc2d985c10506285c53f88f7082e146c2f385e505720aec35b8569030e04dc22680f50c8a13822efc20f14ee10fc2d485c114fe179c2488a1a892f146c24b415f89ea083c1a4825d12d613d445984b3065610ac329834904c6057c2d9871112562f7c2ef463391ee18cc15d45df98be1db42ef880a8f97317c3d1873f0bbd194e21584f5041e16a43e086530eaf146c5ae46538b8216cc388892b0bca2f642b281d914ae26522efc5c1178910ae19584f5041e22cc2ef869f125228942d981710a26146421588ad134a1f2a215c93d0a32146c21587b50efa1edc61b85208b7b02d4376413398be15ac4ed85950b2227342f485bd0b7e0f2403c81330ca5177e107832b09ea1d5c455893d051e22cc259841306920d2c1318a5d02a616cc388871b125624640af85df090227f44b689ef17be317c3b6876f0d5a01c45028ab3151925b61a483450f6e076415980d915c1177e49e877d153e2b443cb8a9313de0cb403881d9160e0acc06886ea82bf13d42d987111256317c373856b13b6057c2f480370bbd24f616f82dd0ef91d5e459820f09ea0cac3ab8267069a16a449e85130a321f545f289b4927b083c45984f5065616a40a987570b661c4438c892b0d7a24f44b687d4927b1dfc240826715e51d5e2d4879f0c1e1dfc3a282270eae120454c8a8c8cc7198c586432b89ea0cac5fc869b0d3a1a7c49588c5125216cc21f8a770a32146c2e085e7092224f44eb8a1b8f9e1f5406c843c927b286c532888303b224f25fcc20f065613d41a4825d12d6083c2d9871b12322fe405288f70476125a5fcc5b30e2224ac10785a90f8217045ec896d83b210fc4b687ce97df16a43cf4beb952e2f162f386ad86960d2403b8bc4881b1ab401c440b88161032313c25f0c4d1a16291868487b30f5c1ec85da92ff14544bf4bb585b62ed25e9c3e9185d2d2e16d8b4a979b0b6c5f749bb800e26ea5ddc22717752cfe16d8b3e95c70b6c5714bbd800e2fe25c1c0111845195e2918656957b05ec55e4b1781662c5a0d6c2d50359270616d89c081830bb40604b7d82f2038254cc0b715312ce61708bfa95e715ac2ca8af30bd110ae5888481044e16942158757151a02ac5be442b801e2ce2195c42b0a2613d410788b30a3222b40528a5d06560d2252ec25d12d7169445fc513117e22c23e5c8ab06571a7461288c5065600f414c87cb032a079c15580e8915b22cc21f8c25065600f43e580e901b216a43e7442b841e13d445985b30e221c6c389892b11ba24644be8c5f06920d2c12e826704d6098c0aa842b014a0a6414981950b3a276c2f28587115a1db40ec81e0915b237445685a517be225a456cb53097510ae2d4879f0b661c4449586e7096621343a285a50fa610ac0ec8beb056510ae62f8743076a1b443ea8bd90ad629b42df85e908560e4a307c2d9186913d610788b30966177417c8301060e0c241858a5d09ea1f743f287470f0212040b882df116e1c6c38c88dd0d7a25ac3d0860f0b4a22b24b5c21d06762006604870a8c1f099c1a78c2f0b2e151c4b544f58c1e0c0427a460f94ba0be4107860f0a32146c52f84db072e1e5c16f821d187d183e17c88010c1d2a7e565823d0ef9200652f8a9e8c1f16cc38c86bd0e36237417c830b061222cc52f8acb100209745bd8b8302e2183c3ab4b83868a2b8621f8b96900312cc5658ae1069e0eac039880096f710fc3c84b5d8b4a1f4a59cc0070dbd2c462d2879495df027c143829294bb0c1c1078a5d0b521efc45b871b11ba246451883070e8e1f843f2830b06121774260896b8b4a2ef245bc749116616cc21f8513115a22dc4b587ea94ef16cc21f8519100a2c444054a5d94ba0be452f84db15de1c6c46e8a9f146229da54fc43f0ec129de17c84db15de) (ReplayFast.packedGroup 6 0xd221c5c04d071627f2525c47516b50e3616d804d00620e340fd8228824f06d409349b193620a4a521c54310ed24e60da8938947b269c47c88f683c706ac0f143c7878e1ad250dc19f14e528160c2822091f711645a8467b8b761a1c474869111de1a6c47d456f83462e1a093c0710cf609e42b7407d824e01f409149fd836a00c24ebc8a10b521f524e6c8970b5a1f524e4c2390691271e3e789bd8b5222224d8c59d14e125b614082830fb90ce60a1833892d70cbc15748f391e617224b1c5190a091c1e0da870692af201c17d87ec8a670bec3fa42538a66094c2bf4939808e08b2256c14908aa12b2461c7ab11b121b642b886c916f115449c48b5887e1bda456c4db0afd21b641b8761126521a623385530b9d20062d6888c8ffb16b455147cb88ce2dc23d5c5b9138d0a3655d85b510d507be14681ef140d1ea6093812300921eb23c5cba500a227023abc621041d1afe11386ec8c43169403044e585de029c0ce829885df18443d4819705210186090887b024213943d782ef0f1e1afc2d487cd1166120443b88330eba214c03084b30a3616cc388871b14b624ac46e89190fd20d2413186ad0bce28142e082931006026c56b44e5824221dc030862085df048403082ef10ee20cc3ae88530b521f3443d851b09761392310c87b0bbf146c1338afb0b6513762d487cc85df21dc43e887b0267146c5c94121802a2264177820f026601844598121002a211c3b888670f321ee40b8848105e602043eb8a5b0b66144c458843f110e0e54604871482430bbc107813300c2005445984b30ee2219c3cc81710902137444f85df0b66144c21f8887072a1a1451b8715016a00a44ee812902420b7c31045df8e221c6c474892b11ba0d2c2ef8c1c8e17067c10846178faa0e543e742ef80c2005410781331166137444f82ef0fae2cac064843f125e221a177c015068a0bbc60d44dd802a219c3b888470a2e16cc52d823d8b521f5a099c133002a1fca099c01502662262108c0a5053104ce030801504221c44495871b12322374099823d116600543cc89bd01b2306a11ec0150fae1dc462f80a506920d2c14c829302b605545ef819f0b3a185c44f42118b6610fc28988b109ba221a030c8b309660d1417c8301060e1afc108887710061fa42d487cd047a21a43c782df058607b438587af033e21ec3d7851b0b661c6c3398b9500c11c2e4fe89ef0676255c5b58a8c847b084435f85a90f9a21dc419875d10a60c24185887b0a3616cc38d88dd123228c42604211860e00543f980150602203400a889911661afc2d48015047a1f5c00a82f90f32211c3b888670f1605c424082df0b660b0c385871b03da067c48c867305220a6457782850136029c308812913e601041328210847b005417c8757014a041c3c585b30e36246414c819f0f722b2c11e478b89b622c23abc5a9002a1f5a385c7990f7205c410e833b176a02d400c46bf8d7e083c43b46bf841e21f42da86638cc623442a1887a8cc7146c43d46538f6e089c4e086ec8c9f1e8411389c10e1519362b58ae88b0714542c146458136237a31ec63d0efe0b6c3cf463d85ae0b543be4633941e15e41e784471361185e4ed857104dd17a622d85418aa6150435c45bf833e125a2b7c049178e246a17ac2f5023d151605980c30e1d14461838c5289eb272450744978aa222d2226c227016110be0b48b66885702f443643c9805e0dba1b8c4ef141d0d36455896314e50cae05e8018842702f4075413b890611d44e04133802a1ff207ac1b9148501862a3821280b708743764015841e13d400a805b0d361a7c474860b125624a421f85b3085625bc28c85a9085e2fb40e2844d10162e14404405b802a0cac07a88b3096613d41078133090222ac09d817100c216a402d87570502125c2e0837114060d3439c8679078218ca1b8c5c11855016e10784f5116612cc19580150b661c4438c892b0d7a317c2d2837100ae016c1318a97150e15bc0b087fb101217942c8864f14b215121b8c8b309ea0184259832b0b661c441a6c92b18be23a461c8349069609ac2ef83aa80c313d445984b301ea0cac00a87470fca10ac03087dc82770bcc1a4834b0f561e8c39f87a104d6098c14485c10756198c3e541338f161cec512878300c31c442e0892b17d5005619584f5041e22cc32680150d361a7434f88e9125623144948a25087e16cc0b885a90a3210bc3a080c905022ad200ac5dd1166083c27a80f5068a16fc0b8848105be005428d88ab0c8a315200ac20f0b7e22cc32685dd09ea03d419584b3068a16cc38888e9125630e462f88ab026609ac131834d0e822fb406481c506e20054113865300c204ec06585e90dee15942b5850f0dd90dc60e285b30e2223a43a0892b06e204ec06585e90f6215942b5850f0f6d0dc62d9871111d21d044958c5f187201821a6c1710b52185a099c4f5116612cc195864d0b7e22ac2d9871112561c6435e88e9069a177c09980570ade05842c885950ca20f2435f8400826713d445984b30656177410780f50b661c6435e87110dce24ac099864d11d2177c61c8171068a2f4c2ca85650b52185c3a08bed0192071431e8015044e194c1b885110dd9194e05a89dc8c7b18f43db45bf841e0cac2df851b162116fe32688b3041e13d41958a250e2223a42d4877f17da1d0425985bf04d6))) (q (q (ReplayFast.packedGroup 6 0x18e2e184c50966018c00e822308a60f842288931091216ac2af4451898a0f84103876f05b6089c35f845110e231645fb81db13fe01c408f8279010e246c5f581e507360892229c063044612cc00e85c308a6182429284c509661dbc0f584fb04f20f6c2d5881909fe121a229c89f098a116444b82f58a862c02111c89f008a1f540ca81b7112e150c4578ad080c7227c02287d50b86131422c822305ea06540db81b5034e225c37685430b9e1cb448c829105320a0404d80630fe10bd613b82cf098a12cc11982f504560f8c2458453148216040f0422384ee0b3c02287d50b86131422c84b30a6e0f842e7822305ea122c2298a410fe20a0430e42f584ee0b3c0b783f70d7e016c17a4223898a0f842598223036e06d40d3855f0eb61bb44e0893080b7089c3b7805a898b227c262889711622cdc3cb844310f2169c5bc88a106e6150c4b78bf98e2625f4278859911a12f0e0b780ea966f2c2c2628897126e227c590c54308ca2c062e78727157f24a44b74a9985de28da4ebc56f0d6509ee1b2835f04f61d324e6ca5311091afe05580b50d7d272e2d5896f112d24de2d388a09227205455f46d585d62cda30ec0450faa1cb439389191252187414843718e220dc42d9465385a20c6460641e383a2078a02dc049009a1d3402d462d85060af230cc897098b110c5e344518f6e0b6c3b7804d00920144329881917850116022828f13ad0116022889e8243107c52e4045808a208c09087f1051e218c421876d08a2107c4b789cc88a3244c4478b210f2d107e38988ef0e36237449243fd94061ac20f8c5b908b6171a0f7c5c1126d011602281ef02fa10fc54c887883df223c2208045910a01144518913111e128c2ff876f02fa2af420f84d5102a11441eb84c51181011658082e10f6e0b94450889f059a202c09087f105c61e5c489886310861db4186854b0b760a2450789cb122a1c84396872b01de03c4079860b125619cc1c98a0703de090436686d10daa07c430c86a3076a0114235826907fa18b40128218963310fc43c4b018b5e21e45fc8b0102fa2c641b24c098b7616d4405831f11452fe614789d71226223c2ff88a30b6a2fe444f88af18892fe614789cc977f09d41ae48c788d2231a58cc76f10b210fc57b88849603110c4474a4986ca0d7c191885882432924090876f1443297c416817915550486489888f02422884524c5af149221e2560c5af00c125c63ab88788243228c41185af10f216b409044f986e613e2489c4430b5e21e2348c1d103c119ee0688ac113d5064e43188430eda0a2417d85bb0b46138408583c1088619ec396888f0f6e244c0c987968b4716ec1e0871a821716ec17d828907821cb42e585c9079e138434388e90d221a6c15d82b90696112c29584bd02161ad2270c5bb0b660f0439685c90b960f3c17d82890542105434d860b05760ae4225823f031614ac58c441585f60a2415082a30b7617242e583cf03220d2c11c858d00ee04bc25e826f0756117c31343c185f60a2446e868d078206441a582a105722c3411c807712e22dd20c9c4130eae228c2dd828910c6210c2d9843f110a2efc44f88b1115e06dc0e086ed0306064c2dd872d134e1eac5808b59082a0ec427085a2922b0aec48a85c897d703ec3294be5913e22bc60840418082085225fc59f05250f1e2d987190d7a1c4c477854b16b223442e785970b7212fc1e34871844e0b6c1978a9d043a2f0c43845e98b9617a42e44bdf850616ec468854907652f662248630978f16ac43c4bc589060dfc5bc4bb585f21d02461caef11852e9629181e69727173c2a885cb0b6e117c27781a3033616cc38f8713013a2f5251bcb8110d21eac35944a9886628dc254801c94cf149462843df88aa299a014c02907be0e3a5c6c0d308712e1e2328b4a96af0d941ae81790e992c6e1418b248cd703ec3d44139854a0a8409c80cc811b09040108a07057617942968187011a19aa4c0c24100420c342ba8bd7140e17940458185130129a642c8a68924b280c60b86b1060a2c9a358cb5908be305c4998b57124913162fa8b1b098a1ac24b6c96d05212e160e2873c91c72e9c4718afa8c7318e43d246f18b821bc25c1c0d913a52dc62dd86068c73156c31c4b5d832a067c4b481ea84370b1410d82ca96b70c344184b5185ae1e12597cb2f0b992d2e2a585ce966b16dc29f85c696570b0c12985f28c6716d4388871b0e2624ac46e88ef151e17941a48a0f0b0e18ca1b8c6790e420dc4148419385120f0434682a1057207140c94311863619f209bc311057604dc2f34a8184d6098c1d5456d8b22165c2b68bd29347268c59a8a80964f117c1a4834b02aa2d5a363c0a1013a146c2a185b311a21c4c36388ef033618443af4afb8506240a4d1c4a11345296614185bb0886285c47b8a830b92068c0cd863509d62962579c547120d0c3e2a18ae084830c3c15c82410bc92b8628d8ad18d8e2342565c3b7078615824bfc54712fd2b0e0e88b82957700ec073449b893623421d9c5bb0b661c4438d83b30e2508262dd87110e361c4c30588dd11de0ae458683490412172255ac5bb0b662344388871b0c16237415c8b0d0692082611b820904dd2a7e2a5853501b60a4254cc0bf01d52a1e0bd8a7b003929de50d8a658b56226252ec5b314b716ac4584a59811e181a12fc30304be) (ReplayFast.packedGroup 6 0x1c01d800f0e0210fc221806b0ec61d9c2d984350e221244251892b0ef62a3c18386970ea1045601f8011000e00ec00785a70e0210fc22187630ece10d4251877b0c4225143a8408d8a2600fc1d183850ed6146c3b9406b807610fc3b1892f008214643b94063817e2aea01ec03d0e91011628c88d0808301043f8806b040221e2020c08d01360114035887900c6223c08a8823008218040be87d50ede10fc44280e90192035c5348830811b04544118063111e05f4075406b8b4e0106020889e80b71b8c538404180b6064c02287d500d61fc414080410e221c6c474891911be0a4404d8195008a1f541408063111e0454411817d12020782020c05b0326010443c81151046018c44785b30a2622c40f5895115ce06ac1cb894501a61bb2035c8a100b6064c031888f022a208c0be85a111462f9444b8041178d016e02d8459008221e445081151046018c4478a5b0b661c4c47789a70af2202c39888a280b7010443c80450faa2284031888f022a208c0be88430eda10bc45185b500b6202c141806b14b604943f8830d0b661c4438d860b1256246447b808d05210496031888f022a208c0be8b6680d72284031888f022a208c0be842f114616d4020887900d6303a02dc063111e0454411817d085e228c020887911420c7402d87b70a96283c035c7271252297202dc063111e0454411817d108101064508063111e0454411817d008a1f5400d81ff1016227c1f88193085e228c2da80410f6e0b3c422805b0fe206043cb404180c6223c08a882302fa01143ea801b07e2064c21788a30b6a0194035825d0ede152c507872d0ce610843cb82d101ee1e2409281ed008110be2ff84a709a10fc6031888f022a208c0be83f1114617fc55243f180c6223c08a882302fa01143ea876f004e1edc2a583f10e5a24642da84210f2e194c3f88281153d108608a8823008a1f540c0843f139a1fc21f8c063111e0454411817d0b92283c60484211145080608a88230ede10fc510888483ff07fc3db889f0b7601143ea828300c6223c08a882302fa303c3968919156603aa0ffc0450faa018c4478115104605f43b7850883270454411876f10b1049e1698b5706be09f43a6412195de2a6202dc063111e0454411817d0d7e016c0944115822a202c22888a103fe225c0c987f102421edc0db8063111e1dbc093842f03ce07ac1248c20824f045440584511142064c3f880450faa04843db886310861db428985b3113e1c6c3898bdf11ba23bc17e82ff024e1ac43cb41ff89c611444508115101616ec44f88b11889049e031888f02e230dc21780eb158616f2090c4511142045440585bb008a1f540908897131a2bea090c451114201143ea8115101616ec14181210f2e0cf443c81930fe22d840ff4121822a202c22888a103261fc4031888f02e22aac0ff4115913e114445081270f6e152c1a28b9100c6223c0908171020e1dbc3b68453116207fc2d588790eae228c251811505f2206445588fb099904561a2845100c61db44508121020e227c09387b71722114c45885ab10f21d5c08a88a283ff0e5c44289511631045644f876d00c6114445083450242041c09387b71722114c44788b10a2605c408a820101d202ac05a86ed035607fc0f389b9028a1604165420180c612220ffc063111e05c425183f1118211fc20183810f8d045644f876d00c6114445083450242041c09387b71722114c44785130ede045405580f9188e27741cb82cb019e0e940ff88fe822b048424580b50dda080408a448b80c60484244c993111d114e2a585b30e361c6446e86bd11560d3c2c885970262091c5e943fd860a2f4a093c063111e04840b882db0d7e089c59f86ed009a04a4239847f001a07ec161812100c6223c0b882db0d7e089c59f86ed009a04a423d88790eae228c5fb876f0662049a090c4511142210c1fe82f902421fc419788a3091625c2090c3fd0f2e12240908452898b247c22f88df14e6028404e8b93033611ac46c43fd913e0ff43f8879714be221422888a1008a1f5443188430eda10fc43c89cb0e361c4c48c88ef0b56225c36389b087fb114445080450f2e1f5443188430eda131420f89cb10f211a40528c4317b62f5446a81550d3a1c9c1fe44c5808a1f5427f869d0d3e231426244ff86060c1422888a1008a1f5443188430eda1ac43968727123213164948c43139621e21dfc5f30bea13141df82c2898b004c45b82c482431144450886310861db4090889e891718cc52e448988a2228402287d510c6210c3b6848910f21d5c23480a511462f54197869d113e1fc449288f91885122622888a110c6210c3b68489065e227c09087f0891311441a2860488a7018c447876f10f21d5c451843f110a128c22989e4890f1c6c389891912fa095a228c5a710f21d5c451845100c6223c2fd876f087e22144f384a308a72af440c4451901611442d280450faa225c458890915f5114622888a300c6223c2fd87b708a6156c2ae89a31181114e22888a300c6223c2fd87b7008a1f542d3887908a62c6c0528bc90f2d114e2d288b088a3169c4b844258b76303a031c06316150f862e0808c80c7018c49b42579206067c2a382568447109407540639616018c40584c508b2269c39389290445018e2628459113e018c3db854b0b9e1c9c494889f12de1862111c9cb113d)) (q (ReplayFast.packedGroup 6 0x151440f82110a3225640228b250e260bbc2dd809b11de1e4c40385cf02de0b4422c835b0ba2048a2a2c03b1122152c17c834504ce0c14181801d0076170c1a286091122216c41d8765068217cc38d8719083e159446e86bd0b262f4c1a743418682076a090c03b0f66216c41d87650a8a1cf433587a9033a224439e81c705020a8c2a5851912b22c9438d871305de022c48c88ef024218d23d4c7b30a8a1cf43358a73118a1c4c4ac88908cd7071444887a914e6231438985b30a3619aa3d4c1c5033e19ae446842f0b56123a108c5ab042109862da8a8f0bca2e042bc8a0f088e0f3c13045458d0e231447787b30502240c4468291033a00ec42d883b0eca048418ec5ab10e905ce3c9868502e60c7418d82d1044e01242a2811f179a0b0438781b5123515163c9822700761a140b98345160615143e8802710e917562d788748a170e545c644e991ce25ba01dc03b0fa216a4449403b9126169c01d44858792078223bc09b1649114e28b890916650d3626c85b30e221c6c37388dd1232095c26082fd09d20d221a0c7890681095e17f8155069500ee12b881f0076123c4598895035e0a4c462871303b722443c4895908a506be14082830fda2e0c403403b90ea095c40f889303b602943c9834d0a161694179888d0bb611dc24288910f12146c0d7803a8a171ecc2d2888d033e224428d85470dea241c247850b0fd90d3643a80a50f26026c12b881f1166225444981db0b4a22343d488070baa1ecc1a68537033e0f744838523091d0d3644687b3033e0b7c2b0852f178222445d082f9069a1fb22eac89305be156c2ae88e50baa19aa3d4c875056e1ea43d982f311221e2428d803a8f532bec46287978e261e264b788908e9b1a14162425783b6224c12b874d0fd9095e3c4865702ce049c403827504fa0d1412b8763091d1e26448834510ea1b543b98793100e02943a687ed188619fc47082570ef62a141b187b30e920cfc5d3888d0a4a188c2f9477b85f220c406483270eef1d2407442579122225415982568ee70b4c3a8474d8ece123a2bfcb411061076e44981db103e2b744a6887504ae15ac4ac87110e3623a449589190afe1fb4378880705a61dcc3a683590cae2bdc24747738ad62564388892b0fda1bc4403828111d207140ff8a888e9b207c0f081951336026c05287930d020d6c07082f901921d022bfc1db103e224c4a68add04ae2564388892b0afe123a2e9c355056a195a2bfca53100e30044f442b38ad61bc408ec11d12b1095e2bf881f0b661c4438d871311d224644be85a5111a0acc0e281d903ae1fb43a48bd70e7a201c17c82d3107a095c3d942b38afe0acc3f68041050216cc38d89191459174607b865685670acc06c848e8aff146c229c88d042321d421f848f08a6148c2178b8d0712074c38741db90ea076c44988b315ca22542d285d10ba6223428d85b30e361c4c48c897d04221e4c12b87b30afe00ea2f6c1d905660abc06c85ed0a1d08461088c43032a1fb4256c1d90081076e44988751166225457287651076216c4ac85190e361c4c48c897d0b4a17442e9888d174e1ecc01d857f0f26310c25d87ed05f227bc50482c514be076c25685f88aff089c6098a8d0e9a1afc07b82c303ee01c201dc71b123222cc44a88071636285c04d80a5007604143c9403b8e36237438888e90eca20ec42d87ed12ae00ea19acbbd0407035403841058cf60cd44f5875300ca0412019c033040509ee129857f127109ce13d875102ce09ca0fec1fd13ed1dbe13e80868027004c0fc8227189d1db622088868ed716bc3eb4007800e2922093c007024d1d9e0038a2084f7001c13d4763800e244a3acc007150d19ae003866a8ea7001c4ff43c9800e0f223a8c00716ad142600385088e9b001c3d44083800e020a1f3c00707cd1d260038a7a8a3f001c28f413f800e04fa3a2c00710a909ce003827286df001c1b74731800e265a376c0071179009e00380268dc7001c4164573800e15ca19bc007066d1afe00388188d2f001c40a461b800e186a34ac0070f591a16003874c80e3001c0384657800e216230ec4690b9d0bbe38d8713123223bc53988df0ebe067404e82ee8c33290c43d45bd8b4e188227ec4fd13c5094e27e82528b0313f45954041974a01022bfc4fd13d915f650e8040841b083402045218a4201021f3c3e7008115de493804089b7136c020456391720102156c2ad0081148e34280408a3f2abc020405380a60102287c9950081143632b80408a172864020443d887a010227fca93008113362b180408963143c020433f867e0102245ca75008112264da804088a72c4c02044519246010221dc695008110e65508040886b10ec020442f94aa0102210c92f0081075e0eb804083a7074c0204395872a01021f8c57d00810e5e2bb804083b3076402043858a460102100c51f008107fe27e858083b713f42bf419389fa076a092c50b008104562868040811b13f4258406b89fa22c2031c4fd072d00fe1668976807b0a04481819f179d00ee1018741006704bc1a5401183e224d2007c51b0b29001e01f8011000e00ec00780330e1e110421c8762806701ac031806b022a1ddc01e803f0ea61d640198011000e00ec0078745050202342d98b250e361c4c04d891911de038c0b886eb098a25443b5406b822a1ddc01e803f0022) (ReplayFast.packedGroup 6 0x27c1c283210a3e18040be87e5128a03ac09380c901362d6c3ff438d8b4e214a190c817051a0c762d3806086230e5408a428d8b4e214c21f885710de027c251857c845b2bfc47e86fe83b70fb41f783e90b6a2c7204fc09f003a08b40ed84d90b56217a128ca0b0521027e43384b303b6136426f85990b3e0fbc1f4851904a2205c4ac871b0e261c6448c88ef0d7a16542c7826710560ebc1d683a90eaa0a441498021034a195432d865915161b2c377809f013a11b42e5855684e7237c14880210349094613987e502fa094443785ff051a129c19485f4851b0a3418880c905f21d0434388c5134a237a188c25110de0a3434b8b7d01361dea146c65706c509ce0be825110de168419285ff0bea129c32b425184a20a3439a892912b2219a128c1db09b2169442f41db90ce14640ed86e70e222562116c44310a5076e1f583ef0a05061e5ca887a828f156c2b1412193ae1552086c2cf04e5042e2d1810a81db09e413880708077307c3a4401d912200ec446851b003900ee01d80ed0f26051c40385bb0b5a1f4414181da803b00ec44880ed0f26051c40385bb003a207c090820710b620ec2d988d10e221c6c38985430a9214ec305891911de172c587845f10ea1acc32c810d0fa202fc59c410d8b76285c47b80a1021a061c0d241db867a0c720a3c147003a207c3a48121003a207c0b9c2cf0621051e00e881f02420b3c13b8751003a207c09082cf04ee0d6c00e881f0076170c19040ed8242007440f82e7020e09dc01d868101020fdc3e882f902e6201c2dd828301da026c60988f7034e19e446a860b0e4e0ae432188d281db0a0c01d85bb05f20484173820710761d940ed80490d2e1b8c44a87ed045a116409180ed028e245415d80710a6e1a4c12888d50456065450b422d850616ec4d38a3d07e61c84474860b125626020edc2830b7604a408f845908090076090803b0b8608b40ed801d01720b6c22281b5009a0e345fb8c5904f201c2222c12105b6089c387813b81f204ec03ec07d0d2a048a13dc32f0b01007626287d1068a007401d8891045a04842e1885b10761d943c986090b8a2234222841f0fda0cbc4e9884d12d62ea41a081d901aa27ac5d0870f10a209ea2e2c5430a361b1c468859d1649106635f867c83b721d426287d1068a007401d8891045a048442d883b0eca076c388871b0e2623a448c88ef15de2d643d587cb0d6619642b3888d036e18b42e2846908321e4a2e2c765107600ec44884c50fa22bbc42d88ef16b21eac3e586b30c760d1400e822d17aa2804053829111b2061421f888102722e0c3f644198242089c609803b040e11642e28ad70fda0a0446f8a73014e106441781a48c5b21d4090803b0b86173c30e84590f26089c16d8c13151a1afc10e870f009a2a6c62c87528acf150c28d856f15a1131601d8891024216bc04088750f2616b4234888d169e076a019c2810b661bd459287110e3623a446e803305450f06539819b0042247c26286350b9e119c461434181a2274a096c5bb149e2454479812d150108b61a0871311de08b2085c5bb07821384085872d0d0e172c462841d11ed11162d581da845b00ec316880710b61d94448822d0a2614641a085a309121fb2116c03b100e16ec2b3888d112211140908279068a08b400e44458076201c2dd8567111a18b40f5820103c2224401d89590e362374388860b11d20d1400e88070b76159c4468b590b9611642e483cf0242216c41d8765038a1e240ea87970b5a01cc03287d105062c6c5ef8b0d01360bf43588b090f2611143a980490cf628423cbc345003a08b44484789900e1fb44ab8c0a845b00ec403885b10761d942d689eb0fa2255c5ef4205840a08b2316c03b100e048442d883b0eca06540d381b3036a06dc38787d1111a285c33c88d5118a23a434f87270e2616cc2ac85170fda07646014567807629c44484559882a16ca118c1fb0ab208c20c3c1870c5913ce37182ae852f146c2d988d10e2616644be88ef09e213cc2e78c170ebe00942348566824304843e8829710011b960e98040852f00ec09087d1052e02dc3c980bf10ea1ecc2a8846916022242335c2530bf10a5e3d9803b0cd622342a882968cd704842d687d08bab0a245b845bf82f203aa14bc1210fa20a5c39389290f110a5e01d82970b921e5c01d85bb100e16644be85bf05ae1e4c23485d48b7f0a740ca8ac91121123e0bc8696855b0b343a842978b9e00ea0f1c385099906be3a980e082cf2df437182b082431ecc01d81210fda06bc44a801d0cd6059c44689ab0b7e1cb4156891913861b8c4038b7d01360a5a0b3c1210fda06bc00e81e302ce2d9a0f1c121035e14943f6801d03c61ecc09081af0fda225400e866b0ece2584247466b8076034406a85450b7e223429281e38cae078c573870e8b7f145c26c85be8a8b0e1428f41af82421fb43d981af0a8a03443358521111919ae01d8551033e2b4428d88908a8b06bc09080530fd906be09087ed00761ecc2a280d9035e22342a8819f0a2e136427986e513a6246457d8806835f036401d85ab035e267c4e980e710ea201c60985bb067a1e4a2a2c1210fda1ecc01d80630a8a17462a8819f0a2e2b422a2c083111908461ed83d7074d048601d87b31122152c090888d033e2b82090c03b11221ecc2a5812105f20a0442d883b0eca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26c3ae8833069a1e3c1798635011604143f482fb0e810d7601f87cd10060a0c43d8519164a256438d8919142e008438988ef11ba1c44305875d106616ec21289a711a629c458683cf07660bf41ae826b045a0ebc2248655096d0d76401875d10f6146401f87cd050620cc4ac871311de234c4d383cf07660bec3f482f90b4211643888425164a24ac53f887f1352054c3c787af013619ec2fa86c907be2d1438042d98b661c6c46e83c706910b5e27e85570cad09ee0ba8070829311b439141338a822eaa04bc17101d500fe2d6803e812b27e437d89e8807f21dc04a87af10f6151c28d86191006025c01f887f0a6a2502034c35d06be01a432b403f90f61fa413d851b012a1ebc2a38133103600fc18f85f506ba052432b413390f602543d78267026509ee3ae883305b20b5c166887d0f1e1d7c40d41338b661c6c38c88dd0d7a16445ff8a14812f21ec04a80970c32200c43b851b0f5e04cc43f85b30e2623bc4d5875882670cbc13d84da812f18644018877012a0b6416b82cd10fa206c0c3809705f20cbc099887e812f21ec26d892d10fe2e844e985f504a61f8c04b88b686a70be41a9835101d203ac064829b120a0aa23b1c3290d2e195c0bf83648cd3151c29a416b86ba0d7c0b586568c3321dc43d80950f5e2afc3938425128111361948656812b02544a042ff87b61232127c2ff049d025622680948b43256438d871311ba23bc12b86b105fa1ad2295c2fb051216ec34d869d0d3e182c47789290572117c2e589590b6614ac1e785170aa911362d68618858307cc334865f16e902564a085ad012a200c2dd887b10ee146c4684117876e0f0c2af4095812a043440d4095812a045a058c4db0fd1025604a82d5040e21ec2fa82f906660cc435f831f103616b443b896f0e3623742d0878f044e0124226834b0692054c12e80b1179a0b0446682288b4321ec04a85f50b5a21dc28d89410eba20cc18f832f10361fa422ac41f0b65045e2d0887e816302c456c4095812a0b5416481f905aa2a4438080ad17f503060b5817f00e102560a48455012a0b545fd4095822e025406081008ebf107c4b746218c4221f23acc5a910f9126e24d85b28d731104439467d851216cc17d871b11ba06441a580770d7113de4678a8287e711e42fa41f196b207c44c2423381da0ccc2fc814904350896539867f11aa23843938a4509ed06fe23283f2811f15bc27582870c0e023c149413f96d61d52060c22705b602c403e87550f161c040df80c1009a1d6409f823304520f74112413f8ae619f409f475985b61c8c3928a9d0ae608a23aac227024604a407c8b6c8e6b0f3c2938554826721ec39a832d149a1ebc076875503b21d6409988768eb306dc10081e48eab16d408ec11d13b51d462d687cc8e6b1cd44ac84da8e6b16d4388892b13b6136a03ec0fb00f91c7e06c817d01d11c3e1bd86a707590f1e1a781310a961c4c38c88ef0d7a16441e382470d61048630883a880b30164090410b80b2042a019c05900650f0602c83c0825b0164096455980b2156214bc059052d0d3602c834c8bd301642f4441f80b2107a270c05909c1168e02c85a2878f01641e342ef80b20bba20ac05908291bbe02c88c28d97016454046c780b228da29cc0590a711ae602c8ab48413016410446b180b21ac235ac059164d0ece02c83b28a8301642a046b380b2236225dc05909751ab602c86ac89830164260462780b2189a137c05904dd1a8e02c8c1c8d3301645fe434780b20d1a34ac05917b90eae02c83aa88170164205467580b219d2340c0591761191e02c8b6e8c870164465462d80b22762314c05916d1185602c8b048c270164323460980b227ca301c0591265155602c85548c03016435a43b180b20ec22ffc0590c2517ee02c86a28bef016435c45c580b2242a1dac0590769158e02c8a6e875f016431443ad80b21aca1d4c0590c290c5e02c871e845b016448641db80b21d7a04fc059062d017e0be84a680bb09f413a876280b30ebc1d683a900be017402c822d15fa076c04f85628b4316b4030451f82fa03a41b1850981ae195a146c40702fe00720edc51f10a60ebc1d683a900be017402c843f10da0e5421983af00b2017c02e83a9075a147c429843f10da110c284885f10ce146c146886b0a8611e40ed886e8aaf11f42fb439d872a0e72284c55710ae147c28445638b5a1f222abc42f0a16074c29183890d31147e2d5885f045b0a3443588670a86146c1164509887e214a26bc4130c4113560e98310851b0a342d487c889a705f425242978a860a5a268c5bb122909062e08240826f170409b44cf868a1422265c1790edd019e0338758896712cc30144c989661822204c4b30811007626a801c898f133c00e44c589a60072253c4d10039129626b801c82f705ec00e417f82fe00720b2c165003905a60b4801c82d705ac00e449f893e0072239c473003911c6238801c88df11bc00e417d82fa0072251c4c900391286265801c880f101c00e4481894a007223fc4c7003911f6253801c88f7128400e447989460072236c47f0039114623e801c8807100c00e444588f600720b8c171003905d60ba801c880b120400e43ef88f200721f6c5fb00390fae2ff801c82ef05dc00e43e98c0200721c6c39508a10c86300844300390a362d2828d003a110c1c6428d851a) (ReplayFast.packedGroup 6 0x6bc10788a7088622943b88847041a0f3421f888708f216cc28984150cf219fc46a88e90ce21a7c39387ab10d21b1c5c086c30bee19b420b880d17061fcc069825f09c6147421b80c901ae1d0453e82f9060a07140e385f90c4e180c1a7807300ea01c44e7824d15bd105e20a88d50e4e1a7c33c88e9088606bc10788a7114a1dc4423820d079a10fc44384790ab2287c3f94415888605c420a8a3f101910560d788a5108e08343b884e50d8e1cb446e872111d2110c0b88107041e229c1e6843f110e11e42d98513040e0d145c187f30502237c539825f0136065448081e504ba0d241a782f9060a0eac2fc8073049a09fa1e6c71b0e26246419cc8ef09ca1b1a106c1af041e229c02787f3088610fc4438479143d06be0d784d708862b920d7c4d70886229c42387710672083421f888708f20fcc0d785f105f21fcc1cb87ad00650ce64538345087e221c23c83f30be209641f98479035e007425386bf06710f062038070841b11442388af0835f11e400e833707e500760bd84070039062620384a481fb1afc1f9404f908e1dc4106804f09c603f443d81af101a23dc50b8aef1366008414085bb0442062420e8417122d06be10680fd10f6310c3cc804f0f72089c2d2820f114e087c0e0801881fb16ac027c20d0f720a044238771113203f42d9871311de0d74406804f114a237c1488033013606540cd81a305f206bc43d82110f320e2e02c86a48423089c16d821d003201341c58a4b15e207ec11482c701ee03b20d7c2810522068c0cd88df123e1eac57783c0809f1dc442380fd06ba20343dc82dd035e1e6411385a700c2229c10f8019016a2b8c0268707001a013c0b684190ea506be1068c43027503f603580d301fa2034423877102162294443843f0277169c43d40fd81a6221c0358513113208343dc8281108e1dc414f84ff02761e6462188df052221ec04d809d032a13bc2b781af003203f407681e5038a075c0388073042229f439e80cb06060ea2108c8470d0e23bc2d381db114906be289800908560e1c1088031074e011c204846f09422bc43e381fb028a03740a582ca82770a7c16d813b00c2229c10f8731036a02d40268bf718b203740d7421f85b602ac10e86bf06620ccc0b68bcc82770b6c14088df0522026c0ca837d02760062069c51300d613541ca84210866087c1d1838701a6006210fc87b088611e403088a6841b1ee44628713043e221c2d98513079a110c43d85ab00d60e54210850b1446035c00c80ed04190f3646287130b66087c4438679125623a41e6830716522fb4064843b082a17942da89b2882b071428985650a0204921e6c8c50e2616cc10f88870cf223a44538479082a0f344d944158a2601ac3e443cd8ee22354393869f118a1c4c2d9867911d2211c20a880d043e221c3dc84e30b5621ec3d58ac70faa00641138a25030211a430e80a50a5215541e6859a8fab06dc0e08a67144a14dc30e47d18b5621ea3e4c311087a07143d9c0c914f91eb62d2806a887701ac210421f887e21ec2d388a5053e1ee421488c50e2611042d9843f10f61eb4453877111aa1c9c34f867911d2211c20a880d0fa21f2428982810f6e1ecc27f82f90656087c21d890103c91f460a287c702f61afc3db843a8f9309741a4834f05f2054c10d81450f8f038c19587b709fd10ee0bd816900e203b41f881f708750cae057832a8f6f16ac03547b391aa1a7c33c88e90e821cf40658349069608e403b826e8f5b19e449588e9060e2ca42168a8f0b4e229234ac6110d29082e105877f0b5e10fc3c747a994e20f862d6879484171cec3c38441144a1ea43cd820b0f121e12105c17d144a1c44305892b0e36246438988ef04160a041498579141e026c1e783e10efa09dc167835b0b7e1a121f0ca250e36246414082930522008438988ef0e761e1c50d819717021e543778a2884170a0439d87870f060c3450b88f711a6281c10583e08f5310fc2d3878e827f089c09f47978f2e0b345a84797963e1fe23c9c2750e911e2e0be83628f131c4449588e90b6a0c1c5f685e50c66140401947238aa21c8a3b7c97d17111d960ec8bac8e47067c56846fb82e21292352c5b311a21c4c2ce859912fa23bc59284f10b9e187404e83cb0d49186638d8713123223bc32140598a9e14fc2a184ef0b661c4c477845f00b20a1c04e8b248b0b213c14b88a687830c5c1e042498492064a2abc3f90b0a2d22290c5210b5222a2290c5ad113a155c2d7887f088618643ce84690b9e14844674619816e025a2d0caab01b2019c3f345578a86229a290c5ad113a146c45344fd8b5621fa012c44302f9008e01280230531139657784e4896f02d405586da87bf222c1eac43f10fd0ebe1d283d5074502c64018105007e1f341d782f905f602c21d7c87b07be1c6c46e89190692285c12e8195075e1fa40ec81e0875f1d7441980330216146c1d743df90f61d7441985b30a3621dc02987e902162182029c05301a214821e3c3890e010d7617d8032869b145c1a6410586ba04141d7c86110ed041643d8803007e1f344ac8711125629fc43f835d10fa146438d8919142e23740cf87af075e00fc3e6880305062c9404d8a3104d61e3c0c882f3020a1fa21d7c03f0f9a200c43d89590e36246450b819f0f5e066c388892b14fe21fc1ae887d05061464592802111d2)) (q (ReplayFast.packedGroup 6 0x220c09d851303b2136c0c6c2f90a1e1594574870511ba0d22023c04703b206260338c0313d62e8c5838ac30ded034e0bd80ea808f001c40e806712b21c6c46e818913d60194561818d01a61bdc02389fc831b08945fa418982761b4c033839f080e27aa070c0e100cd059e04d80bb08a61f3a09dc06713d604ec0ec83f5074d04ee03183a28107014c031808281c32cf433d408d95ce02141d04067800e20744458067110616ac09d4067800e207407087cf00ce146c000406780ce1e44003881d1116138c03080e10f9e20dc3b085b30212201404687b10e46169c444410985060c042e087110e36182c49588dd068e179c12086ac811b02e40468b1705b6089c06a86f701da013431781b5179608a4525853081c3001c40e804f1115019e003881d1116019c02787ce80cf001c40e888b0276019c10b888280cf001c40e88370ec2000428d80670b66076438d8a63097502364e989d101ce08944c8832d01c201c2033c88b0b6601b4402871b11ba04ec0b380d5011a08940758067175201c2046c5b300da201438d89190e2224ac41b8761000e21343d8808d13522e5c000408d8306054c075809b05260a642ce8287033a15c434a406d8e36246446e87110c1601b4046810911ed059e0b3899105f20d2c0a980e882cf0894073413b8eae21ca070c06701d1034e06882b105f228bc070408d8b820c04576404f8b5a2b0201dc271183d00ae3a980ea800f1d9c0178443009e023432b803b02fa03ac0d780d1005e104c01581a9062a194c0d581a7013606542a2800707d204ec06987cf06f6221a003c17d01d6083400386e30236062209dc43f005d00ae01d817d01d600ac0d780d1116a00ba04ac7cf100a1e4444187b1014a0d42027c03b0422151406c806303a203441e481dd074500be01789890e920254027813b078a1c0209dc02f131200ec0158202812b00ec0c687451389023619182b4809f15145b0806302ce26243a48a2316ce1cc432b89c4805f151401d851303ba1d9c2928063005e0aac4a7808d073e0fe40c78af5009e110437b404f807606542a281a70d920be418c813b012a30ec027854708821ec204ac6f3113a226404a880882771b7449584410275063e2a2876700c60e7c20384f2811b253c2928767007607740ef851306e60f241cd837f0306063c0d3808d04b60c94364425b8ece151401d8195053e0b4c0bc87490dc608d412d8565187613644cc86dd0dce140c28281cb08821032169c5af0ece1514075809b0172015426586e3041a0d6c25982d3009e11043e7888306f71ec44028351850629aa046c54502fa09345b3822301721294263805507d612bc26583c30dc601c4046825a8557151401d87670a4a00bc439844102fa03a415580d5073600a41c784cb076e0f6c4f584af098d0aae2a2803b0ece149401780630a2605f407480d1073e301c3808407034e27ac155887e805f018c017802b06a221cc220824c86a310ac12685bf073e0f5c20442ab80c621ec43b87cd0f5e15ac2a38ba70dc21bfc530858e849b05f4075416781a202bc0b341af93161dda01dc03b035e03a2112c0af017a1bda0d7c24d03aa06bc112424d835e00ec00381e10cae0d4415a422581aa0aac51c807080771e4c01d420d86c62d9c32b41af835e075411280d500e2080c068820d03a2151412680bd06f50936214806306de09321bdc1af03aa080c11280d500e203442a2820d0852018c0e8843f0e0200b4126c39f0882101a112c1af042307543bb420d835e0754101874903a215140748b6701a2036403880630dee02f40168873073e110c20342038e9216fc10180e4835f174c0f0413b910e222c4f48804821f21f405e870c81a71f4c44d88090f6a2a8c38b4059913620243da8aa311a5013e2208767110d000600088a5035e04ea000c1af10f6211c3b88001041a2264069871b0e262464477810f09ce16742da85bb0f72013c1488293114e20343f9819501360cbc108879908ca01642e740d3841a00042d9844101a6221a087c771108e00041068899035e21ec27386470b9617243dc804f0d4e118c3f98225021e16cc3888713011e1dba112c02306f501f616d807c841b06bc3e8416982f605a40384001835e21ec0008171003f02e4075400180021fcc00f820d035e21ec10b8899154626ac2e888d3114e07644b5880c842f2d844a8806300a5083600f80010fe61e640d7887b108e1dc43dc810f14ca07d62d9871b1232190c0d1819b0715007e00087f30f3206bc43d8727125216cc00f87b9021f144c3db8489129e06d40d38018803f1c9c49485b30a261cb4339891911ba06bc43d87b703b2014c24481e911322a8c0ca825d16660864087834e800306bc43d804f00021cb448c8a768003013c0d7887b003e000423c88a713562992000c04f0f3206bc43d88470ee2093408585ab1702117c14088470001007e0278b810f32117c14081af10f6211c3b8820d049a042c2d5800191322a8c48e8903033e076c235867f11aa089435385f70ce21a7c1bd866d04be000400f81f5042d093602781af10f617440318951113108360d7887b08660e542e88a64835f211c3b881af114a083c453820d08860f342d98513087e221c23c8ac7049a1e6423480a5147a20345c187f31886034c46a859b0e4e0dcc30e853709f606ac0de8018849b) (ReplayFast.packedGroup 6 0x10fc3d88983041e1ef423c87b901fa02343d087a70e7e100c1c084c7074e05c428984550ef903f61018983044a11b44bc81af0b561ebc21f87b10f72083c3de852501fa06264ac838c81fb050c3d181af0f7616ac3d7843f0f62089462389830f72080c2368979041e1ef407e84590a4a0e9c1c486d90e221c4c37388ef031213542e583a5164614642cc8a0c81fb128c20380fc844b06bc3dd85ab0f5e10fc3d88203011a1e843d3873f0efa123417f83d70f72107c2d989590a260e72101c2030f71084e1f9801d0d7d080e1a282031306084c4ac85ab0f5e10fc3d883950951084e0d787bb02861e8c04687a10f4e1cfc20f87890efa1ef4239847b08ad080e2d6879e835f06bc221820284230c0c6244203835e08443dc80150f7a0fb42d28acb042625e429782030be1084e04687a102861e8c0d782250e36246410987b9002a1ef41f6845107b216a43cf8c430df61df2112c2250f7108463dc8211118a1c4c112c96f18a908460d787b9002a1ef410883ed17de050c3d1808d0f42084c62185db080a1df20e4c6e711d222ec0e483031529088e18282a28427183c621893c8423110c0d742059232237425d8a3114060c142604143811a1e840a1869f12521ee44b787b50e7e1e9c09a85a50f7504d617d82890d3623a4151869f12521a74477860b0b76138415d85c90b9604d4048852b08960f3c30941e78b760bec144867d11a215241d94143840a1e7c2d782110f5e10fc3d887570f7a110c23c8ac7040a1e7c0f3825d0286037a102c08d0f4208143dd87a70e7e042c1ae85190f7108463da87b9011a1e8417d828912de0d2c388815311d2083646d80e8840b1ee404687a10f4e1cfc2d285a90f6a1e7c28d835c840711e456a41e7811a06443d04189835606220efc98f0f45077632f83a883ab027418b41cb8b6e16e41d641b18b2206c42c741c38a4a03a432081e6837b0a2c20741b180f619d20d7c5a70f5d0236003808c831b169c3dd417b8a06141c12281ca820b1d5c3d7408d805610a408287b500a6018c3d287b9011a1ef400a89510f5d02360c681d1005610a40bd81050f6a014c031834113d6023436c418d820a1ed429281050f6a300c0f389b9031306f436c41058f4a04140ec838509b607a417c825d0f7213a41a4410589c61e94082829f0e7e145c0c487bd00c2104c2d987110e361c4c38c86e711ba24644be86bd031a1ee4341856b031e06540cd81e104ba26a41a4800f00f20c245f48608831f0a445c48b65050a0a1c011890e831b071434187b8831300ac214806302f60d0419789eb0d921b6404a843f0f5d05ee0bd80850f5d05ee2d387bb02f6085c3da417b8f4616ec0b388d10a861ee20b3c51b0f71056e17e84c0828706c40e14111870a1352082c0850f5e040e2d7879e81c3038415d844b089e2cba070c6930c161adc39084490b99037e29281ea81ab0fac060836281332cc45bf405b8882016a04ac38716be084a033c6a10695011e02380850f99011e04a804b005610a404c80bd015e1c0c03380d501be2b0c02380e10d92101c3e9851709b2018c3cf87d70a8e0e7c1b9822309e2131c25286e10bde1bfc32687da81c3011c04c80bd015e1c0c03380d515861e7c0e8804b012a1f4c01584290a1e1f5c2b2851b0a8e2ba437e897d080e0e1402083a7032a13e2023c0950fa6019c06a804680cf012c0334099809602543e9814101d605ec023c07113d61f6c023809901b3169c3ec4099870a04443eb409592ba021621f802a80971104015404783aa00ac214862303ce07a40ca825d01da1f5c3cf897f0a1d00ae01580d9086e012c0158a5703b22d8403f804701b216844e985ef0886041203fc02b01b2019e02d87e701d1016e0bd80e88097297c0154047800e00ac06c899f00961c245558c2d000e02f440d80d914be26ec0a181d5008e01c2025c02b185a001c06c80af10362aac3f38047888605ea015c0831106012c0338047005607444b5880503121ec41b9888700b6238c4e3404b805607440c487b10d92020c4418007103a221c133851b031900ae023802b18060dbc01683c903c203ac2b982ae8057011c025836f0106220c0ec84d9038a00ac1b98837070e21cc44385150a8e13c436e86e10dce1c9c03f86c70d562be203fc04703b200ac1b98083110601fc4b9404b83b200ac103804706e6020c441806701a20d0407089b7100a02141db8103009621cc443805b137a0252025c0af013100ae02383730106220c03387b100560d0460189eb100a076413c84d9010a012c0ca81b30f9e22fc1f240858012253c1c7404b87720f74025820480571ec4023806707920dbc01581e1160e03b419b82b480571ec4023802d007602140158790810b020c44187b100ce221c0ec851509b2011c1b988370ec2041c042813b05aa0b743e788890a8613c4370872703e904ee19782c3058a22dc335408583b2011c1b980831106201402d80851111016e28a84d90a8616ec02d84f0810b020c4418515000e207441b87610b521f3c1a6826b069a056c4d44047808e221a03fc19f138d011e041888302761b4c03380470f62151c0c789eb010a07440ee8be70f9e24ec1cf86f700fe059c018408580ce300c09d8083031e011c3d886d3110627ac4b5880511c61f3c60281e1010a0e7a0c7c007008e2e5c3d8881d0106))) (q (q (ReplayFast.packedGroup 6 0xc06412880d00021f5c04b8799061222942d685af10f62c3c390872711d224a418088470ee2079c03584e08613000411e4301810a1fca0a1caa3141d046e3eb80011049025e04b80b910f6110c04b80b70fae0004412816f017221ec180811b06b6195c21f8af7110d046e1808097016e1f5c0008825000e1fcc140816f0136046c1688293101a19e447480e9019215d445383eb028609d4138430185f2025c05b87d70002209400387f302de026c2bf42ff899e006a04bc097088621ec3b5800117862092178c2e707ed0ba6374868283ef07dc00d408d811a1dca169c0ad1671090e2fe81f0831f1c4c4be871b1232063a03ec4430fd21d1c3f082d300fa02f42d585a70fde1fd42e8801b03aa06d41be878080fb0b4c3f0874708861fa412187f50b561fbc28b85d10b66006c388871b0e26246447782f103aa1e0405c8bc514b21f7403e864e83ab145c2d9871311de174423282e9166a2f542e7845f0336068c0ea42f18b561fbc28b85b30e2623bc3fa85d10fc21d1c22c82f1166a269c0cd81a30fba0bfc3c086a517aa117c0ea42ff978a11d432742f18b561fbc28b85b30e3624643fa85d10fc21d1c1748781178a11d4327896c85d3145c30c85b28487110c12142d388861fa422082cf0fd508a6114801a859f142c1ca83850222288c39842c180561f7a011c543123e2dfc1128a71052e173c52387790fb6008c1e585b903361bbc30042b9828a0374032874c84df026c567426d81d2024c0754263807e1f3212bc5a7113506be20085c50d8105ae1f5816a80f713642b587110e321b9c49586bd14da22ec0d7803900f61abc35586770a72163c2c883ff04d9093e037824f0d02098c1d4423784ce146c4d4416b8ec605aa104c49f094d056e12b815a83fb0a2417d85bb026a0d2c0c88077041207f415c8b0d046e09ba0fec6930c161a24390855882131c4449585b50ae20c24319406d80da042208ec307023903fe07f81fd00e10afe23c828c856f011c3df42b583ce14642d142af8a4a26fa155c39511050a2e14081be84a3152c128427d8c3e285a13dc88b085e2272099cb810bd216e40998628836f06dc00d4247938a064a06ac3eb01aa091c2fa427182fa0fac1b14265869209945c086a30b8a117c2a08c150bed083e3e185c30f8a1d0c3eb8271041e1f6c13d8287087e09f421987ce850f099c2a5871b0e261c6446e88ef0d7a097c1a4834f17021f2c3d582f9060a17e43018565175d09f64ac861684f709c42218479135909c613387c50e861f3416c85ab17c509a6144830d140d096e24883f90989092e167801a848f11f432b41f183e21d241938bbe848b0d7c1b288c90296092c03842438b4e1fa2109c2e90035082e26c83750815062e0c5879b0b761e54538872712522892101c5af0f1d062e3ca8345144a1c6c48c818b05e20ba43bf8afb0035062e0c5879483e30d7c22683648317289438d89190e2224ac0c5879d0bfa16a43bf8afb003609dc542848f06c9062e0c580070f02082c3c8830d0bba0adc0f789e909220fa40be835f11921cbc21e418b800e1e04186820b0b820a242d4877f05662894388871b11d2182c49589190aea1cf40f78aa9152e1bc457d84930ad225d415f818b0581077e16782e9101d06be2498b3a831b091c121416582ca09ea0b3c02b0fd5040e1348a1280f715ac01c86af0d56040c4fc859100f60fec2e283130c59040e29e854d162a2cec1d640fd8016121204cc27d0d0902363c9812680bf195c0f5401b811a1e8408187af01321e7c00d80fd0f7616d421f87b100be237c56786790a2624ac3dc8519099904160eb81e881fb02343d080990f3e03f402f88de81fb19e447480fd0f4a040c3d7844302fa0fa400d808d0f42049c0ef80e88037040c3d78ad50f7a03f43d2801b0f7617f408187af0886041202fc0990f3e040c3d780fd0f4a026c0528bc30ef9006e04c879f02061ebc07e87a50036110c1f5847900bd026608187af01fa1e94221843f0f6202643de815187d6041623c828d0d2e147a04cc7b901fa1e9408187af0b521eec221817d087e1ec407580e9015a02ec06b88cd0db2195c0f080df038a074c04c87b48207041408141438182129c252847d078104160c6808d0f4216ac3da81670b662b3c389809b11de1ee42a1822510ba173a047c3710b6a16cc29a871b0e2614fc2a7891911de0a442bc808f09d62f641d640fd811a1e840d787bb01fa1ed40a187bd060e16d4082810305020dc4474892b13be1d04547842d0f6104160a181050f79050e07e87b5035e1eec04687a1068a1e9c39f814302a2080c18283030f7213244b785430a3617cc38987190aca23bc35e81f10b1d05460d787bb02a203f43da82130f5e11145bc83730f7208964b785430a362fe2109c0fd0f6a06bc3dd87b912de150c28d871311a225f447785990b9e106c2784143835e1eec0a880fd0f6a050c3d182f90d7e080c0ba84070426116417a87b8842712942f784c6840703f43da808d0f421e9c39f84430f5e040c0b38032831311e410941518e7e02343d080fd0f6a06bc3dd87a70efa1d7c3dc40fd9306080c0d787bb02861e8c04687a10f4e1cfc2d587af087e1ec407e87b9041e1ef411289790a4a05443be841f0311054623c8171098e101c35f85f90af601c406b8150844b06bc3dd85ab0f5e) (ReplayFast.packedGroup 6 0x6dc0158a670f021bac140818304e5037e3bf89f5018b150c3cc4025804a1dfc1f082ed0f36037c2da81bb0a2e110c26c80c5004a1dfc1a287870e7610fc3c8871f0f020a343cb8a0f092e0c3414487210342066407084d10c1624ac0de8137029d0a360be8799051a0be4074850906b50a362da89db169a1cca062c1bb05da1e6c06f85b5004a1dfc06285ad0f2a110c0be8799047a044c02e81e105f207142c1841b171506ee012877f05da1e6c3cc854307c1037e3ce84430f320fac012877f05da104c0348783031606ec06f865708fa0a32012c2ed0f361e1c39d8a25079a0bb43cd802505fd0bb62d287990642062c0468782844709640b440cb8196088a099c6990265091e12381e884170de4105401b85e2006a169c2d300350abe157801a84672e7400d41df83be006a01dc03b0035081e119801a80b3081c02c413f827e006a10fc21f00350b9e3aa801a85cb104400d42318462006a0a3c14700350b86548801a8027004c00d421b8436006a0c3c207030d03b6076801a85bb10d400d42db89fe006a16bc207077d05ce0b9801a85ab2b0c00d42bf97f6006a15dcc5900350ae65dc801a8103020400d41c18382006a113c22700350ab659c801a845f08bc00d429b9776006a13fc33b003509e6583801a84ef2e7c00d4271950a006a134c7250035090638e801a847f20e400d423d907a006a115c84d0035009e013801a83f7081c31541f99412006a0f1c9ef003507564f0801a837f259400d41b592ce006a024c049003501561038054836707ec00d41ad8ab6006a0d3c2070ac10136026801a82d707e400d415185e6006a089c27700350436103827e80a3014400d40f38aba006a077c22b0035035610382f6819b0b7400d409985aa006a04bc1b50035024e0d3801a811f09e400d405d8366006a021c2e70035010616d801a80330bb400d400985c2006a000c00110f6110c0218825000221ec3ab88a700120062000c0010ed5006600087d70cce024c1c280410872074c0b48019009f02ec075400980021f5c0218825009e229c00480ad011e017414e408f8086209400087d7009e229c05685ad1132024c2d488a5032a06cc00d8aa30936144c075843902d1017600087d701260e1421c816901d609b414d805c809f000402787d6808700043eb85a9114a010c04980970f320b3400380ef0b5e21ec23480f302d605f445385b50b8e1c8449580e903c609b415c4069859a0ab404c80688003024c0218001104a0334452808f063e0354079c09308861104189887a81ab0fac19f80d4819b000441280430b4e0234190887a811f229c0008825000e1fcc140808f012e1e642da833d10f60334507872d12320a442d5851300022d7444c40cd8002209400387f30502023c04b87990b6a0cf443d85ab0002209400387f30502024c02180970f32226455184ef003606fc27f832b0499023e04b87990b6a0cf443d88470ee2023c53240938126229411e8093114a169c43d800101262294021882501470c840464093812e1e6406680f30fae000441280070fe60a04051803d113204343db887b1886110c33c817d01d209344748093062a070a086c0f30fae000441280070fe6033404b87990146211c3b880ff85de16ca051c0f30fae00044128043003625a408682af01e61f5c0008825012e1e644238771113201ac0ea80a307d6229a079c0970f32033407985af10f611a456240f38b5a01aa066c537019a1f5c07987fd003503ce02182d503662a4414e80ad003207e400981ad059209e407f40ef808614dc1a282cd0b5a2a8c00d896905a62a440d68018819b025c3cc8001104a001c3f980cd0f6e21ec2348c43087e110c46a88870e4e05442bc88a6819b00044128043012e1e6442387710146229c18f80cd0aa207544b48270819b000441280070fe60a0459280970f32226405287d08147000441280070fe60a0404b8799108e1dc42da808f03021f4444c4079835a006a021c0a300f2010c40680970f321edc06684f7114903362d38042814701e402182cf0ed901e61808079000e1fca03cc0430ed60c0403c809b049901e640680970512010c18082930cf223a40be8079114e2d042ba4079851e01e43bd827080f30fac0f8817d04ee195c17b847d07de129a021c87b088621ec60d80a3114a01e43eb887b101a0c5c14480970f32029414986790c1623a402183010852033445385c1061a2f5c2ba8269057608fc5ba80ef01e21262066c3e90ef60fca051c31700f21f5c40680970f3221ec2dd818080f30c241808043049a02b405d866700bb1b9400c404390f6110c16b82bf101a0c5c02e88a7061a1704144887b0602025c3cc88470ee20fa44528469161e1c84396872911d2182c495862504d20aec09b82410de2179c29680f101e60e4c36786cd0da218ec4af85fb076a03340218b43038e18440f980a306ee154c089807907a50b5e406831700ba229c186887b0602025c3cc817d05ae1f5c052857e85af0afc443805d062e0a7c16b830102fa091612280e885af0c044068317051221ec04b879905ca2294587872111d20d4c28f42bf887e21ea02ec87b08860172146c17d07d60a3434b8271094e235c16b405d90f60c0415f8c1b06020fac02e8270857f0fac43d8697087e0afc44343178fe6001c1804313859e221a184c44310f5)) (q (ReplayFast.packedGroup 6 0x1c3f787d302de22640de80eb1572026c05c8acf10ee1c54035843f055502be00d81f107d602bc0b78443003e21da057c0070fde1f4c0f8889907d6090c44d800508ca02bc40484f7147a144c04d80e6815f07c41f580070fde1f4c2218877113205cc073809b017a02bc56786df00d61104088888281cf03ac07383590e9203240f481c503ae29f4476895882e700140f883eb0486226c44c851303f616cc04d871301d623bc3a48b8702e506f63e9838503f6026c4ac871311de006c5e180eb000a06f4052895483f71f4c2898007159e1fba077c385000e0d1418980ad017602dc05f86df10ee16a40d48443128e03a406b865703c2073c0ff8071080e021c0148431098e235c0fd83e30abe00240774313849a0c2622183018b5e21da08bc0e711d21eca03cc0130226045c03c42f7843e0012094c12900090bce052846917a90526239814885e311d400241bd82fa05bc0de42ef8a363112176c4df184d0b9628d85ab11350b5e0308820859b120451342c988e211444ce42af8162206a14ec8c506710a6e40e843f10350a5613a835a851b1f0c2768826850f0f344ac422981da025c114427b8f7e083c3ec4265812e0aea128c0150f1221f211ac68711d223bc34d825f0696055413242178b6a0604109c0850fbd081e00387f482e305c4002420384da2eca0eac145059106c6089821306c904f609e81b0837b28d400241bb8972171a0c1c45908ca109c0b0c0b90009033e11a81cc80ff1a7c39380439406305c35883050d69008e02180048037006c44e84fd003622740008023030618140dd88a90a421f6c427877905fe10fc1e6888b12b20f9a00dc0010a421f6c0c188a900461614002896f061e1814388819f11d2006a011c521030622a40b0884f000201fc44e896f0a361c6c389891912fa23bc011407f800206ec29087db02c201fc0678829049a03a404d80c910620be428f85ab07bd033e06785ab10fe10fc1f3888a819f00040dd8183115214843ed807f0502213c3bc89590b56146438882b5083e21fc59288e9102200141e6809b120207040df822701c603b406786da8377138c0c188a902c201fc427877902e205f40b480051052107c4ac81d704f610fc27e41838002169444e816100fe14843ed884f0ef2146c0c1896f06ba06ec38d88111232081450d800510ca05c425b829a8307169c43f85a5113a058403f85210fb620a44a6817d030619e4474843f01d2222c0648bb50a3d06ee28d807f0a421f6c427877912de0d7438d88111232081450d8189844e001200dc16f00fe14843ed801b05f21cf407581c503aa12da0c1c07f0a421f6c046881115f6044c36a8c430009058635481610b4e22a20b0c1610b0a0014221887f0172060c5e188288307060c0b08585000a104c05c82e50312062e28d8000831301fc29087db0b0a0014140884f0ef21bd459281e70346066c4088635044e250a0c1c1610a421f6c22084430ba2222c167887e82c3227422184fc80ff01fc02587f680ff05843fb807f0b4e0f520b0c8a90fee01fc0b0889d0b0a00140b880eb01720f520b0c7f702c201fa0bbc4450009058610b83d4810701fc214808282bf05a4075414f87a218020a3c2830b76094209bc177000902a650785b50bca2a3c223873480df01bc3014003834a000c05440c58a32028e13382d8800b028c3bf80050f1e04dc06287950b4e1e6c1878798826f028c3bf80050f1e169c2d5879b0f2a068c3cc8a250e2623bc00287870a8629c448f82250b9e16e41e5870e818b001451440a3800a080a02bc4e90321009608982ae800b031402b80050f061dfc04c802505c2017416d80a2800b289438988ef018a1dfc002879b0f3216ec3d44057944a1c6435e871311de1c6c46e8799000a1e6c0128787026e1e7402b81470f09015e2a582670f561f2c5ac8349069e110c2ff83b10262194437c816100ae12745d74147800a1e6c3cc88ef084a1e0c062877f059a0c7c16b844307d504de002879b0f32289438988ef1735037e1c281110a161cc2062c0050f361e643c38a250e362464577873b0e2623bc3d58b590f960eb42b387950cb218ec38888e9079a00940298781050229cc1398185087e04e2051c6eb015a0a72002c025000a028c3c080df018a001206fc7650f09028e58880a3000a16a43bf8345144a1c6c48c80250826138c50d80610f3a051c21f8791070a0e5425483af0f19028e00280a30f0900163c1802508261e1c39d85a90b4a1dfc3ca828301be1e14030879d144a1c4438d88e911ba246457d8295142e2bbc0ca819b000a198409b878105f60a844e481cc826f07644f5808f03c1037e3c185a503161e62062c5bd0f3a110c21f83ed03121e42012c443018a1e6c0af80c50f3600943c284130eae1e741f680df144a1c6c48c8281026e1e5428b89030f0e1cec1ae80330f060be40668580826f03142d2879a81bf02143c040c5818a037c512871b0e26246447785cf0b92167420e829281bf110c5bd877f004a1e14062842900561e04512871311de234c3c187110dce104c3c3873b0eae173c2e4879d08ce16640e584790d562b1c3cc80390a320a1c2838503038a1594466820703c103160128785087e1e4420987570f3a110c23c8ac70a6e1e1c06287950f32152c2a4853b01be256438d8713123223bc3d583b10cb6) (ReplayFast.packedGroup 6 0x89e1688004843f0bac002421d85c60012055c0ab000902ce0598004816f02dc002405180a2001210dc483000903ee07d80048233046400240f781ee001207cc0f9000908662ee84b2842b17741a142118bba181200dc5f9003507d62f8801a83e317d400d41ed8be6006a0f2c47d003507761f5801a83a30e5c00d41cd8662006a0e0c333003506fe194801a835f0c9c00d41a58956006a0c9c3f10035061e18f801a82e70c9400d41658bd6006a0aac32f0035053e2fe801a829316242ab4145850209ca070c5b901c101be144806e82870024170413f8eae00c2099c031103504be26c854704ce08dc278859702aa0dd40d741218502065c455869b0d3a23a4462829d05462f8446f409185020bec2dd80910d36050c1a58b0d025e1a4c34482a2812316ec17d828111d2182c09082a3012227c203aca7311aa1a7c50187270cfe19c41408267115608641de830500ea04cc1d5413b94e6235439386790c1623a414082fb0b7609f44f888d30546112c2a48614824301bc5288a04823f11a40528c4311aa166c1b3807e80070a0c46e8919049e0a4c14886370cb20084001410b88f6006a072c5a7008102c61f6801a806b00d401b8a7d0e8d01be17d82a08083110c018c0310002169405887e9008203944ac871311de1c6c46e85190e220724419875d10fa2dcc5ac8b77165a01ba058c04b0081020e4b5801a808301043f480830061010608f887d021602c4072803110661d7409081b7000214644ac841f159e00cc002809b05f20104113821d0e02013415d823102ca05240f84121823e21f407288330eba031400041118042065c1818110823f16940184111813a1a52086c0410009042e3a880308163039401884e30162006c419875d068a200c15783ed000221f43a885bb0a320a0c58d80c512b22344388871b0e2614ec2a4860b11ba246447783b3161a285c4d382fd00421ac43008449089618c415e84df03490396086800501ca00c42d687cd0b4a21f4058801b10661d7409f87e90216200c113821f03821c02086c0e5006216b43e685a510fa02c400d88330eba0434401810b027e1fa2086c10d000200c410080e50b5a1f342d2887d0162006c419875d08720b6c0b9813f02d21fa4140807f023e1a240718901019205140df874105f2086a086c03108820f9c43940e581ca00c42d2887d0b5a1f343ae88331006042c3f48345055e02c42f6801a81cb00c407285230a1604441e340e5806216b43e685a50162006c02987e90502080421c887d10661d741a288730d7205a40008187010215dc2b280e50196048446a88df14e6026c0ca819701c60794064810d0e8229f4039830303ba0732090c54b0d3e1bfc03f834f04be2f4c2c940e58a961a2c47486890d7a1a6c03f859311560d3c12f83fc8103152c14081c503a6020417c811f01ca24040a286870d120b2c33788ef00fe07b45ac85c90b9e08542dc814e823f026c5b588df000a235403f40d385021a6c34e88e9118a19144804081915623ac39e4031800200c443b851b010221f413388330eba0b62040c8770062137402dc51b090e16ca018c00110ee047c02d80b100360d1404087e902421c04018813b0f9a098c2d480bb0992034c4f5413b800a145c058801b10661d742d9871b0e26237447781f510fa28c41a68803019a04ea090c09301fb07443488ba301d900c63808b6b012e013401d8031066a1d4c04782770736021a040c96f0e360a7c02d851710661d7404087cd06ba081440180050082089c3808b6b012e01341328bf70062064c07680fc810320cc3ae808080b7145c419875d0002016c09087e880b702c400d802b01a2016c4f5411f823e21da090c12112de1c6c058801b10661d741ae820505ee200a09fc1d913d6300c032827905aa1c0208fc0b100360e1408f87e903b227ac04781e8823f20cc3ae8001023e04863e68081810200143af8758823f00044b7871b0a3602c400d88330eba0d741028803000a0b6c5b5821f00821c04026809704ca2fdc15387530452047c07d82688213025c01840b181620182054c5b5060e01dc3968739141e172c2f28a8f079e02a42938447021212d411a8600821316d418385e505021cf4108850104c101de18388dd12321a34515834b11be29cc3a0873d00ee022c010812f0472061409040b1800218842da85c30bba20cc3ae83450c0a098c05882430b662344388871b0e260944084854b1256237447787e90b961164122834913520c2c0a986b1000a010409f42458c42152429d85b510661d7413585870bc62ab401542438c4216d428c80530fd20c1c0ff858b0b1a13d20ffc3070b6a28ac478868f0d3507ee2dd8283156d07ce2da860706e107c602082e6834b06940f986650ca906f623c801a82e711e42be41438b761a6c390834b0692172c46986cb08b608b207fc7d3000e1fbc221887701fe007e002816f003d03fe551844310ee1da441f80ff088201ac077c2cf110502be184805f815e16bc43b8495028602b436f81a9087e220c07782cd00bd050e1a28127928e03aa057c345128e001c05780b90bba226c1f48127048902e605c8005015e039e44c85b5000e1fbc3e982810bba0cf443b8345037a039c4a38749051609d448840e7800e1fbc14080eb04da026c05e86df0526271446a81130e4e050a05cc0af0bba)))) (q (q (q (ReplayFast.packedGroup 6 0x10420987d30042226c41f87690fde0bec09a819100060d2c39681588167008444d801710120244018883f0ed211040fe80d6802f043400b816d02c6063c0384017821a02440188041031202cc178816100a2005c05a8091006201040c480b305e204340b08051002e06cc06680170366043411f82c70dbe03dc08c8228819b1fbc05687d3107e1da417c803300d60b3c0ea80e2818705b40b18071021a063a05ac15503f1024641080230042226c05680b8806300c4032c161057900c6048880900ca0334018409182e202440bb80ce8123019404880b48167039405980c30dbd033e0b080ce80cb019443b8821026e04060b080ea80cb208409b8064819f062407240b582e2043413f80b5019e039205ac835016a1b7a072c10d000a04a407c82ae81a7146425384a503da042c20182be819f043411b8239002e08fc0d986df058e013407b8228812300c40488809019b033404287ee819b00c405687d30042226c41f8769053e017c15d4091868a0b5c0b881c1039a022e0388049011e093a032c021113602b417f87d280bf0bec2dd8283027604b40488549014e23dc5db8a3d0cf2117430586148043017c41080210082104c4a94021819a02b43e9805f104222640328809050600843f7808b0a3212b40ca829111aa1a7c45580af85f2136a045c05f104202b43e980651012033444c826713522c6c0a989a480430194404805f104202b4066889904ce1f4c41f876906ba064417d85190d361a7447488c500de1d0446f8a73030a032404d80210116038c30681690cba033a032c5c300be208403180b101ca02bc3f7815504ee30a426d81f105620194129810b01a20402057c0e500be208405680cd1132099c2e1806301621f4c41f87690222144c28c81a701a6254c05687d31886029446a88c50d3e1c4c21f834f015e220c0a98209002d034e0e881ed024a0be40e688ab02d2034a0d3c05f1042170c03180b107de06b401881d1043904464d48033159e044437a40e580be208406685c300c6090c05882350bb605c425384a503ca0f6420381a700e207345e040cd80be208407280cc81e7012c3f740cd92a622642e1805f1042018c05880ad01e61f4c05280cd10122c6c28c843f110606fc06f839503a21434254800c819b170c02f882100c602c4066821f0fde055413b81e303f222b210fc0f3015a1f4c05288990b86017c4108063159e310c28985190cf210fc47481b9110506b62388451002d03ce2e1805f104203cc12b804081e705442e1805f1042018c05881710486176c0d680f3002e053608584a680bf017c0a683e880bf017c0a6c5c30886255202fc14d0bae017a10ec1bf154d06e60de87c8829b169c0a641a992b20b3a0a6c0ad0fa621dc31f817d0352017c04680070bb220243f78c430cf223a407484a704da03240a680dd0aea06f20d4c243043d02be05687d311322b3c21f89590a26220c12880de815b0c0422181b9104202bc004821d058602fc43b843f110602ec05686df037220840d48028858706e4093421d8372208410e80ae857f074400b40518436014409442af809a1b7a022c899154601120dcc8990b5e1da441f81b90b52226c15787ef083e08b2157c5af055d0ac60aa82b0837316bc15f41a9837206a436f42bf806202dc22182bd82e203aa15dc7ef107e1da40fe42af810a00c2116c34505ae00c44ac8443087e08b4441424583820aaa0c7c1cd031d08b61ca824482b312f45bb8159107e1da42e7822d11310aae08680f705890a9e024807081af00ac3f7405586c6195c0f281f0805305f407480d70b5a195c0f081cf00e2101c265805500520f8c21884c6849b0794490424983ca195a115c533101d083e3a187c5068a083c15a81fc83ef013405a8128831f07dc161400b80162d541248b988237226c08d88890b5610fc43e411b87ce226a082c51b113616ac43e851907ce256a04ac44310f901b6082874880cf226c2d9871b1232018c413806700da0a42033c82700ce01b6140820680cf209c0cf8113032a16cc38d89190526026c413884b0eea07ac00383850fea0934452844100f5018e0308ac1063a1dd4425889b0fb201b4407811b0b660a843fa802b0852019c15380630eea104c0c78195033e253c01d822b021e1c340a0809500e1019e3ec87751096046c15087f5082616cc03381531092063c0758195033e03f4087411b868a046a153c2f9060e136c3fa406d8fb2212c3ba834500da16cc08dc51b02350a8e03e87be85430c1c01941f58b5e1f620dfc1bd03e906be0df81af00e10a662d78132850b05bc1b2421f843e176a13cc43f094e06f440e410182020b2a13bc15503d909d60b08177084d04f62b587210e521b9c49586bd117629e409e89da84e70974482426981f21c22132c0f90571098614c8291014e0a143594175816a03aa043c175080e0124043425188060e0c1d340fb821a03dc07c80fb01da004c384804d04ca01c40ba824f880e021a122c1bd0865048e0f28070820f02d40558708803302dc00c82be81ab041c06a40c7820e031a02ac10700a904060838100800b048c0024019803200120a8c151000905d60ba800484871014002423988da001211bc4730009058e0b1800480930124002404d809a001205ac0b50009030e061800482db05b4002416f82de001211ac2df0009) (ReplayFast.packedGroup 6 0x79402b406584761f0202bc1dd03e100f60bf8202802f04dc11383608027101c269400f801e169c01e801700260adc00780030826015c3fa80650002212c3ba851b0b661c6c46e8919097628c417c86c902b6203c5d482b102be03440874057801e000c00080558a36089417782f506e6167422c8477084d005e2d7800e80270a7c0018097007a000c009877510961f6400b8001006725bc102871a802f00f44258775053e003c00082e500660be4043822a802700f40098003002e1f143a1875f0001005e00780030002146c11282f504de2172009c083001f00f4001800f016200040098017037a07c417c85de802f003c00180130266000402d8a3a802704cc042800f002602c40de80168027000c01e8133001e000451d851b087e16cc38888e9006a1c6c48c87eb106e310c567803306ba05440b8824301360be44028129000a09fc02680f90ded003e0078133007a000c02b8429037a00ac56380130eea1fd4000805b0a3625bc13d871b0e261c6407a88dd12fa1af40408055140628c4097409784f601be02d800080af256c009c003010a000402d827b015a0202007c003007a01bc0de8429026600ac04b877510961fd4000896f0e221c6c474800f040a1f6402e8057037a2b1c04c818f05c20b340b480710e1a101c0b580130eb6131a007c7f512de1c6435e871b1232237428d884b0eea00643ec8aef14e600cc501856f05f20c141d4826b00360d3c2b28bd3001d025e03780010266150c214802b012e11a45804097803225bc04b87bf041e022c3e04087855600ec076808680df04cc042806e813b146c2a180a280df02744ad4057901e015c139806e815b11a417a409d813a11a4054c2f50001027600c809d000100ee086803a814716cc38d891915de1c4c4be8b5316ca2b14468856f08ce072a04ec0971359022e0868171048a063c04540978a86146c4b7871312fa2d4c477871b12321c44474803515de2d9417787cb0ade072a049c74f01261f0a02cc51b0e46024201ec03d0006019402c80918b5e1f0a02cc74f0b4e025c4134017803a02740de81bf002e07c202ac38501be0e5424581eb009e093430d403d826602143ef813300b2000c04888270002151c02a803d014316a43e1409d837a06fc0f8825908c100f6385803d0cf210fc1c288e903722072048c0591026000c04882971049024600180810f86067c187800080d7169c099405980d6209c2d38133042601ac41380b10b521f0c04880030002146c21f881d037a06fc0f880590aca096416481d109b20074038824d0722140c4fd8c42812302c40a8824302e2176c0a6863880d701ac2d780030e9e1f0c0488097904a024e2a1851b061e066c0d186a4812301ac041c00304ea00041b9822480d72094035800310260a5a035c003000201ac040c17100ff02dc075406b8a86170c146896f0e2623bc46987f9021a062407d8171020e001202cc0b1037a06fc253822303e101560b880b1048609e2022c18901f21c0a01dc18f048a01c2010c245031e0a9c094401784b2070403840038076005c010889b015a03fc056802111361f4c001801701721194089824b101213dc06d827c8077005c02588210fde226400b80410006008444d883f0ed2107c0d48c3a802f0154003803b00aa208400b8021113616d444c8045015e293201dc055002e00ec16b4055802e1fbc02a8021113602b4073800280ab008444d80ad0fa620fc3b4882105ae1e2420985b300ee02a40ff872d17e1005e00b805510420774018c03102e62ac40604055802e015444c8021113602b43e9802b087e20fc3b480c503b212b40ca81470106202202ac017005610fc43b803b929e015407e803b0dbe02f40af40558126025c36f40178fde015400b882103ba008444d80ad000602e44a380e901aa09b40c3851f03e2079406e4055815a1f4c00b805505022c94289806b1042044c4a381e9046609b40e986de80ab026c0934017815a1f4c14080211136000c41f8769002e226403f811f083e256446a868910ee237c5398059013602740508221030a0a9439e80c905f2038c23f81690326006a00bc01710ee015402cc0ad0fa6008444d8281000620fc3b48899154601fc02c88d50d12220c46f8a730196027405081970c2218340ed872d11ba28c4501856280ab02b43e9802111360a04001883f0ed2226403f841f12b2235434488df14e6026c04e80a104420614152873d01920be407181ed032605a200bc0ad0fa6008444d80030ed2047c44c4003802e012c001401780ca005a018c17300a9005e43b80850007005c00187ef0062007c05687d30042226c41f876910420b5c1838413149a02a2018c003002e007c41080310882220c44c80598826008444d883f0ed2031416740319132000c3f78017003e2084010889b02ee09d40b88413015a1f4c41f876904ce152c03a8a51018a028c0ce88090a260b3c090808105f2143c08a80d302ca0e642634017802e21dc05687d30042226c001883f0ed20f341168898802f1fbc00b80ad0fa6008444d80030136237c46a87271042016411380b8802f20840b780ea800702b43e980910062008444d883f0ed2000c221801701e602a605482a0802f03cc010889b0b6a04fc08e844101dd000e0598091006201040b08003088230b44414003802e202404880ad0062)) (q (ReplayFast.packedGroup 6 0x200cc01d000a00240998021003211040144033801e018c413401d8012007441985a700650076003801d000600cc28b8005001e0d1400485a70eba1fa422080238b6601ec000401d800e00cc2d38033003a0014010802300121fa40b7844110e6012c3e685b30e2208f447482f90e7a071401b404b8012170c4a04033800a0084007821900a900b601687ce8013110c002c033000a002409981370042000c007805710f60074608887c803f01343814005801e001402e803300c2012c3e180090042007c4b48171004d007e001805d001e00cc030804b0f861d3c04e80058096013c007803300c2012c00080030a3616cc388892b11d20024413824300ba1f0c0108065000a1fe415981ef0de210fc00f881c800b05440c48107000901960048170809700040258001000e000c28d85b30e2223a400481370042008c02e8069047a019414082f904190176004803180420062004c00f001200cc018887d0b6a198c0014031806200840374009801e01ac018800102fa000c03c85b508d2150c2e3872112560084004800f0226017411e8adb00d901e6010806f001205f40078007055a017411e88f504aa03a40a58079042901be0be805680d700c40be800f00660184037806b003a01fc00080070f7e1d0c00785b5000600842a185c7087e1f3c01684d9027901fe01082fe80d700c4010806a80df00c4010846900d701a40038065003a16cc0528acc80d305f402b87d880cb05f402b87f480b7044c0364031801e00cc0308003026600c43e180010a3616cc38d8919014a237c027c00f00660184109813280630a3c0188001003a003c46380028067000400180330002000c28d85af009d01662d38826809f013c06c405787d206c2027c00f0b4e019a025c00300671b140074005825200140268268806302844134021801e0084000801d0cd2000a014c2cf0f9d0086010804b127e012c01880330042104c0be8081009e03ac13688f501ea00a44ad4037870a0c42019c00f00c600cc0258207104d00ce018804b0042003c2208889043200b40348033101e065401b404b8b520082018c00f0042018c32540218096252c025800f00c61f0c02b804b001e018c3ec80310f860fa43e2808d0f82008401689ac80af001c3df40318002000c22180310096036201bc00f000215ac00e80030a8e170418682e904e628ca019c00115e6000a018c05b0f9900b629180df005a00e2010c0030002003c18682e9006e000c000851509b20a2400785c10a8e27a417485830e661cdc0e386310d76082a00fc5650bc22e14258400f801e00c400f84430042016402b806515061c8447485af0042007c0188009001e110c0a1828f04c6044c02e82d3036a00cc1ad8701039e1d22032c0090b5e01bc035880280b300c400c801e808b04a4002804d0089007e00f80570006003c23280a8803f015c018802100060164000806502de008c00f806f9006061c11e40658b760bba02cc41300ae170c2d84057801e015c2d485af0129015e010803100ae169c0018059032a044c032806d870a07aa032c7d9032a001c3fa81130a2e078445281c512de2b3c388809b022d016602b85a70fb2008402c8003006222944b7871b1232285c0ef8065030e08f4035c18f0e910166010801f00af003c04a80310042053c0d8827102f206ba02ac02302260a12018c021006201540078441088600e405f80bb01be21ca02ac00f009600c422084430f9e0b3c3e6405182021f32025c06f000500fe00387e880730e1407581410cae01b2018c04b0b5e003c2208003004200c4000804b00a2065400384430a2a151c26c803f12821d743f4887308ca2e1c39087270e521cac47486e70dc21af436b88bb020600e4019c021000e1fa417c818706ae0d5440180e903c20a24064803280a3110c2a38b8f0dc21c9c5c389408097000c007800117a214542a380210062001c26c87430f8a1efc02587d908ca2e1c39087270e521cac22184410dce1b8435e86d70f9e22ec5c78103032a06640d0805100730004010800f0006015401c81c503c2195c1ac8af68073145426c89630a0e15941c880390036052435784910b8a055c26140558002008400184d903da07c42b281a512c6195c482405185f2061c03282890baa038426880f102b9012e001800f00022f442218948806305bc000810100fe2f444bd402180620084000403d88820b02010c00f0042000c025805b007a011e023827a8097000c413844300b204ca019c1c505510086010803180d6110c00740218062003c001802100a20004019804b0fe900ce425877500aa00cc0fa40558a36104c4258775003205843ec86f5159e0d740ca81a30336203c31a818901121c34026864880a3003c0208030804300840004049888200ac03e403b8b5e0ada010c031001e000c01d8020807b110c14c40218a360104590801902c21f143a182b703ce1f04010863d0312086c17889d50846099415c86ed0232042201dc055008100c6001800f088604cc2d78031000100860868161004100c62218133104e024c0b085430a3625bc389897d11de234c3fc810d018600ec0108051011e012422c82f104822d8c11740218186008200bc1dd00ae092400b401d8316000a007c00f03ba00c40078083001e07740d7803d037a007201ec03d035d020e0ee878b0cae) (ReplayFast.packedGroup 5 0x1428c854b12b21c4c38c88ef0d7a002400e804f10661d74123825d0cae04ac0088005807a0084002400b84da031a002c0230072018c005800500ba004c00480528027004c6218019188623543938469014a2b3c2cd8b8108be2d2c434802906ce1b0c1d6401991aa1c9c23480a50b3618741b985370091004e01980090266077406080010032269446f88d50e4e2d2c22c80130246129a00cc009003204ca01cc0050012018c09f800b0b6a00e409981810fbd00e60318001001200945cd872d123200e446f80538fd210fc02987ea8073026c01c40638012018c3e640458312043402281f701561c0a030c2370472275202fc7fb0e960a72027c31b0529002e02e806100be0194005805300020014004813315a6002409989a1087e1d8441b804f1009002e032803300a6022c0008005001204cc14d8ad304ce152c21f8761106e01d414e819d0d3a1bf4090825f069e0be41828bd30756164c039856500150196004813300c7014c4d640618012017c09f80530535017e02e8137070a09b40ba8731005a1b9202ec44300b900ce0c9803280bb002402986b880b70d74407403383ae00ca02cc1fb0ff5015e08285b280ab14d42a58000801701c40f2801a8007002c001405387ce000a002c0050235013e002805e809706dc0014025804a000a024c2dd000500fe0e18002807b014c001403b8462000a01bc005028900ce2bb800280630eec001402d8356000a014c0050a39008e2d6800280431694001401d8a4a000a00cc003040206dc08981ea802f1f04007c187002d00262d58002800b138c001c00500120da400780030032145c2d987110dce29b4423401980420016014802b003200141518ac1001d0066007806300321444002400980120074099803f001200743ae8005001e000c22080210a2e008a010c01d001200142208873001204cc010805b072a0e14626401d800a007414f803d000e007600e802d00b20a3c00c800301262092016c01d0b4e001403e8005001e000c00c802d0a2e16cc38988ef146a019a016c00f000a110400c8021059e2224145819500b5007604880050b5e110406c8005001e000c00c85b508ca00740008543037500762d7802c803300140078003003a00641b5836d1026018c01887c503e60a040244019803200cc00c803700120074099829f007500ce14f8049000900a622080048033002400e81330b4e00a400180190a2e136400e8033000a003c00481330b662bac0c18b470e2500de00e8009012204ca00cc01d0066001400481330052006401b8441059e207201bc005001e283c390872d11d200d403b80488053007401980030a86))) (q (q (ReplayFast.packedGroup 4 0x1b9c02c87cb16b2001c1c8843280172b1c086818903ee261a001c009000a000c3ec87430f8a004400085190b661c4c477871b11ba010402382b70016012c15a81710f820114086818900c200ec132801e8023008400187c30e9e204c000882700220014143800e8023000c00088270f86004400c8005001e000c3a788130a322564388871b0e261b9c48c88ef05e62d643e58171000e009c1c880ed049a268200cc009000600440008827051a1f0c1088003001e00142da856b0a32085c4ac81710e221c64013892b0d7a097453c825b0b29005e21f800e8027021400740118886003e00480030265002e3e287430fb2010c15b4007800a1eac1d6865f0cb22bbc13082ed0dde00dc05384bf02f5000e01080230012001c002801102fa003c00e80eb0006002a008c01100120252008c005001e119401280010a32152c562400f8022020400787d9002204dc003801d0fea05d413682810e6200b401f88e9114a1c4402b400f8022004c01280010032003c00289590e2623bc212805f002d006600280250002146402a4013804a04dc0288005000214642a5853511a22b14007859d0b7611645928803013600c2008c4430022002443e4011804a00bc0028011044e00042a5851900250046002816f0002152c28c8011002700245f988028023) (ReplayFast.packedGroup 3 0x342d9871b1232000c3898007001e007400987f4800f005c003400f85e6003a004c009008100160e48004803f0634002401d9886003a00cc56d0009005600a800e801b1464002400b814a003a003c005001e000428c85b30e3624640018aef0e2623bc38888e9005600d40038167111220dc14086f5159e1f2c3d58b59075a029c31d8611030a04e2003c00f001200ac008804102e2012c0008015037a2b1c0038189001608e411b8987021a013401d800c800f00140018011000214642d9871111d200d4003884b00b61fd2003c009000a003c0018011000214642d9871b1232005402081bd0e2223a401a871311de)) (q (ReplayFast.packedGroup 2 0x840088001001a16cc38d891911ba1c443738713002a000c0038267115626a409880050016003c00e8a3116360a4c3ba809f0b3e007a002c0030022000400685b30e36237400388ab04ce26a438c86bd0e22002400b813105f2099c4748015005600d400c854b11121fd40de800500362f4c4d740078002) (ReplayFast.packedGroup 0 0x46))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479771 : (runProg 6 (evenMask 217) (s2479771,get4 s2479771 0) p2479771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h28 h30 h44 h58 h59 h60 h64 h76 h84 h92 h100 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2479771 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4055,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1067,(R Z2033 u36 36),Z3306⟩,⟨⟨(R u71 Z368 71),Z4140,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1239 57),Z2371,Z3569⟩,⟨(R Z647 u69 69),Z1557,Z2601,Z3829⟩,⟨Z808,(R u100 Z1750 100),(R Z2855 u120 120),Z3963⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4073,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1108,(R Z2142 u58 58),Z3335⟩,⟨⟨Z457,Z4160,Z457,Z457⟩,(R (R Z1363 u28 28) u59 59),Z2411,Z3619⟩,⟨Z700,Z1584,(R u84 Z2677 84),Z3873⟩,⟨Z883,(R u100 (R Z1867 u68 68) 100),(R u57 Z2928 57),Z4000⟩⟩,⟨⟨⟨Z247,Z4092,Z247,Z247⟩,(R u7 Z1145 7),(R u60 (R u44 Z2229 44) 60),Z3443⟩,⟨Z483,Z1487,(R u44 Z2453 44),Z3696⟩,⟨(R u71 Z736 71),Z1604,Z2762,Z3902⟩,⟨Z909,(R u101 Z1899 101),(R u57 Z3118 57),Z4018⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4121,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1186,Z2341,Z3505⟩,⟨(R (R u76 (R Z593 u68 68) 76) u92 92),Z1537,Z2511,Z3778⟩,⟨(R Z780 u12 12),Z1656,(R Z2802 u120 120),Z3923⟩,⟨(R (R u84 (R Z1017 u68 68) 84) u92 92),(R u101 Z1939 101),Z3231,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4059,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1080,(R Z2061 u120 120),(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z387,Z4145,Z387,Z387⟩,(R u57 Z1248 57),Z2378,Z3575⟩,⟨Z653,Z1562,(R (R Z2641 u113 113) u123 123),Z3835⟩,⟨(R u1 Z821 1),(R u100 Z1754 100),Z2865,Z3967⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4078,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1123,Z2170,Z3382⟩,⟨⟨(R Z462 u12 12),Z4167,(R Z462 u12 12),(R Z462 u12 12)⟩,(R Z1367 u59 59),Z2420,Z3641⟩,⟨Z704,Z1589,(R u37 Z2708 37),Z3877⟩,⟨(R u84 Z892 84),(R u37 Z1873 37),(R u122 (R u121 Z2979 121) 122),Z4004⟩⟩,⟨⟨⟨Z287,(R Z4096 u120 120),Z287,Z287⟩,(R u71 Z1161 71),(R u37 Z2281 37),Z3452⟩,⟨Z493,(R (R Z1498 u89 89) u125 125),Z2475,Z3746⟩,⟨(R u71 Z746 71),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2767,Z3906⟩,⟨Z935,(R u37 Z1908 37),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4023⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4125 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1198,Z2348,Z3521⟩,⟨(R (R (R u76 (R Z597 u68 68) 76) u92 92) u108 108),Z1541,Z2547,Z3787⟩,⟨(R u76 Z791 76),(R u37 (R u1 Z1672 1) 37),Z2808,Z3927⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u92 92),(R u37 (R u7 Z1962 7) 37),(R (R Z3236 u59 59) u64 64),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4064,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1097 u30 30),Z2086,Z3322⟩,⟨⟨(R u1 Z398 1),(R Z4149 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2382,Z3591⟩,⟨Z665,Z1569,(R (R Z2646 u113 113) u123 123),Z3858⟩,⟨(R u65 Z849 65),Z1765,(R Z2881 u64 64),Z3972⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4084,(R Z87 u68 68),(R Z87 u68 68)⟩,Z1127,Z2214,Z3388⟩,⟨Z472,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2434,Z3663⟩,⟨(R u7 Z713 7),Z1594,(R u101 Z2736 101),Z3881⟩,⟨Z899,(R u37 (R Z1888 u5 5) 37),(R (R u122 Z2998 122) u124 124),Z4009⟩⟩,⟨⟨⟨Z293,Z4102,Z293,Z293⟩,(R u71 Z1169 71),(R u101 Z2304 101),Z3472⟩,⟨(R u76 Z522 76),Z1529,(R Z2484 u108 108),Z3754⟩,⟨Z754,Z1634,Z2771,Z3910⟩,⟨(R u84 Z945 84),(R u37 Z1914 37),(R u122 Z3196 122),Z4027⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4131,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1209 84),Z2358,Z3531⟩,⟨Z605,Z1545,(R Z2562 u58 58),Z3816⟩,⟨(R u76 Z797 76),(R u101 (R u65 Z1698 65) 101),Z2824,(R Z3931 u120 120)⟩,⟨Z1032,(R u101 (R u71 Z1988 71) 101),(R (R Z3258 u123 123) u125 125),Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4069,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1102 u30 30),Z2124,Z3327⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4154 u120 120),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2394,Z3613⟩,⟨Z687,Z1580,(R u60 Z2652 60),Z3862⟩,⟨Z871,(R u100 Z1845 100),(R u57 Z2923 57),(R Z3976 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4088,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1135 7),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3424⟩,⟨(R u76 Z479 76),(R Z1469 u30 30),(R u44 Z2440 44),Z3670⟩,⟨(R u7 Z722 7),Z1600,Z2754,Z3886⟩,⟨(R u84 Z904 84),(R u101 Z1892 101),(R u57 Z3111 57),(R Z4013 u120 120)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4117,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1175 71),Z2329,Z3491⟩,⟨(R u76 Z529 76),Z1533,(R u57 Z2490 57),Z3763⟩,⟨Z768,Z1652,Z2786,Z3919⟩,⟨(R u84 Z952 84),(R u101 Z1934 101),(R u122 Z3203 122),Z4032⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4135,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u84 Z1220 84),Z2367,Z3563⟩,⟨Z631,Z1553,(R Z2567 u58 58),Z3824⟩,⟨(R u76 Z801 76),Z1732,Z2845,Z3937⟩,⟨Z1054,Z2011,(R (R Z3263 u123 123) u125 125),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4056,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1072 u69 69),(R u100 Z2048 100),(R (R Z3311 u120 120) u124 124)⟩,⟨⟨(R u71 Z369 71),Z4141,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1242 57),Z2373,Z3570⟩,⟨(R Z649 u69 69),Z1558,(R Z2615 u59 59),Z3830⟩,⟨Z811,(R u100 Z1751 100),Z2860,Z3964⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4074,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1109,(R u122 Z2160 122),Z3337⟩,⟨⟨Z458,Z4161,Z458,Z458⟩,(R (R Z1364 u28 28) u59 59),Z2414,Z3620⟩,⟨Z701,Z1585,(R u100 (R u84 Z2683 84) 100),Z3874⟩,⟨Z884,(R (R u100 (R Z1868 u68 68) 100) u108 108),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4001⟩⟩,⟨⟨⟨Z262,Z4093,Z262,Z262⟩,(R u7 Z1146 7),(R u60 (R u44 Z2235 44) 60),Z3445⟩,⟨Z484,(R (R Z1495 u89 89) u125 125),(R Z2459 u64 64),Z3706⟩,⟨(R u71 Z739 71),Z1605,Z2764,Z3903⟩,⟨Z910,(R u101 Z1901 101),Z3158,Z4019⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4122,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1191,Z2343,Z3506⟩,⟨(R (R u76 (R Z594 u68 68) 76) u108 108),Z1538,Z2541,Z3780⟩,⟨(R u76 Z785 76),(R Z1657 u92 92),(R Z2803 u120 120),Z3924⟩,⟨(R (R u84 Z1018 84) u92 92),(R u101 Z1940 101),(R (R Z3232 u59 59) u64 64),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4060,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1083,(R u57 Z2067 57),Z3317⟩,⟨⟨(R u1 Z389 1),Z4146,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1251 57),Z2379,Z3577⟩,⟨Z656,Z1563,(R (R Z2642 u113 113) u123 123),Z3837⟩,⟨(R u1 Z823 1),Z1756,Z2866,Z3969⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4081,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1124,(R u44 Z2175 44),Z3384⟩,⟨(R u76 Z467 76),Z1384,Z2427,Z3645⟩,⟨Z705,Z1590,(R u37 Z2710 37),Z3878⟩,⟨(R u84 Z894 84),(R u37 Z1875 37),(R u122 (R u121 Z2980 121) 122),Z4006⟩⟩,⟨⟨⟨Z289,Z4099,Z289,Z289⟩,(R u71 Z1163 71),(R u37 Z2285 37),Z3458⟩,⟨Z512,(R (R Z1499 u89 89) u125 125),Z2476,Z3747⟩,⟨(R u71 Z748 71),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2768,Z3907⟩,⟨(R Z938 u20 20),(R u37 Z1910 37),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4024⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4128,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1202,Z2349,Z3524⟩,⟨(R (R (R u76 (R Z598 u68 68) 76) u92 92) u108 108),Z1542,Z2548,Z3789⟩,⟨Z794,(R u37 (R u1 Z1677 1) 37),Z2811,Z3928⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u92 92),(R u37 (R u7 Z1971 7) 37),Z3245,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4065,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1098 u30 30),Z2117,Z3324⟩,⟨⟨(R u65 Z415 65),Z4151,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2385,Z3593⟩,⟨(R Z678 u30 30),Z1572,Z2647,Z3859⟩,⟨(R (R Z859 u89 89) u113 113),(R Z1787 u36 36),(R Z2883 u64 64),Z3973⟩⟩,⟨⟨⟨Z88,Z4085,Z88,Z88⟩,Z1128,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3390⟩,⟨Z473,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2435,Z3665⟩,⟨(R u7 Z714 7),Z1595,(R u101 Z2742 101),Z3882⟩,⟨(R u84 Z901 84),(R u101 Z1889 101),(R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64),Z4010⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4114,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1171 71),(R u101 Z2311 101),Z3475⟩,⟨(R u76 Z523 76),Z1530,Z2485,Z3756⟩,⟨Z758,Z1635,Z2773,Z3913⟩,⟨(R u84 Z947 84),Z1931,(R u122 Z3197 122),Z4028⟩⟩,⟨⟨⟨Z334,Z4132,Z334,Z334⟩,Z1210,Z2359,Z3534⟩,⟨Z609,Z1546,(R Z2563 u58 58),Z3820⟩,⟨Z798,Z1712,Z2829,(R Z3932 u120 120)⟩,⟨(R Z1046 u5 5),(R u101 (R u71 Z1997 71) 101),(R (R Z3259 u123 123) u125 125),(R Z4046 u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4070,Z35,Z35⟩,Z1104,(R u44 Z2128 44),Z3328⟩,⟨⟨Z440,Z4156,Z440,Z440⟩,Z1331,Z2401,Z3614⟩,⟨Z697,Z1581,(R u60 Z2658 60),Z3864⟩,⟨Z873,(R u100 Z1856 100),(R u57 Z2924 57),Z3978⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4089,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1137 7),(R (R Z2221 u108 108) u123 123),Z3425⟩,⟨(R u76 Z480 76),(R Z1470 u30 30),(R u44 Z2442 44),Z3675⟩,⟨(R u7 Z723 7),Z1601,Z2755,Z3897⟩,⟨(R u84 Z905 84),(R u101 Z1895 101),(R u57 Z3112 57),Z4015⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4118,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1177,Z2332,Z3495⟩,⟨Z535,Z1534,(R u57 Z2493 57),Z3773⟩,⟨Z772,(R Z1653 u92 92),Z2788,Z3920⟩,⟨Z969,(R u101 Z1936 101),(R Z3208 u125 125),Z4033⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z4136 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1222,Z2368,Z3564⟩,⟨Z635,Z1554,(R Z2590 u113 113),Z3826⟩,⟨(R u76 Z802 76),(R Z1734 u36 36),Z2847,Z3938⟩,⟨Z1058,Z2025,Z3293,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4057,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1075 u69 69),Z2052,(R (R Z3312 u120 120) u124 124)⟩,⟨⟨(R u71 Z370 71),Z4142,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1244 57),Z2375,Z3572⟩,⟨(R Z651 u69 69),Z1559,(R Z2616 u59 59),Z3832⟩,⟨(R u1 Z814 1),(R u100 Z1752 100),Z2862,Z3965⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4075 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1112,Z2161,Z3339⟩,⟨⟨Z459,(R Z4163 u120 120),Z459,Z459⟩,(R (R Z1365 u28 28) u59 59),Z2415,Z3632⟩,⟨Z702,Z1586,(R u100 (R u84 Z2689 84) 100),Z3875⟩,⟨(R Z887 u20 20),(R (R u100 (R Z1869 u68 68) 100) u108 108),(R u122 (R u121 Z2977 121) 122),Z4002⟩⟩,⟨⟨⟨Z264,Z4094,Z264,Z264⟩,(R u7 Z1148 7),Z2276,Z3447⟩,⟨Z485,(R (R Z1496 u89 89) u125 125),Z2463,Z3710⟩,⟨(R u71 Z742 71),Z1606,Z2765,Z3904⟩,⟨Z917,(R u101 (R Z1904 u69 69) 101),Z3166,Z4020⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4123,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1196,Z2345,Z3517⟩,⟨(R (R (R u76 Z595 76) u92 92) u108 108),Z1539,Z2542,Z3783⟩,⟨Z788,(R Z1658 u92 92),Z2806,Z3925⟩,⟨(R u84 (R Z1019 u68 68) 84),(R u101 Z1941 101),(R (R Z3233 u59 59) u64 64),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4061 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1088,(R u57 Z2070 57),Z3319⟩,⟨⟨(R u1 Z392 1),Z4147,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1253 57),Z2380,Z3579⟩,⟨Z659,Z1566,(R (R Z2644 u113 113) u123 123),Z3841⟩,⟨(R u65 Z840 65),Z1758,Z2872,Z3970⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4082,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1125,(R u44 Z2177 44),Z3385⟩,⟨(R u76 Z469 76),(R (R Z1388 u89 89) u92 92),Z2430,Z3649⟩,⟨(R u7 Z707 7),Z1591,(R u37 Z2716 37),Z3879⟩,⟨Z895,(R u37 Z1879 37),(R u122 (R u121 Z2981 121) 122),Z4007⟩⟩,⟨⟨⟨Z290,Z4100,Z290,Z290⟩,(R u71 Z1165 71),(R u37 Z2291 37),Z3469⟩,⟨(R Z515 u12 12),Z1527,Z2477,Z3752⟩,⟨(R u71 Z749 71),(R (R Z1631 u28 28) u64 64),Z2769,Z3908⟩,⟨(R Z940 u20 20),(R u37 Z1911 37),(R (R Z3183 u30 30) u58 58),Z4025⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4129,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1203 u20 20),Z2351,Z3525⟩,⟨Z599,Z1543,Z2553,Z3795⟩,⟨(R u76 Z795 76),(R u37 (R u1 Z1678 1) 37),Z2813,Z3929⟩,⟨Z1023,(R u37 (R u7 Z1973 7) 37),Z3246,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4066,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1100 u30 30),(R u44 Z2118 44),Z3325⟩,⟨⟨(R u65 Z418 65),Z4152,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1312 u28 28) u58 58),Z2388,Z3596⟩,⟨Z684,Z1574,Z2648,Z3860⟩,⟨Z864,(R u100 Z1799 100),(R Z2884 u64 64),Z3974⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4086,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1129,(R (R Z2218 u105 105) u108 108),Z3412⟩,⟨(R u76 Z477 76),(R (R Z1392 u92 92) u123 123),(R u44 Z2436 44),Z3666⟩,⟨(R u7 Z716 7),Z1597,(R (R Z2748 u113 113) u125 125),Z3883⟩,⟨(R u84 Z902 84),(R u101 Z1890 101),(R u57 Z3106 57),Z4011⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4115,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1172 71),(R u101 Z2317 101),Z3488⟩,⟨(R u76 Z525 76),Z1531,(R Z2486 u108 108),Z3757⟩,⟨Z761,Z1641,Z2776,Z3917⟩,⟨(R u84 Z948 84),(R u101 Z1932 101),(R u122 Z3201 122),Z4029⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4133,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u84 Z1213 84),Z2362,Z3545⟩,⟨(R Z621 u5 5),Z1549,(R Z2565 u58 58),Z3821⟩,⟨Z799,Z1729,Z2832,Z3935⟩,⟨(R Z1049 u5 5),(R u101 (R u71 Z1999 71) 101),(R (R Z3260 u123 123) u125 125),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4071,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1105,(R u44 Z2130 44),Z3331⟩,⟨⟨Z446,Z4157,Z446,Z446⟩,(R (R Z1335 u89 89) u92 92),Z2404,Z3615⟩,⟨Z698,Z1582,(R (R Z2670 u20 20) u36 36),Z3866⟩,⟨Z881,(R (R u100 Z1865 100) u108 108),(R u57 Z2925 57),Z3979⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4090,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1139 7),(R (R Z2222 u105 105) u123 123),Z3427⟩,⟨(R u76 Z481 76),(R Z1472 u30 30),(R u44 Z2448 44),Z3677⟩,⟨(R u7 Z725 7),Z1602,Z2757,Z3898⟩,⟨(R u84 Z906 84),(R u101 Z1896 101),(R u57 Z3116 57),Z4016⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4119,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1182,Z2335,Z3500⟩,⟨Z545,Z1535,(R u57 Z2497 57),Z3775⟩,⟨Z774,(R Z1654 u92 92),Z2799,Z3921⟩,⟨(R u84 Z1000 84),(R u101 Z1937 101),Z3211,Z4034⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4138,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u84 Z1225 84),Z2369,Z3566⟩,⟨Z637,Z1555,Z2594,Z3827⟩,⟨(R u76 Z803 76),(R Z1736 u36 36),Z2850,Z3961⟩,⟨Z1060,Z2027,Z3294,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4058,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1076,(R u100 Z2055 100),(R Z3313 u124 124)⟩,⟨⟨(R Z386 u68 68),(R Z4143 u120 120),(R Z386 u68 68),(R Z386 u68 68)⟩,(R u57 Z1245 57),Z2376,Z3574⟩,⟨Z652,Z1560,(R Z2618 u59 59),Z3833⟩,⟨(R u1 Z817 1),(R u100 Z1753 100),Z2863,Z3966⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4077,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1121,(R (R Z2165 u105 105) u108 108),Z3341⟩,⟨⟨Z460,(R Z4164 u120 120),Z460,Z460⟩,(R (R Z1366 u28 28) u59 59),Z2418,Z3635⟩,⟨Z703,Z1588,(R u37 Z2703 37),Z3876⟩,⟨(R u84 Z891 84),(R (R u100 (R Z1870 u68 68) 100) u108 108),(R u122 (R u121 Z2978 121) 122),Z4003⟩⟩,⟨⟨⟨Z285,(R Z4095 u120 120),Z285,Z285⟩,(R u7 Z1149 7),(R u37 Z2278 37),Z3449⟩,⟨Z491,(R Z1497 u125 125),Z2471,Z3713⟩,⟨(R u71 Z745 71),Z1614,Z2766,Z3905⟩,⟨Z932,(R u37 Z1907 37),(R (R Z3179 u58 58) u64 64),Z4021⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4124 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1197,Z2346,Z3519⟩,⟨(R (R (R u76 (R Z596 u68 68) 76) u92 92) u108 108),Z1540,Z2545,Z3784⟩,⟨(R u76 Z790 76),(R u37 (R u1 Z1666 1) 37),Z2807,Z3926⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u92 92),Z1958,(R (R Z3234 u59 59) u64 64),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4063,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1089,(R u57 Z2074 57),Z3321⟩,⟨⟨(R u1 Z396 1),Z4148,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1288,Z2381,Z3589⟩,⟨Z663,Z1568,(R Z2645 u123 123),Z3854⟩,⟨(R u65 Z843 65),Z1763,(R Z2880 u64 64),Z3971⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4083,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1126,Z2188,Z3386⟩,⟨(R u76 Z470 76),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2432,Z3651⟩,⟨(R u7 Z710 7),Z1592,(R u101 Z2729 101),Z3880⟩,⟨Z897,(R u37 Z1880 37),(R u122 (R u121 Z2982 121) 122),Z4008⟩⟩,⟨⟨⟨Z291,Z4101,Z291,Z291⟩,(R u71 Z1167 71),(R u37 Z2294 37),Z3470⟩,⟨(R u76 Z520 76),Z1528,(R Z2483 u108 108),Z3753⟩,⟨(R u71 Z751 71),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2770,Z3909⟩,⟨(R u84 Z944 84),(R u37 Z1913 37),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4026⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4130,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1205 u20 20),Z2356,Z3528⟩,⟨Z602,Z1544,Z2554,Z3813⟩,⟨(R u76 Z796 76),(R u101 (R u65 Z1692 65) 101),Z2815,Z3930⟩,⟨Z1028,(R u37 (R u7 Z1974 7) 37),Z3247,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4068,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1101 u30 30),(R u44 Z2121 44),Z3326⟩,⟨⟨(R u65 Z424 65),Z4153,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1313 u30 30) u58 58),Z2392,Z3610⟩,⟨Z685,Z1579,(R u60 Z2649 60),Z3861⟩,⟨Z869,Z1817,(R Z2885 u64 64),Z3975⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4087,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1132 7),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3415⟩,⟨(R u76 Z478 76),Z1447,Z2439,Z3668⟩,⟨(R u7 Z720 7),Z1598,Z2753,Z3884⟩,⟨(R u84 Z903 84),(R u101 Z1891 101),(R u57 Z3110 57),Z4012⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4116,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1174 71),(R (R Z2325 u105 105) u125 125),Z3489⟩,⟨(R u76 Z526 76),Z1532,(R Z2487 u108 108),Z3762⟩,⟨Z762,Z1642,Z2778,Z3918⟩,⟨(R u84 Z950 84),(R u101 Z1933 101),(R u122 Z3202 122),(R Z4030 u120 120)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4134,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z1219 84),Z2365,Z3551⟩,⟨Z628,Z1551,(R Z2566 u58 58),Z3823⟩,⟨Z800,Z1730,Z2843,Z3936⟩,⟨Z1051,(R u101 (R u71 Z2000 71) 101),(R Z3262 u123 123),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4072,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1107,Z2135,Z3333⟩,⟨⟨Z450,(R Z4158 u120 120),Z450,Z450⟩,Z1341,Z2409,Z3616⟩,⟨Z699,Z1583,(R u100 Z2676 100),Z3868⟩,⟨Z882,(R (R u100 (R Z1866 u68 68) 100) u108 108),(R u57 Z2927 57),Z3999⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4091,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1141 7),(R u60 (R u44 Z2226 44) 60),Z3428⟩,⟨(R u76 Z482 76),Z1473,Z2450,Z3692⟩,⟨(R u71 Z733 71),Z1603,Z2758,Z3901⟩,⟨Z907,(R u101 Z1898 101),(R u57 Z3117 57),Z4017⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4120,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1184,Z2339,Z3501⟩,⟨(R u76 Z573 76),Z1536,(R u57 Z2503 57),Z3776⟩,⟨Z778,(R Z1655 u92 92),(R Z2800 u120 120),Z3922⟩,⟨(R u84 Z1009 84),(R u101 Z1938 101),Z3225,Z4035⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4139,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1232 u120 120),Z2370,Z3568⟩,⟨Z641,Z1556,Z2595,Z3828⟩,⟨Z804,(R u100 Z1749 100),(R Z2853 u120 120),Z3962⟩,⟨Z1064,Z2031,Z3300,Z4054⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479771 ok2479771)
