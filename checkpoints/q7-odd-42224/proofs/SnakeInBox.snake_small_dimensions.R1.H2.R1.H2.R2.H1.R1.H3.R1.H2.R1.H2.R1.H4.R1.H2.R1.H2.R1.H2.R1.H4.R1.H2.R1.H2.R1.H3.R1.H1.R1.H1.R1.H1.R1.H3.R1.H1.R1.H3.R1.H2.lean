import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2296215 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1597519) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 132503030800529) (lf 139103053717661) (lf 3211535)) (node (lf 11879587985) (lf 4362592305) (lf 1044962122311188646) (lf 3490121)) (node (lf 53328528777241) (lf 5436448837) (lf 140203907735727) (lf 3473779)) (node (lf 8560118009301034123400) (lf 121510330785941) (lf 8523833451) (lf 10469629980))) (node (node (node (lf 13221601413) (lf 13422420040) (lf 13221601413) (lf 13221601413)) (lf 1564857) (lf 53332690051153) (lf 3359007)) (node (lf 117108525670533) (lf 5704851525) (lf 7449976939) (lf 3473749)) (node (lf 15235063971) (lf 8707854109071898083468) (lf 1657386792527724592) (lf 3473789)) (node (lf 130304007577771) (lf 16711885013) (lf 69826975096895) (lf 13892911144))) (node (node (node (lf 92918464454789) (lf 16107823216) (lf 92918464454789) (lf 92918464454789)) (lf 104466155389082) (lf 9445746397715736690848) (lf 3178801)) (node (lf 14631010459) (lf 1035941177416278210) (lf 7584194605) (lf 3473761)) (node (lf 368677) (lf 62128917192721) (lf 974899) (lf 13422362631)) (node (lf 4228243495) (lf 14698569883) (lf 141304359002337) (lf 123156845821996))) (node (node (node (lf 1433745) (lf 138553498501216) (lf 1433745) (lf 1433745)) (lf 1024045) (lf 195719646969892) (lf 3350935)) (node (lf 121506572181645) (lf 630851) (lf 1957999) (lf 3391851)) (node (lf 11745435815) (lf 5704933395) (lf 25233924214) (lf 647192)) (node (lf 62126769446959) (lf 105181121531399715726917660) (lf 3227907) (lf 136351925076026)))) (node (node (node (node (lf 13020446852) (lf 15033172035) (lf 13020446852) (lf 13020446852)) (lf 483379) (lf 9298154428528259072156) (lf 3326223)) (node (lf 1812111379) (lf 1441187619047604256) (lf 132506789404873) (lf 3244363)) (node (lf 53330676293649) (lf 7315497029) (lf 9372026984762365821102) (lf 3408249)) (node (lf 10994520702001000833058) (lf 990909030104334484) (lf 2072701) (lf 126454307012636))) (node (node (node (lf 7231862348606289805445) (lf 126457259802696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 104465954128038) (lf 12986944728738600452128) (lf 3227943)) (node (lf 153933775577108) (lf 97926090784102505085681668) (lf 15906726059) (lf 3473755)) (node (lf 15235113123) (lf 778319) (lf 141303419363505) (lf 3383707)) (node (lf 130304007577765) (lf 123709622493385) (lf 14093884496544902398014) (lf 131952670539816))) (node (node (node (lf 92368641532036) (lf 16913129596) (lf 92368641532036) (lf 92368641532036)) (lf 4362559533) (lf 876643) (lf 3391797)) (node (lf 2214830101) (lf 1477224663142154308) (lf 8389500973) (lf 3375461)) (node (lf 94569275629730) (lf 132505178579145) (lf 811091) (lf 16107044871)) (node (lf 12819243183) (lf 68725987057755) (lf 141304224751857) (lf 138550008840236))) (node (node (node (lf 1187857) (lf 138553901154406) (lf 1187857) (lf 1187857)) (lf 1564735) (lf 13208400242012121219142) (lf 3473729)) (node (lf 990878240020267148) (lf 12175328519692063703106) (lf 69826572574823) (lf 3244399)) (node (lf 1384489) (lf 1794259) (lf 3080313) (lf 15435874328)) (node (lf 35737416572945) (lf 123709890977949) (lf 3326211) (lf 1597504)))) (node (node (node (node (lf 4630618117) (lf 16107044931) (lf 4630618117) (lf 4630618117)) (lf 3959840787) (lf 69825498701855) (lf 3408153)) (node (lf 46730922074131) (lf 811075) (lf 128108608430249) (lf 3178833)) (node (lf 15033704592) (lf 14832771277) (lf 62129856946257) (lf 3506553)) (node (lf 129205167038635) (lf 1777875) (lf 141304224653533) (lf 139648446742556))) (node (node (node (lf 1122313) (lf 139651399532616) (lf 1122313) (lf 1122313)) (lf 4228341803) (lf 1585320401323032608) (lf 3408169)) (node (lf 1269787) (lf 117111747289221) (lf 1071986469458690218) (lf 3211615)) (node (lf 2751766563) (lf 1827023) (lf 9445818464107210014896) (lf 3506559)) (node (lf 1062946280693907596) (lf 1794139) (lf 141304358887615) (lf 102266124582956))) (node (node (node (lf 95117487743109) (lf 126458065109076) (lf 95117487743109) (lf 95117487743109)) (lf 1024059) (lf 15504007331) (lf 3522869)) (node (lf 88521223397525) (lf 1477224663142137864) (lf 132507057873069) (lf 3506533)) (node (lf 1368103) (lf 132506252353737) (lf 1859795) (lf 10469212184)) (node (lf 16040452267) (lf 53332555767885) (lf 1157564759124410608) (lf 13087752250))) (node (node (node (lf 3288604689) (lf 139654083887216) (lf 3288604689) (lf 3288604689)) (lf 69823216705583) (lf 131407277777123) (lf 3178821)) (node (lf 6375858207) (lf 1925325) (lf 61030076833839) (lf 3408241)) (node (lf 1333091880732508168) (lf 46734814781461) (lf 136904835801273) (lf 17046683672)) (node (lf 91880723694654925561987088) (lf 123709890928845) (lf 3482023) (lf 14227767360)))) (node (node (node (node (lf 11074084997) (lf 16912449603) (lf 11074084997) (lf 11074084997)) (lf 417829) (lf 17114603743) (lf 3522841)) (node (lf 1677893637) (lf 1859779) (lf 136904835670185) (lf 3277139)) (node (lf 87650737709102135901454371) (lf 13758931085) (lf 1657386792662171728) (lf 3375485)) (node (lf 1417261) (lf 1827015) (lf 16980476124) (lf 11274838056))) (node (node (node (lf 40134926016521) (lf 15034081376) (lf 40134926016521) (lf 40134926016521)) (lf 105015911211163) (lf 141302345441441) (lf 3522857)) (node (lf 10404369013426501156891) (lf 1630279) (lf 8389501035) (lf 3342687)) (node (lf 3020234789) (lf 62128917192781) (lf 9445818463007429755056) (lf 11274616839)) (node (lf 3288719399) (lf 14832853203) (lf 140754602934462) (lf 109962706092076))) (node (node (node (lf 112711552966797) (lf 139652204838996) (lf 112711552966797) (lf 112711552966797)) (lf 4362444829) (lf 6644342821) (lf 3309885)) (node (lf 121506572230805) (lf 8560262138234951729288) (lf 132507057627309) (lf 3424615)) (node (lf 10846892702916925472774) (lf 8855446076609906966728) (lf 8523817079) (lf 524312)) (node (lf 1450033) (lf 53332555702301) (lf 1157563659344281824) (lf 116560715481146))) (node (node (lf 11879456909) (lf 12819325103) (lf 131407143526599) (lf 3342663)) (node (lf 53328528793625) (lf 1925315) (lf 132507192090855) (lf 3506545)) (node (lf 6789194545579406164104) (lf 1531270608053633044) (lf 136904768684216) (lf 10469507100)) (node (lf 132503030849705) (lf 123709890863261) (lf 3211529) (lf 16643981376))))) (node (node (node (node (node (lf 1335429) (lf 1695939) (lf 1335429) (lf 1335429)) (lf 1080961229026328720) (lf 139103053652125) (lf 3244303)) (node (lf 14027071633) (lf 4362592289) (lf 1071984270166769830) (lf 3539273)) (node (lf 35736342700049) (lf 6241787981) (lf 140203773485287) (lf 3506547)) (node (lf 8560118009301034107016) (lf 990910679573217476) (lf 8523833435) (lf 13892812828))) (node (node (node (lf 11074183301) (lf 13893173320) (lf 11074183301) (lf 11074183301)) (lf 1515687) (lf 53332690051105) (lf 3178785)) (node (lf 10470203524) (lf 4899512325) (lf 109412288176133265261609002) (lf 3490133)) (node (lf 11476983971) (lf 1695823) (lf 132507192107241) (lf 3506557)) (node (lf 95119232770189) (lf 15101272265) (lf 69826438225983) (lf 116559507521576))) (node (node (node (lf 110510650499205) (lf 16643981391) (lf 110510650499205) (lf 110510650499205)) (lf 102816283967642) (lf 9445746396616225063072) (lf 3244337)) (node (lf 14631256219) (lf 1646665) (lf 68727060930637) (lf 3490145)) (node (lf 303109) (lf 101553310987325458780586000) (lf 1007715) (lf 1695751)) (node (lf 7449468967) (lf 999920078253867162) (lf 141304358969585) (lf 126455380754476))) (node (node (node (lf 1695889) (lf 139653010145376) (lf 1695889) (lf 1695889)) (lf 1024029) (lf 1603340847549022244) (lf 3375425)) (node (lf 720662262378037388) (lf 745549) (lf 62129856929895) (lf 3178861)) (node (lf 15503532199) (lf 12470404363979179180050) (lf 25233924214) (lf 1695768)) (node (lf 35737416605737) (lf 105181121517887267174711324) (lf 3252619) (lf 138550948364346)))) (node (node (node (node (lf 1089541) (lf 15033983072) (lf 1089541) (lf 1089541)) (lf 417827) (lf 1826911) (lf 3358995)) (node (lf 10109185075051814354963) (lf 565315) (lf 132506789404841) (lf 3260747)) (node (lf 87046200935750735069642768) (lf 7315628109) (lf 9372026984762097385646) (lf 3424633)) (node (lf 10994736881380318609451) (lf 990910679573102740) (lf 8389615709) (lf 131951865233436))) (node (node (node (lf 73735) (lf 131954818023496) (lf 73735) (lf 73735)) (lf 16711622825) (lf 1585320401457348640) (lf 3309863)) (node (lf 153933305774088) (lf 117111747322053) (lf 16040943843) (lf 3490139)) (node (lf 8338730055520019054755) (lf 909391) (lf 141303419347177) (lf 3408255)) (node (lf 792728653582860428) (lf 136904298930389) (lf 14093884496544365527102) (lf 136350717116456))) (node (node (node (lf 109960827576452) (lf 17046683727) (lf 109960827576452) (lf 109960827576452)) (lf 4362559517) (lf 811043) (lf 3424565)) (node (lf 6241394717) (lf 12101424440460528091144) (lf 7315497005) (lf 3391845)) (node (lf 92370051022980) (lf 114912724066449) (lf 811059) (lf 16643981319)) (node (lf 16040468655) (lf 53332555816989) (lf 141304224751841) (lf 139649520484396))) (node (node (node (lf 2214731785) (lf 139653412798566) (lf 2214731785) (lf 2214731785)) (lf 69823350956091) (lf 13208400242012121219110) (lf 3506497)) (node (lf 990879889489035404) (lf 1695949) (lf 62129856897071) (lf 3285391)) (node (lf 26940786663433) (lf 1744981) (lf 141303956185305) (lf 16107044888)) (node (lf 62126769446953) (lf 139103053766869) (lf 3350935) (lf 13422362688)))) (node (node (node (node (lf 4630683653) (lf 16107724912) (lf 4630683653) (lf 4630683653)) (lf 1532083) (lf 12913153249393756454942) (lf 3424537)) (node (lf 5704425491) (lf 1614019) (lf 136905372803273) (lf 3211601)) (node (lf 1335331) (lf 15906513101) (lf 62129856946225) (lf 3539321)) (node (lf 129205167022243) (lf 1827033) (lf 140754468831452) (lf 94569274638376))) (node (node (node (lf 22541666164741) (lf 14227767375) (lf 22541666164741) (lf 22541666164741)) (lf 4228341787) (lf 123710025212113) (lf 3424553)) (node (lf 50029859676187) (lf 954875284611965122) (lf 1941613) (lf 3244383)) (node (lf 303139) (lf 1958095) (lf 8892402629997261095088) (lf 3539327)) (node (lf 1062944631225090188) (lf 6376104027) (lf 141304358756543) (lf 11543248940))) (node (node (node (lf 95118293082253) (lf 131955623329876) (lf 95118293082253) (lf 95118293082253)) (lf 532525) (lf 15772442787) (lf 3359035)) (node (lf 88521223397517) (lf 8560262142083443769540) (lf 139104127639725) (lf 3539301)) (node (lf 25841275035683) (lf 123709085524113) (lf 1859763) (lf 11274616856)) (node (lf 12819226791) (lf 68725987057749) (lf 1157564759124410592) (lf 109963645616186))) (node (node (node (lf 5436088337) (lf 138555109113976) (lf 5436088337) (lf 5436088337)) (lf 69823216705567) (lf 128108608643271) (lf 3227973)) (node (lf 10551960982613844549658) (lf 1794255) (lf 69826438291503) (lf 3441009)) (node (lf 1333091880732491784) (lf 51132995510293) (lf 140754200363224) (lf 92369446043676)) (node (lf 91882494582086001678942224) (lf 139103322218709) (lf 3514795) (lf 15033172032)))) (node (node (node (node (lf 13221568645) (lf 16913031292) (lf 13221568645) (lf 13221568645)) (lf 303125) (lf 17114587355) (lf 3195163)) (node (lf 46730922074117) (lf 1613893) (lf 1080992019110232232) (lf 3375445)) (node (lf 11208532131) (lf 15906611405) (lf 1657386792662171696) (lf 3391869)) (node (lf 3288703013) (lf 122060287918278) (lf 140754468831452) (lf 13087604776))) (node (node (node (lf 40134926082057) (lf 15435874383) (lf 40134926082057) (lf 40134926082057)) (lf 855786745484361882) (lf 9445746397716005191888) (lf 3195179)) (node (lf 10404369013426366930962) (lf 12027628456416746422278) (lf 7315742765) (lf 3375457)) (node (lf 2751766533) (lf 53331750395921) (lf 1007735) (lf 11543085063)) (node (lf 4228259887) (lf 14832853147) (lf 140203706269886) (lf 11543371820))) (node (node (node (lf 918820095555379332) (lf 126458870415456) (lf 918820095555379332) (lf 918820095555379332)) (lf 8389140525) (lf 7315431461) (lf 3326269)) (node (lf 121506572230797) (lf 8560262142083443769480) (lf 139104127393965) (lf 3457383)) (node (lf 10847144907794593103878) (lf 8855446076609906966672) (lf 8121147495) (lf 548888)) (node (lf 62125695688749) (lf 68725987057693) (lf 3162371) (lf 123157785346106))) (node (node (lf 10805715081) (lf 17114325179) (lf 131407143526567) (lf 3408201)) (node (lf 53330676293663) (lf 1925339) (lf 140203907735787) (lf 3539313)) (node (lf 8560118009301034123428) (lf 12544200348022960848916) (lf 8523849851) (lf 10469531676)) (node (lf 97318390276241) (lf 139103322218653) (lf 3326217) (lf 16912449600))))) (node (node (node (node (node (lf 1597573) (lf 14227767363) (lf 1597573) (lf 1597573)) (lf 1080961229026295952) (lf 9298167940976811344076) (lf 3260687)) (node (lf 14027202705) (lf 35738356162593) (lf 1071983720075411622) (lf 3162443)) (node (lf 53328528744465) (lf 7315529805) (lf 140203773452463) (lf 3252619)) (node (lf 1400875) (lf 990910679573217428) (lf 8523833403) (lf 116558702215196))) (node (node (node (lf 13221666949) (lf 116561655005256) (lf 13221666949) (lf 13221666949)) (lf 1466535) (lf 53332689952801) (lf 3522851)) (node (lf 14228299908) (lf 5704884293) (lf 16040960235) (lf 3539285)) (node (lf 15235080355) (lf 663631) (lf 141303419363565) (lf 3539325)) (node (lf 130303739125925) (lf 16711950553) (lf 14093884496544902529118) (lf 123156577386536))) (node (node (node (lf 110512261111941) (lf 16644694136) (lf 110512261111941) (lf 110512261111941)) (lf 855786745484361882) (lf 1859683) (lf 3309873)) (node (lf 1286173) (lf 44535120453701) (lf 68727060930605) (lf 3514795)) (node (lf 95119098552483) (lf 101553901283135817486237712) (lf 1007699) (lf 14227767303)) (node (lf 7449600047) (lf 1810525) (lf 141304358969569) (lf 131952938975276))) (node (node (node (lf 1695919) (lf 131956831289446) (lf 1695919) (lf 1695919)) (lf 8388976669) (lf 195720318058532) (lf 3408193)) (node (lf 990879889489084564) (lf 876621) (lf 69826572574827) (lf 3244397)) (node (lf 15503515811) (lf 1745107) (lf 25233924214) (lf 14227767320)) (node (lf 62125695672361) (lf 123709890978005) (lf 3285391) (lf 139650460008506)))) (node (node (node (node (lf 2483101701) (lf 15435874371) (lf 2483101701) (lf 2483101701)) (lf 417811) (lf 69825498701915) (lf 3522835)) (node (lf 1220629) (lf 581699) (lf 136904835915977) (lf 3342667)) (node (lf 87046201075363972919820304) (lf 100344827939109294114897932) (lf 9372022478413690945710) (lf 3449251)) (node (lf 102816082665643) (lf 14967054547) (lf 8389501021) (lf 136349911810076))) (node (node (node (lf 319495) (lf 136352864600136) (lf 319495) (lf 319495)) (lf 16644513960) (lf 12986944728738600452128) (lf 3326247)) (node (lf 153933775577096) (lf 112713432342661) (lf 16040943787) (lf 3244381)) (node (lf 1351717) (lf 1712335) (lf 141303419314353) (lf 3441023)) (node (lf 1062946280693907620) (lf 136903762026697) (lf 14093884494345342271550) (lf 138549740404776))) (node (node (node (lf 9887652997286160605188) (lf 17047347326) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 483373) (lf 7181492323) (lf 3473717)) (node (lf 6241361941) (lf 1477220814650114056) (lf 110016824881924623630434348) (lf 3424613)) (node (lf 94569074278532) (lf 123709085556881) (lf 679987) (lf 16912449543)) (node (lf 11745452199) (lf 68725718605909) (lf 141304224686305) (lf 12482773050))) (node (node (node (lf 3288473609) (lf 136355548954736) (lf 3288473609) (lf 3288473609)) (lf 69823350956079) (lf 13208400238163494748198) (lf 3522881)) (node (lf 4228128799) (lf 1679555) (lf 69826572574767) (lf 3342703)) (node (lf 1333091880732508196) (lf 51132995625029) (lf 141303956185273) (lf 16643981336)) (node (lf 62125695639569) (lf 121510733455517) (lf 3416479) (lf 647232)))) (node (node (node (node (lf 4630814725) (lf 16643981379) (lf 4630814725) (lf 4630814725)) (lf 1466531) (lf 15101321435) (lf 3473689)) (node (lf 1946361877) (lf 1630403) (lf 136905372803241) (lf 3244369)) (node (lf 2617548835) (lf 14832738501) (lf 62129856716849) (lf 3187075)) (node (lf 1053937981860438178) (lf 1777863) (lf 17181941996) (lf 102265856147496))) (node (node (node (lf 22541666230281) (lf 14228774996) (lf 22541666230281) (lf 22541666230281)) (lf 8254873627) (lf 141302345490653) (lf 3457321)) (node (lf 10404224882845128286226) (lf 918844288368394372) (lf 7584194667) (lf 3277151)) (node (lf 3020234789) (lf 1712209) (lf 9445818464107209818288) (lf 196615)) (node (lf 1062946280693858444) (lf 104576584825608357357961242) (lf 140754603065566) (lf 11543273516))) (node (node (node (lf 112711552868493) (lf 136353669906516) (lf 112711552868493) (lf 112711552868493)) (lf 532509) (lf 1053968771877191842) (lf 3244349)) (node (lf 121506840682651) (lf 7969930299079227113608) (lf 139104396091597) (lf 3359079)) (node (lf 56627600613411) (lf 132505178546321) (lf 1728691) (lf 11543085080)) (node (lf 16040452263) (lf 53332555767837) (lf 1157564759124345056) (lf 12482895930))) (node (node (node (lf 5436219409) (lf 139654620758136) (lf 5436219409) (lf 5436219409)) (lf 11732417495893935505438) (lf 131407277777095) (lf 3211591)) (node (lf 1318945) (lf 1925327) (lf 110620845065368920025317422) (lf 3457393)) (node (lf 128105521225897) (lf 1531274456545771588) (lf 140754200363192) (lf 94568469331996)) (node (lf 97318524526761) (lf 123709890928797) (lf 3547567) (lf 15435874368)))) (node (node (node (node (lf 10000375941) (lf 17046683715) (lf 10000375941) (lf 10000375941)) (lf 169328146415636) (lf 1144037465621479630) (lf 3244315)) (node (lf 5704458261) (lf 46734412161093) (lf 1117024664621220008) (lf 3391829)) (node (lf 11476967587) (lf 14832738445) (lf 13577312605488510795824) (lf 3416479)) (node (lf 97318390292645) (lf 15101272277) (lf 2089087) (lf 109962437656616))) (node (node (node (lf 79791760533807327459983364) (lf 15436734566) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 104466155454634) (lf 8302034753247350751392) (lf 3244331)) (node (lf 120409073885339) (lf 12027736546106338197510) (lf 8389533805) (lf 3408225)) (node (lf 335909) (lf 62128917192777) (lf 974947) (lf 12482723847)) (node (lf 7449485359) (lf 14967070931) (lf 141304359002361) (lf 13892943916))) (node (node (node (lf 918828891648401540) (lf 131956428636256) (lf 918828891648401540) (lf 918828891648401540)) (lf 8389140509) (lf 195720318304324) (lf 3277119)) (node (lf 88521223348365) (lf 8560262142083443753096) (lf 1135039063399416012) (lf 3539303)) (node (lf 11342766243) (lf 1728595) (lf 8523800679) (lf 1597464)) (node (lf 35737416622121) (lf 68725718556749) (lf 3187075) (lf 126456320278586))) (node (node (lf 11879456905) (lf 140200551866543) (lf 1071984270166999238) (lf 3424585)) (node (lf 18143888220177) (lf 1053962173398220994) (lf 140203907735783) (lf 3359091)) (node (lf 8560081976655523119240) (lf 1531274456545656852) (lf 8389615723) (lf 13087506460)) (node (lf 132503030833321) (lf 139103053717709) (lf 3260685) (lf 17046683712))))) (node (node (node (node (node (lf 1597603) (lf 14228676692) (lf 1597603) (lf 1597603)) (lf 1466419) (lf 8265136760400524181660) (lf 3293455)) (node (lf 7674638256168252833928) (lf 4362477601) (lf 136905372803303) (lf 3195211)) (node (lf 53330676293657) (lf 6241755205) (lf 8855513644349823500462) (lf 3375481)) (node (lf 58827831894059) (lf 972894631594852500) (lf 8255266875) (lf 123155772080156))) (node (node (node (lf 13221798021) (lf 123158724870216) (lf 13221798021) (lf 13221798021)) (lf 1564839) (lf 1585320401457348688) (lf 3211559)) (node (lf 1261025489527668744) (lf 5704818693) (lf 15906726115) (lf 3359067)) (node (lf 12013887651) (lf 647239) (lf 132507192074449) (lf 3359103)) (node (lf 130303739125901) (lf 16711885001) (lf 14093884496544902529086) (lf 126455112319016))) (node (node (node (lf 110512261177481) (lf 16912449615) (lf 110512261177481) (lf 110512261177481)) (lf 532539) (lf 843875) (lf 3375413)) (node (lf 18143888236565) (lf 44535120437257) (lf 8389501005) (lf 3539297)) (node (lf 95119098552453) (lf 123709085556937) (lf 1007667) (lf 15033171975)) (node (lf 11879702695) (lf 53332555817045) (lf 141304358904033) (lf 136350985551916))) (node (node (node (lf 13825851536) (lf 136354877866086) (lf 13825851536) (lf 13825851536)) (lf 11658900736126495326236) (lf 1892455) (lf 3440961)) (node (lf 990879889489084556) (lf 876635) (lf 62129856929839) (lf 3211631)) (node (lf 1035923583082487970) (lf 14698586323) (lf 25233924214) (lf 15033171992)) (node (lf 62126769446957) (lf 139103322218715) (lf 3293443) (lf 548928)))) (node (node (node (node (lf 4630585349) (lf 15436636262) (lf 4630585349) (lf 4630585349)) (lf 3959840803) (lf 53332690034719) (lf 3375385)) (node (lf 1677893651) (lf 680003) (lf 136904835915945) (lf 3457357)) (node (lf 123705863938193) (lf 14027432133) (lf 1974385) (lf 3473785)) (node (lf 102815948431523) (lf 14564352199) (lf 1711436586065690716) (lf 138548935098396))) (node (node (node (lf 581639) (lf 138551887888456) (lf 581639) (lf 581639)) (lf 1531963) (lf 1585320401457250336) (lf 3375401)) (node (lf 1261025489527668744) (lf 117111478853765) (lf 15772442795) (lf 3277149)) (node (lf 2751766563) (lf 1695943) (lf 9445818464107210014928) (lf 3473791)) (node (lf 8707655931444491223180) (lf 136904298930377) (lf 141304358887647) (lf 139649252048936))) (node (node (node (lf 86321394720901) (lf 123159530176596) (lf 86321394720901) (lf 86321394720901)) (lf 483357) (lf 15772475619) (lf 3506485)) (node (lf 85837127537679366701088780) (lf 1477224663142154248) (lf 139104396091627) (lf 3457381)) (node (lf 94569275629700) (lf 132505178579089) (lf 13651140118577370775602) (lf 17046683655)) (node (lf 12819226795) (lf 51133398294557) (lf 141303956250849) (lf 12482797626))) (node (node (node (lf 5435957257) (lf 138554572243056) (lf 5435957257) (lf 5435957257)) (lf 69823350956063) (lf 13208400242012120989734) (lf 3547567)) (node (lf 6375612447) (lf 1794253) (lf 69826438324327) (lf 3375473)) (node (lf 1333088032240467976) (lf 51132995624981) (lf 141303956054201) (lf 16912449560)) (node (lf 62126769446929) (lf 139103053766813) (lf 3449251) (lf 1695808)))) (node (node (node (node (lf 10000343173) (lf 16644595832) (lf 10000343173) (lf 10000343173)) (lf 12550824099) (lf 140202833862875) (lf 3490073)) (node (lf 46731190542357) (lf 1728707) (lf 132506789159081) (lf 3342673)) (node (lf 3422871587) (lf 15906480325) (lf 62129722499121) (lf 3219847)) (node (lf 1053944579064422562) (lf 1728711) (lf 17181941980) (lf 11274813480))) (node (node (node (lf 40133852274697) (lf 15033172047) (lf 40133852274697) (lf 40133852274697)) (lf 94905178124557991190806554) (lf 141302345474257) (lf 3506473)) (node (lf 10404368998033204142098) (lf 954875284410613892) (lf 68727060930667) (lf 3318163)) (node (lf 24741763391493) (lf 53331750395977) (lf 9445818464106941382832) (lf 10469212167)) (node (lf 1433647) (lf 14967087323) (lf 140754603065534) (lf 13087637548))) (node (node (node (lf 95118293049477) (lf 138552693194836) (lf 95118293049477) (lf 95118293049477)) (lf 1024065) (lf 7315677221) (lf 3277117)) (node (lf 86322065875085) (lf 8560226109437932765320) (lf 139104396091565) (lf 3408231)) (node (lf 56628003282983) (lf 132506252353681) (lf 15168323762) (lf 12482723864)) (node (lf 16040583343) (lf 68725987057741) (lf 1157564758855909600) (lf 13893058618))) (node (node (node (lf 10805715085) (lf 139654889193596) (lf 10805715085) (lf 10805715085)) (lf 11732696719070832476190) (lf 131407277777063) (lf 3227975)) (node (lf 35736342749209) (lf 1794243) (lf 110621361574202983892762670) (lf 3482023)) (node (lf 128105521160329) (lf 1531274456545771540) (lf 140754200232120) (lf 102265050841116)) (node (lf 132503030849709) (lf 139103322218701) (lf 3178761) (lf 16107044928)))) (node (node (node (node (lf 11074117765) (lf 17047249022) (lf 11074117765) (lf 11074117765)) (lf 1515699) (lf 1843297) (lf 3391773)) (node (lf 5704425477) (lf 5167980613) (lf 1925227) (lf 3424597)) (node (lf 12013838499) (lf 15906480269) (lf 1657386792661942320) (lf 3441021)) (node (lf 97318390292621) (lf 14564368585) (lf 69827243532351) (lf 11274936360))) (node (node (node (lf 79791760605864921497911300) (lf 16107044943) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 104466155454618) (lf 9445746397716005126304) (lf 3309867)) (node (lf 12483526811) (lf 15503794375) (lf 7584194637) (lf 3440993)) (node (lf 2751766533) (lf 53331750363153) (lf 974931) (lf 524295)) (node (lf 4228243499) (lf 14967070875) (lf 141304359002353) (lf 116559775957036))) (node (node (node (lf 9961593105864873607174) (lf 136354475212896) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 368669) (lf 195720318304292) (lf 3326271)) (node (lf 121506840682637) (lf 647245) (lf 1080994218401956012) (lf 3359083)) (node (lf 127004935774371) (lf 6107603027) (lf 2039929) (lf 13422362648)) (node (lf 62125695688745) (lf 68725718556701) (lf 3195139) (lf 131953878499386))) (node (node (lf 14026940553) (lf 17114325167) (lf 1071984270166999206) (lf 3457353)) (node (lf 35736342732825) (lf 1679437) (lf 132507192058031) (lf 3391859)) (node (lf 8560118005452542083208) (lf 119311307530389) (lf 8389615707) (lf 109961632350236)) (node (lf 132503030833297) (lf 121510330736797) (lf 3162383) (lf 1695811))))))
set_option maxRecDepth 524288 in
private def p2296215 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x642044a218d3a19241bb813b025e0d841af8888941f22cc0c88a0f03611b2e365869d025a1924150837186e20dd2311c05f0bfe1c543114a1f90fe038a220c331065a110250ec5dd0ce1197632e805e8c0b1bac30240e18aca1c2438e869d0e161c3438f83c5011a03843248377025a151450dc1b50966163a50cc3bb047d285e17582f308091026043831d00a6102215bc293056d285615f839a9427087431a816c9423015c0a381b2941f015c06d891b04850dc62a4837108c12836199832f0905282e29b85390636129417e43b9877228261db839a92ff15644bf4a07862a0c4416948bf89c222fa502c22702f1280e13f8066940314f422f49ff842608fa4fec54506e927ee17682f7080927e619e852093ef09ec2dc49f5895a06524f9c145031e06aa4f8c18f025527be2bd85a88bb71c542ed80008ce71c1433949ed8ac2147c4f5c70b0e1a1bca4f4c4510aad279e44f862e93cb22a41bb49e3880227861b2838893bf095c3fe468d8d1a0ba230bc365070d17ce30b85f30ac927762bc8577092617524edc13d02e522ae04e83d3015e22ac32449d9896616624ebc365073e0e12442c3eb07851c6e38d88850ac917be19e85690bde1c2a4eac09d015d241e483845c93a70f4c1bb49d18a8a0dda4e7c2a113391926324869d120708742a683768c6b240c31a490f874a15da320c1f10c82017a367c6cf08b9220e2c786cf921e1b3a309c70d0c25186610e88830ad117d62fa8618939b0e841c249cb845615da300c60100bd17c60b986350be2185405649c9874215ca4e3c44708d127162468572938701640d94911922218d24e0c5f10c6926fe0a88228937b017c34887150bfd26ee24c89b9874e15e24dbc4db12e526d60b1822893671584480895493630e9c2bb46338e1a18ca4d7c097130d26b62e58862913305cc14488990c6526ae19e810705a20a244d4c8990cf9260619e84308d131a2417445ed935217b438489ab0d4217c4367898108c126ae1bc853f0ac126a634e86cb131d23364668988934f02bc31a86f70c292696455869c934711944d0c8fd0c61267e1e2859a933b111c22e499b854211924ccc03102e5265e04e8995820e02a24c9c3d51311264622384c108bd263e230854906f126361d3857293170404054498985420df24c3c101130b00ec057498388be260629e856692ff156c435497d825a08724bdc08d01d525e604e837892ef136c2cd4975855a0074190468b82ba08a209bc13702e5179617485e50d1525ce02c81b492db00ec2b4896d015525c62b4896f815225b6388896b8d8a185a4b4c8990c25259e0c881b292bf0cf4167414f87d6257a0a4c1490006053a4b2c31b09520bf24b1c3bb018109de02f82770cbb1814375865c92c30204033495f86ce0e224aec55b0ac9256e20a8369073525661b3838283f307e4033495787320b52342c5590ac517762ee868505d12556223845e92a707bc1a0852092a308fc1df85ba929f129428481d703a208f24a6c06d00d60a224a5c3bf083916b6223855d08d516ae2d6853b0b5525262a085470b51251e0ea81cb0301251638f869f8e1a1a7a4a1c4b3036125060338935831a24d249fc18d00cd24f61af83cd06f524ee2748518927323fc29049378d0e0ba249ac279047924ce2de8596926309f4033492f8b8224b620c85b8925705140bc4929831e090a493c40106ca0e1248cc23f1232090a492c5510709223e3c3878f0f221dd42e0888e9247094c12387b091bb0f4c21846d591ba1b52490c8a906f1247e12b876e923b094c12b87c89237085c0044919839e019a30fc71d0c3d245e0fe8182922b13f42db49138d9e158c488c5f10e1d243e37b8720921b194410e490b888e1182484c293052a0b62449c21d112611822f9c5f30e21241e36786f70d4124160e48066920717c43264901910a1b2a47fc6f111fb1c7436548fb89ae165247cc36707090c3e16d82d9061e0ada2f7c4310bde1afa47bc2bf05b523d62b188f391360a22478c2bf090123be1ea837c8c371c5c30d48cd8862233434e48ed8f6607f43fb463b8e2e18ea475c37911d3222c3844807900e0022473c83500cd1b3638686cc8fa31f4400448e58b821fca471c6670bde184c05448e1918e1aea46fc4530aad237639486ee91b7017c174860111b31c5c34348d7874215da447c5950b2e134c44748d58802165a469c3f30709234633586c38d8a1b0a467c71b119b1c7435e48cb8a361694464c8c70ddd1b6638686d8918f1ca439348c58e1a1c2a461c89f0e0d2306274851a917f102c2d248bd86ca155a45dc4010b3122e61d08578916f0d9c2ab48b589661652459c3f907d20bf2328c5f50ca122c61b2839a915f02ac456c64911571c7430848a98d46193a37ec6fd0a9d229e02f803f0bfe1c542fb48a580a606d2304c6790bd7017c2f58608911b22341bb46a38be61a8a451c71d0e352286364889f8e521b5244ec4950ae9226e38588998e1a199a44bc00100be177c38b86008bc700042f0c5e30bc1225622f88938c9a224637b86ce8cdb17d4336488f87d60ff417e488d8cca222e38e869c9113000417485e10e0a1a22325c5ef0c95221e38d88858e3a1c22441c70911031c7432446418bfe1c54320487f847206c243ec10f00cd21ee3e987d905420dd217cc2f9001121e619c83d90861) (q (ReplayFast.packedGroup 6 0x255c3ba82490eed255e12582590f61253e2e484870ae524de281847c911f014c0d5481f901220dc3a388969037140c22784b0902f110c2d9843c9027009c26e81b4901f255c21e480b842e0bda401c1a7034a00a2400c20b041a178a3f4c21304f608f23dbc041010d1e6e22486fc86c7103434685e506c617a422586fc8efb12f43d4475d842e090a394c55507111c7609e87728e2f20d40c78191000a201a38ac29307111c360c6818f0d4e019a382c02100b51c0e0d881ab09a2001c002814a8e031fbc0c88005031e1b7a37fc783111d0bf60eb894e85830cbc16042bd864e0af215dc32705750af614682bc85770a3415d4007800e0bf2002c00505f9002640980088def202c00446f590360022375c75d00111b8640b80088dbf1fa400446db901e0022362c77d00111ade40f80088d571e6c00446a98f6e0022353c80300111986400800885ef0bdc0044295852a002214bc29700110bb6176800885270a4c0044299853200222f4c6610bd1197e330865e8cb7198432d462d8cc218b22fdc6610bf5017e35b805e80031adc00045fd8dd617f2314c7050c5119de38286768cdf1c5c49b45df8e2e177a2ffc7150bfd04663378118811719bc04546398cde18e233ec70d0cf9188638e86208c1b1c7430646078d8a181a340c6c50d010c3637b830c8d331bdc37a468f8dee1b6a33fc6f70cfd128e39484a28c171ca430540f38e5203ca301c7290c05153e380854e8c4b1c0c2a746218dfe153a251c6df0945183637084a2876b1aa41da460b8d4e0ed2303c6ab07690d8e34c8362861b1a3c18641198c4a0462079c62101e5022e306808a8c07182c045405f8c0e017a2ffc5ff00bd179e301805e8003179c00045e98bd200024a7c5b1094a1494284494184262502447c77d111d1a1e195868692130ccc4a7430f92120c3a453c02b114d22161b388849297134c4b34935842624d20adc02d02b50566016815886c70a3c1b14345864a0d1227ac32b09e913de19584f688270ca420942a985160aa201fc02b007d00f6015803c857b00bc15e42bb805e0aea1a1c325068524fe13d85ba86b70cb41ad4359865a0d62283c3330a0d1076198841c85670a4c15942b585260ad2284c3330a11142e199850a88ab0a6422a42c1852a0b0248dc1d113e9241606c896291b30cc44a5472786a6019a385c4e90d63111c235469d857e11f2302c60500bd19762d3851b03be169428d80f103da194e32e827485d3104c17488d90d61177e2ef80008c9301040bc450d881616ea11dc3d30e35071e394865283470f4c32440e181c2068c3f7855f144a067c04081c6833f020448240e18a1a28943f4823b142e1fbc07081a3033e039c05e82fd01d6084c2af836b014a00940e380850642068411e41c78426019c0fa81c7096f08b4114423b8a1a28940d181c904d21fbc070855f0b1209ec3fe81f700ce15642e88079010a03ac04685630e0e1c2c38487290e1a1c74393871f13de102c21f87f307a61a7425b41a3944a098c3bc81a30fde084c11d83d30fe6043c4a0423b8eb2098c3bc823b142e084c0d187ef0fd22594096891b145206ac0c7823f017a034417e8009062e00a403d89408e371c6c2c7423b944a068c3ac82630ef21fbc13d82790ffa019c43e857b0ab201dc3f9856507a61c2c4b2870d025a1c7c50d41a38fde1fa4070836b04c61de45118a250426285c49f8a2f00b2068c17e80bd047524fe48d8a29127d288e3f780e106d6289413c806700a6288c517c0eb00460292516c45f1443152c10e469d825a1922261c41906a20e8c21d44b78d3a1fbc0fb87f70fda1f9c39f83d313a615142c784b3096e130c0d98a21031a0c743cb493f927e03ac07381ab017a12a405282fd002e0c4c043491b835a06d40c7805700111bf639486fc833f067c02b891a9457063c11e4a2980ae069c48dc91b047924fe49f81aa8bc302dc00085e10c39289e1a9843c8d0f0ba427a86870e2e1b9a511c0e7047206aa070c26101c21eca50fc40b073527ee30880a891670edc2dc40e181c21436131877881c303843f787e91166287c4fd81c9078a288c0ff87f7144a09ec2864a238fde019a4fdc0e10fde1fa445989fb143f09443e68a178426283e0c8823c941713ec2db49fb81c20f144fd84b3110e1ff413d8a24910f15ec34288870b1d27ee3f787e9141e28924f2c13d0ea5259604e86498c921c7438485650a8214fc4f2821c81c3038451246cb83ea0c760fd806681c303841e2858906d60c74286c7fd0af615642b2870b0e1a1c7c202c4bd0b1d0c761098a1713f609ec11e823f128228640c7896501aa036406d840500120c54188831d033a102603e8028863b10240da40e1944a288c3fe85590af616242af85d30fee0dac50b83c50aca1c1c38587290e1a1c9c38f858f09661b2c3f581f7042615642bd858906d6285c4fd80e1143e286420282f106220c745058535036212240e8850c8d971fdc2c4836b142e1b2c0fbc1ff03ee019a365c3c514461ff42bd85590aca1c2c386871f0b1e12cc38387290e4e1c2438e82130b12157c2e987f706d6285c0708a1f143210143658972943f09a413c85a700ce138402985350106287a511c7f70b120dac5118a2584a21f32511ca1713f6084c13d8941047a08fc50c81ff00a6063c4b280d5080a06d400483110813) (ReplayFast.packedGroup 6 0x2eee04a8986977304f44aa4bb7878e0f4453a4bb5891e15d25cec7cd04aa248c3bb859509a62e725d9c6d50a3d2346468828897630cf428f4baf8982146a5d6c1070ead2eae1d689c4973b1f5c2cb84db17392ea637888fd173d2e9e2fa80ac974b1d5c5d1c10705112e8601d80ac8dab1b542344b9f827a117a000c00104cd2e761f787d097172e2c5ce87cd0fae0fdc1fd83e70fa2134c4ab4b9d8b961652490c09d12412e6e11587949733172c4874b97875615da5cac40b16fd2e4e5c0851a9723041c0f5803b067a02bc30a86130d32199c35f851f0512168c2174b8f824a15e40bd817f075a01f40254b8d804a0a6251dc1eb020e290451d826909c213a43f285bd0b6d2e2e2e5859695072a0c2904b898cfe1b025c3c1eb14b12e161d08386970715541c24b818d3219a25bfc3a111612de60e68b7896fb050c10e4b7b8dea28ae10b8a2a96f3048c0ca41f9840207e25bbc22b121d2a9e144868f0cd1248609e8aa70a961524490821c96eb09543fd4aa7827a2a9a304c46b08d2055c3044b73897e12d444446098c120aea5b8c38316df0e145b6c02505691c9e393844296af12ec5ab4b6b842a0a4a5b4c41911612d9e2a8838696cb184c35f4b638d3214825b0c37d15760a7446d4b5f934a02aa5aec45d0a920dd246ec3d316ba163a23ec341020a23720eac2bf08fa120454281d505f614225aec71f0d3e0df25adc2bf104d2d661b0837896af1124547420f841e112c310421184220d8431041c3838606f40b64b5588921172273c1df09cd2d4e27d85b4937f26fc0b64b518d12112c2f14b4f8e6e1dec46d4b4d8d1219dc15d4b4b88a2059423f4b4991fa222c153813f131d2d1e0758b4580ae1baa5a1c35f06e92d061928329084d2cfe147828b06e92cf6348834296770c9419585189633112c58c4b3995462bbc46d4b37848e1e5259ac10501512cce2718468826f00cc09b4b318206179a597c033027e05ca596c101012e25c208ac173022a05c2595c10112e1139e273851a95b72af456d84bf0cdd2ca625f84b508b61a342f4836101220de2593c51b0a42070c4dec9bd06852c9627084b09647212400380050de92c8620585a8945f20d45174b1f949e13543fb40fd806a03f40574b1d89ae136c4208007000a002258dc1e503d61eca58cc13108bd2c5e4008ad8962b178c54c4b13806a040c0574b11813a25c2537c52114de0d043004b0f95c60ddc57acaf715e92c362ef85e30c02139c3444b0b878e10aa584c02b0159239647287fc960f0c94195851e960b0c0c180837c960717d405448f383d623cc2b44b01852e0a642ab465983be07040e2816d08b6146a000c0010cb12bfe2b2871315fb17d44ca4afb864a0ca42174af993b2146a57bc377060e0de257ac5e50d5e0f8235acae30d692bce313815a95e3032c1bb4aef851e0a2c1bc4aed820e25c2575c7fd0b7e1fda574c58501de02a2573c1e902060a22572c0f701511ad630286b495c70d7c1d983768c170d7c1e3840d0c1503be07680ef0b510436311810c95c30cac19485a495bf0a3c14886fc956b16142088ab494df148428d833914dd2b762c2827109da169a56dcabd08ca0a943374ad9827a0872355c7a10d552b5e25f86888d57001400386aa95ab09ac53f4ad389262632568ca830a3d2b3e1d28860919b0cf44664acd848e1fea565c62902b52b26274855d0b492b1e15f8484958b040454e4ac3848e1fe254fca9f04392b0605280ea957f10bc28a85aa957b12d4224845e95770d7c1e383769573147c21285aa956f139425a851a956b09cc2d44ab38386056a465c4e911952ac626b8598955f117c0b6844502a211fa464c8c90a352ab655487d89557091c3ec4a2f800a28ba554c2470fe1287650e82a8954f118436986d10ca21a8c10e854d12f12a9612687cc949f1fbc5274a33800a28ca551c02b01552a8601d89da953f193c54ec96b01512a6e33b880105760874234868f0c992a66136826f0bcd2a5e10e864f12d626524d3c9a713b52a561a285dd0d2126be04b83d5135e1844445898895270e9c3e94a91897e1482547c13908bd2a3625285069517041c07f8786948307ac0838a41051128ee19e851f0df61bcc37c85f514752a2647f851a950f276422f4a85883a0e6a541c6c30df12a063338613132929fe2c28a68948319ac36186670cfa184c5204a7d8446120253dc08d132929e60b6817302a200c424082d9088a29de14d846094eb024c04f888894e70a842304a71878e0f44346433f89c2146a19bc33f066e2972537c4e50cdd29b614d82b9059129ae1d3848d0af129a62ae84e90b4d299e150898e94cb04842ab47d1800a1f42531c48d08fd298626b859a944700145114a5f8966166a52ec40d0822236a52dc035020a02ba52cc03b02e5295e07580570dc129563de87c509aa28fe0028a3e94a70d841bb4a518b7a1ff2527c007000a1b7a526c7f5074e28f615f848d1479292e1e88430949313044cd4a47891a2632522c03b03d626aa521c33911b528ee33e86c3147529060838a3a947f001c3544a3d88fa15441cd4a3b80760cf44c28a3985a20dcc2184a378966148251ac2bf05a91f4600387d09467001c3624a318076257a517c007100d1ad635a84129453102c2dc4a23800e1b8250dc3270c120af24fac48d0f11259e259845e92af))) (q (q (ReplayFast.packedGroup 6 0x7f429849cd86ca27325e5c48f09320b025d4c49517512f2614d803105b12f1e1e9842a91c316a4470842a826312e40988888919323242d34bbf8e5623f422e4bb394d213a44644bad8d32146a5d4c5c30ae92e964458374822f045c3e64b9f845622725cec4bd17712e6e1158bb4971711742a1858e9713200437e4b5585422482568c3930b712a9e24c83ad0af12a6e27684e511b529e619e893a9473051c02b81b5035612a40cb48cf891e120a08bc11704ae1f8a3e7c58f119e109a39ec55d09d2271a38dc53d0a861c6a295c5970a56166216dc33d085d045e5c587cd173a16f42e487df022e0b6c2b787e50fb608ac3ca87571722023404e80950fb2249c3bb46d990f61afa16dc7d3173a045c2b7856d0b921f7c3e68ad103d61b6437982550eee1cf43ee82bf05b61384111848285b7147c28d833509660b6c16985990036100418a82b68e7b1f345ce85c90fbe2b440f58b8b0fb616f43f28a790eae1b6439686f304da09bc39e87cf0faa13a42ae851f06822a9c2f386dd0c72111c09e816d02e6055401985e3011e2a6a36ccb9d0b7a1f943e98ad10f9a29e4366863314721f742ae85c90fbe13a436c8b8b0fb61d5c083826f03d61cf43ea84470c1200d443d4aa78aba13a41a083390c12150c2268a5d0b4929e63e68b9d0b921f7c3e98ad103d616f43f28b8b0fb61cf43ea87571746198c33286670cd2231c47e86330d3228e43ee84e90aba29a42d5851f0a8610445534a398f9a2e742e487df03d6045c2b7856d057e28e453c4ad7884a147a568cb9b022d2a4e534854308d128ee28a8a430b02169a51cc117045604f43ca49ab8802276243dc6330c2602bc10d81728cef0d945bf83850706107401282ef05690dbe1448b810a390a161ca8480822f2e74142856b17161f342e485bd0fca1f7c3ed8117175a0dbc19e8a928a9f16045e9436f885e1b1c35f86390cfa0dbc27084e90fba153c0a881630f2a16b60f5859f827a05b22a7c48305720e9c3e982c907420a843ec436f885e1b1c36086990bea1aec44f851f03b207ac3ca836f006202b43ab436f830205440b185ad0fb9045e14283a707421f4c3ec82a10faa1f3c39e8b8b0fb62e742e487df0b7a1f9414283a70fa60e843ec87cd0eae041c2b5859f0cee0cf4206841110f628ec3ca81170cfe224434c82d10a3e00c40ec81e1030618040968ada822f157419e81070e7a1f3c3ea86690d82232c21885e70c020f44314866f0b02113408b846b113e1bbc4d541178c2a056408b854f06de02a243dc7d50f9e1cf433b833d082221ec33486c108620f444658a1b14ba0b2433e86f3135712d428c48cb84da0784144487b8cfe1a64164851f03c2286a33bc33d082213a427684e5143629741e8829d08622e24164459f867a041c0f780370b3e147c2d182a11355167e37d86f30df217d433e86c3147202ba142cb8b0f9a2e742e485bd0fca1f7c3ed873d0f9e1f542bc887b0b3e1f4c24684990fba1e5422384e90aba07ac142840d11960d045d9851f05762ea433b84b515ad232e0f5855d09d2111c136826f1532182433b889f05761bbc5d98ab714850a163e68b9d0b921f7c2de8b8b0af2167c3e984990f2a07ac3f2848d0fba1574274844710f609b413787db0e7a1f3c3ea8ad1050a2d545218581096a232a5aac55d177d0a165c587db0f9a2e742e487df15a207ac2de87e504da09bc39e87cf0faa147c14286f10b4a23f42c0858317922e7a568c34115a1167e3e68b9d0b7a1f9443d8b8b0fb617243ef857916aa1f7424787950b3e07ac19e8ba5085e1b1c31c813d14b21d5a5d2c7cd050621ea2cfc1eb04da09bc39e87cf0faa167c2d18bb10dde1bec37886f30c7223f433e8ba50072276a5d2c33d0c022f3c31d844916ae12d42518b1903112d561618b9d0b7a1f943e6887b04da09a45c585c90fbe1f6c3eb873d0f9e1f5423384e90aba0b045d2840b16fe0e6c3ec85550eae08a451d81510f2a05840338bcb088e0a840348a5d08d612d436b88fd16a92e962ae84e9067a09b4137873d0f9e1f5414285a50b02160c5688bcb11b52b4608481ef15a210ba142c7310e5e1b0c34c842f050a147a43dcb9d0b7a2e2c3e685c90af21f943ef87db0e7a1f3c3ea8ba50f2a123c24c87dd05821f4c274855d088e0cf443d81ef03c22f2c5e687310e5e1b0c347869908d614640a884b5178e297414d82a1084e1f641e28bd586ca0e0a5e6c4e914d216ac2c08a5c97970cf422384bf053e24ec47f845c90f71f4c19e84e90a3e1bbc37d86f1118e19b44458a690b560a242a2840b08462dfc43d4ba58f9a2e742e487df03d616f45c585790fca1f6c39e87cf0faa2f345d284e909da13943ee848d0fa60cf45ea82890cce19a4335867d0d321b0c2908431085e12fc1d9841117962f3a5eacb8b0fb62eb43e64bd38b06236a5e8c683011a24325e7ca5d14360a7c1644ba583d61f943ed85ab179e1f4c5d88ba50df52f3e20881eb0e7a1f54161848d0fba15742238aa70a3e1bbc37d889f0cda18240848288954f07ac1a08425154e18225e6c1eb0e662e963368ba497971a2401c8677057a257a5e4c4bf11b52f1e39587310e5e23f4340869908c20b4428f812d02f300c40ec8178978b113c2ab4bc387d60e125e0c5830b492efe30485830db21cb42d24a438682290a5dec54908c5) (ReplayFast.packedGroup 6 0x85c0a289f3111e0164003845303a6019a532c003125210042cc89c389b6134c00347038362136438148df800624a410b89c31926237c00349c3831e000c61f89c3070603643ae49c3831e085c00182b5062e29944e149a38fee1d643f587fb0f2e12f44d18a5899270aac1ff838299230abc0508386991f009c1494c8d8b7a322e2ca831b0b2d32263fe85c50fe5017607280e900ee0172494c0bd101624a2643cbf5043923fe04e8b7d11fe0872642c09d06ed320e04d8b4883db024452941df83da077c52e45118b0610342d28511084d32062b48af397fa1c22488c56912222962151c03b0ad21c4c384863911fa29640b7895508ca2c640ef82a30bbe2bca4c1c6cd118a260a63fc4e9151131f61fd859698f714dc189853098f3064c3ae4c7785422fe2486c90d0e2531d605e80e698e7015c0da4c71918a1582637c5a9038a16925fec88b11462ff2620c88b12052d9e0c681aa93e302f411f4623895208f209dc4cf0b2904be09d812f0bc5042e311810a8a4f0fd41d488168867085c228814513e110a61c28c41187d087e2b9848710d2111c24a87ad09260b04417813d0ede2d5442b88d706ca22c410f82210ff6149c214889108c20a6c1c18433076e16dc5424429866a102c1b286c118de02341c283c5086621840838428843f1fec2b984950f5a121c24982c1105e088410f876f16aa215c4588365007604f443484470aae2d9c63789c1112205cc5dc846103b212cc14d8535070e0e0c25583b708aa2c8c00183ff01452d9e4588365011a02545b389250f1e0c541db83f516462a1425585b698df1cbc3268615081600ec60680a7043a21841418419129221da636c07b02f931ae4178b550edd31a626c84d11645303e05e80e889f3064426884f909612e3e05e83c295bf12cc26b845f02821f2a1b1cadf06c528ee1928a3a964f00b45934b0f95de2c3a146c28d171d2c860018b2090270ac44094a6d851a29b2467c48f119d234e1b288d286c70ca41b1465d95c2197228ac3250a292d866078b60964f2c1c59346b586521ad2587c329161d2e3e1948b4c961b0cac5864b2182422e3a409c02110252a6e29f8b20866f0ca419b4a4386562a6a393c32514851106220872694bb0ca452e480f8746203a536c32914d9319e2a88b8c8bb70a2c2ed4a39800628e25a7c781169d233e11588ce97bb13645ee464983f61922602c22b1809251e115894698b3095c512460b8b06182a50dc02f1435295658e8a5497c312245f04b1d89a62c7249bc44f126d28fe3de8a3e8fa31f5c3e84a23908a288a382c3190e091f8608b87e0966721340028c5882cf0d7c1b085e91665048e0918166966719e434682bb166531960f5816c98c7172447d4c618322090a62fca510b2d30be0ec8c2e98bb0f941f8800698b70a8c0a1846098b3213400386b68a2b145c28a4c57845626ea62ac6670511314e1b28854833b134c2cd401980a2009c00c819d034a08fc043832101aa0302628c0a10dc12f3e04e82a106f119260a3864894db10345a6467d867a15ec25e858f0f9e1c7c3908723082219f434c86c30a3210c427284ed020a2f3a33bc2c307420d9433b8a6d070519de1d0867697ef0f144c448ff82662fda294c4c1132205fe47f893a809714a4025817e82c3084c0b0827904512e361c18b8d0709313e201859a932305044c84c4d91720d941d0848f05822db65bf8a8505de0edc4e68b6d0705264e04b899294e7111c53948cf919e15e2625c3a10ec931262bd85a4988f22842344c4584f616da621c27b12591b5636a851898830ffc1f68004987f0e1c1c283150569080e0bd8529040530f60fd8041028e060a345c2150d1530ee0a886b0917f0afc34e88bf073530e62ae826d09e6169a28ec4b30a390d6e189835a986f15ec25e8bb2986b23fc22f4c33878a165a618c8610b922172617c031030530b643785bd10e130ae42b85c910a530a63e485bd0f95309e3f881e70f7d30963fa81e70f85308e10a86de98431fdc2e487fa983f1ff42e187f6983b173c3fb4c1b857e0b6260cc5bd0ae9305e28085b6982b12f44aa4c13882216a2608c55d0e15303e147828b06f51456521851509453036083898491a70e744694c0796b61d9c4278b550f4914a60bd807d02fd11e6060824283032ed40b1848f08f23034603852903010c760e4831c9813098c5ba4947891e15e44678bb502c630240c089470a52058c1428c0d8aa6113c11485b10a11233e0b18395119d302e150851f0de2222c47e898e9813123c2bc8395180f058c2478a0d119e12042a9845104522c040eb804100cd28ce3c18a32980b123c2bc4c0386ca0e741f98b709803211426a84cf14452ffe2488bda96430d742a28b210785074e0e781d302552ff64e8858e97f704f4106808f04392fe61bc854908b92fde22d8b2906be0de25fac5410a962fae5f5856697e70f2c206842a97e30f142184b5188922d425f7c09513152fb6206842694430e0c1c286718536023451084608bb7176c33882a897d7240422f496f92de15925f4c46108be0c241544629822e15a43f041bd8c52179a0dcc1bd037211aa48ac5bf12292f9e09985e297cb04f42324be3880613542cc4be189f2113c34e4bdf89f2113c23f4bdd83fa25ca5edc2bf090501b6036806f0a412f6620c85c70b692f5e0ec818097a7)) (q (ReplayFast.packedGroup 6 0x63c61f81cb0356048408d89f30f5a074c439831d10ae085c3f4890908fe1234635420598fe2ee20e5c003125230fc03e89c3096606a465481d910de063c10b813d039605b42e881510d9a04ac379845110d21fa44608876839704f431888fd1772117c4348445194101f60c78c3f036201f4437820510d2072c46f897b84d228aa478c89f118e1cf456482b9143d237e0018929031e30fc0d9812112f604b40d881d90ff61fa443b84e9088e237c33186c90dde118428f829b11e125ee258800691e30cd419083f9192a218246fcc3f031e06cc0d88003125205143d682170fd221dc2ae84e903a621cc40c874d0242227c46386b114d216ac0ab8581081608f44a084b1033e01a4042800705fe297443083a507f210f20e5c1cb10231fa42854205987e063c0d9807d03a621cc090811b040a18ae24688f0840b01f461f818f036605143d6831d18d6215a089c1cb0a1101f60c78c3f036206cc0a2812103a60c740018929042e08f40e4820500fa021431581130ff21e5c3f885950b3216f420182b7000e12c428586930e931d645aa87ea8c57063c61f81b10366051410b823d03920814042807d0242074c18e8003125221b442987a90b2a16642de8403056e001c258850b0d261dac5aa882a8227063c61f81b1042e08f40cf831d00062b040c78c3f036206cc0a28217047a0724102808500fa09a40ec8121023604b418e80031252044c1e283fb08060adc003849f096213842ca85b10bae142c2ab835d0d2618ac3d788590ee219c65aa88308c5718ac3a9879d0f461e9419e809d181518ae31586710eca1d7c5d882a1174a1bc2349c3a7146919c65d186630cca199c33488c71102222c31986990b562fec0b98b2f160e146c206802b097e321440288888c57213c603876709022d542468826896f199c3798ab905110c264e18c6883a7000c49484b703a6270c634886e83a712dc0c78c3f0362074c0fb886e83a7063c61f81b103660514090812d063a000c4948217022608f40e98269033e072441f87491022214c10280850fd221c42ac85630e0e1c4c38488c70ca223f43388007093e12c427085a70a8e150c2c1821d08be118404f80930612222225bc18f0fd212da2e8c16d08be0544222812a896f000c494818f187e044c59284b713e606c40d584b3138604b43a6884710ee1eb42ac868503d61c1c38987090e1e231c336863911fa1a640b9816d0ba225545f285210a36150c46f806f09da2b2c54c44b7964a0c740018929031e30fc0ec8ca503520514090812d0a1e085c25b885910ae156434287070e261c24387823d118e19b432888fd0d3209a40cf81c9051208140428671000e12c427085a71572151c427821d07f625ea25bc31d000624a40c78c3f03b232940d48145024204b42878217022612dc43b823d033e072410280690c56001c25884e10ad21d3c40e850f0abe1c4c384870f0ca223f434c851b0a3e12fc34983c512ca1dc2349c19d01d6175c046841f043a152c1068461054e0a842ef8693068518ae0018403158112de0ec8ca5028a046c2af82170c5609a425b462b94ea0764652812d164a1a14389863902e600ac3878699160e05b438488fd0ca219b438388c70ab206a40a281210a1e044c47a894d01ea27b427084ed09d22cf440c815b0c4e18ac56d805f0b0603ba59ecc3f031e000c4948217047a07241028085096219c400349ed8d0a1c3c34c8b070e1223f455e8707118e156428d89ed0b4e2ae425f85430b06118414582a10bba2cf253ac31d000624a40c78c3f03b232940d48145024204b4287821702261e7c3cc87390f5a1e8c3d785590ac608f438387130e121c3c134819f0392231c32888fd0d32081455e80850ce2001c25884e10a36169c25f85470b0629d410e4ca5800624a40c78c3f042e06cc25989c3194a21da654c8170f5932962ac85630e1e1a6428d84e910d21144650c16502552c9628780031252063c61f8199042e08bc3fd87fd047a09a440b8797138606c40ec819f0392081404285590fce1fb43fd80c5027a158c38387130e121c3c463865111fa1a6455e8671000e32842298b249943146c2d384bf0b06179432b82668ce3100c190867101d5237e2d481eb0512167c0b9852100e603bc1638301084a2c9a18ec217063a114445e443382be10ca40bc6cb13e50c7618e8a2a8ba306c40d584b3025a117a1bfc87304ae1fe218ecc3f14ca0c740018929031e237c1bf81b103561c0c259812d19410dfe18e8ca5031e30fc53288df042e067c0e481d300ce02142ec85d107ea205c075837f0aae04840d984b31952328218ecc3f0639329661f8ca5063b0c744f94ca591aa3294654c13d1939329e09e87a8994b23540e988df194a329c64f886e994f237c0018929031e30fc0e98ca7096606c40e48067010a06cc09084bd10d22574223870911fa118414d87e90a1612c400383ff0641329e43684bd10e5329646a8ca184d209ec650897f194a26cc4344ca592fe32944d98864994b3054651c2570fe9305660a89de994321d4433886d182a21ca64fc2570fed30562bd8a690e5623f460a4c9d8f5a326e12b879699330fd421e4c378f521ebc61b87a683a7085c0c7823d187e000c49481f703a61c0a64bc7a503d6217246fc3650742237a64ac289020e247a61fc0531281074e0c780031252) (ReplayFast.packedGroup 6 0x18e434c8a3307f610f41d18823007605c408a81770b4e146c28f85ab0b02160c18282e882ef064c3a1832309d213b40de815a81930324578412b80c621140c985690e2619b441c81eb06620ccc3b18ba304d216ec0318845032620e43b181070a1e0bcc17a82eb0bae095451988d5162220d2031c063025620e42e5817682571fbc3b1832f06622dfc41a841f00c61b64426809d0a5a064c28782f3066607ac5c885d510460e9c542855106ba26540e986110c2a20f4445869909d204ac57c46d98b7a05da2c8c10703d600ec36c82da8a5f167c58c815a8a5b0bac17982f5146609543f742b3854212f41ba89450b1d018e3f783310666018c426893f0d4d018e0c9806309d207ac12b8849056622d428d42b380c6095c42486f111fa16542598bb884b72e0428f406384ae20f42af884904b609a4135826d04de1f84109819303d61ffc3a1832305e6018c17a82eb04a6095411f823d0b2a165c3de8a330162241438684b308020e3441a8839056618bc319860b0de629ba159c19303d60bac4ed859f006205444018a0d091a0aca12dc849107a0bcc17a82eb04b620e412a838d1465096e424819303d60bcc17a82eb0666095451988d50b2a20d4259813d04b618cc3668aaf13361234411425b832607ac333859083271fbc296819310820cb41998883092a14cc29781fd0b921ef412d884891071e8412b88490ec621042968333065a064c2e4852f0926208c17982f505d62d5441a8255146610042cd452d82ee2114296819310820cb419985330a5e16fc2e68839109a1fbc0ec88830fae09ac3b1868511362e8a441c8450a5a064c420832d066614cc29785bf0b9a20e442687ef03b21d8c08386850e2619b431c828904d2220c1098333065a064c420853303b207f411682290f4205442cf48c987f6166a296c84502ea1fbc29688828d4f091c3eb452d9092064c296812d0b321d8c1e282f305ea0bac4b2883508020954519452d85ea0bcc17582470fa2064c179806305ea0bac12a8a330d4e064c420852d0b29220e3f782530f79205e1978331073a22c23aec09d0ec51a9e0d681b500ae1c322c8cba30ec514a60a38c728a2b051c00e81b48a17018c353870d028a06b21c7c1391365076e47e89ce83af0f4c44189ce83270bcc17a817714aa094c3f7417f92aa23f4384895c82f724fc4264177909205d612b87ee82bf08ac0bd415d8a36145428c412b878a1004642883481b7057c40b812b0fde143c0ae80db0ff905763f387ed0e7e044c3d987f5071a1fcc274822b040a1a2c03482691322204429486c903b6231c1c7412b902e057c0258174824b0fbc5c7404b8b3a0e3410b850f009616641e28401080604940bb8453032612c40eb823c824b20e441a822b13761d8c4118107013a2332025c38d0966049441e8839009610042c88835045615d424c8823139e0cf40bf404b8b2e143c17582f50a160cbc19882170006057426f818f02561544115839b137615ac025450b828a137a1c6c5cb18f9075e0eb850a824b044c2598125045626ec1c64125824a05dc10b84531179049608982171916100c2e5859909660c7c18b875d0aae04940908129047a23241c1856f0ad62c82464c38d0006126405280eb0222067c636475d845626ec1b2838d871a13a43ae81e7184e1ee44e786cd0de629e43e0475d8a361bc447e88110f7e273c3dc438d8f863094428885b105205044cd833d12710d660f3881082ef044c10b8003000e02f41f7824300ba04a445b80a482eb205c46f81131191036e46f82170b7a32342ca859707f60fbc00384530326188c252875d0aae24c42da80d501b60e342b98577093205d40bb835891bf0ccc198884d0b7a16d21acc359010d23260ae8217045608a413d88c184a61f2a408c4c11021205e0af88691092044c3e4821704560574114827b0ff6079c260887709d220465448990871f0ce45e6415f845611440af848f0902085c2bc838f0aad08160b0806683a7123434e4113822606a60c78c3f035208144bd81d2893b0a0c054430998fe2552102c1f709b206c20e9cc3f031e205c3f4807d040a04b40d5813d03a5081612b87f5182a1fda0e9c1d903ee30da0d4c0031252063c61f80071456114c0d481b1096207dc0e48113102106a661f881703a61e5c09e820503a628ac134807d031e044c0d487f4840b074c0018929000e13443fb41d384ae01f20d4c7e91829044e18481f700fa327c03e818f042e11440b2812b061206a410281f703b204b43f481d302262b1a102c49d031e0c2410b845102ca04ac0d48204893b0c240fb821708a20594219849d09020e5e1cb85568613085c0c787e9086601f418e8003125230fc0d8870311820c2424e890916950c26219845102ca0c2464d48c1800624a40c7821708a205942198c3f0e0606c43f482bf121212123a4cabd0bc91c9639585a68ba302741e9858f0e4a1c7c328869f12050c2631582570e921fc2102c31d031e30fc03e81b103ee063c3f4812d024206c464f81d9028a16240e981131696123412b87f10fd60a844d141d38fd212f450b84b104d213844ef851b0af61bc446488fd1401072e1e2888280fb30fc0c78003125201f418481f7036101f6001892900fa270c0c78c3f039627cc3d6886f09661fec0f581d310d21fa4102887683a7000c494807d1386)))) (q (q (ReplayFast.packedGroup 6 0x156418784630c6e217c1fd84f88c6f02b4315c3a507420e9c4278b55104d118e5678872861f15742ac830f08c621cc43485ff10de07ac12a878f07ea0fe41f488571646113c315433380760cca315c09d0a8204f45aa8a13105e18160a8862a8bff173c10f446387e60fec2ae855908c613e612a878c88c7172c2b9846304aa27d43bf4463807613e44a7846303d616865aa885289f309543c444638a7a118c0b9863111fa259c2ca446382d2095438e430f815a15742ac885b10be21844a7830f04aa1e1c2008b55109d0cce29f809d16be3212191c2550f0d0c3e0b480ad192e156442f855d10b616744138b5b091a04f41878a0915090c3e2a0855106ca12044278151013a284a17ac2fb07d614b216fc02516d503ce4e68850815b04f42ae855901e6023404e8095048e1f8412b8253015a0ccc0c5850b05f6075416f84010f121e2c172c3a1129d0b7e61587bf163a16520eac8690f9221bc05dc44f09f102b608380bb015a03cc04a809d011a075416f83c5170e03cc0478095013a023408380bb015a156429e89db0b3e00ac01a82570bfe0b945d186650cd623f43618461157a10c421583010bb6054c52e42e58b4210ac35e86c111fa1a641918b070ce62a6216fcb870a1e107c2ae85590b3a276c2cf803102a20b7c42a82e18bae064a16fc9cd10a220943c2848d074e0afc24082d9061e15440108a8507360efc07441d581e6027408380bb015a18c431b863312d61b0c3338afb05121684215842f06820bd208cc2e903a903ce08380f2817715040198099015e22b410e40ad83d207ac0ee81e3020e14f408c825704aa091c14080bb082202b4182830101e6027404784630da61b4436182e0831721543c6840110e503ce2a08a9e815b041c0f181dd03d607a408c825704aa091c14080bb0822150454f855905be023404e808f06660f1421886c70bea2c2402f86010c7e062c0b580ac81770b9417182df0aba150418186bb0d8e231c32885f50b56087458484f5011e1b9c376861b0bd602ec079430388560c0c217411983d207ac0ee81e3020e150412b8255048e0a0454f85590aba14f42a0808d013a023c19983c50a16127c2ff860508561aec36388c70bea16ac58480ad09ea05ac37486e70bc618ec08c4605881a104452e8b4f0e9a10043a245ff902a1dec40288190742249a285c52d080e142c42a452d90ae1e3c1ff83ed1645142e2038c2b0f7e23ec429440788020fac1fe8a3286670cc41978597139a30aa198c8730f8e2ac4436432f939a215a170cafb0bea2c2430285ff00be180435786910c7e02b401d816b03160d14218842f081a0f8a0c5c53d0a820b8417285df0233062c08c43238a7a2fa217ac303020e2c2447e853d153219cc056803b05521182179c04b12821b840a388a485d717d4336822904d202b4144803117ad0ba62288551057e0e7c4588a85076e319a0c9c25704aa21cc46a878c82f7219c115849911ae20a45e7885082eb123c24585d680c7219c24a88648097012c03188450d4e15741744063809605ec29687d68097018c422804b0ad10196115857880c70cbc1988b7f106a1a9c0ba884900c60ccc03288cf045620f44dd882303262e6441c4193832613a4259833d03b714640ed86f080cb018c11583230d4e064c3f782e909d2064c0ba88490b9620e403189bb10460cf43b181070d4e019417581d90a3e1be43618bf10b3101960c9833d020e018c03282f50f7a079c12d826904d61a2c3eb8195042608f2175c331065e05d442485cb16fe05d4424806305e60bac12387d70b32142c294840684b7096c144432382ea1654424404b864621141748323108a018c115804a8db3172c2bb404b8646211435381930fde13a40ba88490e1e1a6438886c30ec6012c2e58839020e1b642bc8743074e208a3a1c1751092064c19e851902ef05dc218470d878a166236cc1070d4e064c03187ff0e861264411833d05b6147c28c81ef03c212d41c8c4bf14b9012e19188450db21f5c3f7821303261a9c233817510921c244458063065e0bd419885770aea1264411839116fe243c2ab8835107211544c9804b0f051b663f78323108a1a9c38388c703262b5417446a782ea237c4244323832605d442487ef064609543c182470fae23542af850f06620ccc49f88170bad0c8e41a87ef0e2617d41918763013a1272191c8350e1223f444587130ca2064c3ff874306461d7435383790a9a15241af8361043a2df422e813316e51a9e41a875d032614b43eb8707113e1ffc191833106660a8415282a710461a9c10c845902661c3437e86d9107a24fc42685810b062d3439e46d980c60ccc36c470d9046227c03181930ffe1d0c191833302ce20f436cc16317fd1a9e41a82a7054a064c38488fd11161c4c3288707118e1ffc3a1832306620ccc10e8abd0a8e200449f8689109a2b8c2d4452d848e1fba21ec4bd04750cb645089ce83af12f40eb42e985d220f2031c0630f410ba603187a102c6123c50641bd838205b20bdc331066615640bd406382ea018a0bbc3c513b1018e03187ee82e31954133412b827a321a031c849025605c43b1828300c621144b88817013a20d20b8c8490256107c0318845032607ac3ff832305e60bd4196833105d60ccc353893f109a15643b1856911e61c1c389870f01ea03dc08180ff118e) (q (ReplayFast.packedGroup 6 0xfbc511428580c6156442f82850ff2167428786770bae30ca142c55900c61574433885518a60a141ce83f303021a42170c29b13c50af612987c6850b1564031828515861f82142c55900c61fe42ae858910aa314c43382130aae113c142825304aa142c19842858ab2018c3fc859d0a1e0b820c0c383004a0e120bdc3eb07fa288a08cc89108b9018e2ae81810f3221a42ae818102320e9c41483a510b60e84428880d107602b43d385590a7e14f4142856b00c605ec19e86a10d3e0a8433f88910d7e0b2422e82bd096612fc25a86750e86166a142c04b0aba060408c83a510b60e8442880ad0f4e08ac2ac87f5048e094c33b87e10f860f5410987890352250461e8b00830304641d282eb04560a1408c85590b3a2ed40c087e1048e1754287825118410bae14280ad19390a1608c85590b120c3c115848f0aea0a1461081810d4d0a1608c830f0456123c1d085590a7e1504175809d074e233c27081810fc2091c3f987eb05420cf45e786a50d42194433f8699043a0b4428f812d185d06060b1822b119e123c0b0818105090bae247822b02c620cc3a288050fe2213c1d388cf020e2094270833d05d61b1c37d82db0a3e1464206841103c207bc25f84b511b50bae17582470c6d0c3e05687a5015a04641d383a10f461e5c0568677078a18fa08cc0ad0aba04643d3822b061e1b6443487998aba328a21acca310d10c3e2ae811910b60c3c428809d015a1e9c115853f137620a45e786a50bea26543fa4119823202b421a46358a82027431a853f19091df629f853d0f461e743d6877d065f2f3c1508906823302b408c832f061e30143d18797102e1ffc1fd8798902f02b46028c9c8fff1e7429f853d0b962f3c15086a11122297c22e4119815a0c3c60287a30f4a04641e287970cef14fc64286a509f317d44cb4119815a301418787a30a1e14fc29e84f9023212345e782a10d42224422e877d0c7e1eb227cc0ad180a0c3c3d1850f0b3a15cc2bc87970baa091c3ca84f90c7f1e7429f853d179e0a84350889113b2117227cc213057e19dc2a8844f0736088c11088d9090609140e88508861f0c3c056855d0ab213e43d3806300c913e6056830f086b30143d4894f19390c3e27c855d015a0d942ce830f058618fc3d382c104562dfc46b83b7086a2a1231fc4f9015a301431f83f50f2e1e6612a87728c7f30142ce855d015a0c3c27c83c506ca02b42ae879f0f321ce43d2867d0f5a10041f583fd0ee61aac22785570426093c3ca44f98aba02b427c863f0f4e1fd411588d70b96095c434463f89f216742ae80ad061e0b0c31f87ff091e327231fc3650706172c31f47ff8ae601942e58c9c8f7b095c3d644f98b3a1574056830f058613e43d3822b189913e62ae80ad139a0d941c180250b3a0c3c161850f056a0bbc5428b6b062e13e4239855689f316742b985990ba90c3e3de811909f222e4032830f0f391ef63d3882904562a9a27cc119117201943d0879c8233123c246879c815b156408c80ad0ff10b9629e854107061ef41c2411989f202b408c82e50aba1fd43fb813d0fae31643f7c26304c21de43d983ed07fe02ec52747d787420d9429e8541139a0e0c3dec08d0536224a3d0c2e90cef0afc53e42e589f204640e5c53d0a7604f438684bd011a117c0e589cc823313e4056855d0fea04643fd82e50fed046605684f90cee16742ae87f50a1e046416187fb0fe60d941d087838b961be61f9863f070519de2ce80ad09f215743fa850f02320cf420f85410ff604f433b84010ef202540808a9e8cef150433b8bd1139904663f581191756107c2e586f882331fac24687eb06ca0e8408c47638426155a3aec2610f6505be0a8864d138205ba3a1c66f078a2fb2386c53d0a8204f425e889504391be6197886089f313e4056855d0a7e14f42a087f50fe2027409e8b55043a1fac327864d065e1a8c44887f313a6117c3fd84b30e1a3212374c369171d1b9e2a088af043918ee09e853f0a8202745aa821d105e209c32786a313a518d6454821c8b43168441544f9815a15643fc44ab8a7a130454740ad84ae02b2197c48d074a15e4187c22300960e9415f895b091a120c24084ab08a20a6400282ad068e0b4a056c0ad0aba156429e8541061e13e4439886110d2118c2ff886f03d604f4197821d0c6a193441789c111220afc24689db17921182197c08d013a0cba315c4e1172513e618784f90aba18ac31d80ad10b6172c29e8541027a0874326889114be117a31dc08d013a03ca315c0ad02d2150431d862b129e2f54373884f192e0274603813d16aa0874413864d091a0b644e089988dcf18ec056862b17aa172c52386e68c6b150410e8635170d1b9e2e5853d0a8204f43738825013a095410e877f0c9a224422f84b311911b9e5aa8255071a1e1231dc0ad0c560a6c29e85410c76027409e88928d4f091c3f0463b929e0a6c056853d0c76172c523863f10a620940f5803b027a276c4d084608c7f300c18b859a8c77213c1b289cd004a18fc37b44f9861e02b42ae855910be219c27c863b10aa314c4698383004a1a46370863f842a27a231dc04b09f215642ae8867015a217c1878255048e094c3c687e10f8e24d403e8b5510fa20b44a082bf06a6014c37080eb0086009416a463784261f8227cc559015a217c1ce83a310aa2d54416430f815a) (ReplayFast.packedGroup 6 0x31f41f780050ded126e42783fb0f0911de0e5859704aa05dc10f857508ee126441383fb0efd11de0e5821f0aea018c129817704aa165c31d85230aee11dc1d3849a88ef087c0e5855f08ee15d231dc86307f61e42202cb970dfe235443043338b2e134c1f78a2e82ef087c0e5857702ee157c12387e104f62b420bbc21f039615d431d8499113a101420f80630a7e21ac4388831067a19d442c833302ee21da31dc405083e087c0e585750ce21d7424d859104ae094c29188570c761eb2291c50f0b2a165c29184cf14aa0edc2da475d843e072c4d84671843e072c2bb80630f5e235c1d3867110b11c361f784d30d55101610f81cb0aee15d4246855f091e11dc2024591843e072c46b4477848e1f84109827b045211dc2db440580c61ebc4188b5507422162199c0630a7e14ec42c8c570eba20c20e5c4050b12072c10f80630a7e14ec3868591183e322419987f1013a0f4c4e982610e860c4434f87b302261c7c36f858f1006051c2d9c6cb09662292199c53b154e0ccc16087eb067a0e841b28b7f081616cc34584bd0dbe1f3c1e28180913702340544883811a0a6c441470d80c616443fe4675954e31322c8c257080b018c202889b0396087c2c88ba90b7a1fec1298c29137620bc3a183110cea09ec5bd8803142e15ac0a381fb114a1c3426e4675862209ec5bd8c3d1005164603187d718ae21dc4188a51020e16420bbc107179e1a8434f88910d7e05dc4e74591813a14fc58186a5179d10160e5821f00c610142de87fb00c6087c0e584050b7a2ea4199886907420d9455382c116fe16cc34586f50302102c4178c2d0fae0dac08382db0d8e1af42fa88fd0152264404a8c290a5a285c1884405954e1f5c20f8c4c86670e8460241cb80c616444508591080a072c12b83d30fd60ccc3cb4591880a087c03187d70cea16f42e187fb0f5a20bc6168591081620341d088b911620b0423a893f062119d603187d7080a1ebc43b867510621724528889b007630b4083825503d60cf43c8840110f721ec2cc86f3146d101603184050fae228612b8c888faf1f5c4d688768faf16f42e28860880b018c29f853b039602743eb83d313a61a7c12b871f080a307a3ebc1cb043e19d42de87d70ff61234188891d042609ec3f48935024608a23ebc21f137119d604e80630a821ebc43b85c914a230b40f582530f9619d41348ba30cca04f4440821c8397018c3eb8257183e1fc40e587968faf018c44d88a10b7a1fec3d68255027a247418887d704f6285c29648a180c61ebc43b8a51027a09543c884010fad226e42c85bd10ad2256327896b132d224e1fe8a4e91070f141c5487d800a2c02426c13d170d21260a0813d0f25211651482da840b10042cc81810706136c15a404b80960812089c04b022506a602581a88853012c21448418096299241ec04b13851c0e02587029077012c62e407d809601f218ec04b063920e6025896083f3012c0fc400580960012365c04b0d95001e0258006833f012c0cf48358096280a414c04b126107de02581f69047012c48c480380962502033c04b00cd1e66025887c843f08ac10f475d87a60aca386c53f0a7a12cc18d87ff065e215a1ddc045055a306a15bc4d31665030e07180eb0776030a10fc2b70622087c204c91d0eba1fea188c55f0fc23164566421f80960adc3a180630d22084c13d87e9022608fc4a080bd1602014431f821f01b20c5418d831100321024452421f80960adc3a1811300c6084c348827b047e02f431f8b011282014449a87e90a7e150440185b71046087c3cb87fb0fe20274386813d043a193c35189d310521fca386c4d90e1a1fda10fc04b1046014412b87ad0f32087c414c87d069a03ac0128320843f095c42b87ad142e18ec1d38a47043e141a411c0a113991e66634886f03d61e62401c04b00c61a443a189410ade15b42e287ff100620343cb88178c761fc2406c2570f5a215c5aa882e9007010c156834b05b91ffe05082b107151e6629e854109660c5c09e845f0da6194431c821d13b6023401888028e8730243c786fb84ae1de2348c9df10ed18de0258a190c6d0ade03182b70829142e2cb8c8b0b2a0e341f38a3309a61dd220ac55f0ffa294464685970b2a105452784d309521ecc3f4824d0fc1105645983ef04f61de412787e0856f16242af806304a6091c3f082b718521f2c2cb8c8b0b2a09ec3f488b3095228fa15bc04b00c6157c12387e104aa094c49a867504f61ebc3c8806700a61a4442c850b0b2e166420a87430ade15b426d80e716aa0adc041807b0df5142e04e80630f2214fc2a083c50a160fbc6428b330d4a252c328897c8e871e442cb84150ade15b407380e916aa020c03d80250df70b74418469180961e4408984010b32105426984db01d22ccc33bc0a105ed19d62af82470fc2084c51585890abe094c12a82470fc208fc11e84151432142c31f8c29123616dc3e5463f8096285c31bc0051601142e64684030f2110562c485970b3216f461484d309b61e4405e8b328663100420381910ee90c3e14d838a85d7051c0be801b050b005c1c540ad95fa1a92031c55900c60dfc03185590ff21a9c2ac80630ff202b412982550f8e1e341fd859909a6136c51184150dd102b603185590aba219c05687ab02c61fe412982550f8e1e34142886d09162f7c26b8be30b32))) (q (q (ReplayFast.packedGroup 6 0x2bb4046821b0f4e21bc3c587c50fbe1004493859907262e3c58e47a78ad21c4436187a70bb21f8c417827b10891e9e2b4870911fa14f4230829b13c627843bf83c50bdd1e56083825506ca064c1cf8795057e12444b88937011a0e143cec36b080e14b23cac24704a609541b2855b0efb21a43c487c30fba09ec420875d942e11543b146e782ee1fe412b81770ff20dac0ba8c5310e6095412982470f1a062c3e387e10b32136c2698a2308362e3a31fc0bd0c7d19d62b488e9179d05d603187fd10c6041c0ba8859013a064c031817710ea25fc0b1853f0a82094c3e585690e261c2412386510bea222c3f2821d13aa2f3c401812d006220c40fd849102f905d603187fd04ae05d2170c365073e324a0bac06310ee018c431817710ea1ff4083897f032614f417088310ad21c2438888fd0d8605d42cb8595078a2b7c4c0887082eb018c0bb887512fe058c29e85d702ea2b7c5ef859907fa0fac59943f187e20e7441d8005052a22c22c8c005000e1bda291c345084d11de0038292861f0d943b142e9800e001436d42e186ca0ba41cf82bf0aae2a1410a83eb03021ada166c2af0525087e37081cb87fe1ffa0c9c1cb0f2e095c0e58193043e1e5c3d685c105c224b20e5c4770326087c0e582cd0a461fc2166c4190ab61fd41ce88b105720afc3f5803b12da15a404680950e221de434083f5061e0b32172c5c10a4d072e23b852304ae072c23b855b0326087c172859110d221bc2d6c4fd17b116462ad84190b6a149c42884fd10a5149e1f9859685cb17042e3886e8397095c23b85690e2618e40f58193043e072c29385c1125a0b9409e89108a4f2a8441741cb88ee15a4387869904aa07ac2ad8193043e16442e08419125a16d413484e111e6072c28f80f510a21e2419a85268397170449683a30832107c15f88b104fe1e1424d81ca8b23164442b447782ee1fe415181770ff2064c10f85c102ee095463e878c862303fc054419383260c442d6884f013a11dc3d245ad8622064c2d687f10a461e5a2d6c3110326041c2d68b110f4516b618881930b5a095c29188568b5b0c440c985ad0ab6148c42845ad848e087c188819302ee08b429187d90ad2084c13d8713122a08a431c8853065f05442d64311832605dc2a087ab0ff2217c42a809d027a2a5a0c9c193193a064c10f853d0622156c19787fb0fea04f423b8569011a1c2447e846108be094414d84bd0f9a1fdc13d87ef09fa16ec1c9838a865f0c440c9832f0ce3095c430432f820e19c412b832f105d19c610f859186d630243a18257048e24743f18477073e0c7413d8a17011a1bd429682af07150dfe05083888623064c0bb837e8547095c4394225842a1b820c9c21f02ee08940c987970f561e943ce855b0f4e0d9415187a9122a0b8613d8b368547041c0bb87ab0ad21c4436185ef05b60f1420582550ee6094c12385990f261e5426d84d3171e1aaa0c9c225043e064c151855b0fea216c17082550b7e23543c442a386d605dc2c887f88327089410f819305461fcc413813d04aa1e1c18885bf11a90c4664b89108547087c112819300c60c443f582a315d61fdc27e85b50836165431ac7f7099e2c7a151c13d0e7e1f9c23b8095011e1de44d582a28623041c17085bf09fa16d420585690e221b0c619842a85cb09ec12387d285c314f42b487130e1217d447e82e5181a023404a8311194e1e2c1708460862315a4389863904362e1a172c5690e1223f429e8255027a11dc230877f011a0b820c9c58906d605dc3fc885f105a09540c581930076041c0f5833d10f508960bb82250f2e1eac3d28107073e18d2112c365073e0c442ad8225027a0b9423b8401012a1e22112c311043e0e7c1b282bf1162106c1128671027a0b942008322844b04f417283fd149e140c2278485044a155a338c1070c6b0d9429e89710ad2023404a8709124e0e1c47e871d14ed0c460bb87f9073e0c422c8c58902ee09543c6818b04a6091c2cc87c70fc2136c269821304f611064f88a22862304f4188419390da16fc0c943118b120dac0bb825504a6062c2cc87c705ca136c26983671445087e03187af0882018c10f8311106200ec34888d3011a04f4373431180c60c44220c85900c605dc29188748623018c348836507460fcc188421f80c605dc43a87fd10c6041c10f844100c605dc43a839f10b2148e04e84778a8204f430c421f80c61ff4431810702ee21d410f844190620cbe2b4803b174e1c4a10fc0630ffa218c083817710ea087c031817710ea25fc15f836511622a141db8311827a0b9210fcb1110b1074641a85b70a02019a0e5c799088105de10f81cb02ee074448787f283af2d5442b41d1865e05dc10f81cb08ee148c0e888d70a7622743fb87fb0fe2075c3fa41d180c6087c0e581770ffa0c44109827b0fd208a42db81d10245148e0bb821f039615dc1d387ea88ef018c0bb8414865f087c0e58575091a121c24781770b220cbc3be841f102d0cbe2c88477043e072c2ba85950966148c247853f0a7a0cbc3d1452388ee16440bb8b550fe111de10f81cb0aea12340bb87ea880b2f3c427417782ee087c0e585770abe095c2318063043e072c0bb825704a609542af82470fc210142bb853f0b2a322c2cb84b3078a11dc24d8c850c6a1a844488523176a0e944e7885a8a47212438e811309a6) (ReplayFast.packedGroup 6 0x7ce35d86c70d7a231c33688fd0b5216ac144858309da042456d80fb0c01017e03a805f147619140f9413f827e21123ffc06f08611bfe2d485ab0a8a16042c184f309d21bfc07d87fe914307ac46882da91272cfc402487d80420ad243dc5810d0d1ffe08485eb0a9e29c4213830106e919d605e867482331a842a1811880e301c43ff4845854e1182420c2a10f7120ee12387e50226230241ac495122d0d6627483589063230c2b0481b87d6224a40bc06910051ffe03a842e8fdf101c3c247d38a8e2b623e7c547109208723d3c40d161505662ef862702b11c5614b87148f2b169c61c84ef14b91c96310872485d7133c1754123839a048a386c28308551bfe1448303085e07a454a46e784a609543ba467587de039230cc6490d6d16ce2f38a9903ba0a221f2c3e50b2d0fc602b880687cb166426b85d686e30a8447e888b027a11841978a670892112c5db432f854223f444583711311074607d842a817f11441f8404f809e07442ad876907ca013c3ac804f0b661864027832f0ea6095412982470ea21d543ab82130866285c11f80bf0dd518ee00280070dd5186613d85ba865f0cbc389856903a10cbe02781d102d2157c11687590b6618e412382950eae09ec109891504520cbc3b545bb848e1d5a2d9c1d10ab2013c3b84399873216ea112c41b0b75059611286e102ca08a2245c48b17a516c60c8881a8b5f1dcc38687928a7b1f04269859083a3013c0e8876c87e3059424041d1809e1d640e8804f052a013c2de83f085d70fbc59941d1809e0744175876c88eb123c1d2806485d7013c4a382ea83a3013c3b683e503a2172c23a41d187ca074423ac04f0eb20fc612a8253048e1d443aa87570226084c2cb8c8b0b2a0fbc269887c83a307441f2c04f052b247c3ac41d1809e0bac23385c9052a013c29e87530ece1dc43ac876b03a2279412a8253048e07ac13487510eaa1d5c535875f067a200c03483e50eca0a8423086c90da61b4436688c70cda1a0425b8289059213b407d8a1a87cb0e8410242eb8ee215743b44295809e08840e8420586ca08120e8c75904aa095c12982470ea21dbc3aa8757042608fc03e8a17017a1bac002819389b6100c2cc417787ca0fc20bac4d31445018e2288c66809f018c0bb8175052a013c0c981d10ab61fd421a82470b82310c3ee429592fe21d20bac04f032605dc03181750d22074416b827b0e86102414a8085083216ec28185050f320bac12b80e085d710243a187fb048e1f8c1098b7b100608fc02b804103f602f4043834d16450a5620c839d1162058c17585bb04fe20d4110879903f6192464c829500fe24aa175c3f50a0a11d4033879903f63264175807f052a05140be41d183a21fe20bac04f0326018c0ba85c1125a09ec06185418b8231f2061c0c3072b0954123877682eb107c3fe825504a6091c3c8863b0f961f942198803021e07ec02980e7017a1adc0a387b712960d34599404f8b5e156c0ba8193009e216c3f9825504ae094c123878710c21f043ed827b042610cc11f8a17017e1bda027c5af0ab605d40c9804f0fea10d412b825504a6091c3c487c30fba01f413d8213142e08fc36d80bf900602f40a381fb136e0012027c04f017d0b5e14c8a250ff50a6612b82470fc502fe05f8085013a16bc3a181930a7e14ec14c87fb03460f4c4e9825104c204b434f87cd0f661c7c40185b30b1d0a6604e8aec810b1fc412b8856809f02fc0ba804f04f62ab40428175106a064c0b185af09220afc5ff8047126e13f42d88c8b0b2a137c0fd8540809f05d40c980bf072a02140c9816309220afc240845102ea2ffc28289370b5e013c14c8067008215040fd81950fd2248c061c7cd049e1de2042c5af0a7e021433a87ea810b027457685ae809f064c0b185af02ea124415f8bff126e120428284510532019c020804f0a8207ec0408085032a0b5c3f480250185150604e81930a8205f40968618872b1fc412a8253048e1e143df87d904261fa4219823f100e02f440181470e2e07ec1ca45af82ee1fe40bb81750326074612b887304aa094c123878d0f8e1f8413d8213142e01f40e8439589b62292179c3ef0806288a0e8c803047e07ec17980bd0337136c51140bf82ea064c0bb86e70ab602fc0e887f502c6066c3f585af091613f45a5848308fe09443e687ef072a319a2d7c7f30ad21c3c34c85890fee176425e833d04a214643e684e11889074612b80be8337058c1b2839f057e12441cd8481126e106c2a9845116020eec00240bf8dce156c0ba81930dfe1fd43fd8163017e1fdc24584fd17be2d2c0e840bf8dfe064c37381750ff61fcc2ad87f506ca058c29e853b0a8216bc3f5833d0ad21c1c384870f038e23f434c87950b3212cc290845d0a32117c0ec829b09c204b40cd89e10f66136c2698a4f08360f0c2dd893f016202fc13487cd01ae08dc0c281aa8f2b0f1420085ef0efb04043bc45af86ca0e7c15f849117fe0e6c49b841b0b5e322c52746ff8dce05d40c9877d0dfd07462df81d10b6a080420d85370a6231ec03f84d7000a05340be477d8ab60954129824706ca1df40b1848b09fa2f7c241879d0f2a1f8c1cc893e8f2b16fc2cb46ff82ea018c12a8253048e1e5443086ff0f821f6c200827b0426166411f8a1709b602f42c8479582ea1b9c3ca810704aa094c123836502ee)) (q (ReplayFast.packedGroup 6 0x318c3b58039043627943e985970b32219407d84b309a60374068863b076203d409e8143026604b43aa87350eb61d8407183d1022a07640f781e1035606140a9872b0e62222c47e86c3034e104408882db00f6020c3af849917f2060c14d856f05b9069e2a788db14861124306415383c207bc0ec87350eb61d845e68769091e044403d822b0305045607a82890cc6199433488c711161a6454d837905360a843af85210a360cd42748769022201ec34940e381c6232c14481ef022a1cac398888b0d8621140e88896822b0ec454d83770d3e1afc21881d100bd038e3318665118e222c54d8376807b136c2cc4039807209543a882530eaa0a3c123811718c61dac07180f501f60f1401e40fb8b1201f42cc84db09a618ec05e8b4501cd00f6143810901f61cd43ad88950d7a1bc4395803d0e1a22a45218ad681c7069c14740658932019201cc2530eaa0a3c123811718c61dac0d38287021203ec07a858904aa1d44129875500fa1cd43ad8761011a027c04988650cea0f1420187d30c761d4c24f86eb00ae038c05881150d761b040f9860b0d3210945488038822b1cd43ad8761007a00e42c1840d0e1a0d7c30387308073236c34680390bd21ccc0a986390b3d00f649c8339097e148448386f28073290c337868d096e17e42f480390c6600f408a460f9486169a0d3c2530eaa091c08b8c630ed609543a882130c1e0f142cc88650966136c269808d0c7602f411f8243034a06840d380e7022201ec494875304562812494c1eb0512199444088fd1459183e39a875b0c1e225433286bd0e56232c14487a703a228ec218489591023102307c2550ea2094c3aa87350eb61d84046809f10ca1f4c3a988170c1d21962c4807d0b322d1c26d84d3022218ec0298c0e8c1f07ac14486630cce19ac46386330d861c340e8843113020ce452185a70b0219bc2fc803d13b50a3e1478085051e0a5412b809d10c22bfc439430b932e183c30988c70cce1afc432428f851e0c2c1e2883784a60f943e345b38a9a082c1068bcf0bbe17e401f44f98c222652185c28f048e1f8412a82530f1a1f1c185812d1006014c4a582f307c90c2e147876d10be13e442a428f851e213c12987c1061616ca359c5450b022c3a0bcc0af02f20a221d9c2470fb602743a38809106e08742a3854d10062bdc4bc8069054e20043568a9907c20ecc2d445b38ece159438982470fb61c2444585f50e0e231c04e81ed12ca32141be854506be005412987c10e8e202441b8767100601a409985e30d662a642d48ae508250a3e2b287130bea09541478751132e1e12147c565048e1c4c2fa8937051e094c2d987a30f7e24d447381fb00a60f94449c40307de28bc38b84d3036116ce2b282530e2617d42d989970ea60f943e9c58900fa100c1f7863b0dd61f3e2698191142116ce4cb875486170f141f2428f8aca1c4c336824704a6224c147876d108620543a588550f8e1f84083809d027a200c03489970c1e18444638881111608742a68979054e20042d98a9908222522147c169045a091c2b287070e261c2446386510bea18e4445893105160a3c3ab8aad0faa041c04e89d50fa6296c019813d043a081c400892d182616ca147c5650e12222c14587130c721c1c4638169045a084c147813d125a0ca418586e38b0610342d4428f84a61eec3e7428b851e0a2c40289790eb50c2e2c488950aca1c2447e813d060e1c1c463825507c61b8c357826f082217942c085a8860f0c1c18584648dc704f42b287130bea24c438488fd0c72194438388c7118a094c37148958aca1c4c2fa89310e1223f432883c507a20f1c4ec892a8f9f159438985f512621c2447e86510e0e231c0b482530eaa1efc3da8849013a0f441e387cf043a2fec52d892b0416320c2f488010d1a2a6425085a69127224c3b68855027a13e604e84f90d4a22544814893848e159438387130e121c4446385f511161b0c386893112822d04449892892831c4c2fa89378eae265c55649318e8a265c39a470d8b06103438685a89253094c49485650e121c4444588fd0d8604f4498893908c211942a4830506ea24da49cc2a5060224de3b28107086124c609e85650e221b0c0e8870911fa1c4c31c86510e0e231c4628169045a094c2c486e39256084c40180690dc6160425085a7125b09a414089be8dc7177446d86e303ba09b40e184b7099924ae09e8c8708ca117c0098b5117f6024c3b249298eaa1efc3e38685124f13e4389491b89d2227c4638a92923310041f2491786ce2f0a02dc4d30322252c0d681fb00b5245645c891511ad15e62bc836513762dfc20e82ef07d62dc248ac4950ba9243e08986de920f1b3434f8bbd06e915e65e58578920b26ec3f548e993761dfa0e8c41103a1237e04f8b7c91a3024c5ac432986560ca42d548cd828e05f2461c6990a3d2046274881083eb07d45b3431d863a15541b38297047a072c0c88004918315541b38479066206442cc84db14651a1e18b84de89eb085c2ab433b8e4e13d434386ed067617aa458c3ef04be1de2457c59507de18d2456ca430a9e169a454c5ab0b52160c5214865957e0a22422c09314a519162cb8c8b0b2a0fbc2678a2e86e31f0c631886485a31f142e485970b2a0fbc2678a5480730dc4150833d0cf61bc4168851f059200e427684e9143514be26089910a5d) (ReplayFast.packedGroup 6 0xc41d388f6859702742a6880100660a9c05789a512f10a7612b874d108e179c40c809d12420a94153854f1002087432388c70f2a16a20e8c18305ae060c33881d103060a3c134826f04da0a54109850f0baa0a0414e822b173608a421a815109d2265c358868f0c290a763de813d04ae211c3a68819020e02744d38033006a18042f38801043a193c32686a311222aec56d41d1830619c43a1828f0306143c2ea829503a21ef4204809d173610d40f98257108e1d3440c8107013a143c5348545102e200c0fd829d025a223c45281910966137417f8bcd08422234465429d94d2151c274821d0c960a740f084b683a302740f58a811929060e14785890056060c61588530c8a07420c1c02b0306074612a878483070a3c0c181d104d209ac0a9811683a30a3c0e88247022d0a762748a69179a0ce42c085430b560e4461a851883a30a3c0c181930056084c0a9893511ce014c0e887a3045607ec449859909a628bc05e80ad048601ec0d28a0483a300ac147876503d6213c5d186670c26041c05481eb109e2e8c33486990cce18cc33288fd0cc6231c10d8099170e209441988050b3e2adc0a881d114d2169c42884e1091a2f6a0e8c5430b06118422f84bf1439060e01580b784a61efa01cc35f06c202da015c02b051e00e42c48c3110ba1d9c5cf87a516aa2b4c413403980560a3c01c826904d6045c12a82530f0e054c3e0403980561d9c147825504a6091c3e081170072184439587870326044c04e874710121624401806900a602a407a80f7015a16440c1849f05f204b400581470f4a248415288a903a2193c3518b0f15c6151430741d1843a2fec2a3820b0b4e13b440f4183822616444a5805705f1057e269819103590496006809d06ee0df42a2835f0b4e13b4521813d053a229a01cc28f0056094c3e082550f0e091c08b81930ece0274401805300721ccc2fa80a901ea02b42c884d31296166409680dd878a2252056c3ef18e900e612987c104aa1e1c12381171006014c0a9888b1102064c04e858900720f142cc84d30b220ecc05e812d027a2a6c07387a5080a067c03d822b01ba209a01cc88b112a0ddc096835d0a8a252c2d4859108160492015c039013a07cc015405f83a21a22015c02b04d20a3c123811704aa094c02f80ad0eea318c3c540ad8426054c11f87c5017a17245f1813b147d017e01c809d09f200ac140825304aa09b41378269051e00e40838247022e0274445828b00be1dd4109823f11b202b41a089950c2a184c34c86bf086210bc1e285a30a3a1662056c247022e084c11f893514561cdc04e80ad025a04f43b9822b128e26ec03386cb0d8a258c06082c10082060c2cb83c10ad60e6a02fc02b04d20a3c123811700be054c39d405f851e00e41238117005609a4445828b0a1e017c034834102a6057a101c88b1576220444a821d078a0f4410385470a9620042cc823d0d1212cc0c281d189ca18320afc09d042608f4088815f03a20f142cc862316f208a4115884883a3041c2188afd0d8d057e109823f017a08f44458881013a225410e83c50a9a165c2cc89790c460d6c14d8a3f16f20c7c114884101d615bc2b680a5002e0b7202fc247022e09a4136826f00be054e0c98113042618fc11f40ad91162aec4408895043a0f141e882070a8e152c2cc8a43047a2b8425981850c1a236a02fc247022e222c04e85890f7617ac109823d030a017c09e879301b608ac0b08195093e26ec5388b610f71017e4458abb1102225410e83c507a229c42a3854b0b32290c259860c80570a3c01c809d04aa094c01581f3020e1dd4631878b0ef61e0439b805f0cca1af414487a703de057a02fc77518c61e2c083809d00be07bc14486670c2602bc52d80370ee608ac474405f813a222c55d878b0ef61e0439b810703a21dcc11589470f1213a453485ab0a8a1604474841115ee236c19e81e104b500ae1478039013a00ac0f9809d09f2091c08b825300be318c04e88fd015a04b40a98ca682f30a941be415398c608ac401805303f606d40a984b3163a0dc41f780bd139e039c415807b01bb12640c140ad9102225410e83c51292166420586e9163900ae1478039020e091c08b805f013a00ac40b81f3013a03740568aee81bb0ca408380dd0cca1af43d3815f86f20f4419c843081bb222c06e402b805e00ac49886150c2619fc333828903d61ce411589bb0e820cf415082ca82a7123c0b1815e81bb027455d8329020e054c1e283d10b3212cc06e84110615054e1bb837d0a8a169c2d484ed09ca0a9452e405f84a60b4412981d100bd037652188ad06de22a202fc7930a1e1cec3da8107048e045c04e822b02c2019c034805f1116054c09682030f8613a406e87330e5e19b42fa868f187605e206ec7bb0e761ed408380dd078a0f442cc84b30841080e115848f02c6080a210c4e9179a16ac1b7c1e108420dba1bcc8cb051222b42088abe81bb0ddc2a28a690b4e03743e1405f8f761cec3da86650d7a1cac46582890f4e2afc20888ad00be292a0a9c09d1102222c0a981f395fa1cca0e8c09d034f07ac5408ba282a72aec10e89030a8e25241e885a7022b104452140e3832602f431d40dd89c2233a01cc28f0b12095412982470ea21d5408b807d032600e413486eb0426285c4f8800480730a3c12a875104a61d5412381170326))))) (q (q (q (ReplayFast.packedGroup 6 0x1a9435086511122087410388010caa08ac114826702c626443fa411586fa262414d87eb093201141d382d9009b0ae415f873d0fe900de3f88759006e1fca01cc98b0ef100de04e88950c22296c39586f10d7a18c439f87e70fda248415382a50cb200dc35286a10ca2224410e8abd0a96200422f85110d1100de04e873f0fce1fb455d89030c9e19344488adb153a03e43004033817a27fa000c589030600dc000800d98420dba000c1830fe61fc4019803700020f543ac809d0ff21594384888b157623f438985f50ca21c1c46381c70fee04b439f87e7043200e43cb804d0f9a16141268ab50b521ecc476842309ae06b40578185001a04cc0c385e1046d01363f983d50ef204b40a087b309ae077201cc7f30fe20f441e287f906761662000c7590fe602743fc85650e12222c38886c30e2617d438388c7038e1fdc096873f0fce0ddc1be81ed0432151400a85a9082204f43cb803f02021de400087cd049a1ecc47684d7035a061409982370bc6187401c403f86fa10c4057806f160a0b1c1a2803f0bf61a5a000c22f002a000201bc03703061fcc01987f10eb20864026813d0f2e04543e6858505ba1cac44587970b0a04cc0a182dd0e5623f41e383d10e7e1f9c3f68b29030e2d44310836d08b9061e108845911a104563f9804d07aa0f1c1e882190b121cfc3f387ed045e04cc0a1814104ce195432b85e30bca0d842c0844909ca1c92026c7f30eb204f43cb804d0f9a161412681150d36231c16e41158b0a1e5c04e873f0fce1fb455d837706fa07b41c88549002a1cac398872f0d3204cc59482a50bd2178c346864309ca183455b8a9d030e04140f8404d8eb21fcc09e8797013a1cfc3f387ed07821a6c352869f118e17d435f804d0ef204045f980af086221e40068341067a045401f85810bba17da026c6a3045e08643f985890e7e1f9c3f68759018a036c2108599096604cc0a181410f66099c0c984d30caa195c32d8a4f0bc617f402683b106c21a342c084490c49013634f86bf0d420ce41528431061a04140264421825a0de40a087b31296101602b86de87831d643f9813d0f2e02741be81ed002a0e4439883b3158a1de21d9c22f0003162439f87e7018a04cc0a0800087230ddc2a282dc86f3100c1f78a4e806f060c3f987f10eb200cc3fc8565024a0f441e2809d0e12222c55d88fd0e2617d43288707118e143c2eb85890b3612cc19d879706f21f3453f87f502c600da1bcc2190fe60f541e88759013a1fe42b2870911162aec47e87e70fda08bc0a0826717f2195c22c836d0bca1604310433b89661cfc3f387ed1255049604e870911162aec38886c30e2617d438388c70e7e1f9c3f683770a8a16a42d38a69082213b4272833b0862041409280aa86df1fdc2cb8c630b2a1ecc458863483a3315c3f5403383061d643f987f103a21624019879706de1fdc1b8cc21173d0dbe3cb87590fe607441b786470c9e1a8c1b840378e7e1f9c2c28a7f0b52169c08a87f5084613845ff80af006e1faa1b8c8c704560b742a28bcf12090a3e55d873f0fce1fb41bb85450b52169c20884ed09ca0a3c39387eb086204145b0436f8f2e1d643f981d1013a1cfc3f3821d0a8e153410487cd0456058416e87330e5617d4445897900ce01a415385b301550d6e10485890e7e1f9c1338655063f0a9c40042dd8b4e29a427082d1919e1fd2019c1830eb21fcc3f881d10b1200cc3fb8c2103e72d5456987ea8067060c3ac87f30fe2074404e873f0fce00cc0f281f3043a191c327864d118e25ac35189c11122296c55d8a590fd60a3c1e283d10b3212cc16581158b4e04542d442cb8a86117a147c37706ba15142d48a69074e102c50a87f483e7060c3f881e50eb21fcc0e8809d0a9607cc47e8895078a2a1a0f9c5470c621cac52c89490b4e29a43f5840b09c22932019c7590fe6027439f87e700661f342c28209043a191c32788c712d61a8c55a85a714b62aec521817987a205e2019c09d0fda08bc019821d0c8e193c32688c712d61a8c4488a5b157607a41bb837d0a8a169c2d484ed09ca10441528b3883d316243f387ed07aa0f4413387490cad00ce10987b3100608bc3d985890e7e1f9c034803302021de413381130caa20040058b00806708bc2c4873f0fce00cc1ea826705961952019c20d0416151c04e889511c2184435e872b081a104405784310b4e00cc19c8b0c83a302743fc856512ca1c1c38988c70ca217d410e8949084602a20c1c183010a060c0e8867083bb200c0ff88a483a30a3c0c181d1052a091c08b825710de10240ee826903e61ef424a822b03d230f45bd41f3827a091c08b881704ae09a41238117108e1d341688a9883bb060c3a1828f03a20a5420481dd0f7a095c4378495048e045c089822b03d230f437a41e98456012a0eec1e903ba0b7464a41e983d2104409e809d03e60a763318665118e22044a4821c83e7095c423874d1032041c04e81f3043a191c32788c712d61a8c36185a90b56303414e41f3813a07cc4a4429d95761bfc181887a83d304f404e81e905390c2e01980ae83d307a452d896919290b763338613132d0a7614e8247022e095c3a688470bce0b4604e8a970e9a2064400800b16f50a7612b874d108e179c0838247022e21bc40c809d04f2019c14e8869090e075c417835505960874327896b015e) (q (ReplayFast.packedGroup 6 0x151405c8157011603dc144825b0cd20c145d640b988d61b5c4458af6811707ac0ee85450a8e0b8c04e84e90c0217ac2f3861b0d7202e40fc821d025e027427484130b56022c39941f98c8e231c20985aa83bb13a45348bb30e5e0c1446141bf813a13a40f581dd0b02160c401866f00d206fc0ab860101ee01c20eec4e903d6060c20f8a690e661cbc33686390d320a2428f80f7027a07720f6c25710de1eb4434876f048e045c1098743123a0dac1348a17101a07c417f81ec83e327c459141ed85861d344238247022e205c137826d09d207ac0c1841f0bd61a5c1a1851f0dde227c223860883bb07ac632817302ae00d401d89bc83a3095c43741c787f203aa0dfc6b113ce167a0dec59707ce30042ca41a3827213041844187862e00a20c1c59d06d60002092c3a713b9041615683208137026c18540f995ea2742038c8e30511017e3a585f3161100fe47780af001e00fa01bc3ef0dd1003626a859a8003060c3ac87ed0fce1cfc3f987f1013a00043fd874308120b5c130800d025a086401b826900e21fdc09e813302861e5c4768bdd00be12cc0d681b50e02015c05e880b047d017e1e9857b11ba163c5fe8459054a1c6438f86110d7a1bf434f803f00be0d7c1b081050bbe17a4300868d038a06fc251407183061d643f987f1000200343fd857b013a01c409e8797097a237415081d080e315ec21e87f8806f1fec10c812d0e860b5c204811304c2027401b8071027a1e5c4768133028603e425981c681f30f4c2bd873f0fce1fb446e858f17fa116415282a10e321c7c30886bd0e561fac37e869f007e169c2d483a706ba0d7c1b0810501f2102c1cd85e90bbe0afc346860109e21fd2038c3d30af61fe40f4823b0e12222c22d837c806f0f4c04e812503d212f41e9857b0b1e2ff438f86bd0e561a7c147400d8fe61d643fd83d30e860b5c204811304c209442bd809d0e7e1fb40d185d1112a1fe435e872b001a1e5c01b87f711da1254038805f030e194c0db822b00ce30f436f4187813a0f4c44a86bd020a1ffc4554071892a12cc2bd873f0fce169c2d484e1094214cc19a8431020a131c52e84f305a100de3ac87f30ff615ec25e85d0801b1d6404e87f30ff60f4c44a86bd0c6218442bd85d10e7e1f9c3f68a5b001a00dc02f8b550972131c03881bb037901c62f58a5d0d2e148a02fc41101da2f1a01cc7ed0ca500de25e87fa801b02741e988950c22296c39581a30ff215ec2e8873f0fce169c2d484e10942102c5aa84c70fd629741d384f3147a1fd2000c1830b1200e400680370002060c3f987f10eb2027439f87e70fda07a438987090bea222c02f87cd0b0a09c413981330286061c2ef8b350c01017e0c187f30fe207a401c87f7006e04b400082690eb2017c3cb807107aa1de40a087b311da135c51581c7880a06d2038c7f3013a1c2444587110d861c4c2fa837d03da005401f83b30ef9017e09e8036807300dc00081830fe600e403887cd04e604f42c287590fe21cfc3f387ed038e0f141e883c70b3212cc0ee823100bd07761e383d1013a1cfc3f386110e5602a408284231486169202fc1430266161444581870bc62d4402f41c78282050c0998797045609cc13882090b0a027439f87e70fda071c34d86a111161a644fd81050c0219042ef83610dfa115c119860b14dd01c63f987590fe2027439f87e70fda08bc038877902020f540998143028227ec4408219013a222c55d837706fa07b447f85450a920a942f1863d0d12139430681bf031101c6134814102a61eca01cc1830fe600dc00087f10eb2027439f87e70fda07a438387090e221c3c44588fd0d861a6455d813d00721f342c2827104e608c4126813302862ca45fc8a6f08b2190403885a302b900e628785d7186600e20c2c4db149d00e63ac87f3013a07a4384888b0e2617d41be81ed002a0ecc01c4037800209a42c481830fe200dc3fb81dd0f2e0dc43fb87f30eb2027439f87e70fda1fe40f489650e0e1c4c38483d507a20f1c328888b0ef2087410385470a96153410489790f9a0d6c11e823f030a02f40fc82a7054218d440087eb0d12125c24f84bb149e128c1a484e10a6507760c180370fe61fc43ac81f103ba1de20f8c7f70b1202741ea88950c221c244c387eb03d2308456941e98aca1fe20eec0370b12060c0ee8c21115e165a0eec0c503061fcc3f88759013a1cfc3f387ed0ff215944b287130e120f441e3865111fa08745fd892b0a96082c2f6813f0bc60d6c25d8688806f060c3f887f3006e07741ea8779078a00041348759013a07a43cb81f10f9a082410e864d045622442cc84b312aa266c3fa8a6b0fd507c62c480db0b32084c11e862302a608ac0b0819483d3060c3f887f3006e0f1c1e880010eb202743f6892106da07a43e68585041209c4139821d0c8e193c37e896b0d46112452d8b3883d31d643f98921054e0f1c1e883c504d2027439f87e70fda08bc2cc8203096618c4378872b0cb207c4326889103d22b6c0f286270a5d07c610e854710021974272868883bb0f142878759013a1fe42eb85650e2619442cd81158966321a01bc18300021fcc3f88759013a225430880370f2e00e43ac89650ff209a404e81150f9a082410e864f04561a8c0e3c989120904563ac89650ff2031404e88950dae162439f87e7045e036c36f800b022a) (ReplayFast.packedGroup 6 0xc32091c257051a05cc3d686a7075608ac602812310d221bc1ac87c906130c243a1434782a230420b9c257105e06fc146803b068e2184083824704aa1f841d0878f027a05a41a4826904f2226403381d903c607ac3e4886f0226014c0b9830506ce1bd408580a110fe03a20b9c36b02e614b40c8870286931e3c1b58409142e044c18e852d06090d1e09e81bf0756022c1b2886f170e0954318878f110223f41fa8a2086130fd4184811304f21e6403380530dea0d1605080ea8677136429c4309863a0c22194c0a10ded0c660a5802706fd0c3611589148613044c184430b83d628c44d48ba286130fd4182c38303020a4a171c3a106ca2db214ec18101450a36027801b010906fe0df876c8477173412982550f8e1e340f3c4d7119107362708a62837f013c00d8765039a1d4c0df82570ede167411586d905b9073612b876f009e006c3b281cd048e1d5c10981e707fa0fac31d83651789079e123875703ae013c00d876504a609543aa87510226059443241cd809e006c3b28769039a10040ee41cd839a17242cb41cd82d227943b581eb13b20c220e3c48d0f4106fe027801b1895066e1098a1713e218ea0b2c0a10dd504be41e85988247173c5cb402f805e00b423640a58c5a1bb2037c4c708b9016e02d80a5013a01bc12a81e680df01bc35340a580de016c13587e1009e08ea037c05b04aa01bc052809d03cd029603785590476016a037c04f04aa01bc1b5818300361e3409182bd07f6200c0b2810f00a607ec07380eb04720294011888e824701bc0c182550036016c04e841f024616243d581eb027a04bc14489290cca0a7425a8881111608742a68b0e825f006c037818304aa1e341fd805b02461eac12987c703d61d2c40a8843037e276c490829b01ea00c45aa882d025e203a091c04f04d20954037805b0306006c3c6809d042608f409182bd02cb084c4f888030226071c50b81fb0dc2066c28a4123908620543a582690f5608b40f5813d0452054409181cd14260594033820b041a002c0348b148423013c00d41e78ab2016c2b2870911161c4c2fa8aa315de016c2ac85650e2619b40818707118e0ca4384888b0bea060c20f8233042103e6257812908a9038e12587e080fb00140038b0080df143c027826680b7013c037401d9296007402d406f8b76143c13382550ea2060c1fd801b0eda1d6c3b08589083e01bc03e868501c61c1c38481e7118e222c47e8755126a0a343b4816305c616042c183050eb61d842c480f885c71d442d384e10a260b8c182c08d0f320c12171cc7717fe1d7a146c6850e1223f44458707118e13a42238a6905c616ac2c0858301f2086c22f8a73097e0a3200cc2ef00310c160898b46834707940d142ff8ab60e3a17ac4bd1305059e29f8166846715ec11941ed8b9a07b202dc2f100b50b8e2ae891a85bb0e842bc429185222d420dec5cd03790b4646a8644858f0c6c2d7426f89220eea101c0c5018505ce1b582f48217135c63440fb863221f2071c75100361db42b187130cda094c3aa818307f60a2407a80fa80fb162400d8183083e1db439a87610ea21d4c1fd81eb0ac61c1c38988c70cda194431c828901ea094c3aa807d168e279404689db043a25342a385a701de13b4085406f84d61d5c037825504ce09a412982130ea21d544f889351456285c375863b028e136c03381fb12e501be135875704aa080c13381830ac61c4c31c870911fa1c3c34c828104d2084c137823f083e1d443a983fb13e2166425986230a42038c31d875505fe04e40b68173149201bc593428f8a36147c182834284cf006c0c1841f04ae1d3440c884710e621bc48f85650e0e1c4c38488c70cda17d4445809d04ce040c12a823304232b941084267803621cc11dc09d0aca1c4c2fa849c8207040c0f78288846f29a42238bbe838f044c4f8823d031a064437087991446015c0e342338b02160c07c42118b4e16a427686b481f3151407c409b8e9a211c40c85f50ca21dbc04e8b1305062a6404d8b168407006c3b641d187ba131c2c741a998e21cb207fc5cb16ed01c607f809700e1006e0d481830b962ddc00d41a98352060c00d85cf173d06a60e882990036060c48f8257040608dc00d818306b21f242748467013a211c40c874d083e08ac108882f16ea1e3c0d4823314d216ac35988030d361bd444f864902a21c2a119c2a1013a1ccc3958651111623f45e7823317f108de42388190e9a006c0c182690456084c114815102c621a438586dd0dae194444588fd042220bc5e789cf0467153447f4211875e0192101c47510d1006e0c181d70035045e2cb81170b2907e61fb897683db16542cb8c8b099e0f9c31d41dd84aa1d420ebc5cb04aa094c285411789a602e61f38a328037060c00d82570117157c20f84630bfd006e04582570f5a21bc48f801b04a61f240f5884710321d340c1836b03ae20bc1238117037e276c018812f017106fe09e809d03d618bc3188633118e220447e8bfb043a151c2a5820b0b4e04fc2f184ed18aa03de07b8b30825f0d4c401401b923e095c3d6808b04d6045c109826903060dac0eb882f091a0ebc48e874300fa285c0f8834701720afc176801b05a502e61d7848d11ed022e0c1841f04ae1eb43a68819108e21bc43481eb09d2091c3b78117013a247412a81ed037e200c03481dd0a86))) (q (q (ReplayFast.packedGroup 6 0x87c3f042ad84f622ca10fc5bd0209061e02182550f1a091c3f082530f8e044c01b818709b6200c0fd852905d9061e0898a230f9e0be2085c5bf11f5010e0858299123a095412b88730f1e061c3de821f042609ec49a880313e2285c5bd80431645087e004886f00be20bc52088610fae310a0c3c91d053209543c7821304f6200c4f88a1716f608fc0c38b2280870d2c1568043043d07c6165858e82170a6448e825504ae1e3c109827b142e2dec08581f0855701040a38028853f019c4148c1685070e8c513410584f6041208bc5c10eea323408b42818b8e130a133c27b0451017e02f800904ae21dc134825504a6091c3c887cb02a61f92110c567120231da108c4db1665017e02f855f0d4e09a4108805f0b7a0416109826680bf0a0c0048211013a013c110828104aa094c123805f12de09a4421878d0f8e1f84089830d10060a7c370840309b60164034886d0152185430989c10d7e041407882770382167c3d581fb0a51041616d842f105a0cd4082429f8b7e16dc53084fb05e508861348211125e0274027896f10bd0846108821305ad084612b826906d61d0c16b840913e208f411f8b7b0322063402b8b2300ce061c406804306960ab400c802901b203441088974843f0e9c34982d50a0e0e620c3c22101a2061a085c23d031a019c4f8810b03ee0d3c10f429d869a07ec3db428b8b7e165c2ca83ef18010a1628f842f09c21432098c3c706e604c2135c33516c5099e2db85971166322c2ca84a500f9096e0c9807c84770d7c1bb416d827205b201bc41b006d088602a86cb0a520c4c3db41ff869e07fc19d418780a601043658147030e25ca10fc019114903b607680a88423068404341ed83ee14d20f3c5b903af0efc06041c789c224fa0c5c1290aad060e570857b108d04c6148846080570fec015407f80fe0a44230813108b9026e02b81b2811716341be405b81d2014c411400984aa00042ac818300b6002414c80c30067248c1fd82470fbe00ae2e68a608013026c00085590aca1c2444587130bea1c1c0c1841f00b60dac0c58589013a094c1458aa3011600ac41f878b0f8a08cc1fd800900662c720dfc26913fd00263c5811300121b2c294402b8b9a00ac63e87748057173426b81fd0b3600ac1e2812d12c9062e04d80010ab21594384888b0e2617d43838183083e0dac133891d0f7a027412b874305162a8c42382330316042c1f48033817a00cc1d8836b0516027446385a9153625e46428af7161e0a9c1f0844917121ab20c5c11303fa14a437a403384d200ca04dc169000215642b2870911161c4c2fa86510306107c02d836b0136162404e825305162a8c0de818b0b9a329c6418921112a087464382a510021ab437283e105ce13320dec4b30255062e464859b0e3a037204dc0010ab21594384888b0e26194438388c70306107c12b88471032027409e809b124208cc44a8c870b4e16a41b684a1161d02e60ff88028037006c3b2408b8f5217343c981e70ee501fe1e68b42805707e40af859b119202e200dc91f0036016c0f6876a803700042ac81830ec9000603f802b06d6162400d859d04aa062c41b802b003609543c680010752094c3e3808b0d4d048e14e89168057006c42a805b10da01fc2ce804f047600aa045c3f5043e044c13c8c510f320d2203fc2a30037000462b81230002006c04583ad00fe16740df81bd000106fe0e38a6a837b1a9c1b282130aae06f420082e10b320c14253811309bd06f610981bd08aa000c09480a3122e11e20dec21305f612bc23c412584aa22ec3c3412380fe096a045c5c915a501fe0eb801a80930aac23b401b800216741d38257009e006c42b8049024a0b5c12a84090e86088403f404984ae013c00d88570f5a00041d3808b009221bc43481eb10221f2418482d681ff044c36d4049874e12345d582bf009202fc166407f8226285c18e879d0609012616c82d300fe012421b82848003048c000836b01fe16242ce81bd04a61f1c1f28255031506f61b281be800303fc02781230b3a2154000805b037a21b20dfc39d07e60e0c60183170b3103fe091859d037e084407f82dc842306fc1ae8122840b12a412141bf824616740df8211009e00041d0826b024606fc108859d009e00041d082550ee6081435342118b960e94027801b07221e8a0dfc1230b3a06fc1d98211074209ae4a782c105c508460df82110245096e027835a8423172463185970b2a133c10882d10f7e09643f741bf837e09ac09183b30d4e167412d83a106fe08141ac8371151607ac144866b0d860c8c18582db05722e5212dc38f0b4200ec02d81eb0e8a20144278ba3020e0cf452286691132228412d829f08b61a64208840d12a6290a1d9c1d702450e461b286f8871f209402d882a86b71674000426b837e048c13587e10b3a0d6c1ae83a106ca1e0c16ec22b05b90d762ce804f01fe00021adc59d06b6013c00d882507420dfc2e4820506b10d6e2ce835b07420d943c1837f0b920814545828104aa1dcc38e803b0be108161b28401040a0c142cc835d17a90dfe1d083650f0615cc10982e30aae11cc16043718b9209543c5435d89ea114c343435b8b3a013c0eb800086b309543bf43498226295a10fc113043e0c361098a170881048e09182a2851b11342344173809e0002091c28d04ae05cc3d681230b3a) (ReplayFast.packedGroup 6 0x26e2aa811302d21ca418c829b0562026c2598be4850f044c20280ea8137044c380809b0dbd0a0600b87f880b702f4074805b00ae202a024c2af009109ae1d4828105ca0fcc3fe82530f96166426d84d304d50a0e0c287b285030fcc1d4841f06ce149c47285cb0b8221d41c1829b009e158c38987090ca223f41238a210fca04f40a087af0f961664259845d088e21ac219830484d7001c0028293052e0e0a098c59d02610996275815708dd07ce3ac87eb00761fcc1d083650ffa119c00b82e30572257c341867b0ca217d447e875900761cfc3f687e7027a28841e2867d015604743fd401784ca005a0e5c5cb0b7a008a098c3a1074a008a05cc4fd1889005e143879703e60dbc13582810e86005c2b88130802f1d6408980170fee0a0c24987eb16aa1fc4146836710061b7c02981cb01710a36214838705e20bec07d80b8850f08ac0f941ff850e1fda0f9c7f7113a07fc3f588d70fe207cc3cb418589a606120ffc7f7092604c6141801704ca1fdc1b782d70e8609ac1d283a100460a7c0ff805304f604c405c428b84561e5a144c04f088e311c5dc42878f6623b40bd428384ca15ca140c26506de0b5a00bc01704ca0dbc16b8743121e09ae132836f081107ce5aa8758802f005c3fd826506dd005e2c480170fe202843a14017802e1624204402382e61ff200bc7f70046005c135879704ca1fdc0f9875884d708ac41a417b822605240bd86de84cb099460e87f7183e30842e185c918b205cc3a1814902261b7c02b817501720ffc4e640b9949e1c0426880b9036109963fb85c90811096e367858e849715f425c858e849319cc34a424586aa14da112c1130ea907a6000855f0036167412a875104a60a5448c8754829b27ac2b0414b89c60a320a4c113037d04861f981d6823f000442c80090ee1047604e80950fe210043bc411b8236008c096811d0292052c090811f01450486027808d0b12028c08988d50f9a3084104890d03d1047e08982d6823b008c122811b00461ecc0a6811d023e028c2048401049a1f342cc8243017a18d208dc225004604b412487b308120934130825f0f9a1de420088d50dbe166408d811d0242047c06d84b3047a1fe417e817f0fea0e5c2424249804609160a286de809b10040268778844f24342b14225804605240a58121023e028c0898557116e0e0409782d6843f013c2b142118d9a2314255856283f309943fd41d7873a2f520b6c1e502d906fe05086de809b1d641e286c70fe604044c087eb078a1b7436387f30856102c0268b7e82ef1efc20080c5020e16242ac87bb0f6a1a143838711048e231c36187b10b32069c1d88367017a2e3c205842b06060f8c35785e50b0206fc2d4411780021eca085c04f0542159c2f687090126027c47e810b065d03961cf8c9081c704a40eb8244805710640158b5302ee0a042d682c080ef038c03b811701ca00243d185bd191a16542cb84d307d61aaa071c11700ee03942de80e303cf08ac46b40e38b7a00240d2878501c600242de8595191a165c26982ad145d06960c983330b29045e08b87bc830f084c0898a17060a0ffc31b41178532039408b8077045609ec3458213136a0d943ae417b828e015c2948bdd02ea1344002417587da303a0a9c0570052204c0c881aa826322cc607411780120212072c0770f560a8c00488550d4e0d9413d89350fd21d8c50b8a2b02f6166422a80e5034a06840b1822505ee019c238804102f903de03081fb1471039626d817480ef0af448e85bd020a248a02fc5c3092a15ca019c14112a900ae1ce8b6880130024019804f00ee21d42b287130bea265c02f800900661a4412a879104a61f2c03b887501ca013c2b287130cda2b9c38786990c721944384809d103a212c3a78863005621c409e8b55190623cc0f5821d10021a5407b81c3051d039600480330d22095412987cb048e1f943d78803022e013c03b80e510e9045e0fd879100a6044c431810f015a1adc0a385291296084206ec14317cd01de004803304a61f2c12a87910d22027402f838d18c6218c438810700ee04f40f58929051212cc33280dd0b3101de01980090d22094c3e582470fca09543c887af02a6200c1158113044e1862021cbe30b2e0bac2ca4033822e030c08b80770086041c09889230b820fec0fc8033033a166c2598247050e03d43e88629082e1c3c135843e8263091c3ed411780ee084c13d823f008604c408b8a8a8263010c083821304f601dc4f8892f04a61f0450b825a822f17040f340439622010a03bc0770e85042e1e8813080ef0a64021804f04ae042c02180770f7a095c204809d042609ec49a8a17100627c45bd8799000a0fe420c828312da20ba03bc257009e010c03b810b90c20396493856480ef095c204821304f624d450b880313e22dec3cc800500a60a72038c0e900ee0392021c10b043e010c03885bd0b2a12cc2cb8c8d030e017c3f089570492092c63184d3022e1dcc3c58a33151607ac1db82890c5616d210fc04300e216f42cb83ef071a03142ca84b3078a32340c3805f02161f8412482c70a7a041c0d381eb051219a433586990d8610ac205833f0b69069e58e8a55099e1f12085c043043e01c60c3804300be1eac0d3878d04b21f1c085886d03d601c20d3c187013a1eac021805f0a820a2c42f81a710d9061e0218187048e)) (q (ReplayFast.packedGroup 6 0x1fe43fe80c3003a06141f583670262048a00ec0230b320ff41f5881b0e0200740af81b1003e11e4026c2170dbd007602087f900461ff4098859907d60ff4380881b0eb21de404a8017003a0174328804c80bb08741038478803b1c04096813d12961e5c03c8705003a0e1c2aa84788083049402080df0ff61d643fe80230d0a1c4c2fa805d08022fbc3bc405d82ee037c2af80410ff6008c1f285990b2e1ecc2eb824d04be143c26a87cd0ef218d40a7805d004205d20bbc0df0abe01043fd80230ffa1a1438488fd07ca16642cb87b30966175c0a0825f12aa14ac2928779061606fa0b9c6850e2617d45f740e581da304a06fc04f024a037c2b287130bea03940b98791012a26520b9c0e50abe05cc3a186e704a6095406183e507d60cc4109847881cb094c020817701be21dc092804f0aca1c4c3368107048e1f8c3e4800910ae044c1ad80a100ae05d438886c30bea2c2438388c7113e07a400281ff078a10c421583650372039441741b9893e091c3f18819009e17bc19b81d504da30e464a8543037107fe0c880a100ae044c0e681110102223c0d88147191e13443d6872910de283c13488f283d3002442b80a107fe0ac44f0417781be00242af817710b2100412983e50f9505de12981730802157c1f2812501be05cc004855f02ee143c2eb88d481bf07a43b8404184ae0d0c2c4809b0ffa008c3cb82610f660b5c06f811303fe052436f8057028e07d425e8887078a073441c81110082054a1a1c5890e85049609287f28603138432e412584ae0492038c0711045092618082a904920d0a1bfc53b0a862faa1b8c2fb116e0d721a3c16900ed0ca64758566824b04943f94229869a0d1c11442c785f608520d0c08d029d04961b8886104a61f0412a8247024a1e1c3ed84d309b61004089832900b6164207fc55712a208f41638303034203fc033437d8fd203cc3b143778e12267c44a4371909e1fcc0048766830f0c740c3436f874e23c4191435d831e044c23c42f9882203bc2154293873e0e6a12dc6df03af1bac17682f705f2095c37a825b03ae288a12dc009100e095c37a82970526157c00086b704b610040518b8486b7075c12b86f484b7075c49986e083af1b7c12a85890dbe0024403829305f21e7412d81d70ded096e02786df0012201c2b287130bea16244ca82f9011a02543ce871482330f4c15084bd023215142a4825a81f3156400040f388ce03e205cc0b901e507ce0f980f286b3119c546406380c603ca1aac9c501e50d364da80f286972f1407943498b6203ca1a2c48b01e502fe05f80f284df09bc07941d383a603ca05dc0bb01e50cfe21980f2867722fc079433397fe03ca197c69d01e50c8e53580f286332f840794313975603ca186cbb501e50c2e5a580f28613291c07942bf857e03ca183c4ff01e50c0e28280f285fb140c07942fb88a203ca0b1c16301e50bce24780f285d7124407942e9891a03ca173c48901e50b96233850685c7120c07942dd88fe03ca169c48101e50b3627e80f2859711c407942c788f603ca160c46708a90ace22780f2855b121c079411985420f4c159811906e90a7e1e6823a802b05fc00a845c813302645be417b8012006a07fc0411199029605284f681e705ec079885081170274027856705421c24445808b044103ce65188690fea095412387890fba0ab4079885b07e6166426d84d305d203fc02d40f381e61da20f8c7230da207c2143c6a313a103ce651886901e61fd4004825510a210043c440f3853e219c3b482870fea0024079429f99460b043c4828710d21fd412382530fba1f0c02d859903260a7a160c769057b025459542ad84a61f0a02ec0bd00b9037606e8688850f0ab41434215842a155a156c2ad0fba091c3fa42ad855a1f0c12987f4855b03fc3c482550fe903fe05080fe854715fc1e4858e853f134c174429d89660a3e14d8464850f05ec42841cd80ae0d120bdc7f500121da209bc5cd05a104d600b80e9898207943ac804f03321cfc3f380e9151e1b2436986cd11fa231c32886390de61c245fd824d02da04dc2b087cd0ff204d42a3820b0bbe189c0bd84090ffa2944082417b8982068c559865c826b013c26080e9151e23f438485610ff21b4c31c816d02a204d43ac81e514b21fac32886cd0de60664204821d011a047404e89330fe21ff409881a30a3624940e687f481d31d640cc873f02f61fe4074840882f7112c2a584c103ca04d402785611222084438987090de6194431c88fd0a422fec10e813708ca0ce404e85da81d3111c3fa844503ca1d6409a80e90c9a270452c816d0c0a1faa074c54b0eb204d410e808d023a02744e687f081bf102416b81fd02f5026e09e804f0ff6158c38488fd04c20b5c3d981130eb20a343f881bf01360a1c1e283ff07da1c0436f829900ae12cc25e81b103ee1fda04dc04f0ac61c2413087b3022604f414687f1037e23f404d83c501be03541ff83ed0e02090414c819f1285026e13087b302261b7c07a813d051a1fc402785630e12228c13087b311fa05a402b80e9017a026c14e845f0a860a3c2c7429d817a015c25984bd0fee07dc38181b510fe06343808067069e006214cc71b08bd0a3e09e804f0ac61c24389865100160a345fd88fd0bea1cfc183858d163211945d085da851b013c2b187130ca202744b2858d190d) (ReplayFast.packedGroup 6 0xc4608b804f0aca1c4c2fa8775012a0c421cec2570f650e6e49187b287332c6c28787b3022e157c15b8ba30b2e23542ca8c8b04d20fac4ab8623147d0e5e163839907361dd41fe83eb147e0d2c109839687370b1c0c086a8873310041824117822e24743d941178f66162408b805d0f7e095446a8774872f093c3d8439187d6256208bc7c7022e30a21aac18506a90e3e15984b0871b04dc2cb428f825a0a3a1bcc2b31179069e12981a685bb154416e41a786f2214c12b886f071a05743e28255048e1e2c3ef85991006069c087805318e909360ae814f03e20ad412681cc871b095c437837910a6157c12a8253048e1e2c3ef88d51176084c0d382b706ff09ec4f8437980121daa1adc76b0012214a112c0df03e609c20b2c7570ea208940b2409b81361de2039c42b00e6109a055c01d11f501ae054806b01550a1e2b5856f02ed05661e9809d027a12f40ac82870ba1010e00e804286af007415b4349911623f45ae433782ba164a13cc6991122119412485208473043c03340b7897a0bd438f837f0b1d021605e89f1016e2ab4109827b04f23184033855f010a014c0d28193003a018c15b810f015905f609b83488107125c19b407b83ce16e2023c04702f900a62af87f10002216404285bd0fe2021412982550f7e06943c24019831a1c5c11c8067010601ec00c8029062e06d21a9c07b00cd0d4608983f101d50d2617d859680e302f4038432f84da0754031432b83ca0cf452c86330de6130429043278ce604c2192c123023e15ca0d0c29b034104363bc83790b2d01ae035810c81bb08ac0bb402b8056037218cc02b152901fe015807e85cf00ac4444233805608ca148c02b0521059e015816684ef00ac47f425b80561902113c02b0c110436015810c835300ac337418380561a320a6c02b0c0104c60158688814700ac2f3407d805609da03cc02b114d01de04e8226800f001c00281d680c7001c002825a80bf0314051405d8eaa00243d9402b826200ac03b88428057013c193814d00ba01e441f839f0aa20e0c2a9805f00560acc15f82e70352281c03e405d829a01e441f805d073e018c15f8319077201220a6c32700f220fc02f818280f3053403c41838306212c17382cd065d01e603c884706560c9425e851883530edc1de8382830701e40d4818285270d945b8402b86ca00ac02f8821057e0a4a1a1c1350aed01762b48707113e017219bc1f30a710cc60f58910864f00ac410431d8ab202fe0d485a480f31fb403c80be8627079c2da41f182ba165a0acc4bd03e1042e015810a805b00b40ac430b8332230217dc15d09350b3e20f85d48593107c2e94111883e044215bc41f0bad0ab620f85d88513107c20e4125887e0492139c43b024909c6221812484df0fa4092426d87ce0492135c39d0249093621c812484630e8c092421586ae04920ffc353024907ce1a8812483d3105c09241e7883204920eac3f7024906e62e3812483630fd4092410f821e04920afc3fb024905761f981248293173409241378b820492091c3ab0249047e2e5812481bf0ea409240bf8fda01dc42180bf0f3e0cac192804f0ac61c3c34c80df107e0074168815c803b16fc2e6801c81bf07ac28f40bf817e047c09240bf80be00ac41082eb00ee210c02780df0d0a1c1c4638ae10b0a058c3ea8213057e0e8c090895b017e0acc330826f00f9048615f82d281bf00ac410826b026100ae03b88430056047c092804f0ac61c4438786810d322cec25980df106612f442383f30b31037e193832505420b22015c11f024a20fc090884b0fda171c01580de824320fc08f812500ee210c02785650e0e231c0c187ed0ec2002441981370242234c01280a2823f047c38886c30245047e03b821f108501de02f80770f3e1d8408f87ed001220cc18988210076057c341863903620ab40a441b1823e1d843f68009139220ca0afc327064a0b3a0a4c84d107d047e2af811f02be05220c2c3af024901de03b876082ef30642ba85cb003901de0b4855f0fda000403b884a826b0e94092405f826a017a08fc8430b8a0614425405f8262047c421884706560c9c192804f02ee04941d585cb07e6061442585930966111c14486d50f3e017c41f418580021fb20bbc1770d76227c027805d888e01720bbc84715f6047c421841f02be23543c081010ec1057e2de801c823f111c08f413182621d820aec78104aa1fb20a4c847026b095c3f6411f809e047a098c83300121fb2091c7610fda041c57d411f9062017206fc83300f300243b0405d864e0cac234404189a60d2200fc8bb03260ada00ec041003a047c0008875003e095c129824704aa1a4461487e10f2222ec20081930226134c59986b70142016a011c113063a0c1200fc041003a000408f82550f222354348401d8ffa00743fd857b00821fe400b850f0baa013c39f8023097a007c128805d173a13a436486cd118e1bcc32e405d862607ca00fc01d00821fe400b850f0baa008c0f38796803b162402087f9002e0494011801d049a097c3f08779080204d43cb80db037e273200ec1250ffa01043fc801700461f9c39f87b3003a100400f87e100ba0ec41b388bb026212cc1c18305053608542c2844505f613a411b845d046209cc13886c90d9a1bcc0ae405d80460a0c45d401f880205242cc805b030900763d980230082)))) (q (q (q (ReplayFast.packedGroup 6 0x1e1437d878f03520c2c0fb82cb043a023414e82fb0fde010415b429d8b320a741c442cb840e152c1a5845f0f3a276207fc0ff0426030a0fbc0db0b2a0b842cb40ab81561d0a07fc1f70ee601cc3c687790ad21c2447e80db0f0a1d0c1ca830b0696155c20384450b32165c01e84b31466117414d838301fe0d5c13540ff84f6254416580fe83ef05a438e41a983fa162405d879d0b31053604e812b0b1a240a07fc2ef00820cfc2a885530c6e166407f82f6820b161c3cd408383ba020a06dc3990ef101ce03987430b7a041406140738abe1e4400087788073220447e88a3043a2f94441858e8057231c02782f900561b8c20680db038a01cc01c402b8262200402786850e221b0c38388c705f206a40a6802b12ca0d8a05cc0a110761ada021c0b90abe143c00b8001008609543c840438172157c28780170002010c34841af86fe075a0c3c32b13e2001a071c1f7052206440d740b98a1e005c1d380b904ae0e8a05cc55f01721f842878247002d02e61d3850f002e170c13d80b90426282c2dc8379030e038c187418784f60e840c343a78a1e005c2e1825303a10e96004819a87471dbc004885681c7038c160439d817e1ea21cdc2af01be05741c1439980121d42116c2a704590e0625e8b8a863726045b28984862f0d9c1c0812e85c30c443f741c9839e07240444249862e0c6c1c1405d85c201720ccc24900b900ce0cc803283db07b402e40198032017201ec03d00b90d461a8805c849b093402e40ab81560172020c04100b903fe07f805c86e30dc402e435d86ba017200fc01f00b9061e0c3805c872f1b2c02e433f867e017205dc0bb00b90d161a2805c839b073402e438d936e017202dc05b00b904be097805c82a7054c02e42ab855601720fac1f500b903de07b805c834b069402e438598c201721bfc52900b9064e0c9805c86170c2c02e4379833224721bac1990811044e089805c833b067402e435f945601721adc64900b90d1e61e805c8683066458d43398e2e0172070c0e100b907de0fb805c8657285c02e4313926a0172029c05300b90146028805c8323064402e431189a6017202bc05700b9063e0c7805c832b06640ca41b3836601720d7c1af00b9016602c805c80ab015402e42d189b601720d6c1ad00b906d60da805c8523134402e420f89b201720fec4d700b9051e0a3805c828b051402e41fb83f601720eec1fd00b901c61f7807083570a9c173418d80622752066c35b0fed02fe3fb80bf034e21b2063c1a70fed02fe3fb855f05220d1c3b540b5831a0172044c1ab00b9004e1af840d0b06156405f856109da1c1c3848711118e182c44586c305f2053455d80cd00e610ac051861b0026031c04485e3041e02d2011c05d0362008a08ac1150eb1066e0cd875883ab07945d7409f813e2d220cdc1150ee2091c3ab827b04a601740ee81930335074647d805c81f3075407c87710b2a165c0e884a506250b164898a4883ab04dc3b880f981f21d620e8c26d03aa18ea0c0c8a311160a944fe81d0822b04543b780f90002157c00d859d06ae095416841158b120a5207cc29504a616ec00d805d0552134c0ae803d00c60d9c07c80010ac21c2447e81150ebe037c1708181088a0b1208ac01b06ce0574161811516de0e4208ac01b06d60452170c15d055200f425984d300c6117416ec29b07210b4646a8750858b202c2ab42a982ba1662132c55b138d089e274833d06820ce42088227089a29745368264852321c40008016850b04e41954275979622e2133c4c50a35060e0c1865f04e9053663780730299096e25e89f8849307dc381422d888e0a8415281668247048c2bb41bf85d6011a08ac26b0ec9036e2068bc0819b0f1c1ba40338fe200cc02e804f019a02340a080db0ff2159c3898651022a22ea06dc1bf0b12005c074879701b62a92066c04f080201744f1829b06ca0e1445d88d509660a1c3fc85670e1223f40a084648067100402e88bb019a23543fe811f0ff2156411685630e261c2432888fd09660504019845f08ca152c14d821d011a1ca41bc422d9176100412488d50292137c45d422197ee166a0f7c277038f159c384888b013a08820ddc21b011e0a6422f83d70521042628788ed092e14c2057c36504d60e12034c06903de04241a088290509003e1548013001e02ba066c15f0719032e06680cb12e101be037807e80eb197428d8519037601d412d415184a2197202ec7550f66002402e87c508121b9c08bc01d05a101763d980090f7e045c2af805d02d208b402785630e26091c3d882130c7219b4387813d16360cc448e89db0b3e2cbc12a803502a21dd413388bb073212cc13c405d80ba1022081c1510d62058a02ec755009e045c3d981030f72159c38786990e221b0c38488fd0e0e227c02e87bf0736084c2af8311018a22ec20088d5096600743e281c70f960adc16e844709d21cf422e82c50a310b761bc84df04930c5c1358bd4838f05f408382db067a102c0e38518820701743df87550736084c3d9839d0f920c4445d81030f9609ec1bf82e082070e743e4805d0f7e0e6c3d98755022e0c4446a801d0f8a013c2b287130cda1e4c387869911760b0c25983a302061c2447e82130abe167415b890901be0b7422384e908ba0054124851885bb058c17582dd072d0e8e109826913e20b8631182e1147d) (ReplayFast.packedGroup 6 0x2140a2404b845601d43f5836b002e021c08c826901ba0a843fd8261097a15ec11b816305ae012c19f81288233021c03a87eb0456005c08c87fb097a0b5c109834d065a08a208cc22b010e01d43f5836b002e03760e58577061a04d4274833d116a076a043c22b00ea1fac1b58017010e04643fd81cb0aee0c341c980dc82530d6c36f40dd86d6072c0218145003e044c1ac8594810f08ac0944075893201d4043822b05ae0dd4042816106be019c1a386de810f126406e407589320dac03a87fb0396263203ac1a5002e013c3f3873f0b120f4c25e857b0b1e1c6438f87210e461d64463869f0d321b0c04e825105f22aec23e817906ea290c03a85a6808b02f41cb807d0dbe011402b815b00ce043c0ff8086834b0614032419d83ce293a094cc890685046e08d81cb01ff165c0f380fe823706642cb811b033a049e14185988237028408d86df011204a409383170aad06760e58287122d0496087819d0249039e14881ec818b03c409b40c1818a0302020c0e70081043e087804082bf057c020419d84de0102029c0530081015e02b804081b3036402040a181420102068c0d100810666200804080b30164020419387fe01020c3c403008102f605e804081ab035402040d781ae0102069c0d3008106062ce82b682f7167416741758b3a0b220b3c59d051105962ce8508803f16d400f41458b72007a09bc5b7003d04c617e801e823b09f400f411384fe007a07bc303003d03c6280801e81db0b3400f40e38b7e007a01cc13d0071033602781ee818715240b3406b954601aa057c04f03ed02b62ae8226802b111c00a402386ea008a052c3dd0301020610b837080e70804039407d842e0d72038c0050239014602882aa803305ec00c405d80321fc202dc239008100f60f4801e8037006c00f400787fa00f2002c25300b6007c00080050abe01c412a8041043e1c2447e80810802165c1ab8193000e0d9c03e80a103ae09ac02e8447058d01f648b80df0185016e00282550082091c129807d06220b4400383ef00e2016c3f0800504a60954020807d06220b4400383ef00e2016c1b382750966013c2b2870911fa02941c4829b17ca117459b84450aae2dac0e680f70221029612a8041000a094c123807d06220b4400383ef00e209d4052804f0aca1c4c2fa8a7a80b7044c33b805a814b01043ab816500b50206188807d917601c203cc137003d001612a804105ae095c1298113074601f437a805702ea0a541b280a5039a0e24057802705620444002808101c6044c03e86f500ae073443780ad011201e405a8352815b273443986f5025a323c0a3838b0f7a0e7c198882e814b094c16b825707460dac12a852d03220a5402081b1020e0f14089807d0dea0d9402b8175015a323c0a38387014a066443740ad820e0d9402b81b3011212cc14881d910de0294648882f13020cf454140a587420e7c43985ef105d01f605086f480f72aec10e898f063e04c2038c01904ae0e941d1405580aa0c8414781b480d30e5c0288147036900de20d801e8033094c00c402982fe029200cc0190ec9006e13d832a8033006401488548033006c00f825710ae006400685bf03fa041c555804f0aca166c38883c50d8610ac20589f68033215c00d801f155a006409b80371052095402082fb034e06740878053015a28ba01bc01b003e04dc03d401990ae033455681070036007c027801904aa23cc47a80410f460764089880700ae051c044838d006e0ce200cc01b003e15a438886c30e1e1a6403487130c7217d4134835f003201f40f081c1038a09542cf851b00821e8c259824d100d006600d801f04d20d7c083822f01e203b4215808d012a084c3f48313078a010411f818700e2019c136805905da020400c407d845e006c3a2807c810b09ec00f401b84ae094c00d82550081006e42b801b0f46051404283970719021655487d910ae06bc042811300361e8c03183110349021655487d9010a00020d7caa904261f620d3c2d1189d05160a2814703ad069612a8397035e010208bc191071d006e000855f0b3a15642b1871304aa010409e86390e1e006c42b8117034e07ac129833113b62cbc0d2803506ae0bec4ec8278853b0da43b141b98372007a13ac13711a909b61a887d8849b0e5c1bf4013878e004a122c9f1008103ae075804083cf0fbc02041c787da01020a4c1e7003d04ee2ac817b038e1faa006c149001a09b42cb400d829204ec031832f001904ee0a4813a83ef158404e8376839301dc01941c38f2e00243d141a983c60d043fb417d872e051c044416d8ff2026e04d879682b7051c0fa41538b2e09b407fc2830b29008e16b80230e85036e13a8b7e804706c40898023060a0a5c0508057039a0e2c11c8027039101e6050815280db01b403c403384a6097c01980408187093448b40b98362010200fc0c30ffa1dc4129800910b20104348824701721f941098071003d030e12a87fc815707942608139042205fc379851b014b15a426081390e261c2431c88fd02da070c5ab8b19014a056a039c497048901063bc82530ef2095c039878d0ad21e3c055804101b607dc0be80fe8083036c3c2878f008201cc061830b03ee0df41ab40ff81b61e1438488fd00e6010422382b704d60172020c77904a601cc3c687790ad21c4c32880ff048e1ddc38488fd01b6)) (q (ReplayFast.packedGroup 6 0xe43ac80b1027a0a3402e80b9016e1fac10f87130c72094452c87cd03b2028c0878085011a019a051c26b037209c410a80a300cd02de05c81b9044a07cc06f810f04e6019c01e80f101ce07b41078a4e816b06e40bf82d701da010a01cc75901621fdc25e813d043e02dc2c587130e12194444588fd029a117c02e854b04d600e2059c07902be165a058c005014d02b603c81f0814f002c3fc406f91fa222c2a48361027e01ba051c11d018902361af80b5009a090406a80d301a21ca464780888007000c0cb817c80d701ac0778970809b0474026408181c6074203ac00500ea1fec267801d0b2901d6128826101761f3200fc0ed003d0166050879d01d5013605a823c8093152c62d403b84d600ea020c1990b2d00d644d89d6806316640fe81810b2d009e14d899d058d0096089813680432bcc2b2400d8fee00343fd401780a60102008c2af009a090c11f81cf040a01241b3801103160652008c04d00e9002e00b80310016017430b801105ae302400b80350062002c02e802101420e0c36f8193038e036463c8a4e8043302416b83750102028414b4017802e0044005805d00420c545278c09038d008600b8031001601740108025056223e452740218042004460482d706ea016436f40218062002c02e82df1705005e00b83c505e200d401880110016017460482d706ea02040c88021055e1b7a010c2b516e203ec05080270aaa03ac044819f0479005e14d8035006200443fd800b00ba005c01182d706ea02040c88c8f0dbe0abc01087eb0112076412d86f111fa228c1c0407d81421b7a032c21700b1010e0428136806b00c40218065002e00443fd84bd009e1cfc3cb8bb90d921b3446386f3006a15ec2748150806b00443fd82510f9a002c02e8c0904c200d2021c01700221fec25e8031001601743f580430f2e2ee436686f304a21f340118c0906ea29e401ac213010a0164195803480b3063c03e80bd0485010e00887fb0086084c62c4043806208ac005805d0aee0044021802305ae0dd40bd808506561a2c01ac2c1117900c600583a100b90046005805d0742004401880348023002c02e803500221e5c08f822b024500d6005805d01460c940518177006a0a2a01dc36504920a4a01ac41500761f342c28017006a03a4051800b00ba1fac1d6804f00b2191c32688c7112201c42cc881b05660d9419d407189660a0c16e8be480b31f34104800b00ba0eb409e8203043a06640468917024d00ee00b803501d2002c02e87eb075a020401d859905060d9c5c687628077084c005805d03320fac40d80c1070900d63ac8017067a0b0c09e8415001601743f3873f014e01c401d80590236076452c86330de600d42904059801601742cb828700ae016407d8b71072204bc14b403b807604f404a81011776269c18d86110c260f6447e86bf157a077c16d40a38016017400b82f305d21e5c3f58759014e028c14182d107d60d9c5b882870b2d029e142811f03e1028e051811f02a5028e17487eb05e61e5c005805d0eb2005c2cc8071878a06640388101063500c60088797139600443cb8a5100160174115806501b6059c17783eb05250046005805d027a111c00b873f014600c430f888111fa080c22f899108c222d425984bf05360a1c08f80070b320e4452783c50eb202545fd8101043a0c6c103820b070a176c0588011019d028e00b803517721b3437986d30ca21b24463889f001601740cc813d009e1f9c39f85990146165c1418287023e294448b84e912760234056821d0a8e1692051c017001601740cc81a318bd00d6005805d03322762018c017006213842748a51026e021410140318de218c436b813d009e111c00b800b00ba1f9c39f846908d60ae40aa815701ba12cc25a84bf0eb20254053851f13b62cbc52c8335006200d43f583ad05aa0a6c23086d3112219445fd821d0bc60b9c15485470a9a028c059840f07960ed2053c6d70eb2005c223804f08d6037425f84b509661af43f3873f0a2e05ac05388b50b32047c1e2810103be10b2053c0950c22002c02e8a51066e040405340dd801601743ac8095002e1bc40ea872b027a013c39f8bb90da61944101824f043a151c32e8a51010a165c195881a810f061c0ce40758486012e0c786de80171d640058017097a1fec1b581cb1169002e025879716aa1fac09e836b00161fec0e5807517720c2203ac09d0da61b4432886a30b2e0f14481400b80961e5c5aa87eb013a04f400b8159001601d410e864d11222ee4191407580961e5c09e8017009e1cfc2a3854b0412117c3e686c90d9a01d446386f30cba13a406e836e8017002c14d804b0f2e2d543f5801702b2061404e813d010e2ee422f82e9057e11142a582d905a60874018816e810f002c153804b0f2e005c09e81590b122d543f5809d009e1f9c39f86c90da61b3444f88c70ca21bcc5fd821d04a2151c10582d70bd219e415d808701ba1cf403acc8900e903762a8835503a60c04644400b80961e5c00b813d02b216245aa87eb013a013c3f3873f17ca1b2436986d10d9a227c32886a30de62fec10e8251127a151c2a5854d04160dd416b837b07ba021c2a8836900fa0a5c00588010bd20b9c31e867909ce062415d84a3029613840e94087918e06140438c890ada23c432e82bf09c2088c1714087830a0c2447880758292) (ReplayFast.packedGroup 6 0x23f40118797005a04ec6438bf9028604cc1528313004e058c01c873f0fce211411d82e7093e059419940398006032c08a40278022017400180190fce1cfc08a8263001a1a1438487130ca2222c016813b0462009a016c4bf096a09dc2a6820b041a32144bc83cf0355009e00186850e121c4c32880230e1e1a6447e888b0bea1c1c463889f012e15642748c110e7a014415c802700ee09dc0998bf90a3208b414d83350192063416a40278a8e082c1068a69038200b2011c88b012e320c095813d17f612fc25a827712ca082c1e782e68023000c000826b0046000c00287fb0d0a1c2447e826b0022004c03882a88023028c0018001007200ec00287fb02ba037c009821f0e1223f400882030b3212cc1418367122e0e44013807c8023057406f859905060d9c48b83910736004402f80448077001401c87fb02ba00ec2cc403984d6008a01bc0eb00ae1b7a011c589004500d600e8021000600ce00c801301c1007602e800300321e5c010839d0006156400c80330ace1c24445801300061fec08a81fd003a0274110403380060064010801311da0e7400187fb0fd604540fe801d013a1a1401a810906ee166c043812d095a06b2010c003003f0064053401384c2004c00f8003016215640a082c50041004e0098021800a00cc3fd401380260504001801f01621564260808d17ea01da009c003000a007c058850f0abe13043fd81810fce1cfc3f580370f2e1a140f2803304221c2437988fd0042027c00980ad156e2c6404982e6806f02c400f84c1028205fc1758163003e000c05885590982158438488fd08be111409040018002029a01ac09702020f5434287130e121c442fa888b0d8600fa00fc25f003d00960b9876e80430f442658038803f098400f8021000600143fb87fb022a00cc00e8090804300841ce80050ff601d400e810c8043007c1ce8141000a1fec0bf801d1169007e00180010501006e1538009841220040b84007812e04044b880a68007000c12f80b10042006c3ac8007000600240278141003e1fdc2608bf50391007e071801f0082017200fc0e30eb2050439f810b0fd6007c0768073004a019a00fc17f096602ba00dc2530005001e1ba8003800a007c0048003010202fa001c01f006a01740018037040602dc00d800700c60b0414e4037814e000c4ae870911fa111c00f803500ba00240cc859909660a0c4aa845d06ce04b414d814f0142308c2ab80f3008600dc1e1404381ae0e5c0444003814e00843ac803500ba007c00482bd06ca16240cc859905060c4401b8885017a0b1c36f805700b2000c0308110806b008400f80090eb2029c10f87130bea2fbc39f87e7014e027410f8709111605e455d88fd0e261944383889f009e00d4223805100861f341048077019a04cc06181050c420b9c11a86028087019410980850036010a01ac73f0fce029c10f870911161c3c34c87130ca2013c01a87cd041201dc13b80cd025a1fac17581630666138407b851b03b2011c033403580ca084c042803500870134141804300c501461538143121500e61528348806b0c44041401f800a00243fd801f006a1fec16b88ed017e029c131804f0aca1c2447e8039078a163400d8213010a0134527820f069e015201cc0a704c6019402785650e12228c47e80390966006c1098085009a293c021c06905d900d6010800b0a1e0ab405387fb0012013c131821f0e0e0b5c44f80350fd6006c021821306260144270804d05ca040c0fd81be806b0084053821f0e1e1a6425e833d0176146200fc0a701c20172004c0a300a6008404580b100f604e4055801f0012041c0f1825900ba15a40cc87130bea18e42cb8a5901c600d4415401f95d61fdc2ca8597096618d417f83b7003d024604e80ac80f7014c03d800501021fda03dc0050162022c010856900a601ec15e81990b3212cc141870911fa1c4c3288be5034204aa03dc021011602c439f87e700ba15a438488fd11161c4c328813d12ca027455e83d100f5022e0cd8052810b021412240838262045a029c05300f300143fd4053800a014a007c5690e12228c15188fd0e2617d414c846508be0f5c2248327001d014e005826302d900a61ed81010ad21c4436184310e12228c125888b0e2617d404b89af0052029414f80fd063100a61ef802880430014010404d809a019a010c02100a6020c03c81f88107014c0a48145010a093c3e6405381661fec130802180421fec03c81528043098c01082510f9a019405c831300ce014c08786df014203aa028c065028e1b7a01cc2510f9a01940538299171604b414d86df0142015c02881f500cd00a604b80b48043098c01480390372008405f40398052008401c403d81220ca201cc8ed0fee0174053875901161fac24b81f3010614dc148820f01e2293c01e812500cd008605384bd00ba013c2b08709111623f43ac809d051a00845fc845906da013c10c858b0c4100a604a8753038600e404a80290f2d025600280948053097401440bb89c2010a05bc08506bd025604a8028816b12f46404095814e098c3fd807901f2025405681f100b902b609e821f0e260ddc32881bc805300a4051c0050f2d00e605687ac8053001401480b30ff500a60588039005213242c48139016900a60d487f702720bd43798267099200a2046c0f90edd00e600280b30ff6))) (q (q (ReplayFast.packedGroup 4 0x342118970800f00340018017000e2cb408a4007802e0dac003800b000600643f38559001a00742b087130bea1c240048010800f00440018017001a143c2af800b06d6006400987fb0302001c07f401780060dac00f401183361dbc005c00306d60064005801102d21624001836b00320034058816d0fce00a408a4011800615ec1b5800d004200d42ac843c801b000c0088019014e004402e8003001a15a400d801700061564006801100321f9c39f81150ad21c2400d80a50046222c389865108b60532011cc8311fa222c037803d00fd005e00b88868037000c0088019001a04542b487090e2617d43f380230011005e38488fd0e2619445f283730255002609e80030ab2004c641809d00ee2a8c004400d800600340088032801b023400180110032004c01187fb02be00343cb873f0fce009c01687cd0626006c09d8045002e019a00dc0030d0a1c2444587130ca2004c13b854d003625e2016c0030022006404e86850e12222c01187e704661c4c2fa8707118e156456e806a804f000c0088019013a0034342870f0d321c2444587130bea194438388c70026008c39f87e70ab203d402d89d5036e0c4c3e6820915d2237c13b80cd00d9008e001801100321cfc3f3805d0026045404b8263001a143c342824f0e261c243e686511116) (ReplayFast.packedGroup 3 0x3d4007800b037602a2007c003001a1a1438985f5000e00440074015800a12cc03c84bd018e005c2238013001a026c0ee84c70972000c2bd855f02ea15642b187070e261c24388825105ae227c463865111fa1b0c00a858d18b60454009873f09660034001802b041a023c10e812d036a06b402b804a802f004c006809b0abe000c0ba8345060e026c00982d7067e019c03486de802b131c25c84b30006156400680130fd60424270826514da3122008c21b01510026001800d0d0a111c2ac8707113e00bc128870911fa1c4c2fa88c70af60f241eb858d002a06ec0728009063a27bc63784ef0305002e02480988013)) (q (ReplayFast.packedGroup 2 0x66c00680030ab2159438985f517de0012003c005000600341318024800b000c0008007000a1f9a003c00700ba003400980030abe00240cc80308013001400a80790016000c08a8009110d002e006809b0e7e00540018079000e017400981150d0a221c389870905ae0f141e486510bea23f419f807d006e) (ReplayFast.packedGroup 0 0x18001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296215 : (runProg 6 (evenMask 217) (s2296215,get4 s2296215 0) p2296215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h26 h28 h30 h44 h50 h52 h58 h64 h75 h90 h91 h96 h107 h122 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2296215 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4083,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1227,Z2374,Z3384⟩,⟨(R u71 Z368 71),(R u30 Z1608 30),(R Z2644 u123 123),Z3658⟩,⟨Z771,(R u37 Z1906 37),Z2841,Z3839⟩,⟨Z1021,Z2150,(R u57 Z3116 57),Z3969⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4103,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u91 (R u75 Z1373 75) 91),Z2437,Z3460⟩,⟨Z484,(R u50 Z1726 50),(R u37 Z2703 37),Z3712⟩,⟨(R u65 Z847 65),Z1957,(R (R Z2885 u52 52) u64 64),Z3877⟩,⟨Z1106,(R u107 Z2252 107),Z3230,Z3989⟩⟩,⟨⟨⟨Z179,Z4125,Z179,Z179⟩,(R (R Z1497 u94 94) u125 125),Z2486,Z3545⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R Z1814 u67 67),(R u50 Z2766 50),Z3761⟩,⟨(R u50 (R u26 Z882 26) 50),Z2031,(R u57 Z2922 57),Z3915⟩,⟨(R u7 Z1146 7),(R u101 Z2320 101),Z3293,Z4010⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4151,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u30 (R u26 Z1518 26) 30),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3613⟩,⟨Z696,(R u37 Z1874 37),Z2806,Z3803⟩,⟨(R u91 Z948 91),(R u57 Z2074 57),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),(R Z3949 u76 76)⟩,⟨Z1191,Z2353,Z3321,Z4062⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4089,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,(R u57 (R u26 Z1242 26) 57),Z2380,Z3390⟩,⟨(R u1 Z392 1),(R (R Z1631 u28 28) u64 64),Z2679,Z3665⟩,⟨Z778,(R u37 Z1911 37),Z2856,Z3859⟩,⟨(R Z1044 u5 5),(R Z2168 u122 122),Z3158,Z3975⟩⟩,⟨⟨⟨Z87,Z4109,Z87,Z87⟩,(R (R u91 Z1389 91) u123 123),(R Z2457 u44 44),Z3501⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),Z1734,(R u101 Z2736 101),Z3738⟩,⟨(R u65 Z856 65),(R u37 (R u7 Z1973 7) 37),Z2894,Z3881⟩,⟨Z1115,Z2260,(R Z3234 u64 64),Z3995⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z4129,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,(R u30 Z1502 30),(R u57 (R u50 Z2493 50) 57),Z3564⟩,⟨(R u30 Z664 30),(R (R Z1839 u44 44) u52 52),(R u50 Z2771 50),Z3775⟩,⟨(R (R Z912 u90 90) u114 114),Z2049,(R u57 Z2926 57),Z3931⟩,⟨(R u71 Z1163 71),Z2332,Z3301,Z4015⟩⟩,⟨⟨⟨Z334,Z4160,Z334,Z334⟩,Z1553,(R Z2615 u52 52),Z3617⟩,⟨(R Z703 u94 94),(R u37 (R Z1888 u5 5) 37),Z2811,Z3821⟩,⟨Z970,(R u121 (R u107 Z2102 107) 121),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z3955 u76 76)⟩,⟨Z1199,Z2359,Z3327,(R Z4066 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4095,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u57 Z1254 57),Z2392,Z3433⟩,⟨Z444,(R u37 (R u1 Z1678 1) 37),Z2683,Z3689⟩,⟨(R (R (R Z809 u76 76) u79 79) u96 96),(R u101 Z1933 101),Z2862,Z3863⟩,⟨Z1058,(R u107 (R u75 Z2200 75) 107),Z3198,Z3979⟩⟩,⟨⟨⟨Z141,Z4113,Z141,Z141⟩,(R u30 Z1449 30),(R (R Z2461 u44 44) u64 64),Z3509⟩,⟨Z599,Z1756,(R Z2748 u125 125),Z3752⟩,⟨(R u50 Z868 50),(R u101 (R u71 Z1999 71) 101),Z2907,Z3885⟩,⟨(R Z1126 u94 94),Z2276,Z3246,Z4001⟩⟩,⟨⟨⟨Z285,Z4135,Z285,Z285⟩,(R u30 (R u26 Z1507 26) 30),(R u121 Z2529 121),Z3570⟩,⟨Z679,(R (R Z1844 u44 44) u52 52),Z2783,Z3782⟩,⟨Z917,Z2054,(R u121 Z2942 121),(R Z3939 u76 76)⟩,⟨(R u71 Z1171 71),Z2340,(R Z3312 u96 96),Z4052⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4164,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1568,Z2621,Z3632⟩,⟨(R u7 Z725 7),(R u101 Z1892 101),Z2819,Z3827⟩,⟨(R (R Z995 u28 28) u52 52),Z2126,Z3098,(R Z3959 u76 76)⟩,⟨Z1203,Z2366,Z3335,(R Z4070 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4099,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u30 (R u26 Z1293 26) 30),(R u107 Z2414 107),Z3439⟩,⟨(R u26 Z454 26),(R u101 (R u65 Z1704 65) 101),Z2693,Z3703⟩,⟨Z833,(R u101 Z1938 101),(R (R Z2880 u52 52) u64 64),Z3873⟩,⟨Z1076,(R u107 (R u75 Z2214 75) 107),(R (R (R Z3209 u94 94) u122 122) u125 125),Z3985⟩⟩,⟨⟨⟨Z160,Z4119,Z160,Z160⟩,Z1487,Z2480,Z3515⟩,⟨(R Z623 u5 5),Z1765,(R u50 Z2758 50),Z3757⟩,⟨(R u50 Z877 50),Z2025,Z2911,Z3899⟩,⟨(R u7 Z1135 7),(R u101 Z2307 101),(R (R Z3260 u123 123) u125 125),Z4005⟩⟩,⟨⟨⟨Z293,Z4139,Z293,Z293⟩,(R u30 Z1514 30),(R u50 Z2551 50),Z3603⟩,⟨Z685,Z1868,Z2795,Z3787⟩,⟨(R Z938 u27 27),Z2058,(R u57 Z3000 57),(R (R Z3945 u76 76) u96 96)⟩,⟨Z1182,Z2344,(R Z3316 u96 96),Z4056⟩⟩,⟨⟨(R u71 Z363 71),(R u91 Z1590 91),Z2632,Z3651⟩,⟨Z765,(R u101 Z1899 101),Z2833,Z3831⟩,⟨Z1017,(R (R Z2141 u44 44) u58 58),(R (R Z3102 u122 122) u123 123),(R Z3965 u96 96)⟩,⟨Z1215,Z2370,Z3352,(R Z4076 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4084,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1232 u96 96),Z2375,Z3385⟩,⟨(R u71 Z369 71),(R u30 Z1609 30),(R Z2645 u123 123),Z3660⟩,⟨Z775,(R u37 Z1907 37),Z2843,Z3840⟩,⟨Z1022,(R Z2164 u122 122),(R u57 Z3117 57),Z3970⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4104,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 (R u75 Z1375 75) 91),Z2439,Z3469⟩,⟨(R (R (R Z487 u73 73) u76 76) u90 90),(R u50 Z1728 50),Z2722,Z3713⟩,⟨(R u65 Z849 65),Z1958,Z2886,Z3878⟩,⟨Z1108,(R u107 Z2254 107),Z3231,Z3990⟩⟩,⟨⟨⟨Z180,Z4126,Z180,Z180⟩,(R (R Z1498 u94 94) u125 125),Z2487,Z3547⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z1818,Z2767,Z3762⟩,⟨(R u50 (R u26 Z884 26) 50),Z2033,(R u57 Z2923 57),Z3918⟩,⟨(R u7 Z1148 7),(R Z2325 u125 125),Z3295,Z4012⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4152,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u30 (R u26 Z1519 26) 30),(R (R u50 Z2566 50) u58 58),Z3614⟩,⟨(R Z699 u94 94),(R u37 Z1875 37),Z2807,Z3810⟩,⟨(R u91 Z952 91),(R Z2086 u43 43),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),(R Z3950 u76 76)⟩,⟨Z1193,Z2354,Z3322,Z4063⟩⟩⟩,⟨⟨⟨⟨Z35,Z4090,Z35,Z35⟩,(R u57 (R u26 Z1244 26) 57),Z2382,Z3401⟩,⟨(R Z410 u11 11),(R u37 (R u1 Z1666 1) 37),Z2680,Z3666⟩,⟨Z780,(R u37 Z1913 37),Z2857,Z3860⟩,⟨(R Z1047 u5 5),(R Z2169 u122 122),(R u30 Z3168 30),Z3976⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4110,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u91 Z1429 91),(R (R Z2458 u44 44) u64 64),Z3505⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),Z1749,(R u101 Z2738 101),Z3739⟩,⟨Z859,(R u37 (R u7 Z1974 7) 37),Z2896,Z3882⟩,⟨(R Z1123 u94 94),Z2261,(R Z3235 u64 64),Z3996⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4130,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,(R u30 Z1503 30),(R u57 (R u50 Z2497 50) 57),Z3566⟩,⟨(R u30 Z668 30),(R Z1840 u44 44),(R u50 Z2772 50),Z3776⟩,⟨(R (R Z914 u90 90) u114 114),Z2050,(R u57 Z2927 57),Z3933⟩,⟨(R u71 Z1165 71),Z2333,Z3302,Z4016⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4161,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1557,(R Z2616 u52 52),Z3618⟩,⟨(R Z704 u94 94),(R u101 Z1889 101),Z2813,Z3823⟩,⟨Z976,Z2117,Z3095,(R Z3956 u76 76)⟩,⟨Z1200,Z2361,Z3328,(R Z4067 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4096,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u121 (R u91 Z1274 91) 121),(R Z2404 u43 43),Z3434⟩,⟨(R u26 Z450 26),(R u101 (R u65 Z1692 65) 101),Z2690,Z3690⟩,⟨Z811,(R u101 Z1934 101),Z2863,Z3864⟩,⟨Z1067,(R u107 (R u75 Z2203 75) 107),(R (R Z3205 u122 122) u125 125),Z3980⟩⟩,⟨⟨⟨Z155,Z4114,Z155,Z155⟩,(R u30 Z1450 30),Z2463,Z3510⟩,⟨Z603,(R Z1759 u114 114),Z2753,Z3753⟩,⟨(R u50 (R u26 Z873 26) 50),(R u101 (R u71 Z2000 71) 101),Z2908,Z3886⟩,⟨(R Z1127 u94 94),(R u37 Z2278 37),Z3247,(R Z4002 u96 96)⟩⟩,⟨⟨⟨Z287,Z4136,Z287,Z287⟩,(R u30 (R u26 Z1511 26) 30),(R u121 Z2532 121),Z3589⟩,⟨Z680,Z1865,Z2788,Z3783⟩,⟨Z918,Z2055,(R u121 Z2943 121),(R Z3940 u76 76)⟩,⟨(R u71 Z1172 71),Z2341,(R Z3313 u96 96),Z4053⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4165,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1569,Z2623,Z3635⟩,⟨(R Z728 u11 11),(R u101 Z1895 101),Z2824,Z3828⟩,⟨(R (R Z996 u28 28) u52 52),Z2135,(R (R Z3099 u122 122) u123 123),Z3960⟩,⟨Z1205,Z2367,Z3337,(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4100,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u30 (R u26 Z1305 26) 30),(R u107 Z2420 107),Z3443⟩,⟨Z455,Z1712,(R Z2696 u114 114),Z3707⟩,⟨(R u65 Z840 65),(R u101 Z1939 101),(R (R Z2881 u52 52) u64 64),Z3874⟩,⟨(R u30 Z1087 30),(R (R u107 Z2217 107) u123 123),(R (R Z3210 u94 94) u122 122),Z3986⟩⟩,⟨⟨⟨Z161,Z4122,Z161,Z161⟩,(R Z1494 u94 94),Z2482,Z3519⟩,⟨(R Z624 u5 5),(R Z1787 u43 43),(R u50 Z2760 50),Z3758⟩,⟨(R u26 Z878 26),Z2026,(R u57 Z2919 57),Z3901⟩,⟨(R u7 Z1137 7),(R u101 Z2311 101),(R (R Z3263 u123 123) u125 125),Z4006⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4148,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u30 Z1515 30),(R u50 Z2560 50),Z3604⟩,⟨Z687,Z1869,Z2799,Z3789⟩,⟨(R Z943 u27 27),Z2061,(R u57 Z3001 57),(R Z3946 u76 76)⟩,⟨Z1186,Z2345,Z3317,Z4058⟩⟩,⟨⟨(R u71 Z365 71),(R u91 Z1592 91),Z2633,Z3653⟩,⟨Z768,(R u101 Z1901 101),Z2834,Z3832⟩,⟨Z1018,(R Z2142 u58 58),(R u57 Z3106 57),Z3966⟩,⟨Z1220,Z2371,Z3359,(R Z4077 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4085,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1233 u96 96),Z2376,Z3386⟩,⟨(R u71 Z370 71),Z1614,(R Z2646 u123 123),Z3661⟩,⟨Z776,(R u37 Z1908 37),Z2850,Z3854⟩,⟨Z1023,(R Z2166 u122 122),(R u57 Z3118 57),Z3971⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4105,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u91 (R u75 Z1381 75) 91),Z2444,Z3486⟩,⟨(R (R (R Z490 u73 73) u76 76) u90 90),(R u50 Z1729 50),(R u101 Z2729 101),Z3715⟩,⟨(R u65 Z853 65),(R u37 (R u7 Z1962 7) 37),Z2887,Z3879⟩,⟨Z1109,(R u107 Z2255 107),(R Z3232 u64 64),Z3992⟩⟩,⟨⟨⟨Z183,Z4127,Z183,Z183⟩,(R Z1499 u125 125),Z2488,Z3550⟩,⟨Z652,Z1819,Z2768,Z3763⟩,⟨Z891,Z2034,(R u57 Z2924 57),Z3921⟩,⟨(R u7 Z1149 7),Z2329,Z3296,Z4013⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4158,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u30 Z1520 30),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3615⟩,⟨(R Z701 u94 94),(R u37 Z1876 37),Z2808,Z3813⟩,⟨(R u91 Z958 91),(R u121 (R u107 Z2093 107) 121),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),(R Z3951 u76 76)⟩,⟨Z1195,Z2356,Z3324,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4093,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u57 (R u26 Z1245 26) 57),Z2385,Z3410⟩,⟨Z440,(R u37 (R u1 Z1672 1) 37),Z2681,Z3670⟩,⟨Z782,Z1931,Z2858,Z3861⟩,⟨Z1051,(R u107 Z2197 107),(R u30 Z3178 30),Z3977⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4111,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z2459 u64 64),Z3506⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),Z1751,(R u101 Z2742 101),Z3745⟩,⟨Z864,(R u101 (R u71 Z1988 71) 101),Z2903,Z3883⟩,⟨(R Z1124 u94 94),Z2263,(R Z3236 u64 64),Z3997⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4131,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u30 (R u26 Z1505 26) 30),(R u57 Z2499 57),Z3568⟩,⟨(R u30 Z671 30),(R (R Z1842 u44 44) u52 52),Z2777,Z3778⟩,⟨(R (R Z915 u90 90) u114 114),Z2052,(R u57 Z2928 57),Z3935⟩,⟨(R u71 Z1167 71),Z2335,Z3304,(R Z4050 u96 96)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4162,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1562,(R Z2618 u52 52),Z3619⟩,⟨(R u7 Z713 7),(R u101 Z1890 101),Z2815,Z3825⟩,⟨(R (R Z992 u28 28) u52 52),Z2122,Z3096,(R Z3957 u76 76)⟩,⟨Z1201,Z2362,Z3331,(R Z4068 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4097,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u121 (R u91 Z1276 91) 121),(R u107 Z2409 107),Z3436⟩,⟨(R u26 Z452 26),(R u101 (R u65 Z1698 65) 101),Z2691,Z3691⟩,⟨(R u1 Z814 1),(R u101 Z1936 101),Z2869,Z3866⟩,⟨(R Z1072 u69 69),(R u107 (R u75 Z2205 75) 107),(R (R (R Z3206 u94 94) u122 122) u125 125),Z3983⟩⟩,⟨⟨⟨Z158,Z4115,Z158,Z158⟩,(R u30 Z1457 30),Z2464,Z3512⟩,⟨(R Z620 u5 5),(R Z1761 u114 114),(R u50 Z2754 50),Z3754⟩,⟨(R u26 Z875 26),Z2011,Z2909,(R Z3895 u76 76)⟩,⟨(R Z1128 u94 94),Z2299,(R (R Z3258 u123 123) u125 125),Z4003⟩⟩,⟨⟨⟨Z289,Z4137,Z289,Z289⟩,(R u30 (R u26 Z1512 26) 30),(R Z2537 u114 114),Z3601⟩,⟨Z682,Z1866,Z2793,Z3784⟩,⟨Z921,Z2056,(R u121 Z2944 121),(R Z3941 u76 76)⟩,⟨(R u71 Z1174 71),Z2342,(R Z3314 u96 96),Z4054⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4166,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1574 u27 27),Z2626,Z3644⟩,⟨Z758,(R u101 Z1896 101),Z2829,Z3829⟩,⟨Z1014,(R (R Z2138 u44 44) u58 58),(R (R Z3100 u122 122) u123 123),Z3961⟩,⟨Z1209,Z2368,Z3339,(R Z4074 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4101,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z2432 u79 79),Z3445⟩,⟨(R u26 Z456 26),Z1723,(R Z2699 u114 114),Z3708⟩,⟨(R u65 Z843 65),(R u101 Z1940 101),(R Z2883 u64 64),Z3875⟩,⟨Z1103,(R u107 Z2250 107),Z3211,Z3987⟩⟩,⟨⟨⟨Z163,Z4123,Z163,Z163⟩,(R (R Z1495 u94 94) u125 125),Z2483,Z3521⟩,⟨Z635,(R Z1791 u43 43),(R u50 Z2764 50),Z3759⟩,⟨(R u50 (R u26 Z879 26) 50),Z2028,(R u57 Z2920 57),Z3907⟩,⟨(R u7 Z1139 7),(R u101 Z2313 101),Z3291,Z4007⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4149,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u30 Z1516 30),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3610⟩,⟨Z689,Z1870,(R Z2800 u114 114),Z3792⟩,⟨(R u91 Z945 91),Z2064,(R u57 Z3010 57),(R Z3947 u76 76)⟩,⟨Z1187,Z2346,Z3318,Z4060⟩⟩,⟨⟨(R u71 Z366 71),Z1594,(R Z2641 u123 123),Z3654⟩,⟨Z769,(R u101 (R Z1904 u69 69) 101),Z2837,Z3833⟩,⟨Z1019,(R (R Z2143 u44 44) u58 58),(R u57 Z3110 57),Z3967⟩,⟨Z1221,Z2372,Z3376,(R Z4078 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4086,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1235,Z2377,Z3388⟩,⟨Z386,(R u30 Z1620 30),Z2678,Z3663⟩,⟨Z777,(R u37 Z1910 37),Z2855,Z3858⟩,⟨Z1038,(R Z2167 u122 122),(R u57 Z3123 57),Z3973⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4107,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u91 (R u75 Z1384 75) 91),(R (R Z2456 u44 44) u64 64),Z3500⟩,⟨(R (R Z567 u11 11) u28 28),(R u50 Z1732 50),(R u101 Z2732 101),Z3733⟩,⟨(R u65 Z854 65),(R u37 (R u7 Z1971 7) 37),Z2891,Z3880⟩,⟨Z1112,(R u107 Z2257 107),(R Z3233 u64 64),Z3994⟩⟩,⟨⟨⟨Z186,Z4128,Z186,Z186⟩,(R u30 (R u26 Z1501 26) 30),(R u57 (R u50 Z2490 50) 57),Z3563⟩,⟨Z653,Z1831,(R u50 Z2770 50),Z3764⟩,⟨Z902,Z2048,(R u57 Z2925 57),Z3925⟩,⟨(R u71 Z1161 71),Z2330,Z3298,Z4014⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z4159,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,(R u30 Z1524 30),Z2594,Z3616⟩,⟨(R Z702 u94 94),(R u37 Z1885 37),Z2810,Z3820⟩,⟨(R Z966 u67 67),(R u121 Z2096 121),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),(R Z3953 u76 76)⟩,⟨Z1197,Z2358,Z3325,(R Z4065 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4094,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 Z1253 57),Z2386,Z3432⟩,⟨(R u26 Z443 26),(R u37 (R u1 Z1677 1) 37),Z2682,Z3675⟩,⟨Z799,(R u101 Z1932 101),Z2859,Z3862⟩,⟨Z1054,(R u107 Z2198 107),(R (R Z3179 u58 58) u64 64),Z3978⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4112,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1447,(R (R Z2460 u44 44) u64 64),Z3508⟩,⟨(R (R Z572 u28 28) u44 44),Z1753,(R u101 Z2745 101),Z3746⟩,⟨(R u26 Z866 26),(R u101 (R u71 Z1997 71) 101),Z2906,Z3884⟩,⟨Z1125,Z2266,Z3245,Z3998⟩⟩,⟨⟨⟨Z284,Z4133,Z284,Z284⟩,(R u30 (R u26 Z1506 26) 30),(R u121 Z2525 121),Z3569⟩,⟨Z674,(R (R Z1843 u44 44) u52 52),Z2781,Z3780⟩,⟨(R (R Z916 u90 90) u114 114),Z2053,(R (R u57 Z2929 57) u58 58),Z3937⟩,⟨(R u71 Z1169 71),Z2336,Z3307,Z4051⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4163,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1563,(R Z2619 u52 52),Z3620⟩,⟨(R u7 Z714 7),(R u101 Z1891 101),Z2817,Z3826⟩,⟨(R (R Z994 u28 28) u52 52),Z2124,Z3097,(R Z3958 u76 76)⟩,⟨Z1202,Z2365,Z3333,(R Z4069 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4098,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 Z1279 121),Z2411,Z3437⟩,⟨Z453,(R u101 (R u65 Z1703 65) 101),Z2692,Z3696⟩,⟨(R u1 Z825 1),(R u101 Z1937 101),Z2875,Z3868⟩,⟨(R Z1075 u69 69),(R u107 (R u75 Z2211 75) 107),(R (R (R Z3207 u94 94) u122 122) u125 125),(R Z3984 u96 96)⟩⟩,⟨⟨⟨Z159,Z4118,Z159,Z159⟩,Z1473,Z2475,Z3514⟩,⟨(R Z621 u5 5),(R Z1763 u114 114),Z2755,Z3756⟩,⟨Z876,Z2022,Z2910,Z3897⟩,⟨Z1129,(R u101 Z2304 101),(R (R Z3259 u123 123) u125 125),Z4004⟩⟩,⟨⟨⟨Z290,Z4138,Z290,Z290⟩,(R u30 (R u26 Z1513 26) 30),(R u50 Z2548 50),Z3602⟩,⟨Z683,Z1867,Z2794,Z3786⟩,⟨Z924,Z2057,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R Z3944 u76 76)⟩,⟨(R u71 Z1175 71),Z2343,(R Z3315 u96 96),Z4055⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4167,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1579 u27 27),Z2627,Z3645⟩,⟨Z764,(R u101 Z1898 101),Z2832,Z3830⟩,⟨Z1016,(R (R Z2140 u44 44) u58 58),(R (R Z3101 u122 122) u123 123),Z3964⟩,⟨Z1212,Z2369,Z3351,(R Z4075 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4102,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 (R u75 Z1370 75) 91),Z2435,Z3452⟩,⟨(R u26 Z460 26),(R u50 Z1724 50),Z2700,Z3710⟩,⟨(R u65 Z845 65),(R u101 Z1941 101),(R (R Z2884 u52 52) u64 64),Z3876⟩,⟨Z1105,(R u107 Z2251 107),Z3227,Z3988⟩⟩,⟨⟨⟨Z164,Z4124,Z164,Z164⟩,(R (R Z1496 u94 94) u125 125),Z2485,Z3524⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R u107 Z1799 107),(R u50 Z2765 50),Z3760⟩,⟨(R u50 Z880 50),Z2029,(R u57 Z2921 57),(R Z3909 u96 96)⟩,⟨(R u7 Z1143 7),(R u101 Z2317 101),Z3292,Z4008⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4150,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u30 (R u26 Z1517 26) 30),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3612⟩,⟨Z693,(R u37 Z1873 37),(R Z2802 u114 114),Z3801⟩,⟨Z947,(R u57 Z2070 57),Z3052,(R Z3948 u76 76)⟩,⟨Z1189,Z2348,Z3319,Z4061⟩⟩,⟨⟨(R u71 Z367 71),(R u91 Z1597 91),(R Z2642 u123 123),Z3656⟩,⟨Z770,Z1905,Z2839,Z3835⟩,⟨Z1020,Z2147,(R u57 Z3111 57),Z3968⟩,⟨Z1224,Z2373,Z3382,Z4082⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296215 ok2296215)
