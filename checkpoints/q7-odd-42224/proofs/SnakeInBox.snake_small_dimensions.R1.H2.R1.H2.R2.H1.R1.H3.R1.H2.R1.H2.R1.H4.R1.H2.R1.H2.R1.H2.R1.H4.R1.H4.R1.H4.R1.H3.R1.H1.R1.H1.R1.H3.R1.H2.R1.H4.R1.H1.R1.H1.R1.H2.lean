import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s2482507 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (lf 15637815463) (lf 15570878660) (lf 8523735087)) (node (node (lf 5436088337) (lf 126454307012636) (lf 5436088337) (lf 5436088337)) (lf 35737416622125) (lf 51132995624981) (lf 8523833435)) (node (node (lf 120409073885339) (lf 125357211287616) (lf 120409073885339) (lf 120409073885339)) (lf 11585104751532957909034) (lf 69825364451415) (lf 3285391)) (node (lf 12953329821) (lf 140200686117039) (lf 1062977070777794724) (lf 3522875))) (node (node (node (lf 4630814725) (lf 3473791) (lf 4630814725) (lf 4630814725)) (lf 129205167055019) (lf 1925315) (lf 1657385143260479568)) (node (node (lf 14161191059) (lf 138550008840236) (lf 14161191059) (lf 14161191059)) (lf 1466419) (lf 9076798001593970114710) (lf 208915598884956)) (node (node (lf 121506572230805) (lf 15435874371) (lf 121506572230805) (lf 121506572230805)) (lf 106115557187741) (lf 53332690051105) (lf 3326223)) (node (lf 11208532131) (lf 35738356162593) (lf 7047274597) (lf 3244363))) (node (node (node (lf 24740957888517) (lf 1597575) (lf 24740957888517) (lf 24740957888517)) (lf 130304007577771) (lf 14832738445) (lf 2056439)) (node (node (lf 10537312389) (lf 102266795671606) (lf 10537312389) (lf 10537312389)) (lf 12550824083) (lf 14967070875) (lf 69827243663455)) (node (node (lf 2080595991) (lf 16912449615) (lf 2080595991) (lf 2080595991)) (lf 139100905971869) (lf 1153045214564941984) (lf 3178789)) (node (lf 10773348923200854310916) (lf 1153027620231151776) (lf 9224444023324234498218) (lf 3277151))) (node (node (node (lf 647199) (lf 16912539772) (lf 647199) (lf 647199)) (lf 7449468971) (lf 12396644407632502292496) (lf 8523800679)) (node (node (lf 118209782210711) (lf 12482895930) (lf 118209782210711) (lf 118209782210711)) (lf 11437260579116744491030) (lf 139103322218715) (lf 9445881521099197104318)) (node (node (lf 1318945) (lf 126458870415456) (lf 1318945) (lf 1318945)) (lf 34638576148527) (lf 15772442787) (lf 3178801)) (node (lf 125906229436549) (lf 11953868503918561476612) (lf 110016824868412175078228012) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (lf 15570616484) (lf 745549) (lf 131407411994799)) (node (node (lf 14026940557) (lf 100067101294636) (lf 14026940557) (lf 14026940557)) (lf 4362477613) (lf 12544200348022960848916) (lf 16980599019)) (node (node (lf 981886983952629915) (lf 647235) (lf 981886983952629915) (lf 981886983952629915)) (lf 94905178124557991190806554) (lf 140202833862875) (lf 3350935)) (node (lf 123708011454621) (lf 140200551866551) (lf 108203214782563847118798886) (lf 3408193))) (node (node (node (lf 11074183301) (lf 11543085063) (lf 11074183301) (lf 11074183301)) (lf 1053944579064430763) (lf 6241787981) (lf 1657384043480219696)) (node (node (lf 14161240211) (lf 105565196386356) (lf 14161240211) (lf 14161240211)) (lf 3557187603) (lf 1794139) (lf 141304224768189)) (node (node (lf 121508719730829) (lf 17046683715) (lf 121508719730829) (lf 121508719730829)) (lf 139100906021045) (lf 53332555735073) (lf 3277079)) (node (lf 11476983971) (lf 1441187619047604256) (lf 15638257893) (lf 3457357))) (node (node (node (lf 95118293082253) (lf 1695879) (lf 95118293082253) (lf 95118293082253)) (lf 130303739076749) (lf 663631) (lf 2056419)) (node (node (lf 810733704834072708) (lf 12214460470) (lf 810733704834072708) (lf 810733704834072708)) (lf 169328347856916) (lf 1810525) (lf 14093884496544902398014)) (node (node (lf 6375858207) (lf 14362001492) (lf 6375858207) (lf 6375858207)) (lf 9298023808194401632412) (lf 1859683) (lf 3211559)) (node (lf 99517413499043) (lf 1597507) (lf 7315742765) (lf 3490145))) (node (node (node (lf 1302673) (lf 98966515908636) (lf 1302673) (lf 1302673)) (lf 11879702699) (lf 1008921229322190992) (lf 17114783959)) (node (node (lf 10738647188) (lf 123157785346106) (lf 10738647188) (lf 10738647188)) (lf 11437512784544503480342) (lf 123709890863261) (lf 141304359002305)) (node (node (lf 35736342732817) (lf 138553766936676) (lf 35736342732817) (lf 35736342732817)) (lf 69823216705567) (lf 59930430971973) (lf 3424565)) (node (lf 56628540203047) (lf 15369543813) (lf 139104127590605) (lf 3441009)))) (node (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (lf 32438747504683) (lf 12175328519692063703106) (lf 1144045712696787118)) (node (node (lf 936845490254913676) (lf 13087637548) (lf 936845490254913676) (lf 936845490254913676)) (lf 11879702701) (lf 122609976631495) (lf 17114816731)) (node (node (lf 51129505521691) (lf 688195) (lf 51129505521691) (lf 51129505521691)) (lf 7010609527555859234970) (lf 140202699612375) (lf 3514795)) (node (lf 123708011454609) (lf 140200551833759) (lf 9076870068535266394310) (lf 3522881))) (node (node (node (lf 1105927) (lf 12214255623) (lf 1105927) (lf 1105927)) (lf 26941055082509) (lf 100344827939109294114897932) (lf 974899)) (node (node (lf 46732801122323) (lf 13893009460) (lf 46732801122323) (lf 46732801122323)) (lf 12282405043) (lf 6376087579) (lf 141304224522429)) (node (node (lf 8117414157133615939724) (lf 14362001487) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557138605) (lf 141302345490653) (lf 3293467)) (node (lf 1351717) (lf 106115691421857) (lf 7449960491) (lf 3260753))) (node (node (node (lf 112711552966797) (lf 14362402902) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488486540) (lf 1712335) (lf 1859763)) (node (node (lf 10256777031044682629126) (lf 123157516910646) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 103915996995733) (lf 68725987057749) (lf 141304358985951)) (node (node (lf 14966595743) (lf 16912449620) (lf 14966595743) (lf 14966595743)) (lf 35738356244527) (lf 7181492323) (lf 3162411)) (node (lf 11611185285) (lf 811075) (lf 7315693645) (lf 3391845))) (node (node (node (lf 1433735) (lf 10469531676) (lf 1433735) (lf 1433735)) (lf 11745452199) (lf 5704933395) (lf 16577650871)) (node (node (lf 1310868) (lf 139650460008506) (lf 1310868) (lf 1310868)) (lf 105015642742935) (lf 1008927827197264028) (lf 141304291885248)) (node (node (lf 10625756967207516225552) (lf 139654889193596) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 96114251522628260181950494) (lf 13134568226422339960868) (lf 3359031)) (node (lf 12282290339) (lf 15503909063) (lf 1135037413930598604) (lf 3359091)))) (node (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (lf 10994736881380318601250) (lf 1925325) (lf 7449976881)) (node (node (lf 1812127763) (lf 117659287601196) (lf 1812127763) (lf 1812127763)) (lf 11879686289) (lf 999917328870719638) (lf 2072701)) (node (node (lf 88521223397525) (lf 15033172035) (lf 88521223397525) (lf 88521223397525)) (lf 9224218816401005428890) (lf 9371954918371161129118) (lf 3211535)) (node (lf 2885984291) (lf 9371810785588751483038) (lf 9076870068535266164902) (lf 3342661))) (node (node (node (lf 1237127) (lf 12885426183) (lf 1237127) (lf 1237127)) (lf 11068532859376786243596) (lf 14832738501) (lf 811091)) (node (node (lf 10182981046450943836164) (lf 125356405981236) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12550856883) (lf 16846135515) (lf 1153060609606779068)) (node (node (lf 2214846491) (lf 15301640271) (lf 2214846491) (lf 2214846491)) (lf 139101174472877) (lf 123709890896033) (lf 3178785)) (node (lf 29140078338053) (lf 141300197728433) (lf 16040943843) (lf 3490133))) (node (node (node (lf 918828892453707908) (lf 15301927012) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719403) (lf 1712209) (lf 1040503)) (node (node (lf 12282224791) (lf 139650191573046) (lf 12282224791) (lf 12282224791)) (lf 99517749035156) (lf 51132995575837) (lf 141304358756543)) (node (node (lf 12819095703) (lf 126458199326806) (lf 12819095703) (lf 12819095703)) (lf 35738356211743) (lf 15772459235) (lf 3326251)) (node (lf 15369281669) (lf 1859779) (lf 7315497005) (lf 3359079))) (node (node (node (lf 927837191354318982) (lf 10469670940) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452263) (lf 981902380672499858) (lf 8389615723)) (node (node (lf 50031738724379) (lf 13893107776) (lf 50031738724379) (lf 50031738724379)) (lf 1107986125593821334) (lf 1826911) (lf 3162371)) (node (lf 12953329823) (lf 140200686117051) (lf 1062977070778040484) (lf 3522871)) (node (lf 15503646887) (lf 15638077637) (lf 7449960551) (lf 3252619))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473785) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11812520100) (lf 15570960582) (lf 69826438291503)) (node (node (lf 5436219409) (lf 138548935098396) (lf 5436219409) (lf 5436219409)) (lf 3288719405) (lf 6241820741) (lf 8523833403)) (node (node (lf 120409073868947) (lf 126456722931776) (lf 120409073868947) (lf 120409073868947)) (lf 11585104751532957909018) (lf 69825364418591) (lf 3293443)) (node (lf 15100813469) (lf 140200686117023) (lf 1892455) (lf 3277119))) (node (node (node (lf 10000375941) (lf 3539327) (lf 10000375941) (lf 10000375941)) (lf 129205167022243) (lf 1925339) (lf 1657385143260479536)) (node (node (lf 10403111059) (lf 139649520484396) (lf 10403111059) (lf 10403111059)) (lf 3691421747) (lf 712789) (lf 1711436586065690716)) (node (node (lf 121508719763613) (lf 15436636262) (lf 121508719763613) (lf 121508719763613)) (lf 139101174472891) (lf 6510338129) (lf 3178773)) (node (lf 11476967587) (lf 1441187619047604256) (lf 860263) (lf 3260747))) (node (node (node (lf 42334217805837) (lf 647175) (lf 42334217805837) (lf 42334217805837)) (lf 95119232770189) (lf 15906480269) (lf 2023651)) (node (node (lf 12147990677) (lf 105565330604086) (lf 12147990677) (lf 12147990677)) (lf 6863008549520194945170) (lf 14698569883) (lf 69826438225983)) (node (node (lf 6375596059) (lf 16913129596) (lf 6375596059) (lf 6375596059)) (lf 139100905906333) (lf 9445746397716005126304) (lf 3195173)) (node (lf 11611185315) (lf 9445602264933595480224) (lf 1941613) (lf 3293535))) (node (node (node (lf 647215) (lf 17046683655) (lf 647215) (lf 647215)) (lf 4228243495) (lf 15101206733) (lf 8523800631)) (node (node (lf 7896026205551422750854) (lf 13893058618) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11437512784544503578662) (lf 123709890977949) (lf 9445881518900173848766)) (node (node (lf 35736342749213) (lf 138553498501216) (lf 35736342749213) (lf 35736342749213)) (lf 34638576148511) (lf 8634112179769926238370) (lf 3326257)) (node (lf 8412526040113556504708) (lf 11953940565910645915652) (lf 139104127639781) (lf 3309935)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (lf 15570698406) (lf 876621) (lf 140203773485231)) (node (node (lf 11879587985) (lf 102266124582956) (lf 11879587985) (lf 11879587985)) (lf 3288702993) (lf 1761367) (lf 16980599003)) (node (node (lf 981886983952621714) (lf 1695811) (lf 981886983952621714) (lf 981886983952621714)) (lf 105016045559979) (lf 140202833862871) (lf 3416479)) (node (lf 12953329809) (lf 140200551866543) (lf 108203214755541699262988326) (lf 3440961))) (node (node (node (lf 13221666949) (lf 11543830572) (lf 13221666949) (lf 13221666949)) (lf 1053944579064422562) (lf 7315529805) (lf 1007735)) (node (node (lf 7748434236364146507923) (lf 12080144436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959873587) (lf 6376104027) (lf 139105067180253)) (node (node (lf 6936696433977169445004) (lf 17047249022) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399599773) (lf 6510223393) (lf 3293463)) (node (lf 12013887651) (lf 1441187619047604256) (lf 1908967) (lf 3490125))) (node (node (node (lf 112711552868493) (lf 688135) (lf 112711552868493) (lf 112711552868493)) (lf 6936768500368374268044) (lf 647239) (lf 2056403)) (node (node (lf 1237015) (lf 13893025846) (lf 1237015) (lf 1237015)) (lf 1387137825643986964) (lf 68725987057755) (lf 14093884496544365527102)) (node (node (lf 10805829787) (lf 15033172052) (lf 10805829787) (lf 10805829787)) (lf 9298010295745849426076) (lf 6913040483) (lf 3227943)) (node (lf 125905692565667) (lf 565315) (lf 68726792478821) (lf 3514795))) (node (node (node (lf 1433745) (lf 100066027552796) (lf 1433745) (lf 1433745)) (lf 11879702695) (lf 1728595) (lf 17114783927)) (node (node (lf 10738647188) (lf 125356808634426) (lf 10738647188) (lf 10738647188)) (lf 93696104730988573316399126) (lf 139103322218653) (lf 141304358772929)) (node (node (lf 53330676293661) (lf 139653278580836) (lf 53330676293661) (lf 53330676293661)) (lf 69823216672815) (lf 13134568226422340206660) (lf 3473717)) (node (lf 10846928735012479320070) (lf 1026932878448541828) (lf 139104127590573) (lf 3457393)))) (node (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (lf 32438613270563) (lf 1695949) (lf 1144045712428351662)) (node (node (lf 1204243) (lf 11543371820) (lf 1204243) (lf 1204243)) (lf 106114751783085) (lf 122609976631447) (lf 17114816699)) (node (node (lf 51129505521685) (lf 1597524) (lf 51129505521685) (lf 51129505521685)) (lf 9224227824150620029098) (lf 140202699612319) (lf 3547567)) (node (lf 8265006124671624773776) (lf 7084410014100092207262) (lf 9076870068535266394278) (lf 3547567))) (node (node (node (lf 188423) (lf 12214919222) (lf 188423) (lf 188423)) (lf 59926672416805) (lf 14027432133) (lf 1007715)) (node (node (lf 29139004465157) (lf 12080283700) (lf 29139004465157) (lf 29139004465157)) (lf 12550840499) (lf 6107586587) (lf 139104127525053)) (node (node (lf 8117414155484147122316) (lf 14362992726) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557138589) (lf 123710025212065) (lf 3326235)) (node (lf 29140078338083) (lf 141300197744817) (lf 16040960235) (lf 3342673))) (node (node (node (lf 774704907479523460) (lf 15033171975) (lf 774704907479523460) (lf 774704907479523460)) (lf 8707709974640019669132) (lf 1695943) (lf 1728691)) (node (node (lf 10671546515) (lf 125356540198966) (lf 10671546515) (lf 10671546515)) (lf 103915996881045) (lf 68725987057741) (lf 141304358953151)) (node (node (lf 10671579287) (lf 17046683732) (lf 10671579287) (lf 10671579287)) (lf 35738356244511) (lf 6913024035) (lf 3195179)) (node (lf 15369347237) (lf 1614019) (lf 7315693613) (lf 3424613))) (node (node (node (lf 1433759) (lf 13087506460) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 14698602707) (lf 25233899624)) (node (node (lf 1269787) (lf 12885450816) (lf 1269787) (lf 1269787)) (lf 855784546461073558) (lf 1135030266232520860) (lf 1157564759124213952)) (node (lf 10805829789) (lf 106115691405495) (lf 125909316706469) (lf 3408183)) (node (lf 15503515811) (lf 8486466157489704943750) (lf 1067481769849749676) (lf 3391859)))) (node (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (lf 102816082665643) (lf 1794255) (lf 7449944145)) (node (node (lf 10134659219) (lf 123156845821996) (lf 10134659219) (lf 10134659219)) (lf 106114751766673) (lf 1108007568553951382) (lf 68727732019293)) (node (node (lf 121506840682651) (lf 15033983072) (lf 121506840682651) (lf 121506840682651)) (lf 9224227823600260169882) (lf 9371950412022486253726) (lf 3244303)) (node (lf 3422855203) (lf 9371810785588483047582) (lf 9076870067985174806694) (lf 3227975))) (node (node (node (lf 1368199) (lf 12886007872) (lf 1368199) (lf 1368199)) (lf 97318390292645) (lf 15906480325) (lf 811059)) (node (node (lf 10537312403) (lf 126455917625396) (lf 10537312403) (lf 10537312403)) (lf 12282388643) (lf 14832853147) (lf 1139548160517701820)) (node (node (lf 2214846487) (lf 15302516836) (lf 2214846487) (lf 2214846487)) (lf 139101174472861) (lf 141302345474209) (lf 3211553)) (node (lf 55528894341157) (lf 141300197630113) (lf 16846282987) (lf 3277149))) (node (node (node (lf 385041) (lf 15435874311) (lf 385041) (lf 385041)) (lf 3288719399) (lf 6510223437) (lf 974951)) (node (node (lf 14429708439) (lf 105565599039546) (lf 14429708439) (lf 14429708439)) (lf 846776247694688404) (lf 68725718556701) (lf 9445881521099734106334)) (node (node (lf 14966579351) (lf 138552827412566) (lf 14966579351) (lf 14966579351)) (lf 69823350956087) (lf 15369789603) (lf 3391789)) (node (lf 99517413499013) (lf 1613893) (lf 68726792429645) (lf 3424615))) (node (node (node (lf 1187857) (lf 117658213859356) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 6241820755) (lf 8389615707)) (node (node (lf 10404368998033204142098) (lf 12885590080) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1107989974220062870) (lf 69825498701915) (lf 3195139)) (node (lf 15100813471) (lf 106115691372719) (lf 8707908163813707907236) (lf 3359035)) (node (lf 127005875364007) (lf 127557309087940) (lf 8523735147) (lf 3375481))))) (node (node (node (node (node (lf 1106053) (lf 3539321) (lf 1106053) (lf 1106053)) (lf 127555161342116) (lf 15570960580) (lf 110621361574202983892762670)) (node (node (lf 10805715085) (lf 139648446742556) (lf 10805715085) (lf 10805715085)) (lf 4362477615) (lf 6241820693) (lf 8255135803)) (node (node (lf 837756402579759250) (lf 138551351017536) (lf 837756402579759250) (lf 837756402579759250)) (lf 11585104751532957843482) (lf 105784551419033653416149022) (lf 3318163)) (node (lf 106113677893777) (lf 105015911309487) (lf 61029942616103) (lf 3350935))) (node (node (node (lf 11074117765) (lf 10469212167) (lf 11074117765) (lf 11074117765)) (lf 837765199746654370) (lf 1053962173398220994) (lf 1657385143260282928)) (node (node (lf 12013723795) (lf 100067638165556) (lf 12013723795) (lf 12013723795)) (lf 3959857203) (lf 794711) (lf 208915598770268)) (node (node (lf 121506572181645) (lf 16912449603) (lf 121506572181645) (lf 121506572181645)) (lf 103916399665325) (lf 6510338081) (lf 3211543)) (node (lf 12013838499) (lf 175926223028272) (lf 860261) (lf 3293515))) (node (node (node (lf 86321394720901) (lf 1695751) (lf 86321394720901) (lf 86321394720901)) (lf 130303739125901) (lf 8707854109071898083468) (lf 2023635)) (node (node (lf 12147925125) (lf 12214362166) (lf 12147925125) (lf 12147925125)) (lf 1482805) (lf 16846119067) (lf 14093884496544902529118)) (node (node (lf 4228112407) (lf 17046683727) (lf 4228112407) (lf 4228112407)) (lf 7084401006900703232156) (lf 1153045214564843680) (lf 3227941)) (node (lf 12148056227) (lf 1153027620231053472) (lf 7315742821) (lf 3318163))) (node (node (node (lf 9961593105864873607174) (lf 17046757502) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468967) (lf 123709085556881) (lf 7986798647)) (node (node (lf 10805764245) (lf 12482936890) (lf 10805764245) (lf 10805764245)) (lf 11437512784544503578646) (lf 139103053766813) (lf 9408965512754617893054)) (node (node (lf 53328528793629) (lf 139653010145376) (lf 53328528793629) (lf 53328528793629)) (lf 69823216705591) (lf 1876069) (lf 3375413)) (node (lf 1368103) (lf 15369609413) (lf 130307900350637) (lf 3375473)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (lf 15570698404) (lf 745551) (lf 140203773452463)) (node (node (lf 14027071633) (lf 105564659515436) (lf 14027071633) (lf 14027071633)) (lf 4362477585) (lf 6376054807) (lf 16980598971)) (node (node (lf 1286173) (lf 1597519) (lf 1286173) (lf 1286173)) (lf 105015911211163) (lf 123710025162911) (lf 3449251)) (node (lf 15100813457) (lf 140200551866527) (lf 108203214782563847118569510) (lf 3473729))) (node (node (node (lf 13221798021) (lf 12080021511) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 6241755205) (lf 974947)) (node (node (lf 1220629) (lf 13087703092) (lf 1220629) (lf 1220629)) (lf 3691405331) (lf 6241869907) (lf 139105067180221)) (node (node (lf 8117288054694580748428) (lf 688207) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100906021037) (lf 12986944728738600452128) (lf 3195163)) (node (lf 15235113123) (lf 175926222913568) (lf 1908965) (lf 3178833))) (node (node (node (lf 95118293049477) (lf 1106004) (lf 95118293049477) (lf 95118293049477)) (lf 8707709976289488486564) (lf 778319) (lf 2056371)) (node (node (lf 47832446984211) (lf 12214501430) (lf 47832446984211) (lf 47832446984211)) (lf 1387137825643986964) (lf 68725718605909) (lf 14093884494345342271550)) (node (node (lf 10805829783) (lf 15301640276) (lf 10805829783) (lf 10805829783)) (lf 1564735) (lf 7181475939) (lf 3309863)) (node (lf 125906229436579) (lf 581699) (lf 68726792478765) (lf 3309923))) (node (node (node (lf 1695889) (lf 102265050841116) (lf 1695889) (lf 1695889)) (lf 12819243183) (lf 5839167571) (lf 16577781975)) (node (node (lf 1228948) (lf 126456320278586) (lf 1228948) (lf 1228948)) (lf 105015642841255) (lf 139103053652125) (lf 141304224555201)) (node (node (lf 53330676293649) (lf 138553901154406) (lf 53330676293649) (lf 53330676293649)) (lf 69823216672799) (lf 13134568226422340206628) (lf 3506485)) (node (lf 10847144907794593103878) (lf 1630279) (lf 130307497500845) (lf 3482023)))) (node (node (node (node (lf 1597603) (lf 3506557) (lf 1597603) (lf 1597603)) (lf 58827831877675) (lf 1679555) (lf 7449976937)) (node (node (lf 1543675923) (lf 13892943916) (lf 1543675923) (lf 1543675923)) (lf 12953460911) (lf 122609976533143) (lf 16846250171)) (node (node (lf 10478164982626875818004) (lf 14362001475) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 9224227824150620029082) (lf 140202699579551) (lf 3383707)) (node (lf 1335331) (lf 9371810785588751548590) (lf 8781695141208057757862) (lf 3178821))) (node (node (node (lf 319495) (lf 12482723847) (lf 319495) (lf 319495)) (lf 11068532859376786292772) (lf 14832771277) (lf 1007699)) (node (node (lf 46732801187861) (lf 117659824472116) (lf 46732801187861) (lf 46732801187861)) (lf 12148170915) (lf 14967087323) (lf 1153060609606910172)) (node (node (lf 8117414157133615890572) (lf 15033172047) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139101174472885) (lf 123710025113761) (lf 3391773)) (node (lf 55528357404707) (lf 141300197744801) (lf 16846266603) (lf 3391829))) (node (node (node (lf 918820095555379332) (lf 15033491552) (lf 918820095555379332) (lf 918820095555379332)) (lf 8707709976289488437388) (lf 1827023) (lf 1126035161941164210)) (node (node (lf 12282159251) (lf 126456051843126) (lf 12282159251) (lf 12282159251)) (lf 103366241173668) (lf 68725987057693) (lf 141304358887647)) (node (node (lf 12819095707) (lf 123159664394326) (lf 12819095707) (lf 12819095707)) (lf 69823350956091) (lf 106993846205060452603936802) (lf 3244331)) (node (lf 12148056197) (lf 1630403) (lf 8389501005) (lf 3457381))) (node (node (node (lf 1695903) (lf 10469629980) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 14430134419) (lf 2056315)) (node (node (lf 32437673631771) (lf 13087801408) (lf 32437673631771) (lf 32437673631771)) (lf 1107989974220161190) (lf 1135028616763637916) (lf 141304291655872)) (node (lf 106113677910173) (lf 106115691405487) (lf 130307766132901) (lf 3424567)) (node (lf 12282355879) (lf 14027382981) (lf 1135037413930401964) (lf 3424627)))) (node (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (lf 102815948431523) (lf 1925327) (lf 7449944113)) (node (node (lf 10403094675) (lf 125355869110316) (lf 10403094675) (lf 10403094675)) (lf 12953460881) (lf 1108003719927611542) (lf 1711436586065690716)) (node (node (lf 86322065875085) (lf 15301640259) (lf 86322065875085) (lf 86322065875085)) (lf 106115557187765) (lf 1843297) (lf 3260687)) (node (lf 6644080675) (lf 9371806279240076607646) (lf 1908841) (lf 3342663))) (node (node (node (lf 1630343) (lf 1597447) (lf 1630343) (lf 1630343)) (lf 103915728511147) (lf 13758931085) (lf 679987)) (node (node (lf 12147925139) (lf 138550545711156) (lf 12147925139) (lf 12147925139)) (lf 12282388627) (lf 14967070931) (lf 1153060608667254972)) (node (node (lf 4228128799) (lf 15435874383) (lf 4228128799) (lf 4228128799)) (lf 103915996946589) (lf 1153045214564942032) (lf 3277089)) (node (lf 55528357404677) (lf 869299194305052832) (lf 16040943787) (lf 3293533))) (node (node (node (lf 647185) (lf 15436144742) (lf 647185) (lf 647185)) (lf 7449485359) (lf 5436448785) (lf 974935)) (node (node (lf 14429905047) (lf 12482797626) (lf 14429905047) (lf 14429905047)) (lf 103366241058964) (lf 68725718491165) (lf 9445881521099734106302)) (node (node (lf 14966841503) (lf 139652339056726) (lf 14966841503) (lf 14966841503)) (lf 69823350956079) (lf 15772475619) (lf 3457325)) (node (lf 125906229502117) (lf 55531042086981) (lf 68726792429613) (lf 3457383))) (node (node (node (lf 2214731789) (lf 123155772080156) (lf 2214731789) (lf 2214731789)) (lf 8781505959783715651750) (lf 5704933445) (lf 8389615675)) (node (node (lf 102815008792731) (lf 117660629778496) (lf 102815008792731) (lf 102815008792731)) (lf 1531963) (lf 69825498701911) (lf 3227907)) (node (lf 123708011454623) (lf 106115691372703) (lf 1044961022799544484) (lf 3391803)) (node (lf 8486322024707295297670) (lf 13960265924) (lf 8523735143) (lf 3408249))))) (node (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (lf 127555161342116) (lf 647245) (lf 140203773485287)) (node (node (lf 11879456909) (lf 98967589650476) (lf 11879456909) (lf 11879456909)) (lf 35737416605713) (lf 51132995510293) (lf 17114833147)) (node (node (lf 981871590655615122) (lf 139650862661696) (lf 981871590655615122) (lf 981871590655615122)) (lf 11585104749883086422042) (lf 123710025195735) (lf 3326211)) (node (lf 123705863938193) (lf 105015911309471) (lf 108203214782563847118798918) (lf 3375425))) (node (node (node (lf 13221601413) (lf 10470088732) (lf 13221601413) (lf 13221601413)) (lf 1053937981860438178) (lf 5436448837) (lf 1657385142991847472)) (node (node (lf 14161207443) (lf 102266661453876) (lf 14161207443) (lf 14161207443)) (lf 3557187619) (lf 794709) (lf 141304224768237)) (node (node (lf 121508719730837) (lf 16913031292) (lf 121508719730837) (lf 121508719730837)) (lf 103916399665309) (lf 6510321697) (lf 3227927)) (node (lf 15235063971) (lf 175926223028256) (lf 15638257893) (lf 3342667))) (node (node (node (lf 95117487743109) (lf 1105999) (lf 95117487743109) (lf 95117487743109)) (lf 130304812916909) (lf 1695823) (lf 2023603)) (node (node (lf 99516339626117) (lf 13087719478) (lf 99516339626117) (lf 99516339626117)) (lf 169328347856932) (lf 9224371956933029675162) (lf 14093884496544902529086)) (node (node (lf 6375596055) (lf 17047347326) (lf 6375596055) (lf 6375596055)) (lf 9298023808194401697948) (lf 1153045214430625952) (lf 3309861)) (node (lf 15369281699) (lf 1153027620096835744) (lf 8389501035) (lf 3342687))) (node (node (node (lf 1187975) (lf 94568469331996) (lf 1187975) (lf 1187975)) (lf 7449600047) (lf 15101206673) (lf 17114783975)) (node (node (lf 10738647188) (lf 117660227125306) (lf 10738647188) (lf 10738647188)) (lf 11437512780695877238806) (lf 139103322218701) (lf 141304359002337)) (node (node (lf 53330676293663) (lf 126459138850916) (lf 53330676293663) (lf 53330676293663)) (lf 69823216705583) (lf 59930430972003) (lf 3391797)) (node (lf 56628540137507) (lf 13758931077) (lf 139104127639725) (lf 3408241)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (lf 1400875) (lf 876623) (lf 1076488969238724782)) (node (node (lf 14027202705) (lf 11543273516) (lf 14027202705) (lf 14027202705)) (lf 11215908654132681342992) (lf 52232641372183) (lf 17114816747)) (node (node (lf 18143888236565) (lf 1695939) (lf 18143888236565) (lf 18143888236565)) (lf 138001528610971) (lf 140202833862815) (lf 3482023)) (node (lf 15101075617) (lf 140200551833775) (lf 131407143297191) (lf 3506497))) (node (node (node (lf 882795696851353733) (lf 12080701492) (lf 882795696851353733) (lf 882795696851353733)) (lf 59926672416811) (lf 7315628109) (lf 974931)) (node (node (lf 29139004465171) (lf 12080242740) (lf 29139004465171) (lf 29139004465171)) (lf 3959840803) (lf 6241869851) (lf 141304224653533)) (node (node (lf 8117414157133615939732) (lf 1695828) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021021) (lf 123710025212113) (lf 3244315)) (node (lf 8338730055520019054755) (lf 106115691421873) (lf 7315742763) (lf 3244369))) (node (node (node (lf 112710479093893) (lf 14362001415) (lf 112710479093893) (lf 112710479093893)) (lf 8707655931444491223180) (lf 909391) (lf 1859795)) (node (node (lf 47832447049751) (lf 117659958689846) (lf 47832447049751) (lf 47832447049751)) (lf 169328347742228) (lf 68725718605853) (lf 141304358985967)) (node (node (lf 12819112095) (lf 15435874388) (lf 12819112095) (lf 12819112095)) (lf 35738356244535) (lf 6778806307) (lf 3326247)) (node (lf 12148121765) (lf 680003) (lf 8389501029) (lf 3375461))) (node (node (node (lf 1302663) (lf 105563585773596) (lf 1302663) (lf 1302663)) (lf 16040468655) (lf 6107603027) (lf 16577781943)) (node (node (lf 1310870) (lf 138550948364346) (lf 1310870) (lf 1310870)) (lf 100617327796375) (lf 1135030266232520908) (lf 141304291885280)) (node (node (lf 10625756950164884652048) (lf 139653412798566) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 96111964126363120197550110) (lf 13134550210374361710628) (lf 3522869)) (node (lf 11745419427) (lf 12027664488512300269574) (lf 139104127393965) (lf 3539313)))) (node (node (node (node (lf 873787397950718084) (lf 3539325) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736874783114616866) (lf 1794253) (lf 7449976913)) (node (node (lf 1812111379) (lf 11543412780) (lf 1812111379) (lf 1812111379)) (lf 12953460909) (lf 1108007568553951430) (lf 16846119099)) (node (node (lf 10478164982626875768844) (lf 14362894422) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 9224227824150619963546) (lf 8265145767599913156766) (lf 3162383)) (node (lf 2617548835) (lf 9371810785588751548574) (lf 9076843046387410583718) (lf 3227973))) (node (node (node (lf 581639) (lf 12483354682) (lf 581639) (lf 581639)) (lf 11068532859376786292748) (lf 15906513101) (lf 1007667)) (node (node (lf 46732801122309) (lf 123157382692916) (lf 46732801122309) (lf 46732801122309)) (lf 12148170899) (lf 14832853203) (lf 1153060609606910140)) (node (node (lf 1302559) (lf 15034081376) (lf 1302559) (lf 1302559)) (lf 106115557073053) (lf 141302345474257) (lf 3522845)) (node (lf 55528894275619) (lf 106115557105825) (lf 15906726059) (lf 3424597))) (node (node (node (lf 918828891648401540) (lf 15301640199) (lf 918828891648401540) (lf 918828891648401540)) (lf 1433647) (lf 1958095) (lf 2023543)) (node (node (lf 14429642899) (lf 138550679928886) (lf 14429642899) (lf 14429642899)) (lf 103366241173652) (lf 68725718556749) (lf 141304358887615)) (node (node (lf 14966579355) (lf 125358687682646) (lf 14966579355) (lf 14966579355)) (lf 35738356211759) (lf 15504023779) (lf 3309867)) (node (lf 15369412773) (lf 1728707) (lf 8389500973) (lf 3539301))) (node (node (node (lf 1695919) (lf 13892812828) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 14698569875) (lf 8523849851)) (node (node (lf 32437539397651) (lf 12885549120) (lf 32437539397651) (lf 32437539397651)) (lf 1107989974220161174) (lf 1135030266232406172) (lf 141304157438144)) (node (lf 123705863954589) (lf 106115691405471) (lf 1062977070778040516) (lf 3473719)) (node (lf 15503581351) (lf 15637995717) (lf 1957999) (lf 3539315)))) (node (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (lf 129205167038635) (lf 1794243) (lf 7315726385)) (node (node (lf 12013707411) (lf 126455380754476) (lf 12013707411) (lf 12013707411)) (lf 864788446912544912) (lf 1108007568553853078) (lf 208915598884972)) (node (node (lf 103914386186389) (lf 15302418532) (lf 103914386186389) (lf 103914386186389)) (lf 106115557187757) (lf 6510338141) (lf 3293455)) (node (lf 2886000675) (lf 1581121) (lf 7047274597) (lf 3195211))) (node (node (node (lf 1155085) (lf 1105987) (lf 1155085) (lf 1155085)) (lf 97318390292621) (lf 15906611405) (lf 13651140118577370775602)) (node (node (lf 99516339626131) (lf 139650057355316) (lf 99516339626131) (lf 99516339626131)) (lf 12550824099) (lf 16846151899) (lf 2089087)) (node (node (lf 6375612447) (lf 15436734566) (lf 6375612447) (lf 6375612447)) (lf 139100905971885) (lf 1013431976714698912) (lf 3326241)) (node (lf 55528894275589) (lf 1153027620231151792) (lf 15772442795) (lf 3211615))) (node (node (node (lf 385055) (lf 16912449543) (lf 385055) (lf 385055)) (lf 3154468903) (lf 6510223377) (lf 974903)) (node (node (lf 118209782145171) (lf 13087752250) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 105180088500219139439820828) (lf 9445881521099733975230)) (node (node (lf 8191210140627843104918) (lf 125359358771296) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823350956063) (lf 15504007331) (lf 3522861)) (node (lf 125905692565637) (lf 55531042021381) (lf 68726792233005) (lf 3244397))) (node (node (node (lf 3288604689) (lf 125354795368476) (lf 3288604689) (lf 3288604689)) (lf 1450033) (lf 5704933397) (lf 8523833451)) (node (node (lf 102814874558611) (lf 123158187999296) (lf 102814874558611) (lf 102814874558611)) (lf 11584834533905444192282) (lf 69825498701855) (lf 3252619)) (node (lf 10805813393) (lf 140200686117047) (lf 1062975421309026468) (lf 3440955)) (node (lf 15637733541) (lf 127557309087940) (lf 7449927727) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p2482507 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18cc34f4a11854628424cac995058d2cfe04e8b3d8976041a59dc18b053a0f1251dc31d14750dc603283710e3a1f843c14b3983b20822391c151011601e205cc00301721be44038722966f077c0e58016942b0cd450a4b29866a1ae2590c5a70af927ce5948b2113e52cae34385570c0e178c2c986dd0b8215e40f981f706f2074c11249f390fa2cac59889f310f52cd62838b3388e6125a4f9c66d07e2167443b8873104e169443f85570b2e07cc0fb84030802119c1f48079002e14344f94b31894621e2597c0d900f12cb61ad83a493eb27d43bd4b2b8b462202594cb29164221f2594cb290ce5125624a83fc96532c9444286570cb6197432f888110f621ac28580dd164f0fc424f4b258cb219ca591c08b04de01e2590c4a710f12c7e15282c6963b152c2b64b1b90121bea58cc45f0c512c5e2d583f2962b0c5426086e4962719dc34f4b11854a0b34587c9d30d3d2c36400881096170fc454e864f0b2d1b360ab84c10a311b2e366862b0d952c263418300960f18c431b86c8960b26c416347b98302060c47f471184f209bc10546358ed21db4386871110221ee431a4ae5852e2b92581c66306ca0b92547c18f151d2c0631b86a095ff2bc403c8afd81fa0e1c18a4af184362bc2573c21b15cd2bee14a83bd04ee082a57cc5fd0c4128563748a1495ef0fc42504af58ab615e23cfc79f08212bce155834f06052bc61c283129547243c551415f81fa057a577c38b071a01e2576c4a711fd2bae3738ae98a1619a436f49ff857627fa573c0fd00f12b960e1820295c7087418c4ae1830603a2551ca6b0b5a2a8a384c7090f4d29ee1ba8a7a95bf129c49b4add82962afe18a8319029e2afa56dc29100f12b6619786b8823f0c4c08f831a95af0e2417b4ad5817e0b5a569c4630a8d2b46344868b08492b3e3648acd9416202a565c381070601e250ec20b034208323ecca1d0fb12b261b982f6958f07d403c4ac583a60832561c18301dd2b0616082bf002d2afe1398078957b071c1044abb8aae15da55cc33f156f072416d4ab58bd615e2559c1c915551cd64078734956319ac1c882f6955f10ec21c86b4955b07e41044aab867e0b52554c6870d692a9e33386de954b29ac200840307ca11a2551c41308a2114c1f583fc87470d3c1d14aa18d260c6a54fc4a311692a761f8866d0939294e33b85dd0d3d15be529856e95371e441d64a998cfa1a8231ac4890c6a1a8254bc6430af12a5617b864106292a4e19882d495231fb44094a8f8dda0f1a546c4a311f92a2e0f882bb05f12a260f78202950f07c41014a858cbe0a8c4f382ca95070a8c165456f8a9616842b74a8186fe19ac36e4a7f94ba005a53ec9b10add110e125824d0886015253dc37700f129e60fa8a6f94de0dec53bc64705f529d600b81f105760bca539c26d14e3053c03c4a6f86f60bca536c29503ea082a535c45108a6100a389c7130e6d29a625388548ebb1fb43ae4a67852a01e2532c7e714c7203c3e84a61894e22ca52fc1c505a929761e983d50801296e1bc831494b30ad416a4a57866a0b52395c4a712991c16382872a94ab100c200843307d5294e3e8870b0ffa28e24ebc3f108051e463c889d70ce529462d28672949f1c94526c8090e591d6e407875a94970adc524c0bd05ad27964f287d0948f0a5c0e78202948b17ac35b4a4383a616b41034a4193261e2251fc3e50afd28f60e7889c94770acc16a4a398b4219ca489c913002d28de2d18672946b213449780789467167433947d390021f4a518c8df106e005a517c6e711fd28b60eb82dc945724040c7895e9453063c0774a278b0a1b1a512c5ad03ae0822511c6690db5288640c86c6943f055c0834a1d90361f9250dc3650d9128662ff85f9142f0194208871910121e7a50ac6870d6d284e4e483ac94230d6c4e0c9c107491f263e587c8941f271c3f34a0d94161f924fdc9fb10311f6e40087da8ef31c4c3bc4a0b90362062504c8010ffd281e2ab85a90b2528164e187fa940717f43114a0189f21b124ffc2bd002d27f640f877590021dd24fdc81b0f0d27e6389876e93ef18fc35087f113eb206c40549f381ae127a4f8c4db0d4127be0c6807893db1fc431f49eb8032000a4f4c0650e121c824f3c76713cb1c2c3fe867293c7079410149e1809202424efc1bb058d27760d481fc93b7079410349d98ff619ca4ebc71310092756180869f045e0e924e9c9a11021274638887b8939f0a9416449cd84aa09440d1822a93970e9c4e4c789138f203c40649c583ae0b624e1c81b0fb1270617189bf8f0e26f640d877093770e9c4dcc7ff10021e2a08ac117022a010407b80f5136f000c03286fb10121c624dac0030dff1bfc37e49b38ada26c63b589af8fda1f524d6c2a3059126ae38987909353032c17247b5901e1ed24d3c4e109ce10924d2c00308221bf43fc87a09347108c27a49a18e1a1da24cfc67d0d3d1c1e00187090e0d267634f899b8ce62666406880f0ff9265e3b882e4932b1ff44c9c80f0ecd1d8638b88070ec126460e782d4931f0cac1868250931b1a3c34884249317061c0bb8078931307140ea8016930f07e410549858842005a4c1c4e509da10924c0c1e90bfe16224bfc949094a252a4bec5a311a925ee2d1896092f316942d1896692ef1694469497585120e924b9c2d505ae02f406281c5002d) (ReplayFast.packedGroup 6 0x3c4077809b0f06268c064802b00522e6422c8537086a119c2fa8a67069629ec1e2827f15a216742d2858112ad299e1e083c702b2299a3c1c18f01de03c404d80ad122e13a42718127024203042128017139e0b2447382a10d2a088c18c436f825213242eb86a5101a203c3fe818f15461e0c1b74aa38d32104c20d84f515462f3606080f093af00e45144783925619645198a5c86df063c26485d70d4a205c3c9876f101a203c3f3880b1036206409482c501e202b44d68a2901ba063c07885d70d32236441888c90cee19645e686c50d8e05241b786230c4a16744be845913ad0dbe1a6822d04fe0a2c14183bd00ca049c38e834b0fc20bf43c1836e979b17dc2fe88d50cda16ac1f88b7f178310e42004bbf86fa0dec03c498d8dd619a42858545086a119c4c68bbe954f128c4ab497b8c961b6a094c97b02522a9c5e04bcb853a299a5e0cbbd031e0dfc59d83c5052a16ec2978bc08b7719ac37086df08ae19342dd82f503f2183a1c8c38f072201e25e2c4670a892ef641d88f90cd6128c47e850b01ba03bc24d818d0ca629c2553c6eb0a7614e625185388dc7197429ccb5711f904a64bd84c902521bac29b86e2825304a44bd852f0a7211441168699058a128c5e288fd10a2119c0788bbd15960a541e08127154d2f1621a852f0a72114411684c90d320b143348bc511ea20ec461898d0bae0a8c23386df0db61a9413d881700f21e4c06d876f179303a45e3c0ad05912f1629c8bc5053a2cec1e380f106f2049c1a54bc58a7211445de8295145200e45e1c0db00f12efe56586de825325ec11684c90dc6063c094829d052a2efa553c6e10696268c3498aa70c1d2f062a284550a1e01e401c80ee977f128c2a284550a16143c42880788dc7230c2eb865f0d4a203440787fd0ce6128c2ce85a311fa275c48141298d320b140c783c5078e0de41a5812901222ef422a85448dc31b8c32086e0977b0f141e3837907020e0c1a58079024e2ef24d1c419134525ee253897a977b00e40734bbb86f20f125dcc20107792ede20a841f09dd2ed60fb860d0b2525ee4bd88fe954b155c2c844f789462552279c4f7082e13ca4bdc4c90bae1a9440b87930ede203440787fd10aa246c34c84a312aa2ed4339859d12f616941f8895f08062a9421a829d170613da5dac6310cbe196c4ef88d112c2257c5d9c1f916a52ec65d682c8975f032c24d4bad8ed22c343504bab8b7a089a5d4c1d90af111960248ba7002e0744048824b08ca087c2124ba783862e9610e824a974708740d74ba18362070c0e88a83002e02b407f812e859b0a941664b9f8cee1b225cec04902fe04d25cdc8070df2000a3cbc7f90f2d2e661fe8b1708092e5e333855f0ca92e5624e849f08e614625c9c96f0cca23625c8c297077d2e3e33e84d50d411e9e3d38410971b204454c4b8b85660c9416d4b898b861aea5c3c2a305cd29c617c82f704ee29c25c2c64f0b352e0e0c080f1143a030405d801697031f542b64b7f87e22cd42c8855d08492de615182c696e71a5434b842495a31a7c548ca0f0c5126c614d829300f11d86147876100c91f5654887d4934f173c34f49898e32019238ac7710e2a1e1c1d349738a96161a3d6c68700a6254a385c9b105991aa61a683c4888b055c08543f78cbe19ca084c0650f5a201c38b40538d0e24ac4a38ad10e162194346868b0d1219343258641094e128c4b2895d134e118c4b983410d521ab419f8ad302f627bc0c6810913120b6405e80c501ca005c029849d03de11141fb8208931319344b9864b13120b4c06b80aa96e3075c16a4b6d81be0be24c1c65f11b11e863d084108f77037424e470f869a0bd2386c1d30af11c2e34388bf1256251c568868d11e21a243248b6d13061c34483833b0e1e1ff4385876716e22c7c0d887bb147e25aa3ddc1b103761eea5b8c68d0d0e23c4152892b128e2dcc568470f8d0e24ac4a3868d11e20a945688b710d7a170c2f485ef12d6228c2d281bb058e1dac38787d50ada18b43394b718d0e1bb45b4c4a712c91c36343892b0d12251c5b68983117e128c4ae8ad10c9619242538b6912ca118c0c185470d4e2dc4346868711e21fec3fe87ff0e2a1c2c386877b0ece1e2c5bc8b1e96fb196c4b74b7b8c922dda5bcc68d0d0e23c44958689128e260c1528ad10cea19240d88b7b16f2228a5bdc34300a2094c12a820f04fe0c1c1d680f302c204c25bcc1bb12d62dde2d6857896e717a42f7896b13be228a53eca7d163d2db634388bf110a1a3434388f1016a0a94251895d05921d9c38587891256251c56886890c9a19045b984a712ca269c5b68ad3120e05841d3834d069e23645bac0dd05ed2dce34384a312ba192c5b4868d0d0e23c405a82a505921d9c38587fd0d4e24ac4a38ad10c922dc6339859d0b4a25ac5b7c3e50aed2db64d3818f15a52dae06a801696d3196c32f896f11b22d9e06e8a9c96cb07c417a47bb9146014414b82548f471eec380c4110e021e8a5b1c1e50b152d86028825496bf09c40d4822a96bb19242ac89a70d692d6e1f4857c96b30cb410f825293df05ec4f74b5781ba03ba5aac0dd05f12d4e2ab866d07e2169c2cb4b518512175c5a64acf8cfa0d943318acf0d3d2d3e2d48204969b19f41a7869f169727241d24b49806600d41734b478cde19c45a2c94f1687128c4ac4b418ada)) (q (ReplayFast.packedGroup 6 0x19c0928019052e011a070c67101c20bda25cc4b9096a1b7a2ddc5bb0dbe07d432682f4808f1a645f484f30812011c1e28537058a2f042518a2901e2037406a8917173200ac06446fd81aa0322023c2c50d3210245e08be9177e1a6427982c5008d006600c8067024a20ec34c8be909e60a444f785388033019c09282cd003220ec47a869917d213cc37e89ef031a07d456389ff0e6f074410146fd8a72019a166c6711519006600c826d069a049443780b5107623cc47a88390d322fa4033812905320e4403c8907070e056433b865911b6275c152880b102e206c3c9877b10321dbc18083030d8e0b3407b86010b6217f40cc8903042e19bc0fc875505f21fe44ff86fd13d50066092886f016a1a645f484f309920b1456188db068e0064371c83b02c227bc1398a99102e1e4c39b876f022e0b3401f81b10495006656188db0cfa0a9434c8125058a0d1c1a6886f016a20ec479883917d2019c09484c90dc62dac1c889071532202c40b881b0f261dec40c876f06020c0c36382cd041e06642d8826101ee06c410b84430eaa00644da4b6b80ce1a6409284f3158601ac0348bbd07312b0e1a6806709920ae41c489070cee1964350880b10362064363883b11ea17f4481866f03f2080c17c81c303a22daa092c06717fe2b0c14b812493c3037424c4125866e06241de8337031213241a683c70a6e2784152867d1532202c40d877b06060c04079820f181204940784c098cfa04ac128824b015a170c0d88b1093c30dcc471883713c22efa561cbff00ce128c47e80dd1585301e15c832b1805301615c8c038d2a087c1894b0d961a1da2600c677164a266434e4bff80ce129c5f780dd0f7203ba5fec0c101cd2fe610e801697071a542d985b70dba191c18947d1901e1f442b845038a06140450b473f88221c2439f47218e4201924cbc6690dc91ce62fb859a8e431c5c4038738893f074c2c0406782521c8424f8066931b01ac034839c893f132434c840917f2127c448882b112a2224151899710ce2fdc25186771132263445149979706265a5fdc6070db92e0e44a882b052a0a7403c8a2901b62f8a4cbc2a31056224434c8409170603c4514859d024e032c33983bd0ff60d3440d8996893f1a64204849f17f3197c5f38983118e20cc465898c893f0a5c24f4bf7816a2ec2534c5f70c4d28ce06d850d0931237e22a84510a89127e46f849f14d20c7c5194bf59532203440b880f0f261ff43b789f317e702d44e74a338d32102416283c501e228a4375809b13ae032440681d1101e08343fe8a3294d31a645344aa38bfa163224fc6990812237c19b83bc89331264322849e91bf1a6420482c5008e237c5518bc1801a00e400280c901d12a8e34c8be9159629ec4eb880d102e203c3c987fd0ede27cc05a82c9139e0a8c46049d789922a645ef88f091bf275c27484a3058a1a64023834d09922a8c46f88c71196233c4608acb0cfa2a6446c880b101a206c40788190ffa1b1c33985f70b3a25f45bfc66d16fd237e251834d09921a641518bf31016203440b881b101e1e4c3b8877b0ffa1dbc1718b490ce616742d285a311be19f418089cf058e066412f80b703da07043a4874390121d0a46fc8e311be239c5e088ec97e72a6447188df159623c433b869d0b9e23ac2d68b82964f19b45934aa3858a1a640238409154629ea5f4c413083613d25dbc0cb01d5011e2048467012201240238a2901e2026c06440678252019c253889a80cf1c8414b87210d32019c279833714d310241de471d8fc21c72033c29700ce1a64279833714d21a642048be915961bbc1e340678d3213cc19b8409176e019c035829b0092024421a84ef097604ac05d80c1002e0c5e0e18a1d15ca092c2d589dc86230c5c3268310930719644c14bf18362081a5f7c4a709ed2c365868a9897db2b9c1284beb897212ec18a4be98826106c2774be78cba197c4674be5809204aa1f5c3d307d52f8e251889897c3128c4674bd5821a13d2390c8c30e42197c26486730ffe20044088bd5120e2f7e33b86a097b31a542124bd58cbe132433987ff1002204454c88db0ff6206c3b88bd50252223441d88f911ea1a4c5768bdd016a21bc27484e3065610945ec821f158201340e8825297bb197c3398bdb900a1e4c3b789ac97b30a8c47c88f5015a02d443784e306562b8421280cb043e0b941a6831297af035c24d4bd58cbe170c2648bd38ce61ffc40088110d4915ee0e985570af51c862ce883b11f223d425384a311fe23f439085a312052b1e17b82f501b22b1a5e0c72117812f460d882c6975b19dc5d64bc386e60d2a204c181031e13ca1b7c029019104a625184c902520dbc34c8409094e25542d58bc18cda0fc45e084ef096e12d424b44098bae1a94406880f0fce202c40d88190946129c2eb8853126a25944b0867708112df632c8b7c86df13242eb86a5101a203c3f3880b10362064094851d06de20e447b89070cee2f0c48184a308112f0e1b7883b11f223d42d58a8d0e4319b41f88b351782100c5bf84250a5e119c3048bc3093d102632c85fd0b461b1436386210c460524041828300ca1c843c287c70f6614142048460940319b41f885570b22127c3c1c5f714010dbe094836f09461e0a5e7c0ad01e11e0e26485d70d4a063c55189d7102e1e4c3b7822d0d320b144ae89170cee) (ReplayFast.packedGroup 6 0x18c4315865f10d61d4e26d8bf6890f011c18f82430d320b1425183bd090e29ec1bc895d01de03c423380d70192008c048474f8cd61a4c372472d86e60ef213ec1f704f91bee37d80028e33206c30a8a208e13020c3b046f98efa203c40e46f3841e170c12646e3815a04ba121c0190ad2090a2f8c53f126d15a622a84510a7e2b7a243c3c7077a0dee1bc86ee8487011c19b80190d32090c1de837306f60df45df8049173a04c405d80c10216105c211841f139a005c2f88b37049606a45724243808e0cdc12183bc88cb02b40d88a848487011c00c8242872f2a64079881706060c5e3c9878084870c5c565898304860d3419b8569072e02b409780f302aa0e74139824d0362074c24382a50cfa0c0c23282c6890f23c447585cf0b4a19cc60087fd090e1f421cbc33704860c5c565856913060e5c139824d0362074c37189cf0ece203c3fe86730b3a2bea371c8c111d6169454245698d3215a42e182490dc602b40978155073a09dc10146e38dc60e5e1cb80788dc7260c1a6825704ee08142ce86730ff6201440d87930ee220643b789cf118223c446e883511c20a8c54282e30cee1b1c60081970bf617f426684d703da1044384874e8ad304c409a856902aa02741ce810b04e6105c211841f04962cdc2f84569826209440aa827307390c5e121833700d201245ce813101760304085841f062e005a232c7650843206c3bd431780d60c5a121c3370d3229ec0248b9d08ca04c405d80c1131e02445d381d3086e005c21085f0808f011c41d88f904860a444f78aec8acf022c539453985322b6a1a3c55b035d0b3631d856c808f0b3446d8047107623e434c82c50486129c25188ff0f7223f44f7886f068e19c406e81f509b602d437182fa893f000c0e086f9100e1d02166c243008e0ae441d88f9059a129c25188ff11fa063406e8a70848714e4023c8c3008e21bc05a82a305921da440088110ece203c3fe84db0cbe1a9431a86730b8615a41ed859d093e2402023c8c3008e090c46d86f30ace2a6440b87930ede2f3c4e7470d903627b2121c8f511f220ec12187190e1a022c0b98ada8e330cac028823f009a1c62386c8f9107623d419580190d3204d4098872d02021a4c34a86f1084a2b4c57642438546197c12188db094e23fc25188fd0ace2a64405880d102e206c40787930ee21ff43b78673139e16942d180ad1202240c5708b530dff032c0f282e68acf19f4151865f090a11ec4e787650ece1da440d880f10021fc43fe88110c7e19cc34f85490ace16742e1870d1201090e12186f3894e1ee2121c32b107623e447a80190d321bcc12186f10d261cb45ce813504921bfa396c32b0176030400b8ac1072b0874189424386560e54396875300a2013412187188ea70cac5f681308e5b0cac0248b9d04a202ec0608bf88de7129c47f832b0cbe20ec47c88f500321d4c40287930ede1bcc5d086ff8dfe01443964753907623e447a86730b4a151c48081d308c6119c396c32b072a1bfc02682450e332b04188831302022f6237fc32b02622b9c12546f3865601245ce80ad01760304541801703622e921cac32b04aa01241ca453b8d2a0c4a1cac32b04aa09345b0804d0436087410f8ac100f2005c21280fd0176034c23b80aa808f011c1368019072a13ce1c9814f072f0564077439584da20ec47c88f5072a0a6403c43958656053c0aa813100a208fc0268ac116e60c62094c0fb00061bfc39740479186197c47c88f50032011c094839711b60e5454c86d90dae203425384a3101e23fc3dc88fd0ffa14fc33984630b3a168c5bf8902872f230c023883b11f21a641cb818302fe2bbc37943978656230c023883b11f223d400c839715de01245ce8465015a02ec0d88b37150a169448043978d321bc2094c8c3008e0d3432f88f911ee23cc47a822d0032134426684d711fe1ee427988db072a1b6436b81290ce6128c2ce85a30a7e23f4481846316fd04a615187fb0ffe04a44024395872e01cc1ca44f389a21ee447f88c3008e20ec47c80190d321bc436c8aef0813119c29f4129903620043c987710ef620443b7812905c5019e50587fa808f197c00c840915da14740c180670ffe011c4008b8d11b511961958131061a092a204c34d0546197c47b88f3045a006426884cd09ae23fc3dc80670ff61ffc402881b10021e4c3b8877b10221dbc1718129008e236a094c67d06020b1c34f819904be16bc10b84110e121d62033c83b11f219cc2a0854702ba119c03c85a504ee290c480404786561ee447f834d0cbe20ec47c88f50ff6206c40c854109f205745cf89070716142403c846501762e7200cc6990252019c00c888d105622540238409053a0a5403c812581b203ba023c0470d3213cc44a882b058a049429b853b0e5a1c645df8ac7077a0ae41a5472d8ce22f8a38cc09101e211040118058824b011c34c82c508120f145e183c6808f1c6439683bb0992043402388951056224414e8295024a01e405d80c101b229d2396c4c9021a011c34c8409077a049c07580dd17c51c66264810d008e1a6420483c50782049c41588950d321024092c29d052a01e406c80e6808f2254415889310520d341bf8373177e228c445807b0cee19641528a991016206c3bd881916120c0c3638b9f0b6209840a184b100ca1c64404872d0ea603ec00082168033))) (q (q (ReplayFast.packedGroup 6 0x209e413888c985f197c4524c2d818e28c2615c16b074d30a619a834110dd309e15882d6984b1ba43768964945f28bc4834c238892113c3134c21867e0d044334c1f87ae0f6432a4c1d8df61d2260dc34d163930662f586ba97df1a0c0a38bee982f04f409f86c8982b113c22686c4879f0f3c1e8870c98271a0c27f8bee98231a0c1b386010d8d303e1ed802e981b17dc2c9473983ca1ce2605c1db05b930262e887a098070d543644bff86aa2cfa4fdc9fb074d2fe63d5876a97ef17f433086c497eb17ec2e2862297df0da43644bed87ca169c2bb4bd98a9215b25e1ca0d0c452ef634485e30d752ede52082c6907f002c41f4bb58c460d342fb86dc9757042c0964ba5878e0f041be89b095f723e457d4b99939e0d545cc4ba194820e9256dc00b15b52e6652083a6971b1e1c50586ca970b1ea43b54b7f86ba0d7c3814b738bd2178c58ac8b116292dae2d9860e96c3232c00a800b00261fda5aec56d16b329943114b3f8d062c7259bc2b105a92cae2c8859704f21842591c26f0c1d2c7633085fd0d8d2b760058adc963713ec27f8a16962f2e142504af180162bc258ac0150026002c3f94afb802a004c00587f4904f1ae434586bd0bde179c47c8afb002a209a588c9fd0d8d1b8e07986e29607126424e86d516052c2e15a81c905a92c0e327859095ab0adc56a4aff81961fc23abc45b142d16c62d880030eae085a57dc6b90d7a1a2434585ef00152bc600980150f952bb604c8a4f81f6293c0684ae787e2164456fc64f092d2b7600a801314612b6e00a80130fc120fe00a883e95a7198c1714ac38cce181c2c8415382a6028c0714ac1865601241254ab992be06dc48c893510a626da559c2850b8e285a550c1e5176e0b9a54ac6770ff620143fe8a0b1356271c5cf83a7074a1a8409f84ab0a0a01fc542c9e90f8d29d6303855d0b8129ce15c821d038607c40d7864305f20bd406c838500f20a641014a5d86e60c7c52dc297077914ee10e853b002929561608c030025248e491893694430a8c42c82c91257264c3b949278d2e131a491c4a51265247e15c83891541246e24a853e922f0b0415f841e92270a9c15489b4921f1a5c4238314921b0ae41c488f58d260c4a463c69314b50a4e18f8293053622b653d807901fa0c42448c6a50d3e133c26e86790f4121ce15f831890b30a8c172484d85460b8a2cac5950c861662423c103083d2106497821d043e002c41fc013100120f610d821d0f8a01e2415c02700a9209e00987f4903316a452e480f86562952404c67d1621201e0378a20802f215400b47f990c21fe23fbc8330fed1fd641d87f48fe720bc3f94801909a244a3f6c8510fd91fae42e87ea8fc3209c3f047dd90b21f723e6c8650f991f2e41587ca8f87114c40c4425909210923c2c8470f8500c6018878487ab00f41ea43c9907e0f22366c03b0d990fce22983f28f8b21243e243ef88960f341f744259082109200ac0150849002e00584248027004c21240179236005a3fcc927002d1fde46380168feb23d400b47f3915a005a3f6c917002d1fae49180168fc321cc00b47dd923e005a3e6c92b002d1f2e44880168f8b243c00b47c3921a005a3c2c83d002d107e20f801687ab0f5400b43c98792005a1ebc3d7002d105620a801687a70f4c00b43d987b2005a3b1c7850ec51cce3c2873288231f1420840658f8a0192001c7c500051ef63e287bc8e631f1439847b18f8a1f0a3cfc7e10f611d2e3fc874a8e8b1fe43a247278ff21c9a3cdc7f90f351e4e404879e8df7202437d4717900e1c5a3a8c8070ea11d7e3c9875e8f4b20043d2471f901e1c7a3bec80f0ef91c6e3e5871a88631fb421847ab8fda1faa3d4c7ed0fb918fe3fb863e8f4b1fd431f471f8fe618fa2aac7cd0aa910c63d484308e371eac21844118f4a1042032c71f00c91c5e38b80648e071c6c03240038e06000a500c5a71401299e01c8a6694bb199c5954a118cc6284252ac2b915fd28e634b8b14944301d456e49ff94ba29524f6c3d916b927ae3368b0a93bb0ae454a49d78cb628da4e6c65b147126063328980931f199c5da457b8b5215ea4bfc5e716b1206e2d08b1c90330f5458b480d85722bc23ffc2b515711fc61558b0283d700d40f541ed806a07b22aac3d10aa9181622786048a0b113428243e187960f821f1c3cb07c50fbe01b83ee88c3112423040d1806603423a7c3890e9d1f4622b8b228e47115439147b7856a2aca234c45108d1038e01c80e28d9b09c44ee460f88ae183a0fec03b03f9184e5f7897e8a33115428c447987ae11e2308c4570c2117c622b86128ac70f642b1451b88aa146a28bc4550a2d0fce1ea83f28ad309d45d5412182422cfa232c4550d99090e22a84510be1011e0238019048611942b4478188ce01e23bdc5fd0a9616223b8c37f0edf1bac1e24569894e128c2b484db17ea23a4473875911e219dc3a982a316ae23023acc6eb0e5b142c2a0456993e621b44028bf50f2612143b789ce88cb00642b48464890f19b41f8859088cb011c18f872d0486011c3ac84870cee128c232886b119e136c05a87530d4218f44068811101e20043fe87b70ce612242ce897d07b61da61f8840088cb19dc18f82a30ea627cc3fd881b0ee20a8c1de834d05c60b940f280cb0416080c073859d08c91c7638e80648ecf000c58d87248eb3) (ReplayFast.packedGroup 6 0xb5a695c68d05660ca418a4c7190d60d0456a8d2b056a1fdc6388d2d83aa0b72695c86b15aa0b5416b81c518e134a647e82891131349e47d8289112d34964818289113d348e1b28b3e9a4309cc1134d1f8076082a68ec373077d346e2e7881a9a33173c33b8d188ef719843bd4d198d3a0e8633083a09a230cf416e4d0988ae115436d43a18bfa202c4e1854b0b3e162212cc16d07420c040cc8259136d341e28486910dbd340e40987ab1016282c2cf85fd15f2148c3624ceb85760f525b6c2bd16d92b6e2ab81d9038e0f542cb4a7790ee2b6a179ca7705e5166633685ab07e2166266cc68d0d2e30ca13bc27304ee06ba61dc6910cd230ea4bdc45308aa115c334897b094129660e68a588c731094009801507ae0f5468887ec85870054009800b084a0b0c60f45cb8cf2172c34f454f8c7215aa2a6c54d0a9d30fe2fe858885f70a7414a8bbf00f2036417d45db8bb623a425388e494a72e0452946fd8cce340a2edc6fd11b6176c66c86ed187e294266cc5db11de169433986310ce618ac68345db906a237447088050ffa27e44e38d0911de342c0db81bf19b20b2405789b51122176c2e587a1099f133c6754cd98c6e2c044898cd89a170b3c16380af016618dc1538b01136a336634f84cf09ba3362684c6fd11b620144fc8a8f111606ec68482ce951f0ce414b8a8e987f197432f865911ce230447887ad187d2cbe3378b2e8f2b2e6c3ca83e0933326645894d038c1a0e0436e46fd91ca1bf4476865b0b4202d4685883511ba2384339880513f20b3c16481b7037e0a841518d031182345e1a68cc78946239c41bc67116e91bf62d586fd0cae197432f88e711820fc40fc8cc70b2d1bf62d588e5016a04341628d1705420a8c41b88c103f219bc17c8cd10df9345e1648d1593261ff45284d038cb619cc40289ab1a060e92687c0f1029a03b241bc8e3106e0a8c68788c103f2082c2b380f09a271d2c3814d118a1619a424b4d038cb619cc3fd8805138626ac4fc83a702c605a412e8703136a244c681425d84ba096c2c44d0f85420a8c4608d0d83f219bc17a4d0b8b4a18b431d8673100a27e41648d09816a2392683c75311c934160db81bf12261bec681c0af059134060db89b482eb06140ba4c6583f2319267fcb5311cd31962d28c6482eb05d403c4cfd83020f1a657c4b5097232bc36d4cfb99be1a7a67ccacd0d8d33de33c85cd0d3d33d62e78b1299e7222c2ee88ea95670a342ea8ab296070fc45814bc397861b1a678c81d14c615aa5acc5cf16b12c4633185970b2207942fb8b11109930b619e8c2c99df155c2ad81fc99db132c675c67b0d4133a62698ce78baa1a92672c6770ee61dd44e3881f19c71a842908b9e99c30e941d68c9506ae05b450b4cdf8c6615aa66ec2cd058d2a4654886a499b715ac319869c99b3172c3d04cd58b8e335266bc2851566285c66ac6790d3d334e30085fb142d33460148208999f00b4104422b83a2013412a824b0b6e08aa36bc6d704f60e62666c789138e1a92665c1d70af133264e38b1292e7167c33085fd12e51dee2cf877a998f193c32187ba998b2c4c1ad89ca99870ff41ed856a99832c7431985869493222c0e787b7067e292416e82b7172b031451840e1893212745ca865302ba0382555c1cf1555292655581db0f6e0cfc5248a30997b19fc65e4c0986ba0a141d545c58b8a302265fc0cb01dd2c6e2fe8b1d0d9619fc58d4cbd8d02285a65dc0c305ad32e60658498996f1f943134cb58d021b123abc45f0ead32ce3ec86269963174c31147d98fb2161a657c3810c1d32b60c28cab853a0f1a654c27b0c1d329e0dd82ce994b0cd45b84ca388721602650c1d5038a28c20e5c1cb03be261264fc8e30bc617a456e4c9d8aae165a64dc8c10cfa235a64cc7a5102132561ac8167074d09e613b82790db909c61388c94859706fc1654395857e0e5264bc2c101fe0c52649c663016a324a64ac1a9044d324e1ad8a2099230a8c1ad82e496b32d642b54c8f839e0acc19282d495930ae45644c8d87de1e6c3d04c8b93ce0b22644c0a501c51e062a085470a1e1e02597cbbf05ea0bdc0fd8b2e990f0ac417c4c85844606ba641c2bb057a0f4a509ca130d493206199886c98ff1b14506ca0d0c4131f630586dc98f72c4c507ca0f0c4531e634f8a0f0c411cce181809906020c0c2d780fb0e661e9a63bc869066e221a63ac2d705ba0adc15a81dd18e707843e54c679102031c6334c7190d6031c3fb4c6f867a02fc16d4c6d85620b6250cc6290c46117c22d8a1886c70d8c1b0870298d711dc15b865498af24d462b4c6987e22552633c881017e1faa632cb5311d5317e1a98c5f074d318e06380bf1001318633e89f098bf04e4181454f8f42153c4da4c5d904a21c450b4c5b809a04d2616c2d505ba0adc15a8c2c952707745494c5986ca1b1a62bc8531232285a62ac27f0c45314e2fd86c68f471e8c26f4c5186660cc4433414182820c0a627c87d017e031c00b4c4d89ae175434e4c4b810218a2624c2b70fed311e5a48830988b155c2d385789887224c414888f142d310649c891d10ae285a61fc37f15d130f64dc83a4987711cc32a4af78cda2bda61cc5f90b0d30de1f7858a986b013401745d18ba21e4a084c6230c52099408484609867250c00a800b00261fe241fc92f107d30c6344868b15f5)) (q (ReplayFast.packedGroup 6 0x114c22a84570505377622a8457069a0d9447a89469bb706041de4dd988a6115c0d681a90b35367e6cf82ce9baf030c6134dd588aa115c343866b0dc9374e15582e29ba3013406081349b9f114c22a89e09b9b031416e4d7b88aa104c22b8d7a9b97035417c4d958cb636546e4cd79127d371e0e78b8a82430acc03b8075083a0c4c18a82270242068c16d4dc586520b5a6e1c1dd1715370656f859a9b7f05b44f44d9183a236426dec1d1004609526ddc1cf05b9368e1558da29b7307240ed87c49b6f114c22a8db692f7114c22a84570cae196432d865f0cba251c49f88cb12661b84656897b0c920bc42cd4db793c2248a46fc18f11bd36d601487c49b2b196c32f8d949b5f0a1c50b4d95927e07e44654b178b422c5a569c2a306b62b4a6bdc34d069e35ec3724d099b2a1daa656c66b1a112c5e4f2881a960b0ca416a49c9965a27245894ae3826204d407f80c70f890a0e3368b16840b2014339411d91f224fc141820511f20cbc10e81c3052e047412685eb1275081644a845708aa2b8c4a38451195a0cbc52f88b1160a0cbc34681c7040a170c6acc5ad152d32b6376818909d6150a582c8950e1224ea571c37911eb1ba43704205926e168c1024283865e23e447a893b050613ac509c937094e24ba141c68d0ffe251c2d186bb0d72170c2f586ed112a24dc102cb25038e17f44858845088e0afc3fd880314161eac311862104fe0a2c141845b16360d342d683130352081247ac32f14be22c408e870911291ffe3748d088e13168c32d89e51ab504762a585a30cb623e44228447065e1a3415f822d043a070c1ca8297063223d41a68373174e09344a388cb023a170c2fe87ff11620a8c33987fb100626f44e18a0b0f560b944c086cb0c4618840a387089383356c0dd8b048ac307944e04539864232b453d8d5885d31344509424985d20cac007821d049215845d38567038614e412980fd1b5d21ce52089ac8ac30cac10e82490ac20c42174c32b001e0024571821d049200542b0887285c30ba431882e09b671dac4d089af10222d026d8c01911f530061958249174e0cac007821d0492300415f853901fa0c4418c856719b236be21f81309b5b18ec31682e298030cac10e82490386094a29dc5cf18010926007800915c60cac02882490a752e8e0f98ba29b570fdc151899493332664592456181fa14e60078539174d09de2f28daa84930874007800915c60cac15f80510092005453d8aef0ac221cc34a8155101e0e6c13b827b049217026d5c5ed002936a658e88ba9b4f0a8c5db8b2c9b4b1adc21f86b89b470d945694da19326271c58082c89b3f02cc4894d9d868617ac34586ba95c70cac0808697122e2b8a6cdc68d177a1aec2f48b609b33030c07848f586f223d26cbc375062136564d7881a9b2704040984d91809a09526c7c4a71199312615a8c489b1b0acc16b4d8b83aa1fda439c69510e5362610d824a9b0f1a5c08083149b0b142c5ebc47517ad360e4b5835b11a5360626986a497d32fa41214d7f9aa20bd40d78273073135f60618d2e8e431c840b74ba3857e157c0e18ba29923198c6484c0d83ca3032493c101124d042601a81089a0719846814caf8d2232ba646c3cd191929ce0078a72820700340814c778ac231da6bdc6930d1e1a4456e4d7988a6115c2ca4cd7851a335a084cc2302111e0e33687829433308c50c4caf884632ba669c44f19a51d5e22487568a071134281478191be1e02234c1d908d132362268c8c8f2b0f2c3ca4b038cce2c0a115c0090455317643a8c5c915b0c84456453b857e14ea538cd4914e12b6e2d48ada90331ba440c41038d2e040a6b0c2990e6d354e3238d609a8316b46a04d478b5a34e2642c66b1a8d1eee33887ba98ef0afc6424c6f856e31ba5f6c55717d9201e034880696db19c45b64c518ce2354a612cc5118ed28be6128a2e94eb1a3c53a4ac38aba2b0a578c89515e12b764718adc99b31a5466c482b887a20aa3e1c03d0f850fce01e83f29a430cac09a812f009a03fc3e64c39928e002c690446f88de11c4383879d0f4e0fbc61c4d77818a075416c4d75843e0c626b9c34f14411c5638a884c9ae3274c3524d6f80d235b607180ee9a43251c00a80130f9914660ae84bd0a31243e1ba83190346089a081c103058200440038423121e348418c4d6b810201fc31244698b5a0fa46a084690b0135a614e82029acf0dcc15c82f4941b283436540df81be11d424d4c8d89fa13ec6464b398b5a2ce22bbc5ad0aed32762d48c9c9acb178c35b4d638bae25a23edc7db103e2cfa6b0c65305de12826afc2b903ea0e1417a4d5d8ca6125a6adc1bb0ba6206a5c8c339172135661df83c1052a05d26abc00919a200ac106857d04d6155c0fe4acd959a2cfa6aac55f03e6164a6a9c47501be12826a8c2f902b20bd26a7c69307121b72699c4191a651c2e2e981bb0e16206a6a6c62b0d3d1f663ec86209a9707140ea83d69a9300e401d82f89a8f07d41c782f49a8b0a646a1c1d104192d9615d8b649a830fa41ff4d3f83f20be269ec1b3136934ee2eb8b128daf07e42c982f505f2056436b478387e2121c3c184968c0719841ae86030d8d34e60ec820c88d310dc2344d37838a07543e64d318b3e34c269ac7ed14bf0ad452f4d2d818e34b2699c42309e134c62e78c7a94cb29942b64d2f864e) (ReplayFast.packedGroup 6 0x114c22a82e7019612645f44bb980da250c191841319b2114c20d807700ea115c18883130ca20afc16081fd020e16440c08bb897d301b44a1841d04e22a3c49144ab80da104c66c84aa954b01b44a182ab1bba0b8a39bc06d128637544a38113127e17f42d187fb1416270c39b81e50b1218cc5fb806d128637544a38aa509fb24cc27e893711bf1bb446f4aa588a6115406e8d5305ed1cde089893f16ca1ff4531845308a20bd415e82b10f8a22c439b8d4112751cde6ad8895052e1cda089c45308ae07e417a86510b3501b6089894700da23e450986eb11bd12ae18e8d7c822701b447c869908a2115435f81130dde063c25588b1125e006429f483d852e011a255c6bf0d32044c377851d09561a646cc8be8895701b447c86bf0d32044c0c786ee822701b447c892f094e237c49b406d8956232c036893b0b9e242c42284470b4a197c6bc899d100a1ff440186370c6619e433d89ab14c6271c3d5856b19f61a94216835706b2335c50b8c4b075901b603686430d321074209811303ae20f42fa8b769093187c1d2483d8226323c4718df5198901b65528cc511c601b425588ca8487323c44a406d954a0fdc3fe89c7100a26ac32f839f0d32115422b811303ae31ec41e827f0512225403685c3133a26643528675128e132436d8d7b0dee0e9c28e8161048520f65968ce280db0c94424807500da104c12a824d1b7a20f46378054998b12ac46583f70ffa271c40289ab0ff6108432f890b108a111c33e82ab069e317c4ce8cc50d4131ee25588cb121621142238c7b11c619f4155834f1bde24ec552865f07ee26743fd88050ffa17546f9c4211356271c18183a518be1a842578cd6954b114c22b859d0b462a9449f4def98f6238c33e84ab1196173c34f8de3902228246bc4c7b8956232c63d86370c5619ec33b8679128e35ec6f1893b19f7173c25588cb1216211422385a51af21fec40287fd137a26ac53189c705ca0e941d38cfb0d4a04ec1468285085a285a6f1c1131b2b0acc4e24c7b82260acc63d89c5127535e62d283f698f7173c34f88171356044c25588cb191e22541448c7b19c7251c6bd83a498f70a242e784ab1392232a5c6c5fd18f512ae6e78de2822712ac49f8113119607e43a1c5ab1af1044e458811311c619f43a1893b0b9e1a7c40b89f91356202c21082a512162114223834f169a26b45bc8c5f06060a34142801d036e025c4db4743895624fc458845308ae16a42ab8d791b2a16440f281f90cce232c4a3835b19c61c52255cb8d095622c408988e3054a19f41cf869908aa115c32d85a3133a19cc3fd88050ffa10844d589f9138e317c4e782c70d4200746f7834d06a21d0c1d68df30dee1b826f9c1610992114422a853e8e87175c4858845088e0a345598989095a1d0c6f8c71f0aa607026f7c8b10226238c152867d18be242c4228447198b0c0c1d284af15652e3608988e30cfa173c2cf85218d3e2044504865b0ce512ae08988e31162251c1aa8bff0a4227ea089c8b10226251c5c6835b06be232c4a38def127e12ac589881114123392255c947198a12ac672c5a3164912ae33b890b108a111c3fd88050ffa282c4d589c717ee0eb435084ab156533161cf816119ca36da5c6c8b10226251c33b8b8d13f62c7449f8def1196198c66287150b9e07946e4893a9bdf114c0fc866f193a35e449d859d1bbd2e3645881130a43338c46589470cee2e342e7852112762f7c4058a0b163a24fc0fc8dc98b5235e25c6c6771626202c5058b1d127e07e46bc859d133114862648161128e242c42284470baa090c0b3816d0a42132c5598cd3171a0e92671c161128e19dc6718dc90d4213241214dc98cc619dc4058817137a282c4d589f9109a1b1c5968b79135a09941468e0099cb1a6422884550de21512671c9470cc619dc672884d03ca37243fd87fd1416271c671411388aa115c3a788cb0cbe115c22a874f119637ec0498def022626b43b28993137a1ff46fb411388ae11543a788cb1bf237ec0498def074e37cc1448895050a0a340898df11016205c4de89f91c022de26f8c8cb1bf20e9c6f98285051a242c42284470d421a9433d8ab302ce37c46fe4113815a058420d841d082613240898a7701fe0cac0974dfd8ce637d62ce8a6a9bdf232c6fc8df305122254142828d04fe0a8c4858845088e0d646bd89890cae199c6fa893f0ff620142d189bd13f236ac4d6801d1c0637bc37d4dfb88ae11543a788cb1bf237cc1448895050a0a3413f82a3121621142238dfb1bfa1fec40289bd13f22de44d6801d1c020d646bd89890cce380c17381970df602c44974e03803a242c4228077012a1bec0ca81b703fa290c49d4e01803a242c4228447074e21644268095027637fe0cb89b69bfb114c22886730b3a168c49f85a507f62e8c49d83e90f8937c63fd88050ffa26f44fc89c710b226b409d8df09bf7115c22a874f0cbe232a6fcc8cb0f0e1e2c4de8a090cbe37d46bd8df7909a07946e4c6730b3a168c6e44df58cae199c51b893e9be70e946bd86691bc537c666a890b108a111c4f4871d0e7a05bc267811319ce1e9a6f7c19705cd37b602681329bd7009c1274de99b9e24ca6f3c3dd0ad537962ea84dd0d49378e4998de1894624ba6efc5cf133136e62eb869e9afb0acc20d8075083a292c6be8a3b020e36e448783148507)))) (q (q (q (ReplayFast.packedGroup 6 0x27b60058013002a1fb24dbc0130016005400b49b396a600ec1f885a708e611d41eb883f07d22fb41ffc43707fd26c60098015132f002c3f5498b8bd22aa24bdc2b915ad251e6d982c692871a4c15c8654927f13240568bb092770d0c60c4937807200ec1794933929613ac43c492f92ca13ac44245398d72179c272883e80db01b429c424980da0922491c06d179509de0368276921f01b460042fb80da0bea31cc06d0c710b0e03682c281c301b4070417580da05d2485c06d174923e60368b2e801701b4005401380da004a47ac06d14a9238e03689b091bf01b4539429380da0a4a456c06d115900560368014919701b45df456780da159a1c8c06d072122c60368aee912b01b4565487780da299a422c06d158d203e0368a708fff01b44f647c580da27ba39bc06d157d1ac6036880e895701b453d407980da01e222bc06d131511564d982c688a30f9c3b4415d82ba056424d410b825604d425d810a883b2b6c5a7441b8aae2ef45954413811e082a1d1c4bf0ca90a0e5d682c6848b138c239892684870fa41e9419b8c6204765db83ac822700f453f40bf912e30644a6407786aa0e9a03ac2b905f101b603a806d128625ec32c865f128e232c3738db680eb24bc03a8a6b0b5a24ec6bc88cb094637a203ac8051356114422a811d11f2066c45880bf0226232c03a88e3069e046444a824304fe01dc43b8c2b074e24dc0b0853e80ef073c0368943067e01dc637822b0f6e1f12121c19b116220144d5811d11f202fc08988cb00ea114c47141198512114a03ac11300da250c20d807700ea104c66c82b306521aec35c8243039e2e2c141839b06260c541ca8245013a041c08c8ae2850701b414189428487170c036894306520acc20988030f5610742f98243128e0a0e3738a12848723e444a828900da104c66c807700ea107435f839b062609c46e4893f0b46280a089c06d1286107420982b11556044c4718cd906521aec16a81d70be5044e47c806d12860ac45558895051220144d587fb14160bf408983a3128e1a1c65686e7126e05ac43b81218682375a05fc06d1286066c458811d11f220144d587fb1416106c209812111c6090c44a82890506114c46582b10226251c65686e70d6213c452f82d7018e02fc3e2411391c623e403b80750d7e2ffc1cc893f0cde044a229c34f07490a0e47c880513560a0c1d24243833622c40368943048619345554243823a066c458812111c623e43fd8a0b137a114c03b807508aa115c25586510542191c15888cb07260d3c17186e503ca251c2cd82428957066c458806d1556250a121cbff127d048640289ab11f2090c144806d12860ca42098cd9045a0484223c34d07490e8e036894307460ea425588ca850701b44a186870d1a251c1aa88e28337047447c880513f226ac0368943125e0a0c0cd8975112a0cb41a188e317e621da0cdc9f900da250c1a6819b128e3754465834f135a238c05a832f10ed066e4fc89ab00da250c4858845088e0d541ae835f11c60cb4197889510ee0a2405a83ad05920b3c0b4819b055206e44db4283925e047447c806d08260a0c4718cd91bc224cc39b834d0ffe251c1ad874311951ffe22a8457132d1d0e33882b916e91cde6f089330e6e373c4654737823a23e440289ab074a0a1414689f90ff626f45bc8e01135913f63cd83ee873b05b414683ac8507047447c880513f201b44a18b1f054a273c00e80ad016a02c414188cb073a12ae1a683551baa251a1cec877100a26ac3fd842100da250c2288455074a0e9c0b0839d126e13ac2a1812f0dce03cc4a3868306050e76142828d1216211422381671312096452686fb0d0a03ec0cc82fe8507047447c880513f2273c58f89ab0ff626f41a783a5051a0a14700411d80da250c08e89470d0e1ffc33484fd1245047608e834d0ff6282c03b80750d7e12ac499873711c60e7459f893f03f203741414737823a1afc25589330e6e22c41a687fb137a114c22a8373119632e442c473780da250c03b8075083a104c19a8a5f0e6e0e7466c82b31476323c16b81d5121e02743e2473780da250c19a8a5f08a611546288c271b6a2cda255c4ab09fb01b446f89428957122c491411d8956251c0368943023a237c6db44ab80da250c22a845711e9047646584ab0ff6282c4de806d128604744718ddd154a1a0c3f88b3f03ca1b24065893f050613f208ec6410c8e0e7c0368943083601dc03a841d06460c4c18a8737044e00440838181023a19b46b6473780da250c20d807514b62a3c0c08107014631ec49144ab80da250c03b841d08261cdc2558be911c633641918c890e860c5418882bf198a089a3a1c06d12860c8c2098cd9083601d43a18313057e0b0408387c503022ff23a1c74300da250c1cf841b00ee01d420e8cc5044e004408e8106998b01b44a18a8f1425322603689430646104c66c839f083601dc03a841d1912054c05181070302296c6628313044e376408e4cc588a611546ae4c8980da250c191841319b2114c03a8455062a194c24b8c8898f7114c22a849897d301b44a18737119637743fd89bd17d222c442c80cb17d222c440289f9135a02b40764c4b8302296a5f4c06d17d2250a255c73711961fec4de81e509562a944714be9866a297c52587c5177307546e644ab8ff626f439b8bb9119612ac45882a303ca) (ReplayFast.packedGroup 6 0x2c0a00dc11300360e6407086128e47270c50585890c662fda070c0dd022e03845458db2873302f406a80ec808b20144d589f90e1d006e00d88b711fe011443e88551296184c05a80dd01de05845cc88e90e860d342b383a70f121e2c4c98a09059e19cc038c1b10b3a0832022c0450c25006e00d8b6c808b19c4038401b8e46011400d861280eb173c4ce401b8ce2037408b80e100e201bc05683ed01de058403a81e50336129c459884b122224b443c8951140a13545cc872b11ca006c1cc4045808a2db625388fa95af07e433785a915b62ab2022c0450e4719bc037861303f219bc06e80e116da2fa45458a7b07a901c608b80bb00e10116089804489fb259c2d68401157a0fa43f541138ce2184a022cad7022601143918ad700de30d42a585a1139a1fec40289c313561294498884f122a21ec04b816b0bb60e9c15c834d05ea21140f2807b0b1613f45bf4ad78e460374077807503ca011407083ed140b066c2a585a10ce628142c5407580ea2b5c17947239b9201c43094113894a22d2022c06f008a044c1f98dbd0ae716b455e840308020fa453f8c8301aa03bc046880e8227045c39580dd01de01bc1cc811315ad0e6606e80ef05ee0bcc3298cd903ea126c3918d46822716b406e80ef05721a343a1880f0ace02346a3820d080a03242b980a10ca901160378dc9008a36f4038c0dd022e038454580c107a901166e485ad157a29fc08980c107e60112037c039007601bc038893700ea0e626e4c0d5017603b2089c11701c2030405d81129b7b12944ab44558c6e18cc22a4c518aba31426dbc32d110d038606e80e09b6b02f46d9c0c507a9367e10781ae9aff130c23c4c35894a256204bc80513f2273c04b8b1e8e6b0c9445045198a320c52301c0fd1869045e06e80ec803705ac1a68387070a0e9c03c87870f1201ec50587351326045c16482cf003618dc58389130c0613fc3814d7d8ff6201450589ab0d9235ee29283a699b3194c4f787ba8e6f336439b4d6d832e162a6b4c1c304060a446a9c29900f135062818bf695af053c56b839899f707d41014ceb838a075400b4469874e0e9403f82810e4101161f4804508d1338e06080bb002d33160e281d5100132e60e281d50fd932b61948c2714be322605e80c50fd9321e06282d898f7030463d4097803a0a941aa86830ff6201421089ab060601dc04b83a498f7039c5d6c1731759280e49b8a0305e51b0631986c10b1131e60f081cd002d31be27289b697171a345c54c51843e170261ac17302552f962728c6e9743129c4a44b7d8dea1ae25b3c00d01fe2f9403c4b3989ca04ba59bc66f03f2321c06a80dd0562354417a8d49184e0b6419481c503aa0e641ec827b0b352cce05e80c5183d2bbe06087f295d3025405c470f83f219bc2d58aad041606c413f82c7074a0a843874adf82c605a43814a4d865a3062509cd9f058d24fe02688008e671bd435b430f81fa19bc15c8d490d6201e418781fb05e9195e05d80c10fd918c605d80c1100105060a0873284b307e4158855f038a35fa012c0250cb609644b08b7d0cae293432f88d501ba142c24c803d05f625b424d894f0ca618ac3188753110224fc56f42fb8a16037424d864b093200f43738a7115d209ec577839084b3009432d819b894e253a012c65f004a2cca055c0ff015500960fc80250cae037450940259672066c32e862b0cae256c0fc825906fe2fa45b2893705ea035406c8b3705f6194431687ed031635a44c3859b12ae00942ce85f70b9e024422c8c789673197c59c8b338cae066c5998be696bb30d436f4b3387e216ac3b48ac3080610cc5b0851116652ce60cd86870cae2ce4374837f0dfa24dc5e58c509673195c12c80dd03f2284e17c865316cd18b60fc8b39142509660cd865d11fa09641a6838911ce07e42d58aad041606c413f8ba1163d096632e81f9033618b432b8be9126e0bd45b280d501b219443f68b370b362ce46b085f712ae34a444c85a50ba606ec5ae4097812e0962637c4ed001529be060841d82fe03a20cdc65d0cb2195c4c1886512ba037463d816114de241c0fc8be916da0be42b382bb083a1f344b5819b040607444514a6f979607ec5374a8f83f22a3c6374c7b8cb219744ae8b57130531be64e89ef05f1314617d83c49563036455842fb83f20bea085c04902152fee3478bfa986b145403c4c0183f20bec1054b8197021a7a5fec693192d13be21c84ee97d307e41794bcb831605e403c4ac981ba2b22581c0c118692ad60e98ab4848716a41f88b53160610040f980d704852efe1f2857c976f0d5c14283a497630fa423a83d6975b05fc03c4ba58016004c00a87dc9727087c53a4b8b865a1ada31cc00b0c712dd644d85e7136d2cde0fc8ae300f21944597c60d0b3524fe0c1862b0c62119c29f893f15c12bbe3e28bc494e71a4c1958a728e7f1cfc0b74ae39a922b7e1c88844957b07c455e404583b201140174ad780d6064a12cc16704b12b2e0bf80f0958f145c3724a0f941e1a7a55fcb93154b198433188d4951f07e4179898719a2159c0734a7b81de03b42b38029040529ce5ce86b094e31a1c37386da8b37166c3e1859294d716ac1f88adf0b2d299e303855d0b3529562f1857e949b196c32e8958942707e44f78c9c940707d403c419b83760a240cd49ef857a33aa4c5c4e71315)) (q (ReplayFast.packedGroup 6 0x2b2e2f3821f04992a562728d9294ab15642bc4a4f89da17bc35d4a278cde07e450349fd81863442399cc9519ee36bc6704077803a216404a80768ac303140f082dc8a4b129c4a942e194be292c69b8dcd0f99006e00d895300362da2117c3e7005d01de1d283a7109a01fc12d8dfe803701dc11788ff003623444b1894b06b6128c3098525116e0b8443e84db1b662f7c0b08817102203c44d58a09017a031459683f7002e09fc2ce8a1c85c319dc1ad885510a624d406183e301e203b412b816101962a541d383f70f0e37e44de8a0b12c2289c1704525894619dc1ad8853126a15844de8a0b15a62e7c363826509f2370454a89610a4a0fda2b0c765101626b42428bde8a4b0d6c4de8a0b144e2b4a23ec163046511a62fe89c314163302117c077129623fc00d88d106b611a445b852511d20aac399856113fa27fc30988d106b6149447482ab0e661584527833f113627f44af868307e225842a585a107ee1fec40287fd08421c344d58a63161211f41d2822f0ad5293e52f879893fb0aac0eb8a25041a079413f82e3137e114a4fdca4b0e2b33ac16e446980ee252c47f801b11a20d6c151846911d21a0c3998bf107ee184c38a887d016a324c16480cb0eca26f45058ad30d8e07942c289fa8e2b01dc47f801b11a211a4474873317e21c546bc895e8e6716742d583f712c21fec5058bfe8e2b23fc46885ad0c261c5444d8343156a17ac32487328e2b16b45f883f70512168c508896103ca2d4a234c07700362344151894b11fe1c544af846910fa02d464982c90196184c3b28993137a1ff456983f703ca16742d089fb93d62582234c07711fe006c468835b10a624d408689fb113606ec5bc8765134226f43c58859074e04ec23449fb865e0e6c1248ce3002e0744026897f005e0f9c4db810109ca04ca38ac8d105460b144a588ff06b6214c49a85ad0946184c38a887d016a324c43982c9019605840b18765134203a44de878b15a60e940f2827f04b6081c56f81d90e4e032404980d08e2b1a3419780ab16fa139427689b70bc6156438a8579038e005a4edc017139b0adc05e82d88ac30754106820904fe15823ccca4b002d1dde6d28c6e8e4b156452a47158ab2178c5d4452586520acc52f8a4b1aee005a28fc0b50e4101562f3832d043e25fc126829900a910c64dd89f2846726243818d05142501de00d8077094e233447d89510cee0d6c11986a10a3e149c4fd8b9e87c7030c5658d0f00f108ce4058817141626ac6bd8b9e84632ee452587f68327292c3fc417385461d4a03bcd8f094e23ec1ad861300ee38341a0832910f223943418c2b1afa1e1c4de8a0b1b461b240f284f9144a37044a689cd129d01de25384a511f6363c1ad892d1222212c459819310f205cc197807683270d6c086816b18561c543c387890f1607944de8993141232445bc89ad07ee032c04a81b1003a065c056859d01d21bec10387250116034409b819282e7129c45984a511f6363c1ad892d1222212c43c817300ef239452780970eca1e1c1fb8b1f00ee114c2ce81b10a4a09fc4ed89fc82e7129c459861311f6363c1ad892d1222212c0558173019621643b98777137a1dd44c98787103e362444b8dd916f232541d383a5037206ec11982310a4a149c29582810d9227a465e879907c610c26c4c699121e200431881d1009a00bc4bf83e7107e119608084e51b9d05ce055868d11f60d6c232894f02e6225c4eb835b100a26ac4ba41738d32243c0b988010f16077c50489cd129905ce48788010c6200140e8804d14de03a40b08173075601e413f8d88949f1a0c151835b137a10845058c910606304c36480990962293a165c0b70595383652f8a4b100233146e64e0b94be292c5dc87f49c131a64487839b0fe5381e227844d0d952fc61ad87fb100a26f44d589f915a60e945bc81e504fe2fc259cc32f167137f60ec8dfc9c0b07440e187f69b1f006c6c74e03914a2aac0e7833f1b9a3122700c2911b11371619482b314be37146bb80bd0fed362e0e28d8a9bfb071c3fb4dfb8e4e03426fcc35b0f0e282c5cf84f91b8137de4928677079d37be1898def06312ef65788bbd1139146654e83f10a312cce1f485808e4717f439141a7834e00445994cd399a632f43634df58d961b243408cd2834f1a34159832916660b540d381a30caa0c4c18c84731bdf05540834c0b818a302a6f6c46b0e3d37a606d849893fb1a0c6d189fd0d910e6e346832f01760b0407f8c970632087c10d839b025604bc02884e50025378616080ff1aea004a0efc68d065e306427284ed009a077c4bf800a9a5f030c1598d2e9bbb030c6e14873816a21cc1d34dd982da375e14383aa975f191c5d74dd593fe00b42004dc1941626f46e04baf8542194c5d782e49b830fc459385198196146239cc84d0e721b2a28cc66d05c20b940f28637160e1b1c27c85f71b8111965938a9d08ca194c28c4dcf818237b2502c0c3056602ac50282da9abb191c6ae40ab817602aa599c2b30d1a2ccc6e24dbf816a26b26dec1671b7d36ce4e58bde986b00cc01a82e0940b073450240ab858202aa5ccc2b31b8902ae06b80aa8737053c1cd4b3982022ce2581c0810e4113be2f58b8a8977013409a812b005e12ec2774a0583c21fda089c35b06aa2302055c4750155006e00d895300362da2070c3e903be) (ReplayFast.packedGroup 6 0x1a3415c8bbd0b4616943a18d0d07e622041978c9709f92ef61a68c231779165649b859510cd308e3a18c42977b19cc40187ab100a26ac1a6835f06ba34443a18937177a308c13f8b7f198e060c34686b10092119c0484cc7873e30fe2518d2898470ae428e8d0d0d1a308c1d68b030c4e18a42fe85c3110213ac35d4bbd865e2dfe251887a946700143ee4a13977a2e7c44e461590fe306443342a981620aa4164411386b60d540228615118237144528833100a1ff44d589f90f6a2cf405a82c90c7a0d6c1aa88c10d1a20c446288c906be0d7435f8b7f0466044c5098d83122612240dc84c9149a2222419c8331a2219cc251859d12ee25f451988ce8c2b0d541a68615016a30fc632880513f20b241508cc698cb19cc25185a311ce31944764c3f8c2a0d3415c87431a1a384c40289ab18862cf461f4c438946213a61fc34d1a1a384c3fd8a0b016a20144fc82c90c6e305415389c306ba0d6c5bf874b03d6310c05a82c90c76128c61f89589c2719cc621c4a30b46256230ac355008a1afc1cf8615114e01bc25188e68c2b0d343a18a9f0572343434c83291c2a2c146bb8a5f0c2a292c3ee81b10fd6174c58b4b3d851a21860b483ac8e6b0354077459585721a34196880d062a1f1470c8125013a041c03c8b3d09821022089ca131c520b22022c1130b2a22f439a8941124a217c688851f12da011446b8bb3094621844ad4bb38ff620144de89ab13f232441d389ad1c4e2de2430c8610ce635e42ce896914672d4c1f8840303ee28cc6c7404590be250439a851f12da011433984a30b4a256c5d989688a3f344428e85fd0b4619cc3fd8805141626ac4fc86c70d960e941d38637027e0a34142851f05911656089873510c2250442f8d111886235c251895b1b32220c6e7896d0b560fc42018a3308ce01e438881f70b29373e2d186730ff6201423489ab07de0e9c5db879b15bd33c636584690c6e1a04172848f0a09319e06280bd0ff1310e35f839f1c251cd61a6835506b623bc6e788d68c2b1cd46c441138cee18541af835b02261afc6218cf1162634ec63385c30b9e222446a8d8303a63112678c35b0226310c33b880b1022282c5048673094616744bb897d119e1da45a98a0107d207cc06b87f698870d7c1aa834d18862c4c2e78c6719e2377647688eb0cde18b46864cf186be0d341aa8c431c8a319e5ef84cd19aa19dc6268d110a3a17f42d186730ff6270c50583cd182a2fdc3c987bf18bb128c2824c43902e20444d589f9141219cc2d18e450e1e23b2424cb1d0a9633c2089c677022618565028c430d3e18544244c439016205c50589ab185b1b1c30e83a4969734bc647886695470a245a58d3a940b19dc33987fb14161b1c3398805135638cc4ce41139a220d341aa835b06ba0d7c08984a31546168c2d28c2d11a6230443588a5119e0c9c5024c2d9c8a229c6cc886c954719cc3fe89c71a76317458985cf185a19cc3fe89c717be133458985cf0ff6270c6218e45006e00d45514c2d914e21b4475888b03ae30b2621c7fd138e335433b8c4d1a761fec5058c151886319a62ece231149310e1468cd718ba31046218ddd1155319e15c87fd138e34ec33b87fb1416305440289ab1a22147472183ad1c821c8403d8937108a19bc45d8c67113d044e1ad8355069a19dc4f884a3101620445058a090ce616742d185a51c8e23b40898c6511cd391e25186bf1c8a23544698833114a233c33683f10aae2d4c50082b301ae2cac6bb81f31309391625182b9168e1d0c17a81f912b118563c3878b1416282436386150ce5390e33b8d110a3a17f42d18673100a1ff440189ab138e1eac1d689f11606189a720cd3b0cee26745968bdf074a0eb42e788d309920d540b088b912ce21fc44e88eb01860c3a5aac67116a91ffe2f587ff156938fe06087dc9c7b1e4c3a481ec88fb26ac4fc83a5074e0a34142847c9c7717a45784e3989d60d0c35e4e37861a04aa71ac13f0e410c3e195830e9c6718641d24e31860238be0cf81ec9c5b0f2c1e8856a9c57092409a812f009a03fc3f94de181fe3784097412d809a04b2714c0211225378627184e91b87378434a801298cf22041248c671b85389e09d80769c4b2abc1f54d9983063662667c5ab07e21da420189ff1baa119c0628ccf041a0b740fb833f053d2b9e3368ae69c4719dc69d89f1111227f4435454f8a9e1222710c0db01dd387e1448cb0861f2e74187812e95df02ec5774e1d873e1afc0378b429c3711641fe4e198f8a03c270bc6490abe35dc60f4e1583ae2c12709c06f1b9936d60e287f880df19c406e811700de2a2c6da4dd782d2375a037c67101ba045c3dd806f1516031405e83d69c230fb45b14e0f83e228924fec1cf13f90f361e683d10b0d37fe26686a09a6317f46984df9830603c26ecc5d71719373e3a18dcd8946256a6d9c1d50fc136be06182d89b271cd4477833f11151cd619487349b1f119c03c4d8985620b546beca4b1af7073c0e281d50f9530364de8a0b1b4630343634af5839a2bd269bc19d0e3d2c161598b049a231afc1cf801a973f13b45cf4d0594be0b7416b81d5039e330615b87ca99270ac45554bf180ae2a52131c2630b112ea62f78afa8daf155c31686d6973f17a435d4ad98d1a2b62238c4710e192df63cb83e096d31a341248855136e37844bf804d1309))) (q (q (ReplayFast.packedGroup 6 0x1b1c31b868105921d9425189bd0a0a311c5424055816a01bc08980450a3e2c9440289f9135a2224462883111aa11f42d488d2804725fc011805488ff01bc0898045074a0e9c144816312fa11fc40f8a090ce613f4280c595110d11fe022828912fa0a141468d11079a13f444385951156381c28e8b250ff61ff44de8a63186a27a43e38259117616a445c847f0d921b2c6fa86330c32379a23fc4f90a3a2c943fd8e07137a30d44f487c704b222ec23f85011ad222d223fce0713d21f1c62e43cd9b8a229212cc9bd0bfa33c458e406f822601bc1e682590f0e1e243c584211416264c50486c114120aa463286730d060a9458f8bff139e11fc2d286c90d8e0c0418187a50bf606640a184b101f61cc42aa46c1808a27cc63284a302421a0c5ff86c909f22b122d4c5a912ed153e2ce85a30b4a23b44bb88ea84b3044c1cf83a504fe29ac0898d110a3a01bc1e68259074a0a1428f86730ff6201450589f90e1e153a358c9cf0dc60c0a2a7ce0710b6153c47645f19c0e222c414854e8b2b16742d185a5177909661e6806f1a2214740898045074a09fc1448259103e28244f98b25024216742d18c5b144e221a12cc3a505120a1470382591926229c416854f8d0611bc36443cd80de044c0228d110d7e16543c58a0913e62c940c1859d0b460f342a78bcf18450f3636b85a30b4a17c444e8867113e372456b413f9c0e17f458e86270c460f34365867f0d0210ac040813f0e7d1656022806f02261ac44ba86d7058a344434682b90a3a0e7c1d283a7050a237c0b086730ff6201450589f90a3e16542758afd0d8220343878e0710b621742378079160e2f1c5ce46c1874a0e7c44f866f03f20be406e8c3e8b2b1b5c34682b910ce16545e08881174620341c380790cde07e46b082f901aa1f8228fc1130ce61fec5058e07138617f458e851f0d9600d436046d7865e0cb443346b19a220114089806f12ea1a346a4888712fa21a441782490d6213ac5778b9c89b31be462f406f8226136436b87870f121e2c505899314122c942518c650b46169434186c909f201bc5f98ac5916a22ec06e8b2680df1afc1cf806f1c3a255c0fc8a248daf1364089839f074a09fc36b8a6b8b3a168c62d8ac518851b5e14480451a220e7c59287fb100a282c4fc8a6b016a0b244e786370bb6222c58e88eb11da16a436b87fe94d72c943fd8a0b0512011412c8c93114e1a0c3648da909f207e42518a6b1169096635f839f1116221c5ff82b1113e35dc12c8b37017a1f2a237c3a7074a01fc71a446d88da11ba36bc66f0dad30063378c00951f19bc5474ae38cd62b8a3b4c5ab0ed12b263388ac88c5f10d421b86bc88df18bc2374d698cc63702321c6431c2d1b5e2d486d6960711245814723865638aa330c6610e45015620c805488d31984234454d87a215325b3c32b16cd0966337825894f7001453d4a8f8b522a3a690c2491a41355e0ec8d56944300945104d49865213f268fc32b1bc11196195846498f7001463d46c18c561b0268bc00f1ad10bee33582fa94d719b453544518b56114258bc65b162d334e0128d72978b06345e24a4f8686293a54ac32f15292b2e1968aca9643155c5904afd85722bf2663c32b1b8518b6323862c928719ac4a14cad89ca3672624c6691b092fee0c580e690b3009442c484d804a2132577c0c315dd037e33880de93171b9c4c5497b8cd625ea5f8c66717f5299e3338a6694670cd452f490f866236ea30ac2b1189117c634686990be213ac4878c190c2a1ac45ce80bb1c7d18560068a328be31a3440682b90c2a21fc27384e10bd629dc10f8559063237bc2e080a90be219bc32a44d989b2167415c8113008a34441cf85a30a9e02d446f8bf10749237e2d1859d0d1a09fc68f8c43065a237c62d8c190bd6074c27384e10b022b2c005801307a5316e2ce898712f1310e13f89871a49308e15c897517e31e247228b4713260e146a482cf0f8a06c410482f101dd2ef645c8a27917625de2ab8ab48a9f0ae468884a31c8a2d1c1c28d490f8a03bc06e8cad1169136602281130d1a34441cf86730ff620143fe8a0b135627e43da8a631c0e0e941d3827f05120a34142816102c6136405a82cf059206c431b8b1d0d8e17dc30c854f065a25dc42d81f9040525de4fc80b505920a9c31e82cf13560e9c0b183a5050a0a3414480650e8e289c0e08bbd004225da5dec70f12cd289e716847c8a9f20a44478d25046607e43378a0711391366346897d09fa20bc443880d09b202b470c44d98d1a19cc3fe8a630f6a1fec505810d0572136427384e1162a087c0788319013a37ba26cc68d183222e435d882d1156381c2e185ef0bce2c542548cd309b20f742a7497d865236da4bbcc190992122227ecd7d1609044e0228d110a3a0d341aa835b06ba0d7c08984fd11822324418886b0d1a13ac0c1832f192e20cc402880313561eac5de88890512289c1d6897712fa1c846fe8b9f0aae2c8403d8d9b07d22fc25decc97072a28c66e887f6944f0a241d68b03171218a227ec11306aa0d3402284fd144e168c2d28ddc944f0d544368121114e319440187ab100a27e44d58d11030613ac1af835d0a3a289c4458343177a0a8415d82bd059228c40568c5a977b0d5468b4a27906a238414483ad1606189c31485f70bfa174c4768a2711d513f6089834d008a) (ReplayFast.packedGroup 6 0x169450240cf9496297c337813f0186033a337c86d1b662c12090c1bb00cb02d4167403b8be2147432c839f069a0d541ad80450002253447288cd0d1a0ae403288b3024224cc43c832f0626083c33788970376225c2d28673100a1d7c693803a8cdf2bf44068395146a18c45ce412180020d34022835b119a0d54472806511662534488884b125a0d741af86590b4a19cc40289ab13f22cf41194065926e04841948b991a56292c52f80c5108e019406c81068be3196468840458cb217c4022894c8be319642e689510ba319dc03ac5a500e9173632c80448b7f0ac441b41ad837606b22cac59f1091158e05689ac8a9f153c434832b110d153e193832510cd147e6968ad514be200228cc5e3107d140626584d98bbe17343d3447f809238dc560440b8cc630321d5ccf916250e6e16e82d5056a318a11ac5dd14a508663468a4c805b00b41e941ad92ea29045bc4147838a0822089c0c503c20b62054c1d51b6900de01b80350b15021e3378d3e80df16fc0d6856280cb1a3419482b3062634ac03282d505ae297c49b8029013a2612032cc9304e20bca02bc0a91afd01560058015183d00ee2e9823480031964089805700021e1c3c589bd0842282c50484a30ce608646bc85a30076165456981e50a3223b467f88ea8077146401d400180ae01540378d110a3a044c022808709d625d40a3818300ca0e6c00085010546102c34183ab176e11fc4118765062e1ac2205c54f11150eae3418c2c800301140898d110a3a01bc02a8057010e25d40a3839b00ca13ac59287fb1006282c3d58e07081600041d58c1909b2016c02f828518223024300816f11ba23ac36386230e762fd42e844d99a22044c032851d00aa2c943fd847f9416381c4de8c35074a0e9c146847f0e410eae3fd89bd0546282c7038c350cea0f3c5d940018226015c0228d110a3a01bc02a808712ea01940a3839b164a1fec5058e07137a30d427588a70d06368c3f88c110d921b1c6d481e501962fbc27c85f700020a341d587050b861aec324864b0c82126c2cd440b8ff6282c70389bd186a223c5d98886873732ec06182b71af60b72032c1131a221474037805500ae20c4464821900ca230212ccc711149051e1a183a5074e224c445882911120a3414282ab0d061c8426c85f0819f328416e408790ea20944f9886d00cb1fec3418a0b0d923044237405780aa044c0228d11073e1be402b87870f121e2c4de8a0b132628244f984a30ce635e40c1840b0b46165442c80cb05462f2202bc6bf1a220114089806f0d1a0e7c032818309d60cbc067859d0b4616944ba86c1065e1a3444f889d14262e7c59c8a95020603043e581c703e6015c0438206827f0cbc38740cf808a01941978d1109d61be435f811300de0154346851d073e2c943fd89bd141630d4703813f0d020a34142851f10b22b4c06581e50e460e6c12482590002051c06786cb0fda17dc2fe85990fd51c8e0f28b250ff626f442c8a0b0e46051c06786cb113217dc2fe8599113d1c8e59287fb137a21645058e07186a000228fc32f0306147c387c2b319751a060898d110a3a015437c8065164a1fec50588030f5626f41d5847f0d02016c300816f0c46189c39e842b0f3e1182340c1131a22147402a8045164a1fec50586f9137a30d419784eb0d1a2e24382425981822b8209fcb250ff626f461a88030f56282c14483ab17121c14300862280cb0114089805512ea219c03285a30b4a22042d4887e80cb1be46888045022601544f987fb137a25d436b84fd10d22b4c42c851d00ca0a3414281e513e61fec505882510ea00040a380cf0d9621ec2fb85fd0b322202000ca0b0001019637c8d11008a044c02a89f30ff626f44ba86d710ce200c3d58a0b138621c443a851d075611fc09f88810b5221fc5fa86810a3a27cc40187ab0ff6270c505813f110226f423f88250d1a1c1458185c30c4e17dc35d84e709c2314453b400180ca27a438e874d0f8e1ca412c81ed0002128c068468180b618040b786c70c461cec2e8c6810ba11c1659287fb100626f43d5847f160618a237cc6bf1a220114089806f00aa0e7c4358219030613ac1978805135625d4444839b049228c2360c39b049230646e887dc8a3f21a444384eb1c120304391447f8276305c31b82e480ab044c23f86c100aa1e1c3c589bd0842282c5048c351c0e128c6bc8dcf0a32239c47588ed007619b42ab8d6907e2229c27c87388a330aac34187f118221b8c5f7874d0e0a0c0c04c80d08077239c47588ed144a14643b4803b0a3d0156360847f022601141d283a7176e0a2437c88e1111629242a78055114d1be60b186c102260aac34186f90ff6128c33985a30c3a1b1c4118779062e1fc418186e301321d3438280d08df326f42108a0b186a381c56f874b17fe1b8e15586831c62368a360c47f00de044c02288c9043223043fd88050d06282c4d586c7074a0a2430e888900aa380a23fc113008a34441cf847f0f0e1e243c589bd1416264c50484a30ce6168c2d28219081636fc2cac82f117222d445d8b530a321da428fc1f31761102e2d282b30652102c5b88ccf12ad102e5b88978843301bc4194043881617640218219046d11fe037811308fe02d44ba83a5074e058c28f8823103e27e450489ad1065147e142828d016a01bc688851d0226381c02a861d0d96)) (q (ReplayFast.packedGroup 6 0x1f064b6845d175e25bc3d686e714611efe08c89d5113d1cb633d84cb0d391c6e3418a1a8e0f139c2708cd71aca26c2297c5e31361117664c895908ba25bc0cd89610a161bac334885d031e2f143968545112a32bc21a852f136111766668331113e0cd44b6831d11da2ebc46a833311022a940cd893d1242216c020c3650bae19f41558b13159e27d44058817102a03d407b80f90842282c3af850516120abc13087bf0f821f1c10a87070f261c7402084dd0516117438d80210471335e34586891361333e33e867711da0de44b74ccd9496297c5dc87ea99770a541df453b89b614ea134c6690db908ee2538960844f08ec134822699530f1c1e0837d12452ebe5d78b449933128c4a74baf975e217415888371196062c5ab4baf9932066c4b08baf05f62d125d9c0c51c4a0ff25d7cc9905622ebc0618bb305b12ebe4a78c99175e0e242df8b42975f2ebc1a48c9905622b8c6bb81cf00d2273459b87ea99432cdc1a44c9992de301e4818bf38002253a5d9c0c3083a07140ea87ea975f0ac416a8a4b1aee07143f5441d81aa0af420e8ae293ab22ec19f81cf139a297c16e80c50fd5155649e892110b60aac1a7867d0ef20c5c31f807f094e275440b8961113e27c42aa88808ef319f403f88048c7f19f41a782ab00fe205c350869f085e0c5c3b989bd0efa1e1c1818301074e12bc2d7852702221e8a18bc67d0cbe19cc03f88170d3e1a84217834f05560b8c12d878708420c0c18084af04be067c2d78e3c84b719f434f861f08a501fe1a782ab0cbe26ac3bc831708a60e9c171830118be096c03f8d131c5d1556000896f0cfa0aac32f893d124219cc25189590a1631244bc85a503a603843f581950ab615543bc8baf17e5155633e881715321c8c6268cd508f610442aa863e93eb0c0c4fa869e8d2f173c22a452986562ecc09842378d2e1a544d8403f807e08da214c67310061eac3fe89c70bae33544ce86a50c5219ec2948428932f092419583890572301c5fe8d87132d140635085010d3d322e15280250cfa26742ea8ad4966b0d3442c4833855220ca599c5ab0411177e67b85df0e461e82260c02508e6125c59a8511003511162d68b32887b13042224027804e10f41f5449d88ea035c24e4c7d89aa3052638c3c7077e062c2554c65854a318e0128c8a828b0b9c171814501a116c6130801d06ca1fc46d18b090d8e02540cb85b08d53248c3544c5d976e379443083591781218666a84cf1bca285c66b88608a5f1a3c36f8c510a5e1e0262cca27058d31463478c7c988707944264c3f804a197445a4ba9831e03c25c0cba91119251e31d82c888ab251c22a863b170130d63418c58985b03744bd4ba98bce2ea211ec315047a0c6a611c36514412ade15a8ab6813b027418a4c19864e21ba60bcc990d4530562eb86a48f5f1e5c3d74c0d8d260c4c21286dc98131a5432a4bf58cee19643fd88050ffa282c4d589c70d8e0e9430c8b12942719ac5094bf385560c5c3bc82e3060207946cf436986d20c0c0a186c897df0a3414287209793188c31485ff160529c65388ca91a0d2f0626783a5074e058c66b4bbd854a277a5d9c32b02ea086c6cb4bb182d60eb2538c50914e10d9e15889c486170094343801a834729d45f881a3044b0c2c139822484c30d9c18082610d8d2e2620b84230be52ce634686b8966f07c468b4b2f8bba2d02583c1f7165d2bbe35086a50cfa33ca56ac67d0ce61fec4028df30ff901c62eb899900e20b1a569c18d1796006a562c35705020e9229cc343149e14e435b4a558bca295255dc1cf18d9115e0e88456955f173c4a64a9583a61c92115c06b053208aa0ccc19913692a1654c89d3139d10a621487a294d706ec5bc4a53832e127a526c4c91999275633e8773137a1df44e3878713a929261448e1f1ac6188a522c3a7137e216223fc1bf1a0109de2ad8c3b04ed115e03c8457053211fa520c4730a22126a51ac66b00f20e4430686dc897319ac1978389057212e2518c66915d6142c396814f14e209ec1c94a2785460a944604a1f829e0e4a289c5130dbd284e1c482f49397272c34f499185622642502c4eb068925fe55785e9157525de2d18588926f002c0e8897e922723a41a788d091bf0d3c46b44b98dba1ae425c88c59b4a1adc2d980548b7b293c02a44258b7a09d43074055884a0152424c33f148901560098054908f220c27489628b73055c260851680af16f42dc891f00ae250a419c72313491cde498873685d3175c174482f83ba09323d3c1d518d91e7e2608a1e8e7f128c3f6473b8cd61d3c51c8a1e8e73343430740c7818e078416d4737922a213c50b45df89ae177a398c5bd04e1177e2ef86a48e53135c67347238cf637fa387cc150cee2502157c2af04262c22382c6951ae904ce099812f00a2012439b46f984921faa358c7fb14163052237c4a312610c3e0228205816e06e41674045936a244c0d982c6807700043588897040a21e4022866f116617c42758183129a2444425892d0076147432c85a50ce61fec4028bb3141626ac4fc88cd074a0a1423786c9160e1b2c34182c90bfa2394056830f129d1ac6000894d00761a02337c3411c190816000803b0cde2534488884b125a1ac444b86c1116619642d2847d04091b0619f8e0c8d632534340c6590b4a0a2461e86728cdf25344a8813f8cb2) (q (ReplayFast.packedGroup 6 0xfa396c98f007d15ee2bd803e8df3280401f46cd972e00fa354cb4f007d19b64f5803e8ccf2d4c01f460f903200fa306ca9d007d07ee0fd803e83ef07dc01f458f8b1e00fa0f9c1f3007d0fc61f8803e8c13183401f46078c0e00fa2d5c609007d157e2af803e83f307e401f45a78cce00fa2cbc66d007d164e2d5803e8b23169c01f455d8b061b322abc5830c1d07f62c181fc8aab164c01f45318b2e00fa297c591007d115e2c189788813157401f43f38aae00fa122c58307e508ee159831d118d066e15189df0376342208dc07710b200f609d83a68073046c188400f8e5a2862006c5a50c4d001601e800f000a00e400688010946129c42888550932142c432819b145220ea0cdc00f000a0034098c0011001047e33e899c80a3168c290403f807e235422b894e807f0144056823b129e066c4b0811f120600fc376818f11762174251895901de032c06d86a9144101c63ea89a680a3066c4b0811f1752240a01fc94f12da066c4b0811f1206063c11d88bb003210244768071048a14bc4b78677007e227c18f8a5d00a223540b98880807f066c4b0811f1206063c11d88bb003201c4122852f12de19dc034807304fe21742eb8b13102e1d7c2988881064203f44568131041e00fa297c6eb0a1e1502038c19b12c2047c481818f00e225bc3758bba80e3066c4b0811f1206063c11d88bb10ba011c44f85d70a5e205c4fc86770a6222042db88d5054601c2298c11f120608ec45d81730946286c46a452f8336258408f8903031e1a7c5898ccf0ede25ba22bc11f120621742518baf12b11026204889f0cfa08ec45d82a50336258408f8903031e36e440b89f9178e03c2204c23b1176066c4b0811f1206063c42e883c848b047c481885d1245072e1918c7107820a742554153855228c2028c19b12c2047c481818f0df2014409a411f8a5e25b411d88bb023e23b433e82a502a622043a9894e82a7047c476852f12da155446a819b12c2060c5ab8b44823f14bc4b681cb113e175c0cd89610e86060c42e8b45129e00044b7850b023e0d344588975149a102208fc94f000225bc42d823b1176066c297896d073e1d0c08681cb113e349411b896112f216740c1811f08ae03bc05d80c10fd6071c15f8693048a082455e81530d9a0c6a22bc19b08ad09160cd89610306142c12289b109d2118c1f2891a823f1a4c42d823b1176066c297896d073e1d0c08681cb113e349411b89610b3a217408f80bb01fe02ac1608ae107e60c6c06984030442363a08fc6930e8614c406087eb057e088c08f453183361d0c22bcdf912c108de2eb80250ce6201440189ab0f5625d41d686230c5204f41338b028397066c4b087430306217419586f90492347c3f5804d026a180c27184e9129e000411b800b12de087c0e5853108ae0c4c32386e50b66182c6a9825083971d0c0cd896103060cac37c82491a3e1fac026813509d208ec45d894f000225bc4cb88d509c6002c10f885d08ae2e0c12981b1039625e46d544578e86066c4b0818306561be41248d1f0fd601344a7800112de180c42e838b08ad1d0e3a1896711011d0e3c888d50e862d123c8c52f12da08ec44088bb127a248442d89d3129e136c05a8dbf10e636844d081630f1220443c849d3847622ec50287891326274a502c35706b214bc4b6823b117624f4490885b10c2205c4fc89d39b7e253a2b4c6930dba1b7c4e9856906260c44160879e93a7004415f879f0629259e297896d047622ec49e892110b6253c00084db016a25bc6d083890f12235462e89d31b7d1ffe40287fd13f2298c5ae452f929e00044b7852f03362584373868d10ba128c4ac8aeb0a162f14458452f8ffe14bc4a7800112de19a45a147ff833625843738c488a5f14bc3ff8bf30f591ffe47687ff045a08ec1cf819b12c22814624452f91da1ffc0cd8961189229c44b3898b0a5d259e11d88bb004a259c4bc8c9993ce2ef2538c42314e131265f9896e940b2aa450286b68fff2fcc4b7868703362584373889f047622ec012893d1242216c62485eb0bce17bc4b389b109c229c433586b90ffe23541a18673069e220423e880498932fcc4b7819b12c21b9c44f823b1176253c3ff8c65016a38e444047ff833625842ce87ff12f1301e33e8db8975f03745ab8a7917952d764ef81bb0ba60b32564c5cf0d4a2a964088a0914a10146124885d00a128c602285de85370f1c1e0829b0955286e56489588df302ec06086f88f8319a444a8b5c8e0f0cec67e45b786420dcc6ed40518092013402884ab0fd608dc64b445d830203c211dc94f04761174481894f000225bc38387c112da1a3419482b31b321b9c59c8da50d6e13844d885b7149637ba3e3c0c505b51f064a7845d120600044b7819b12c21a645d788d50cbe1c1c159893d1242217442d87c1021a1efc33984a30b3a25e44ac8c8f03ae28946bb850b189208343f5826b0ab61f1414f857d187610241f284f48f83066c4b08d9911011efe3fe89c7100a26ac62e4791976e2182383c8ed0e0e259c22e8903175e23542aa896d058a35e440289ab0f7d1c1e476819b12c211744818baf11aa15544b6865f0f8e25bc4c586e70f82138438389b1067e1acc44f8a1b0f22046250dc5590b3a332a3e0c19b12c211744818baf11aa23b42aa87c7129e1f045a149d5937204623e3c45d180d) (ReplayFast.packedGroup 6 0x30d447482a3138626f40f2855d0ef60b8c4af834d05ce0c4a073c8ff040606c454180ad016a21f43dc83bd01ce0d340658858947301bc47f8943946a184a369c3b31246128606c82f2891f17f40128c3500cf019c51b42e78ca6191c15085fd0b46009451b87fb100626f44e18a0b0f5630d447482bf0582005c36981e50cc20b9c2c684f9091e032c1f684a112a91b4e0ec8651040609fc1dd86230b8615fc01580f0821723fc4a5810b09ee234408d82a111fe00944af85a50ce61fec4de86d303ca07dc1738a05197d1b4e012895f0b4a19cc40187ab100a27e432386510b261b4c1058555113609fc2fb8cb08da723fc14b820315ca06c40e88a83002e02b405a80a510fa1ee407344f78b26227a085c4f711fe009433987fb100a1ff44de89f914c6042c4af86d303ca07e40fb88d1140a368c42688e9069a0c8c52d8b5d11351b4e27b86d311a225e415180250ce620144fc8bd0926f03f449146d3968e1abe17c85bd81ba184a085c94b0b22042a27bc5a50267257c08dc94b0946184c3ea85970ed2199c24e83e903e6005a085c8ff113e23446df89ad10fa02b422e406f92960094688896500de042c4af824309ed042e4a5806f12c60094688805312ca169433988050ffa27e453186d316ba21f444d8a4f021604cc4748c65163e06c4115811a8267226c12482c1002e11940058b751205042e4b180251a221694339880513f21ff45318b5d11361b4c43e834312ca169c029810b02661abc27289030b791b4e0328dbf03622344115c1f912f104ce1248ce3173a04cc45880fd0626086c03c410b900a27e40128d1112ca23a46328b1f015a02d408d810b10f901be4b1894b004a344451b87fd14c620144fc85a312ca1b4c4af854b1ab6226c03788e918ca2c7c05680b5036221f41a1811b083a042c11582bb0b86005c2b5804d181d046e40289ab0ff626f40128853123224d44688913023508ae20e810b0576005c1158d910522243663d873b81b201e2085c41d190a2b8c50d8069021501be4b180251a22014c4b2832d126e234433582b90712243418a8c05084a01bc51c86e50caa16f42dc84750e7524de4b1832d004a34440298dbf10fa293c1248ce3126e005c07f82c1198e13940994937809a119449b46d3929600946888a37100a27e44b2805314de191c369866b11a236fc43e807711d20cbc4a18d87173e0c4c44d821f136d01de4688025146e20144fc89ab163e04640d88077113529be0128a3710061eac40289f91356168c4a58d1112ca214c49a8a7311360a244ba83ad069a04f453a887d1792170c4a188e91226319458f80ad036210745b28445002d250e4298289004a28dc40187ab100a26ac1d68975027a252c2d189351a2229d45e485c310fa0d340298965065e325c35d8b9f09ca26dc2ac894311a236ac0d88b7692872bf448689430446088423c83d700f203745374a75804a28dc40289ab05120eb44ba813d13f21fec4e185a3016a36fc0b48c6518c60dc431d82638bfe098a539c5a312960094688805312ca074c03b8a7310fa02d46328c6311d20a8410c832d1abe0e244bd83151a66155c06a873a94e7074c5278cad136e16b452a4077804a28dc40289f913561fec4de85a31a22014c4298919126a23446df887d14e623a44898c6502362c7a01ec03d00ed29ce1968a4f195a2da2538c9f91779299e045807894bb0a740484a57802208741248dee949b06ec58b4005800a32a20e5c005039528d60028bae8537001414d47c1800a1f02294c0050a5128c60028ad2943700145d6402d800a00b250cc00518e120f6002883c92db00144b64133800a04ca321c0050c85069e00281a687c700141f14573800a15ca121c0050485281e0028a72940b00145e5489f800a227a440c005110101b6002806c940300146a54175800a05d24f5c0051905242e002890a8f0300143c047eb800a1faa4e9c005183d245e002891691c7001447143d3800a0f4a1ecc00507b1107e002841e9367001453f4985800a26121ebc00507ad0a4e0028292882b001420a4047800a011a465c0051195159e0028566872300141c848b1800a22c244ac0051129211600288448fa300143e847c5800a1f12255c005095501e600280789247001449149b1884a169a4cbc4db0d49011640287fd13f2271c5bc89ad112206e4057804482bb00143298647078e0f040ae8922931f00142858aeb178a22523fbc64d0262295c3fa4615800a1fdc30a866b183d261e1948b388b07160c591406f8b0601ba212c583084900fe583803e92ff160c6064979966600fa0d1c1a3007d25be2c18b6a92db28d401f496792fe00fa205c40b007d2586573803e92b3355401f46438c8600fa043c087007d253e686803e8b5316a401f493d964200fa490cad7007d090e121803e9237281c01f462d8c5a00fa481cb93007d23e64c3803e91db160c55f48d597d200fa463c9b3007d22ee5f8803e915b299c01f47698ed200fa44fcc01007d2206547803e8b37166c01f445188a200fa439cb27007d106e20d803e90cb2bdc01f485d974600fa3c1c783007d16662cc803e90b7327401f485595b600fa37ec6fd007d2146588803e890f121c01f483b965600fa40ccaad007d1fae47c803e8fab31a401f479197da00fa3b7cc45007d1d7e53a803e8e872b0c01f427d84fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70c0e781d103a6005c45b895f004a006c58f89a113261e2c40887fd0ce6096c2d088d10b4e07e42f8c2bd1b95109e4d3806e84b7096c3394253843e17941294271968e359a085c42707c21ebc23040518b4a19cc4ce87fd0c66298c4e3856b0ada1a946f288910042136c5be404180de014445b889b0216234432f8271018621f44a584db008216f62eb86a5102216e65048a368083014445b8271018a02f400b85b912be156c63c894b0b7a010425189550faa30ec2c8876f0e86005421d857c8b7f07cc4bc45b980a222dc08588d100de226c2ee82711296030c43e84db1bc61a92138c89b00de16e44af85dd04e116e602888b703ae0b6432885bd07b316b45ad42f9831603c2138c051116e042c468865f154a01bc17c869f00de19f44748d8d064e09c443e438f8316225217cc6a500dd010602888b70216234432f801b008221f4061845c8083184c02888b712ca042c468848b05f20e3c0208d7707e20f644ff4041913601bc02888b70cbe24d448c8853056601021c7c59305f301bc02888b712ca19dc44d82f90d4220443e9848b0216234432f801b126a246442983d912be177440d81b1071d0f6644d806f00a222dc08588d10cbe006c4b289351232214c0eb838f9476010602088e8861b0aac4fb42f980de09c626d894a8217250c08589650cb2006a085c051116e19ac15886af0216014445b806f11360ac40f281f915c607c408d895f0bba1a7c405881113861f4c2d0854b0cb6162c2b583ed07b60ff4309808d16ad046e08981d713b5042e4a18051116e0ac403786990c5619d433e801b11d219ac1c4897b142616fc06c810b123e16e437b86de821709c43988423158d014608d805111a200944a1801a80a3046c468889b00a2042c06a82f91242257a17cc06f02a717740a9410b80a2046c468866b061a07e454588d512f60be41bf838f11d20af447f8017021631ec43e430d80a2046c44088d080a3046c468889b061a014451a88fe80a30e7c03786990dee168c028430d82362344335889b00de091418685dd0376168422a430d8ae6257a028c06f0bae19ac02885290cea19f4402880311d226ac3d582b9071201dc5718b3b11fd08de15c8a128447088c4c2411b80de226c2eb811b12be054e0dd85a508a9046e037889b0bae054c1a682a3126a2464429823711fe046c2d1852900a2318c3fe80450cfa02b44e3887d11d21a940c0832109920ef449b812e846f01bc2eb834d05be009449a891910a60e7c489828906b20d5c00d8693061a0a242d185290f7e08da186c06f0d320e7c37b89351232214c2d380e70dba201440187bf0bee26ac3d5862516060eb2149c55b07b1054e037889b126a24644298293109a0c342f881b9109a079c01282a305ca175c2d1852918c620143fe8045012a27e44e38153017117c644d8293109a0c345bc89930ffa14a60128a36861b0794012852916f2264c3fe86730b4a0c32294c1e503760c364af86670c250a4e151889b0ee6264c16381b9138e01bc49a891910a6054c4a5418590fa12ac0c2837706ea0c841248049052604ac5b3830d002e0744560429390fa092403784ab030a0e7c62788b7008e252a11fc29311c608fc07e85288b7b0ad415b801683b7076c3e3451387e21272089c2b1022501be03788b712c6144c47f871106520cfc474889b0b7a075c4af85f111a2046438ac9b91af117c603788b70b7a0e6467545bd80de22dc28988ff139a1ddc6bb80170be2259438a866b0b7a2a2a38ac96300de22dc28988ff0e220ca4474833f0e2a226a3bbc06f116e258c388833f11360ca4474851311fe0ac438ac8d10cbe04644dc80e68e2301bc45b8a5f14961c4438a451392c601bc45b83351466144c388c06f116e03143cc451380de22dc4b1833513f512e644a851300f10d4e01682028617232c42242e78cd6353a14ec0250b42279c653425d8a96009433987fb100a270c4d589f9026608cc1a8825d0749042e152802510a6246449a895f14a216944028c65135627e423e80af01662cf4099810b058d06b62fb8197033a1622099c35302c60e9a085c351157101de1448bb512e901be08588ff00de184c0128d1112ca01dc16489930ffa039e5288a37026501de15182a511a230b4474406f9296042c4b1806f061602d443e80e700ee0d0c35b40779136252c05a887d004a23fc688896506162aa435b84e509da0cbc4db88e9035a257c03b81a383461dba0d6c94b016a21f418586b7065e1c4447440e7929602d443e8025021623fc688896512c601bc185829d12be1ddc474832f01ce226c25c82e711a22e0c1a681ac81cf039c4b147778e22039c44d4711804a34545de42e78eee1ae2073c5e7068617bc073429d8bc60b9c19788e9023601de4a580251a222594537866b00ed042e03789630216250c468410b8e22248c0bc81cb11d20a5414e839f02161a1c3e086128e230e7c4a58707064621f447480b5128623446df876b135e042c3438a7317220f1444d8a050dfa356c4af86130b5a1c441344a73869a2884065838114732814077410b92ca123c0854323864628622aec34d197e2882173cb9f01cf31bc35c406f92c601bc47f8a2f1296009408585fd19ca1fec40289bd141627e451c88d1186a23a4346832305ce039c1dd89231c42184a173c0250bfa33943fd8a0b11a2) (ReplayFast.packedGroup 6 0x165c1e0834d097e139c270863f0d121adc39885c30b6628344a2850b0db512fe19a8b290a8e150425f86890c5e18fa3acc2830c251cc617d88af066a103c206840700c6018402e85a518822dc40eb8a3307e60adc1ec87848e37063c2a340518b9e0142371c3650dc51c4633e89f484c31a0c13043698d060da237bc39f107905360a7814c8deb062c52e46f38cc630d2377c6630e3501ae0358a308a3b147437744f18a3a13c2376c51d0de9151628e86f68a2f147428b40178a8a005a29fc53f002d150e2a180168a83150400b453d8a7a005a2a3c547002d06360c680168323064400b417782ee005a0bdc17b002d05f60be80168a0f141c00b44e389c6005a270c4e1002d063e0c780168a6f14dc00b45358a6a005a233c467002d14ce29980168a1b143400b450f8a1e005a284c509002d142e285801689d313a400b44e789ce005a231c463002d060e0c18016830f061c00b44eb89d6005a373c6e7002d1bae37580168313062400b46138dda005a21fc43f19450e5e1f8874285f724b41cb82fb094e005c2518613031e24c43ac89448d5f1bb435742fb80e60bec31c8397125a1bcc31f860f128a184c35746f3925a1ac627086af894e005a31cc5e90f210e5e47b83970c721b9c34d46398c721a6e13e89448c730bec03983f30b26262c396892d0f8a1e0427084a312620fc43a186388c7f0054009800b0f090bee17d83968c570e2415c894e8c271bb40398593031e227c31542fb85f601cc2c98613113e1bb40c7862b919228a407881cb019602b461188e08c2723dc01d82fa8bc3165c1f8853085f7251434386e7125a128c498898f128a1b9c34380730b4e164c16283f10ed2142c57582fb09821d0c4ff83e7178a22c416144df889a113c224867718fd12ee2e7854b0fb101ce03983978506005a058cb0f058d01ce28e83970a96154c319863b089e112401285a300e623dc51b88050ffa200c4fc89c70f56189c31082891212103c206840710860b1c164801d03821d043a3874517361ef43ef80b1015e137c35085e0890326b4163801d038101ce25d88c9031e12044a286eb072e152c49c861300e6143c1c186e1078a160c4b7868f0dbe35640e381d90f0a034c07746138b62184c065834d10b21dcc4c98bcf1359184e24089450b6222545fd80ad14e516c649183c48977063c24089450ee20dfc33586eb0b76143c49144b983b20f62240c3970c6600943588a368817270c4ec4397804a168c13c89c306f71fec51b4283894e24b213ec001125909e6225844f0b0d08062f38902830b0d9420540f38ef20802037c299052201e2020ccfb1409005e00b895f0b4a01ba00bc041002e23fc14b80e783a6021e2d6820c80df01bc073887d01e623a404386730ffa271c630894a82ab0a5c19883be82371a4425c40f3802e23fc02080f3116e073c51d40f3802e23fc020831f01e6046c1b982b902aa053403c88450c8220320a6c14d029627720aac017031623fa08dc8d101e6005c47f8041063e0a5c0378699143228141da821b0236264c3fe852904fa1824377411b81ce21f46df894a81e7005c47f8041063e0a5c50c801711fe010418f8297077a005c47f806f0d320dea073c041002e23fc19b810d052e01bc3dc89fd189622dc1a6818511d219f415280e7015a338c4e781c30eca2684210881106021bcc4cf40e7854a01bc33e834d00820cdc116891910a6039c024889511962594468811b099204bc079815513ea0c0c03c85c30efe09cc4d0824d03622c7a08dc2a50cfa009454c8a850506202c4de8421141616c2073c2a50cfa04d409584c9072d006e15c83890cd625fa00bc94b04f222dc012839f003601bc08d8041126a246442980e70ff620143fe89bd13f2271c1548cd50e461ca43d08745084e257c0e980170976136c240887c8977214c48c806f04f222dc1548935138e335439187290f421c9c012839f0036046c6d08b01016e0b1c4d28197094625540a28c2d11a11206020824919c600941cf801b00de08b4264869b140e234415189ad16f202dc2408d370381005e4a58693008201bc34c86a5132e132443e82490656338c5ce88b1192e005c02684bb1c02286a213c5cf0b4a11fc22a42798236323c020403d854600943398dab18c61fec40289bd135600f4172425b81aa25ea09cc67d169a27d44e5813917dd046e12d87fd138e046a12dc08701cd080633e807f062e18fc40b87730d42264c24289ce810f009432d865d0cbe22dc4aa88d105620374043411b80de1a6412d88e90cfa0e7c49a88530d3e170c37b842712be09e408d859d0b46039c3bc881911a1046e12d806f11d219f434f85c3084e257c13c8201023509e632d876e8403010414c829100f209fc12d88e9073e19cc40289ab08a60e94468834d01b20bcc1008278823701bc474867d084e257c12d820d0b22080c32d806f146e20144d587fb084226f41cf801b11d219f4213895f19aa1a84264869f085e170c12d8041126a246442981e50c262a1c0fa862b023601ec03488b7054a31946458c5f015a0d444308c5710fa12a450d8049083a2eaa315c39f0cb6006c543866b00822b8c1c886510c9a0af436e857f002e10946f5461391d223444898dd284f32a5c3b785790cb61924328855b00362b8c13c81fc849f2d7c127425b80de23a41cf80410362)) (q (ReplayFast.packedGroup 6 0x17423e423380ba08ca31cc05d0e6518be02e8cbc8a9b01742a6458180ba36f204bc05d012d15d602e8ade8ab70174390446d80ba11b226fc05d0ec1131602e8d0a8987017458d44bd80ba33820a0c05d02810d8e02e83628977017450b446f80ba1e8a208c05d0821106e02e8700881f01743c9440d80ba27a2205c05d0e39101e02e898887c7017438b43a380ba1e821b8c05d0e050c2e02e8ab285f701741b8411580ba0452141c18f0a81037e14180de830b06143fd415d83f2246a06fc15d01be1a2c34486490026005401685768507057432482438b5a2dba0aec0df0d1605740eb8b7282bb1ab406f85750d0e1aac320868b0d1217a4009800b002a0f5420d87ad107e00043fa86a70d1a327c141848f1bf9037e06f815d0d161a2458a864916e628fa0aec15d0f5a1a2c344868d0c92090c009801500162b741e9857d0afe1ab4353828316c2123c2c8428384fa062c002427d8c8219341854279816a23320aec15d0d161a2457d82438bd22dea0aec7ad0cb21a2c344868d000220fc47285e90ede019c5ff41319166239424788cc81bf192406f85e9147d037e3d6868b0d12004c00a800b0fed031e57d8013002a002c0984073897a0e8a031c4c3098a1952030c1d71479017649684a7125a11bc121865b0506031c286850b128a1c3c40e8821138e1ea4317824300e622bc207805d00c6101c20680610cb609e4620892d050625040eb89231476351c470878118c22dc41998874818f103c206840700c6018402e80df018e310206fc2430cb609e42d0840a818f057447b827d128a090c03988af01be0bec063828303ae16b4512820d04d607f41f182b50ab630ec2be83e507ea13d429e415d848601cc457865b018e24b41418941081e1034203806300c2017422684bb112a12ac4a288e10e1e207441089c70f52318413c887518820624199815d16e112ee063844f831e03bc1e2844b81b6248a06fc0df089511362338191002d112e1218073115e19c406e811715161e6217dc2fb048601cc457865b0506112c38789450cd2125c23a8a008897090c03988af0cb6103c206840700c6018402e88210f5209e40eb8c4085f7090c32d82831282103c206840700c6018402e82fb092e19a44a286770e1e207441089c70f5209e462085ad152e170c34f42fb9aba12641218073115e031c14184730892005c2a084631b5e13d2121c24312721ddc3f48a09125a103c206840700c6018402e84a30e6e0fc417d89e11af22322224c0e505b10bee207805d00c60184203840d125a128c39b84a7048624e42d282831282173c17d850b09be25121fdc50f0dc10b5e1f883fa84ef075c4e642438e6211320f0c50d00f2119c20140c7925a103c206840700c6018402e84a30e6e1a6c0f08c41018e1ee20f0c92d094e1a6c207805d00c60184203840d09461cdc28587af0eee16943f484bb14120fc41fb89e11191031e06388930b5a090a063c40f00ba018c0308407081a24b425187370d3619a4253850b17ae078447b82831282113c22485d7051218943f389c70d4a301c26d88e110ea0acc19380c3018e18e416d4243925a129c34d840f00ba018c0308407081a128c39b87af089e112c22481dd04ee0fa42c0857d0802090c2e1854905ae1f6213bc40f00ba018c0308407081a24b425187370d3619a4253850b17ae1e043c2827715e91a6e0f0869b11ed078649684a70f5e103c02e806300c2101c20684a30e6e0a0c37589450e1e20843d587771882078445780730e63165c333851303e61da41f4878483c3103c02e8063080e1034030892d094e0a0c3d786eb128a1c3c41087ab0eee31043d4844f08961cc4496840f00ba018c0308407081a128c39b859707e216441f985131076121c2d98af50af207843c247b9915e01cc12147318b461cc23d7c65b081e01740318061080e103432e873707e2197c46482fb13c11e66062878484f3168413c4781856e0ad43c247778506250422784490b9e169431047718d7e1bc213cc54b04f11d660c780f085f7103c206840700c6018402e86590cba0bec4a24639839a1e1225fc7e9141219ca25dc2831282113c225844909750b5e2d183f0811b1504046853c85070b5c32d84bf11ee0a0c2268073115e103c206840700c6018402e844f089611242d18639128a1a1c33486e70a161b7c36d827b12de1adc19f88930512189c65987e50a96270c62087318b1a18fe0f28a248c7312fc317c27d11ed12fe14182d700e622bc19a8613097e18bc0c7844f089611241e083c7069a09fc2348cb6897f0a0c30982d700e622bc19a844d128a1eb450a850b097e16cc511462f8b460b5a17dc50b0e6d0b5e16b82fb115d0b5e317859305ad18be2cb844d9262128c49642d785ae24b4226800111ed0b5e16b892d017a03143c2846f0a23157c0f985e085af24b44a2840f081a101c031806100ba18e416b82b7056a1e14251873707e2125c3a184010a220f9c31f42d7928a24b431c86870caa15241f98939089a23dc16b82d9067e06c444985a50c5e174c5324639889a23dc207840d080e018c030805d0ca6128c39b83f108e61d0c31f8639127218bc3f48a091af2045c464462f8b4a113c70f8aab112512fe35c8da509c218fa226c75905f622bc19a840f081a101c031806100ba11342278449050624b42518737031e) (ReplayFast.packedGroup 6 0x1c6c22c86290c4209fc2fb83b7011a225437043b78a6a0f142338894864f17f45fb862109f2116429e410b803608542d18085112e075c51d88e5180e202c50585d70216254c5c68b3f04fe0d341d8410b842a021444b801b03ae28ec4728c07101626f432d832706fe233470682ab02150c9e34c801b042a0c9c4d183770763063c1e243778b060fec491437382ba2332193c33303ae0e6a169c18700f1068e06f85e303461ada13ec3f30b22075c2be802b1a7228940788d0f04d6299a139ca5914961584400426989d220fa12ac351097508ee26984cb0c71089e26c8d80842b006c109c3f303ae0f644bc89cd03e620020abc18301e105361588ab081eb2ecc07840a38a8210d400b406789ce1ad200dc94d01ea239400d88cd0146019c4a9877901f303e41bb8923143103e615983bf0782248c403814b0d2a0c4451d8a5f044d019e46680a30566169404288970ba6019c07c88fb04760de43b083bf02ae248a07cc693119a0acc042889705120fdc402880313561eac5d884470c4621e43b083150bee361c0ab82690a2d028e425891106520c9c18e895110f21ccc47d4067919a169404288971096244403388fb1a4e0fdc40289ab1c1a0ca41d280f312a1019e18e837904e5006e07a88e500ce006c1b98d1d07820534491401b91f6019c07a88e50f260acc1c4801b129d019e07a88e5129a02141948327063a254447d8d2701460d341c4806712a5028e159894f1a62254c173866b12f616ec212891f01461e7a07ace0d129a1694042889701ea233407c83f6822b045407680d7198a0b6208ac2d3017a0314400811501de0edc5448a04822b036c22485b082170d341d883af01de03c406582d313c60baa07cc8050ffa26ac4e38119180e1c5c47d40f581ea12943c040f59c1a25342d28085112e174c07a80f9066a254433e8c071016204450587d3022a2334158894f0a96346c2b581b1037a042c13f80410789042e2d28ad1141e34c42fb895302162a0403d827c822b19f42d2818f078a09fc4918ad108b2005c27c850f0dde254a07cc0f5129a1694042889711f6349c12a895301f20d3c46682b1129e2b8c32d8115146d05c606280f081eb38344a685a5010a0d3407a88fb1a4e03e208ac54b00f616942e987fd1006298c3d5881b0ad618a40de810a81f30e943c58a0907ee19cc3d188cc81eb0d34042889706660cd41d883af10f22544603880b141603d44a98b3f0b2603c4169820c81eb301c40b87131016108433e839f069a174c425891106fe2254466807b05561c4418080f501f2084c10a821105f2102c203840f015a1cf426e817102290b3615586830dc60c0c3a684b10f621412139c3bf078205f4491425586aa1a02107c38312450216042879683bb10e427a415b82b61502042c0850562083c55781dd05b2031405e82519c1e2002126c65b146e20143fe89ab138e04cc35383510d3502164258911119a197c0428e0d067a0cc443c88fb0e0628da115c65f0b721e2a088c57f0ca22dc2042c20f191e23944258911022223ec198820f0b8602120aac2170eaa1d2c7174111855619f41a78701062e01fc3b989bd102e1df43c386a106020c0c1d3842f095e16bc293811108dd02160e78155052e02141e3420f8f0a323c47286c112a219f410788fb0d3e202c4088a0b14121e641fb88cd0562323c47281cf04562ffc4a98ae305322a1c1cc8c871001021612a824d010a09ca107c29706620efc1e3834d0f0a1e6436089510662323c472867d0d3e202c40884210fa6083c042889504e6110c3bb420f84aa09440d881dd041e253416683008f4719743c04273829e09ca115c1cf04551e662d285a3129a073c3b747858f0a1e5e36089508f0b1e143cc88cd0b5a07743cb89908f33323c472867d0f32167432f899c8f331e140ee87990f43194415b82b507b220023ccc1dd16e21e5e123820c8887254c1988c8f11ca19f467a880b0842302c3cb88cd05560d94180820f039e055414b8cfd131a110a3cbc3310562242c0c7818b1a061faa3c9c03b12a51e063c089488f0b323c472867d0d3e2044504894d0b4a35e44668781129219744ce478185622d5408b80bd018a07c44004779807623ea3bbc82f12991d8634986df062626c4370473782fa064403c47338e0635e2398c7ad1091126637384988e43254419a8e0c8e3b12944a44717866a2542111c34d06ca23941908d87192e0c4c111883e8d53142441f427384e601e229cc6690a161b7a11ec06f071a1b940ab823c863f14e443c429b863e0a6c1df819109550e1e318813e82bb2d1c0ae413f849204bc09a80ff127d019e38b83870cb22a8c44b806f00ce07e4354813f12991aa60e986a880cf19dc0338b1c8e2f0ae432c8717146e253a38bc6770ff6282c58e894e893324cc35c41fb89c2139c06341e181ba199c1f8849903f60782214c0dd031e03ba1f0c33505b9099e1f08797074503ce1d6813d0bae1ff440189c70f563534311842904ce1a9a02ec05d01e500f602e803c8273017409c405180ba014212ec05d04b91c3e02e8a748a030174280407f80ba01fa381c05d0f7d0c5e02e83168e0301743bc442980ba10a2022c05d00891ab602e88328d5701745f745df80ba177a2e2c05d0b891a9e02e88608d3701745e0468b80ba2b5226cc05d09b1190602e89a488fb))) (q (q (ReplayFast.packedGroup 6 0x1040d08a1d12460df61be84a08873226447382f9854a1c2a0d2c041146a16b42768949094a063c07781a501b227ac1fc802707d61bd420b843915c6146c29f41a589ee010451a85ad09da09142ce818f01de03541fe8cc51002119c0d281c315c60be44a944ed80522524252875885f309144a688b3112e17f42e98d5b0fa61fa470d862085e329e451c4041808203bc27681f505f20bc2276c2f9008200141018923075e1282178c0d905e22cec03c4041813e0102092c3c5024a248a17cc4ed03ea03ac28b80d900f2035427b82f9091609140f884a3100200ac1fe84a508cd145e276850583ea28e217cc4ed03ea03ac50281f109ee03bc09280d501ba01e412287ed005625241fe84a708cd03ae50282f90e7603aa276c6d30405137645c896911d622742eb8808898b00a4078430f92d223ac603889c82f706340bd8078837f0094339880513f213140df81b7061d136640287fd13f209364e3824d0bbd134e02980df007511561168344889306342338016888f119c2a34287916214e2140c28705020dc2187c5cf061d110e349832b0176325c458838b071a05fc5b3432783ca16742fb85850b2e0c9a21ec5e110e60794065831e8867167422b866c885f26d42ba43e1866a292c51987e11b6603141f0438784920e1a207c40f063a3062207cc8111b5027e14a8a04813b027c04e440b960a0f8c46d8a3307c2292c5ca43fb87e615e21f1c329066a236a1ecc35b17e90ede2ee83b684e307e413843b783761152193c3f30aa90c7e0128b86861f0094339899d0ffa18dc3198a63138e318c2b586a5132e02bc2168794861b0094494805085c3169434b41a784d607f2089c95304ba0c9c0d386471aee0c3c089896b12a624a443186710b2e23642a5852502ae221417083b70ad615b41ee83df036227343e68195063e25c426d87330d4a241c4058a3b138623c4236867d06190c7e0d38647063e2c14555890711e2228c4ea83f6876f0c3c4f242e1834e191c089896b0b9e174c4b88aab11450b4622c86171985069e4a984a702ae128c4ae8327061e0edc4b8831f034e0b8448388f1067e228c14483d905a201ac46c83f71372114a1ecc3b712e20c7c48382e1067e228c1448327061e03c40b08a9a876f044c4b585cf12a6129c0ab888509b61a94193830f1335055e061815680d72d5c06e806b101d0c9e08985a512d50c7e19a82e0861f196c32e898303f225741588b548227254c13b85ad061e25c4089831e861f16b4187431f930623642d6827703ae24a4431831f11e20acc6978a3b1aee221448387cd0e0628dc0f98208863f23642d682e103ae0c7c4518c07102e26ac1068119120e0ee41d784a70946113c4ae431f93062364494886313fa0cc4442890718c2202c38189bd146e0c5a187c277061e044e0898abd0f990c3e70a88f111b20aac1708335120e0d3c19f88a313060a16193811884bb128c4ae4021894e063a00fc021003e0b3a126c2a9061d085606080bb0f9907864ae81ad8946254a04bc4030866100203fc01b11ca01dc03f89530b4e006c4598025012e0d341a788cd03f2253c46a8b650c9a0af431680d9100225344b685a51ac219cc44b811594e2201204bc39f012e20144d589f9074a2c7c13f8d270362045446681f9040504564258911007a01742d289510b52253204bc39f004a212c48886730b3a16944a683f303321cb4466805d12a22ad444b89750f0e1e244de8993109a216458f89cf03ca032c0d880ad01d2081c045829e80ff2394459803b0b220fcc04b868306aa00944258911022a25240cc88cd00ba01fc4a88823156a1b2444b848d12ea26fc648419991020354490411587e6165c0f083f110a2233204bc0251096244404b8673094a16744a4803b0b2e0fcc2f085130ed207cc1f48800821f0d3c01e40858b42097203bc01b116623941528025109624442d18a3718c61fec40288030842270c50589ab13f21eac5ff8b1f12a6007404289510d0e04544a68077015e04cc0878b3d0359043e00e83a5074e0a14087857503320bfa0d6c01b116600944258911069a0d3c1a888cd080e19ac37d81ad0db901de4a88077003622cc58f81b110f213b4272812d907e15642f18b76822b239400d88b3004a28dc3fd8a0b17fe254c0428951100a27e458f89ab0376225c08a8687167a0c7a08ac01b116623940128a37100a27e458f81bb112e1fec5058bff12a602144a886870b46212c488825d063d01de3438aa90b8617ac44b811900ee19ac4664085803622cc47282a50b46318c0128a37100a27e458f801d0ffa271c4d587fb0842212c488867d180e2a644cf89a718be10bc3458351010a0a3418583e3095a1d046f8408591ca212c2d1801b11660a940128911146e1ff44e3899f153210bc345834f119a0d3412684c90ff6301c6318a0b17fe254c54d816110f2225c056866b083a16ec5b2843d025a200200dc84b1222021444b82150b46196c08588fb1a4e006c4a880f38ce620144d580f30749006e08588fb010a349c10a865b003609cc19488e5022a233422982ab069e0c9e3c389bd04a318fc171411583ae273408982508217006c0858951066a09ca085c01b03ae042c25289491c1a16b43d0820d075e0452085c215010a225c00d81d71476239460388130f56202c505867d0bae168c085832712a6) (ReplayFast.packedGroup 6 0x22241a782ab0cbe35e41d387fb02c226f4177c9a901dd0946373868905fa0734444839f0cbe178c35b8011068a09444de837a84a30734444834f0556197c12841ff83fe225c37381cd11120d3c1d381610a82142c5f142ed839a114c44440e589d603920fac1c703e90ab657f888a853b0ad466042918cf219ec1d142258c4608943104265839a222432f85a30b4a1be444e42098b5a03bc37f820884b70ab4238406180c21dba127c0df0d71089604184de83d7161c2c5826503d507fe4518001112d07d60ec87ca83c7128c44b41cd80ee225a0d5c1cd18e506962c98510831b102460441518bc638ea0a7c6790bf2283a008c6b70d6a004427084e715e1004635986890846169c45d86070ebe1b6c11281ab00221b340d488ad092211e20a3c147060612bc2598c16828f1dfc21087a5101612b43514117874233d207acacd180d03b620485c080e3129403840e58dce1ae206ec5e90bc6004a06ccc211105023e0fc8b47000e122c57183910ca20bcc01f873a811322cc03bc4a3000d01ae252800680830bfc31b8304805b22cc00088be800f001c33880dd151601dc01687bb093a0f5a016c077000e023c5aa81f90ce20374020804b005a2a2c1ea806b17ad01de003808f16aa07e404481170082159c0b0834d005a00a4106859d0cb626ec339406b8ce2037432d806b12f61b642538076811f010400380dd05da29ec66c408996ae001a025c0070ce203740258cd900e2203c0774071831a03ba025c007008219c406e80ef14f60634176880e8083001c33880dd106e194c020849b01de14340c68a028083001c06e88d505e6079441b86530082152c32d85a10ce61fec4e1858b07da1eea020c007106e194466c84b90e5500b600280070ce2037454580410fea2d5c00288fb0ce20374025883705e6194c0fa849b02a200b2025ca7b029e07d4016c02d00f1010600380050ce2037415e88fb16ae203c016c4a70319001e2158957005a001447e82f10112001c0f8866b0576284c47385a10a960914223889916ca0d3454583db0512174c03884130ad6256c45a87d70fa61a1c02081c518da26ac3f480e5075218a41fc80f50a561b9a016c007057607c4223889905e219ac5b2842b12ae001447e855f0512169426e400781120f6c215895705e219ac00288fd0096001c2f8802d0406082413f859d011e0a4450982f511ce13742a48643116a06ec53e408f81120bc433580070be20f4c015802d0406012c215895701e2159c27b82f4800f022400383d30056023c17780ec811f022400383d30856255c0fc854b03ca012c1ed89151292167c2e9856b0f9e1f4c4e1881101b2239c04785df1a9a1e6c61b408f8112001c1e9802b03f2012c1ed842b12ae0bc44ad808f173222d4012856e81b3255c6bb84131169001e0fc804b045a10ac178825b06fa001c4a489cd0349001e2158007009608b41cc81e2809702241ed842b12ae0bc4335889901b20af412d85f115c6239c0fc82990a96051c02581b1039e22d462d8a7c828f001c1f5404b883210ec025824e81b3226404482f1005a0f4c06c82031ac201bc1c884a081b32264044802b034203640a3887a81b310ac4ab889905e207e42cf854b01120f6c48a884f021a03640938325065a22d44ad85cf0ad61f4c40881be824f1a4c1c482b906260c543cf812681b307e404483db0856255c473807101b2256a038c59f0a96173c33e80710ad5036621589570b3e001447e8915109e324c45a8085051a009404281691535023e4ad868705be06c40dd88b5056227346438614811310ac4ab84010f860bc406c88990ba613b427b8ae3011e07c40ff8a4d116a0e641fe87ed01120a7401744f785620ae445a841311cd023e178866b0be2100421584ed01b222643e1895715c6284c4738413116a32e4101808f07f913b600280d91a52226447e842b12ae10042ce82f10cd607e42f88291129e284c47384dd0c8622d461f8c9889bb0d342cd85f71c3e1fbc4d583a4852307e432882b10572166c45a88e70bee2ef45fc8e1e81b30bc4335829103f217c42238651057600fc3f68d61072201e406c88d4888f0bc433585f115c635446b08b370fd90a461788291116a053459b8c89157510e60c680f085232e8432d800511fa28dc40289f908021f0c2ce82f107fa119c57182a118c60b1c05681b11a1e0a421bec37d05e1104e15289c0853b02b4062829d11691006178841315c60af415d87ed08022b8c328800503f21cb44bc88f903a20a7a209c40103f2104c2024401848a1002215c2f10cd610760cc82450ae50df632b841c86df159401d42f1800a23f44ae800112910a4600280f102c2063454d80791a5206861488cfa824f10940934081964a200c3d5880513561fec50585fd0cb625d4144835d06be189c54d8623085602042e4862f1a81051e50d80f0824f19ac372874f0d1e2d7a092c0c50f4d01060f88146800b28d407584a703420df44918041031e03c417880d509da07141b785b7038e070c05681b109ee0014309850509ba10e445a4005831e03c409280051196049c2234505894603aa276c041031e03c401482f101aa1cfc07541a5916a239c43d8957113202d417c41a18082141427b80dd048a07c406a802d03fe1002075c1a514da28140d080eb0e6a2002075c1a514da010401480ea8343)) (q (ReplayFast.packedGroup 6 0x2b141d283ad19ee1ca4391834d06b21b9425d85f71ad50a0e1ed84c919b509b615583651611099614d801084c31a4c45886e484b313e422c854284a313242a0422b97160042111cbb704861e1a107c27f08b22a420cfc19f140a0e0465d41f587820f1c4c6815904da01e20f4c3390021078e2a583dd08d905560aa88830cfa21fc4d38811141227ca0eec00510d5055643f839f13e620144fc815518520ce44348bbd002105560aa887e833f0f0410783c682ab27cc40289f90ff6282c0aa88850dd20f844348bbd00220a5c5c8838f078d05560aa800510d62cc443d83650d7e0bf43778b3f09f2184c0c783c1131a21dc4394155800a21ac1b28b310d060aac32f83e110d2123c4f987fb100a26f42108a0b13f21fc442686ef182630443798bbd09f617ec5768309033e05520e6c3cd118105b627d8cb482cf059c0b6840682ef096446b417581be13ac49d415f82ee0b4a098c17b01e1042e00388ce82070a2c58c406d91f60cec0088103021606ac459894d026216940af8b25100a27e45de806d11c9057e19d81ab129a169400885d3021622cc01289530f5a169c37e817514a2201440189f90f562ef447283790dba09841e1413191f6042c459833b03561c244a6410391f60cec37489530cb204c44a685d314a21ff453181031036356c0d8839b1165040e19d815f0dd2254c32c861314a21ff453185a50ba6040c1ed84a50ed22522098c8fb0c260cec2d6851f026212944a4845d0a2218c2098c6e912a617f42d180df06762e7c32c86131096244445989d70ff6200c4e18a0b0f56129400288cd026207340f4808308d2161c1a68549192e12e440082bf0445020e2fe83ef0f3a1e6c0ee8af90c46020c22d840d06da130a0eec5c90bb2323465a83a2839b270c4de85fd0cc221342c4858d09f613fc1b585510eae32342ec862083971a246b241ab81be093c5cf86b709ca14620afc51f116505460048352820706ec2b8409f813e072a029c923041900460e688890cbe225c08188870546014c00888a10cee128c44c815f135a2f743b289a10b3a26f4505881117be11ec38685490b4609943c184930879045e0fb820a802307344448103110e00440af89ac80231d944de8011111a225c253818f0c26014c0e6888903960ab40774053912e2f8c4518897022e22840298011111a045c45086e9112e129c0a8415f8206221c44b8011111a02b405a845d10cd05462858539089a225208bc103110e225c008888d0032129c375850b0505040e44b8011111a129c25188990206228c375850b089a225422741038022223444b81031142129c0c784a3113203c407780bd018a036c6bd87cb1246080c04381e503e6045c44e41038022223419a8a4b1af60044446833505ba0b54062829c8023004444b40ab94a2173c2d287fd133a298c66f40118156227400888a1039a222432f8a510b9e16943fe899d14c6271c31986a5090615aa055c2510206004445081e311160734444865f111e20a444b84a3113202ac2e688a302a22bc42d6815f10ce1c0c0d5415f8cd2142c34981830a7e119c45886e50c1601e406d815e82a3004445088970946226412885cd1146142c05581cd1112197c447882908c60f9429f84050306167443387030ce502ae081825102a213a45788011112e128c44c81cd1112197c2e688a30b5a02ac0d5ca37072d02ae0f1888b0022228444b84a3113205440558251020613a457886950b9a228c0d584c90b5a10141f487cb039a222432f87fb0ffa270c4e381f50a221a842018c770b4618cc70841ab8a6e119c14341518022228444b84a31132040c0e688890cbe223c414886709ea077421a87030ce628dc2ce82d6820700440e68889073e197c081825102a228dc44b85cd0946228c44c85a707e213020a8c0111142078c44581cd1112223c414870307b2219c45184e30a12249c44b847317c5040e2118417002217d42b288a103c6222c0e688890cbe223c41488870206153c3818a3700c1040e0f1888b0566108c20b80110bea22840e688890cbe223c414810303560b6c07287030186219a072c673146e16741fd4011912e129c0e6888903c6222c44b8011100a27e4119800111461a3427e88871b7e039443340118022225c00088a303c6222c0e688890cbe35e451b84a3113a22641f981510972245c61d4011912e000445181e311161a340e688890cbe0944373822b13261ff451b80108457225c00088a304a21b9c11581e31116073444482331b7e1af4275886684c317dc62a4243938626f44c081e906ae36b2119c97d1b7e1b5a115c1e31116221c4be84fc83ff27e44d5847d167a2edc1ac823283c7073444481ff069e0aac32f8787137a0b8c50584210456078c45186f304c22c242fd819f042e1d543a586e283c708ac0e6888903fe1e2c5048d79113a0fcc414888f05e222841a782ab0cbe1e1c4de82e303ca0b9406585a705ea19cc0f1859d0aaa090c3038af085eb169c0a881e39482078c44c422b839a222411581fe85e31e1c4de878b141208ac18b42ed8cfa0d3c155865f133a175434541ff85e2225c25188990002228c33484a70a162f5c0ff888705da09fc0d5808683ff073444481ff1142223c414805d05e7168c08741ff83fe0946253889683ff07fc27084e709d62bc444b800111460944178c89d039a) (ReplayFast.packedGroup 6 0xa74285850f0b6622ec204859b007e07e41c940f58d6e00a625386e68043129c010886f01ea00a4441865b022221a42d18223028e21b40cac329019d051e4f9880513561fec4de8825069e0aac22982e508620a3409d855a8223008443780f513e620144fc82a3022221fc4ef85a10052220c00088850dce21c441281470456043c4364147804221bc4f9880513f200a444184d310e220941d083fd14ee138408786b9046621b2088c02110de00a444180f50002221437389f3100a27e41548b79135a02dc08889ab09a625d4251834d0a7904462b289f30ff626f44388825093e12740f3886d069e213207ac07710d500a601480f513e620143fe89f9138e1a9434f8637090a0b2207ac4a716fe21a4010886f0052122c003886b13e61ff44e3899f10da0acc3fd89c30cb621c441280010d4a1a7c44284d70cea18cc14886690a161e6c5eb83ef0b460a1c2c5858703ca17dc6bd823d040500a6010886f10e22094251802910da001c43585a305d900a6010886f094621ec00088850cd2129c2858bd70b8621c42e7887f0bae17542e380290a5220143fe89f9138e1c8c208874703a6001c222886b0fc20a8c0ca848080532d2c43440218a4e220c11d802110d200a443f8537073e103c08884a7094621ec214886b06ca03d2014c527110608ec33b80290cb61684253854b02220084434839f10e22094251887b085221ac225840f162608d41b282ab101606f40da81470e221084505825b06d204a2225c18f08be0d34077844b0779117e33b8b1d19922072088c0290a4e220c11d8677004221a4612853710fe129c0c78447052e073c101834d03ca16542418d18805300844348527110600a42eb83308053170c01088690a4e220c2eb85cf10fe296422f8c75056e1f84014802b022114de52c8a4b0ac21f8211dc885094e1bac01088690a4e03e4436815503ae021c491850f04750086293888310e220944f984d90a4e220c01083908a4f0014435839710da14dc4348527054a27cc40289f9058e1fec0d889bd0cb6129c0c782088a7b14e443d45378a4e037c1cf8c290d5e093c0e58da50a571ac453b443f8b5a10fc22284f1122e2faa293c6af02aa027c436451f84f605ea0cec19d0a9a127a103c1c703e6081a113c581044d0ab6156820a8a3717a42738aa88a33129c40044e585660c9416a438f89ca292c28387dc83c70f7c0f14011871e00421b5c36b0021039e07380108a2f350c008422d845a2e22036c22d00d906860d0801082eb05d4008423d847a0042187c22d061d14466e38010870f0e1c00841a3845a068a221c443002114363988010827f04fc008425384a60042100c201002108fe11f801083b7076c008450798160042282ca57002114061168d2680df01bc00844fb8af6004227bcb0b002113d642e801089df08b42b444ed845a2bba272cab70021137e700801089bb2a5400844c394aa004225ec705002112ce4fe80108943364400840238046004210cc219002112762778010893716a400844939c0a0042248ca4f002111f6565801088cb1194008447b99260042070c0e10021077e0ef801088f3345c0084473998e0042238cab500210926124801088db34840084395872a0042234cd45002111865c8801088bf2a4c008445b90820042226c8f50021111e52d8010886b238c0084047808e0042216cba7002110ae602801088332034008441795ca0042209ca430021101e52380108093012400842418482004202cc22d00b1087e10f8010880308b42fa4247848e00421fec5e700210fee2f2801087d708b42f9404d809a004210ec21d00210d0e1a18010852f0a5c008429f845a0a7a114c22d04510f862f68010874317bc0084349845a0d221a5c22d06950e6e2f58010865b0cb40084325864a00420e8c1d10021070e0e18010839307240084299853200420e7c1cf00210cde19b801086570cac008433d867a0042198c33100210e661c4894e81f30c7407c43978d5e027a022c0450ce50dde13d85568477063c375844d112a08ec2a089a306ed07d604f81f501dd055e253815687231bdc008438f866e312a1becc8f00210dee3ed877a86db168c5ee432382f203c210dc21b0021027e04f832286d702f4487424b849600421b0c007118502ae33f8c52803f173c2e58cf50156269c02886a51682218c45f801f085a19ec0db86ad08dd026e077809b01e10d7600d88b2851f118420687b282db0fc441d40838a9617f433187fb1006270c50587ab12e626040b683ef01061e743cd87630b8a1884311845f051d0cfe19f801086a70a242d28a9a868b141c2a0433983ae2efa18bc35d17e90c263db8010860b245c32a404186c226f4210884d04be0102181c08911490bfe17685a30e010bd61f889568163175c0584015995a0042009c0150016004c1ea42db8bae35c45bc42d7961a2c7a169c95d0cce25aa113ccf70a0219ec11384bc83a7074c00842ad943a07f214ec29d09ce211a14ecc3309d629da14dc5d70c4508ee0c786eb078900b601684a3116500b645488ab105a22d401688050ffa26ac4e38ac5182a08ec3fe89c7115620b42eb8b130d3e22fc33a86690a160a1c459428b9bf60a02016c65f115222d401686730b3a294451b88b907e612e428885130fe500b6334802c850f0a242eb88050ffa200c4d589c70f56)))) (q (q (q (ReplayFast.packedGroup 6 0xbc0d8811d11722c5c3b4803e82cf19342328491001500b6452802d1179055601d8010828f009461740399436194401c81470c8e07dc2cc859a828f286c110864d0ca200e42e085c30302058415982b905fa059c2f183fd028e19940bf8154828f051c0e6417f8512115c54d4167943605fc0b380111162060c3238c51030215120c2c32b009a05be0e884de82cf286c110864d0ca200e42e0818303020acc0b38b6d0b9a00ec4a8884b122201041fd41678bc60ff401d815592021c244544147949a234a01cca1b0442060c0c082b90b6609ec13785ab0c1600e447680110dda2b6415982b9054205240a388b3000222a20a4c8c3000223320a3c9d70ff626f46fb8b490246241447d84d906561282091c00107b2254201cc1230071046e33b8173022b01dc4614113800a235a088c82709ce13846188b810d6d03ee0c1800281eb026c6b740e7852e07a41e340e58292089206bc25703d9034e3c5881100972edc6f286a706b21a6a00fc337000500464a9801112d6007c06b86f101ca25c408988bf1252218c1c884a309b2257429480e08023044c45f80d712e2007c1868003004a294417086f10ff606ec4de8010803f044c45f80d712e214940128929009625ac52885a5100a1ff44fc8a63138e007a025c0e5022622fc292804b01a6241c3ac80ef015a032c510834d089e0782069c0d312a6128c4ae80e180be0fa43b440d381ca035c4b88113117e012c15180251252218c29485a30ff60bfc381895318c626f4478800309b202b455080e108260924074806f01a61f32072c56501ae25c4292804b022622fc49488630306063c0bd8003120e1c0c29481f7035a0b4a06bc0d712d614940258113117e24a443185a501ce35e408780e5100a23c44fc81ff14d6000c4978183042a11b2073c95301ae25ac292804b022622fc4838a2f031e03d43b289bd094603bc4ae80cb166a113a072c5a50096044c45f892910c635e4087880511e227e40ff8a6b0492000a06bc95301ca0e6c2e180d70a4a039c1f984b90a4a035c07285c30736254c073805f04b9039e0258113117e24a443189d7100a27e407d8907145e093c19d80e681f7275c40187ab0b460094144870f007a2a6c1ac8bc881cb035c06f8525022622fc01286b50d7628bc4a980fb13261ff425180e513ae25740ec805f8b2e017a07dc04b022622fc151892910c636fc163800303620cbc3b782f311e1035e292804b022622fc264892f09c2139c4a98c39016a178c2ac8dbf12a61db44c989d10ffa128c4ae85ad0aee12e42bc83db038e12243e6846b01ae275c30640118302012c08988bf00220d3442680f103ca105c10a40f58096044c45f809f11e22ef414b870701cf36fc001404b809601ac46c40d9968e02c2025c8d9035a012a058c04b0916107204bc2a50cfa02c2049c175000501860c48003800621e202dc39d0975010632d85a3051203ca014c71508a5008614b80e68007010402d800310da21a419280210a0e073c27a80288007016c4f987fd138e010443480031106008433e899f134e170c030887e80b727cc40187ab0ffa271c40289ab0006220c01088710126221402d809710dd016e2eb82890e461ca466a83a5075a129c20d8411027a1cf43f1816f00b618146b540978042169c0018883138e301c436804110d20c741bc84ef094e1baa049c003110627cc3fe89c7180e21b42eb8a63008221a441285cd0cee21bc2078c4d094e1a7429b818f099a21fc2d280970ae215b41ef854d012603c40208869004203143f08b31034a21ea04bc04110d206c451d405f8b26069428989b28083000c441887113e620144fc82a9104a1ff44e3872319aa1ca41d1842710fe1d1439387fb137a13640128021033221ac1518b790902065c251814480531f8405e82dc80070084001802910d60104001802910d60ae4010800107322212020c27110dd00a64f988030f5620144fc89ab00060bf40108871104a00a40ca88690546010443f849b00020b1c1548205110a06c40d985a70ede26d437d85c30bd2178c4ba828914ee2edc1ac83ad06e2059c6b5807b0a1217dc13040418052000c17e819510d20e7c4f9880513f200842b28a6b007622142d38201094621ec2c983f10982025c53b402980060e5c43740038052000c4348c290d32036443689f3100a26ac03b811910d5000e0148021058a000c43f804108aa126a020c00310fe037c43682a5004a0b14014802110e220940f489f3000a201443589f901ea0b1c16482a9040a22140d980ad0b4e1ba437e860f0b2226d4088896701960b0c5fd811a800700a4436800303d204544f940038aca21b415282c5004221c4412886f08aa00ec44289f30ff620144fc82cb163e0aa40d881b708fe000c397874d008221ac0fc8147011d010621089bd054a00941a782e303da017c020825f01f61a1418041478532080a088c0210dfa27cc3fd89bd104a0b941b1807b0f822dfa07ac365004221c441289f30ff620144de842113f2368c13682af040a0aa41088c1d1c5d00a6436802910de03d40ee888500422cc443d85970d0605544f983f30b22061207ac6870dd21ae43748699094e138414e81cb02a900a62698001110a03d40008885005200842698001110a169c34c86b91b4a044436d86070a5504460108001110a169c1cf84b509e2) (ReplayFast.packedGroup 6 0x140440b89ab08a60dca021c043129a169403889510512244442580f30cba197c00388cc80e32534021807f116601c4337800280ff169401287ff0ce501c60388043129a008c00889111096197c6bc8353100a05ac0ff86e706b901c6021894d0ba6008c00888cd00e21b9c1ae807f149a18aa038c06b1199010e4a6804300e2008c008839f0102233405c8801011e0214459835d08f60ac4062854508722b8a042c0030b42196c01180111222212c33988050ffa26ac4e381bf12a22cf404288e5046e0cb409340b98cd602ae0e182bb03e22a1c6a8806e811f200431881d1009a0684017890d14360a6423483f9012102066bc880505be01c42d0891110960204459810f03fe2394001832b0492200431881d1009a05bc301802f03fa01bc0a840819222212c259808f00062004399830912a101c62d0807101022332038c0230022001c15e80d500e22b8a021c0431299020604088b3039e2732047c911109612cc2838003067e1ccc4a840819af2201401180111222212c08781ff03962392021c0230022164c02188cd03f2023c14c820a8087164c488884b1af220144d580431166073c259820d000609fc399845312a223946c984fc808735e440285a500460044488884b021e07fc472800309ea18c4221832b100201340e8816f0c0608bc50d803f0256040422d40238076008c33b86990cb21afc488884b073e1bc403f80430ce626743fd88050ffa048c18b85d7141626ac4e388cd0d42132404083a515360d7c0b086a700060cac1c34081804617542e386770cb22444425828d0c321b1428180068087008c33b86590b460664466835b0086187430f83aa80870d6c33b8659165a272438c878680472444425839f0046010c28080ed116600ec04088cd06b6284401e8b2d03ca167430d85a30f0e0fcc4de8a0b0bc2216410286ca8103001c0cc85a30101010e05c814911ca254419680ab0d1a0e7c1b7894d017e074c02181fb053213744158252817325440558175007502ae0a488e501562544197839f0d7e1bb40d5803a81570524472895100763854001803b01562ec43c38a0b02d6008c32c88b3153612942918007129223341ad8a11064e1b2a011c023007602ae13f8951029223941cf850100871afc24e821903a611f437681fa804700ec01185a30086018e10988b280871afc0a488e512a21a3406885e30bd220fc01185a307e612e448b8063119a0d6c2ce816d129212a41cd85c30cb2244442582c5165a369c3c387890f1a06e40d989bd14161d6c4c987ab10b202ac0d68625019a190405c8601136a1d54021406387e605745a3861100c609d41c2831a81a3008c07688b301a2168c3b781b11b4e036446640d1916625440a488e50d1a1afc488884b073e1bb411586b50d6e1324197800302d62ec43c4878f094a264c3e480070a5a23340d684ff06b629145bc8095016603440d9876681db25440a4821111c9008e35f839f004603b437681cc84230ca470641cd92a20524472868d0cb21adc19781cd153503b632c85c3097e18a2011c951029223943468659073e008c4598673100a1ff440189f914c61eac31486270b8617dc2fe8211129a2d7419680ed03f61aea108c76f02ba06c46d588cc80470e7c4a8814911ca008c70a894c80470ca434686590ce6200c3d586290b86174c35d81cf0a2207ec275802281db087c0764205891a25220a4c39f05fa05fc35f86ed12a200ec1aa81491046207c4d58a09074a0a244eb849a829300ec1cf83550d06196460186c717fe30442fb849b02ba0a240a483a505561e1c4de84210fe20da424682cc8403009433e82a5079d04fe195813e8383070410b87510e8107d6285801083db19f43c3880b074e0e94350899f0d56132c18541e9977207a416e81c514961f720f4cbb903d9067e0cf8bb903d207b605e8a5f0fb907a61cf81e1945603c20cfc39f145600140cf81d90d7e25a430981f483b30764001819f03bb19dc00288d311720a8c3a9894c83b3001446988b9030207640788bcd015a2f744a689ff08ae128c17a419f8022067c39586ea83b322e40ec80ad08ba000c05a894c83b322e42ce800517ba234a0e6c16b000507260e484e48397110c0014135826a000a0b6c59702d906de05a84db1b4106d62718268835f154c6b641ad916626b44664195953e0d720c4c1f3035d061601d8900830713842738afa82ff01fc47d404f89c2139c4f6403993260932018c8fd094623ea00cc2bf058200e440081890022006400087f480330b0415f8039031200440bf804f05661fcc400818300320f2401884d909461fb41e989d70ed100661cf80190309013e20a8985083e04343fc829d009e031a0c4c2bf00720b040bf880107aa128c3f6850b1ab9061611f804682ff0b0415f80390a31059e14a83bc82ab22a46d8890480db1364294404f8c262b6201cc039179900fe03781d1049500e650d8185007e060415c82b3007200b40c1804f1186241448088fb0376134416d404f85720acc0c08039005a00fc0c1816105420a24027811d03760ba44b4404f85120a8408e81bb129900fe32884b8807300e40c18167007e129c036403f80722f94197864d0d76059c50d81610566191c1508651009e2e7c01f8154809f194425c832f0c9a00e45f286bb07d6059a01fc2890182170c1f5804f0876)) (q (ReplayFast.packedGroup 6 0x8d60af815d00f108ce2628202845f192432888c48457128c2a081f511f9085602b8214843b041c18d410182920672072c5fd1016204c4e18a0b0f5626045fb80e5163902e6042821d0172040418c422784fe278a112c0ff0fe9088e07f84bc844304040014219859e0b1c05b82a70c81085e06080f0830f118c1f3840482df021407e80ff020201bc05c87f5009a05bc03c81870123119c048421583460ddc0d0421383ea125a108c17f00f1081e06080bb0fe907ee06181fb1a0904360868348840b0434278412f821a0d2a064c10d019101660868058820f04340834105821a0412001c12f000507ee19e800283f30d0c0014187830e000a0f8c4eb000507b6274800283bf138c00140498092000a026c04d0005030606080028303060400141cd865e000a0e5c3210005070e1a0800283830cec00141bf8666000a05dc0bb0005030e06180028203040400140fd81fa000a07fc0ff000506d635f851c83571afc30840118dca00420d1c6db0021068636f8010833b1b74008418d8dc200420bfc50f002105e6375801082eb181c008416d871600420b5c38d0021057e1c1801082bb0e0400841578a2a00420a8c6090021053e1bc8010829b0dfc00841498712004209fc6d1002104ee3748010825b169c008412b8d220042093c68f0021048e3348010823b19ac00840f38d260042076c61b05a10366151848081a70f440ce40d18b8e053a011c2ab0045033632d8976817f0f2c13340b9857e1412043c1d7010d02ce39080a681630cc428340af80020052053c01511f5029632c85d08143055c00140998b5a0ce2047c07f114902061448c3d1af101f62a585d305120d4c2b5862902c60f741474073854600940d989750f0e1e244de899300720b9457489ac80bb0a8c012834f0cfa01743c381ed074e317c09d877f0eea0b9202ec67d069e0a8c01289bd08420174172809915e501c65bc89a10f162edc408876b0eba0a8c1448975047204741ac807d044e156a035cb79134220443b28421137a0a8c012834f0cfa0b5c579899f05ca12bc2ea814080bb008c5a88a5280b7136c05a8dbf134218d41e580d280af142400840438dce0042020c92302f23882019c033006a0c7c4184023869e0b8a00cc4a7002b212c488805d00ae233400a88e500320bcc45940199c1a015c466805d002a23941a782ab0cb6010c00c8951050a0cfa00cc073002b01041cf80150036151400a8043065209ca00ac02300221a4c02b88cd00ba010c459806b0b46275c40289ab00b600541978b9f12ea36ac1a681b10032361c096401584920cac0ef8015173e11cc400405b80ae2334020805d13ae1ff44e388051356168c3fd82431222212c4a88ce919aa33b464a805a80d70174035880513ad01ae425891100ba010402b88cd1166000c4d589f9176232544d68b79015e02cc03885a300d501c669e828080d7015c466804107ee22cc00189f916f206c44d58c2b069a010c035895107360864196843e80d7015c466891110961c0a02bc06b0083008c0088041119a19ac05880428083015c4a8808100e20174021802300222444425804103a6168c4eb870317ba00f400180ad069a0cac1248bfd1002013426f825302be06d409f404180ae254402e891110960102045c01d03660d5c04540578102008c00880710d26017432d80431222212c1cf86e700ae127446685010b46088c5ee8a9b1b5600740d9808b00060cbc24c408b815e10ba042c32b0005015e1c4866b0d261b9c28d82e70a721b7c02b86a8810301c402e80230022244442588b306ba1b9c4a8804106f901c602e80430aca008c008891110960e7c472817f0dce25442d182ed119a01c445982b106ce049413b8b71029a030c650880080e7239433e805d0b46196c488884b0a4219cc2e385d5100a1ff44d589c700e6000c267869b167a04cc12a407391ca01742d1884b1222010417688cd067a3622038c67d0b46196c1528c65008214a429087fb100a1ff42e385d5084226ac4fc89c70d16317c58f8a9906a20074353846f095a12bc38f83070aa60702031c2a3004a1e1c3c489bd1326158c550405d8086018c021859100e20fcc01180110b4e12e4042805d107e01cc4ac880108ee0c1405c405d8086164402e81d3098501760218023002202044a4805d011e068a02ec04307e612e42c880230022169c303895910020574466872d0102244442589510e3a01740bd88e50582063405380a101d1021602185910f220f9421b840480e7008c00885a70086021442d83f3097216443968081129201c41cf80a5122e19540398477096e2154400857d09ea0fd4103829f0116129429f40a5804600442d38043010a216c30383f309721644396808112920e7c472817f01722154400876f040e029446689ef068e08a412040a580460044488884b014902e61cf817f11ca02044a4807100860fcc01180110b4e244442584770caa0af405288cc810b008c008860700860fcc25c8081129201c42d3891110960e7c2c781f303f220044668085107e11dc32a82c111ca05fc052c05d12a2023e25286e6810b16443c883e507fd0206021859100e20fcc01180110b4e0e7c1f884870e8612e40d28801118e195416080a502fe1b544324071804600441cf869302fe1b3c02180df12a21a3c348883f11ca1e442e183e1133e) (ReplayFast.packedGroup 6 0x21407980b902de03ec103800281230cfc088406b80861eb40fa82390a82147c0d0406981f6010c0f8822a80b703cc05c404581e602e407f87f2803b09ec0b58078802b1cac0228185003a25a404c81dd0029011603488d300d6026445c801d12d20054012891d10ae175c0228457025a234c035805b120205e400e8969013200540ec8a2b01de04bc04d80f3029e113c0d0817f01c501ae04c88b900b601ac1518c630b3a115c48082971456082c28b809b03e61f72035c0ad03c1016e4a68099117200744b4801510ae016a00ac94d00ee01ac0c28099003a25a40ec806b030a072c475894d11a601ac1b2809911720a8c00e8969002a247442b85d7012e2c4c5678711037206cc40b84b1028627e4154812880d7234c04c88b9004a2534395806b015a03044d689930ffa19cc251895708ae017a035c06b129a026445c88d3054600744b48015004a247442b80fb09b200e425186730ee6255c2ce8aa1024614a40ed864f0bc101ae469806b013222e400e8969002a02b44d689a11022240418781cb03b101ae480818101e100560358019002901ae480801f003a25a404c81d8807f0f1c1e0815f0869005601f88eb00d6025400a403f80d60e7c0c28091007d01ae4a6890100c201aa01fc0fb010a03cc1ca809d007e02f204ec09d01821f7205ec085000604d407f8106807f02140ef81ed174a113410f87dd0622013407e803e8123005404888eb012b025403b88d2812b005404c88b9003a25a448e885700b902461cf818501f605ac0b6808b80f2012414c809080d700744b48099072222e202ec34f0cfa0a94035813900ba175405b89cf19a62a143b284cd0842050200ec1871202006400e88d300d3001c251894c803b01a447581871202026411682891172009448e8857021e114c1a785a30f0e1e244de8993004621644d68b79032e032c056801d012a03a437d817b0e92035a034c187120200ec02187ad045e022c469811d057205240808845129e06840e48069084a015c06a821c811708bc0c38901013208b4144803b00861eb445c891d10ae022c2ce85a30436018c4a68099117236fc05a89a113261e2c3fe84a3075a02f44ab8161068a2e92031c12d02ea10240ce8555069a05b44ba817b00c5086e0c389010076010c3d68257002a05d410d408b804a2a6c01e8bdd011636aa117c187120200ec0f880430f5a08ea116c187120200644a68187120200ec0218099045a1eb445c80b5045e23ac63285a3094604b44ab823900be0fc40ba84510982002a117c187120200ec02187ad065a08bc46982b90292040420c842b0e7108be1168099117202d40c389010076010c3d68bdd1b7e16742d18765094604b44de89570472084c1f884c1045d095e27084e7174908b60c38901003207e40c389010076010c07d81f10d7a0ff41d08ba50357015c2a040b9857e02e20c3c1870e56184a0c3c72b030d067e1f885970b2614c429781f70b6606aa0c3c94d013222e40cf81870381086e11c8aa6842707d421e420589c2063c1a241e9846a06820c3c0b5129a026445c818f0946255c21488d30aba113a05ec09911722f7425189d70b3a255c0c3805e8133026448080bd12d20cd40f441c586620c7427640bd929a129c04c890103d20cc41028213129a128c4ab80c5017a1f7434c809912020714013421381320782102c099120206fc0f441d581e6063418981a1084a04b2099c2b302b5041e02687dc81ef064465540a1845a081204cc0150946215c08380a1002a07544b4821311d6136c276880b137a108440b89ab013219f432f834f0556128c579845302660b9407b828a8427215c48e80a1002a07544b4821311a6128c4ab82b30e06275c6bb805e83ab07544758329160a292c0e241d5802a041c10988d30cbe0d3c15589750f0e1e2c4de8a0905c60b9425183f703ca032c2198956839304740a482f6838b07540e287dc8143028400a4107820e1a6448e8857039223ac10988d304360d3c178859d074a073c13f820c842701dc00a41db873e061400a89d7094e128c0ed895681b703cc0b580da82b703cc0b6815a83b70fc410941c9864a0acc0ed81c90fba02f4288410792d20cfc08380c5017a13dc3ee410792d20cfc1c740db810a03f418a4099800e234a02cc951094e37340b48107120a02f40548951018a1fe40618027831e03bc0d280db0132248c10181ef00f2119c37a8059004e110424a853e82d3197432f800711ad041e06180bd0152254406287f910be08f403b88d7047e0a2454d867302d220143fe88031356298c3d58bb7020e25a403e85be820f08f41cf823f0ce620144d58107144909560bf8de8849f05fc491424d83ea0682123c8df11dd086e4b4891d05da234a0d4c82d11560bfa0d3c04d018204d20adc21b062504360048cd1034e34e204cc005004216b404381d7144a09ac4918a0519de07f404c857914b210040df83b908462f54253815b01dd041e043826b04fe09dc48285ad02f605c407887f90526030c15a8a5903522bd404c824708020e94086829f084616d41a6831b00d2041a124c2490497256c2518950849303844b4424188ea12e41eb423f8b4a25a44a885a301c2373211ec4a712a1045e08b8a048477073435c40138c9604ac093801303ea048c24b423983ea048c0d14101823a040211bc10d05a9))) (q (q (ReplayFast.packedGroup 6 0x1f400a808d116601d40c0801f019723940a7844680eb19f40128074817f02c419884f7032502f62c9820c8167002411e801300fa04ec0738461031608d2009c07d002602cc00484a5094e0224062805f129102ce004807f94c201fc00a4097800a2332044c59301e2343c491811680270024252801500fa025c0448013017e06c400284a70cb6167c2e9854b003602cc42588cd1292135463e8123101620444098815137a270c3e987ab0f9226040818095017a1934325813f05aa125c1dc83ed16c6080a04ac07d000a23341a6814f076a0ecc47280ef04060aac0658094817f129c2e9881b0fa6204463e8950802701f4004813b0f5a0cd400940bd824601f40048015017a02fc0f2820312460eec71040bf8cb6167c2a580cd0b1617dc1f683ef002203b43ce84f9081a059429640bd824601f400a854b033a06842fb8157019a248c4f14089802a022400440a1802a174c58b40978302025c044c70914c100b6044802c812b079417540918582088a046c4a70011020619f8e0a80fb002400bc4a7014d004e6d286b701421ae2006c0c3184d00260068013000a01f419a801502f2027c0e08017031e039c3d6800900520f14491817f034204b40ca85d3033609e417c400980260054006818f000a01f40e083350f5a05e40ae83af01020244102812303ea2f5c09882390146032458a8009046607f40ba408182ba08d40bc809f00fa0cd40e08017031e039c00287ad0102081409181f5026208e405180ad011a0b0a040c18f000a03d203ec17901ee08d43d68179078202040c685330d7100fe0bc807d049e00fa046c2f902e901462d2801480270034002800d002601440bc844f049501460068179046a01440fa844880a3014411a402982460932009c013001a05e400a808d005202540c780150b4a004c0068179078a0f0413f8923025e05fc0c685f705361f9c4e382510389025614b83b0805302340bc8095076203cc0bc85cf0b4a09fc491817f031a06842fb812d0536283c01480d10fce19ec53189c71a3630546f281bd09b602fa04ac29704c902362e785a502f20184046827f052e248c0bf818d00fa17dc14d83c10fce06fc53189c7133e2cbc0dd88a6811b01841e240178bb6229a009c095001a08d40c8814d02f200542d285cf00a2048c04680a3002e132422c86a510261eac31085f70026068a048c00d012208d204ac00d046a07d4048c14d00a102061e083bf02fa1f4203ec17901e6072c0d0864703a901460c880f4807f01840e583c2807b04b40938175033900be1988179031e00fa00ec4670e3500360288015001a1eb4021801d00fe00f4245812303ea001c0d0834d010200ba01ec00d002a007402880a7007a128c085403d80fe35e440289ab0232008e25188b511ce0ca45828a4b197100760538077001a0074011402f879a02f200ec04303ea1eb4224801c8047005402880a7001a008c25188b5067e141c5258d34804716943d684a317ce19cc3fd89bd006620144fc88cf122a36fc5ee803d021e07e407d81f1015a0d34473813500060e5402680ff0fd9003600680a700a20054011848b024607d40038bd7005e05a442f88d700fe16946bc802d100a1ff440180a91356298c3d5809901222edc59e807c805f00540288023012a048c0fa8bd70916001c04c84db182a20445048d791b16024432d802f0c9a03cc11b40958916001c03f802c803b007405e402f89b600542a585dd0512167c60a8a911016205c4088813138626ac3e987ab0ad629241ee85f701da00441f6834d0b160ea46eb8163021100a6507863316b1008e6e6801500ee01fc01680d70131003600a8051005207d4091848b014e001c017816910be249446b8d790ff620144de800d03fe22f40e784e50045003646b8d7910061eac40289f913561694492885f03f622f41548b79007a2edc23f834d06b2091c1b880f3051a00441d685f716060032017c0290916001c0fa812317ae029c2e780d50b9e169407d81fb028e025452888a503521ff44538a63138e03cc04280b90fe6030402681d1005e0a0c09a40d589b61a944088a091af2124c52889d70122051a014c0a700ee00a204ec5a50b9e0352014c09d1b99008e4778029044e008a06bc4db17ce2b2204ecbe7013a136c564409d83f6027206ac673100a27e415487fd14c638b466e8bd3133a11fc26b8290813b2f9c04a8a9e8117021407d80db02b6022a04ac5cf0b4a29443fe8a631c5a271c40289f90ff626f401982a919ba01d4394847f052100760fa812301e608e400e81a0812307d42c9805f07e22584106817104aa1f42028c0a7012201dc0284091813a024400a8043120a169452883b70ffa22a44e3809900d3136c60a40519186029c048801500a224143d685d30b4a01a404a88a91c160ca454680bd824607d411c81a104f613ca04ac1bb0242066c3b2876b0946164c4de89af11fa2f641094051813a0244479801500a2005404c8153115102460538115012a24140218091115202f401280150b4a1eb425188fd024607d411c81a100d617dc13d818302ea152c224807904aa0fb42c38b851b7d02f602181f903e203ec35e81ab1701027632e865f06c102560538095002a23cc25183610cbe014204ac015012a026607d8097818603c204ac5cf0d3222a40aa802514a21ff44e3899f11b6) (ReplayFast.packedGroup 6 0x10c01f812d019a020c011803d0726287c0bf81a302ea0b0c27085408047029c03d8be100f60bf405380230946020c06f804302f6164c01f80cd11fa018c02781ab13d9008e01180a6807f033401f8066807b010c09680cd034200f402b82c280f70694074407980a203fa034c221018d01460408009003e063c04f80b101e200c604d80c8803f184c06681f103821ae2004c009013e164c015805100fa03040f9801d81ae0f4a004c07b00f200c40048081011200746df801f1b7e26844088068803f268440884db016a18d44cb83db0b86037200ec083014e05e439b801f179e26b44d08811182a132400e82110a81007e00f80a680f7002403c80af006219dc03d80a702e6230a03dc079004234ec40b89f900f626b4044c8cd09460384467407b815a022203cc1031165011602d8085008a069c05d87f280e7192c23a80b907ad01c60ef81ed162900e646e8835007101761ba81668063020408080a5020e00c40708009014e2f840538a8d0946213c48a805d11cd00c608380830b26027c07980e101160024053803117c20a242eb812d0946213c48a8071007206e43c487e700e62b141d6834d06b22c0c2ad862500f617dc03c408b80b6022c16080b1136503a6096809f03ea0fc40748496820f029c081c0e1153d040605280ff815e038401840a5810201842c9809b042e26cc02485be8103129c0404083825a0544052408181c21c7203fc3350b2601fc519808100560adc04183d30139028601580a081fb027c0cf4055819a0152063c03f00ea031a07cc10f11dd02960fb80a481ef080446e4055807e01d402a40f5847e2c92077c5d7133101e603c817f0021000e086800281db0a4c00140e98482000a070c0e100050026004824880bb002402e40938126000a073c9c5000503960e980028043008400140e38736000a06fc49b0005037627d800281b7365400140d9893a000a06bc27d0005035606e800281a308240014087810e000a066c0df0005032e004849e818309dc00140bf8a1a000a05ec199000502ce1298002816312e400140a980120362052c91b000502863b78002813f0fcc001409d927a000a04bc3670005025670a8002811f1c94001408d88e2000a041cd5700050206516800280ff3294001407d944a000a03ac5e3000501462be80028093071c001403f8bd2000a01dc579000500d62ac80028057075c00140258b5a000a00fc0030b22074c14b820c802f229c00ac14f007d00262b28003801200ac001400980760022001c01f014e025c00f884b0006002432c8015094a005c2d08024802f007c00184a51292007c053801700fe0fc42c98dd48057007c4884025810619ca00fc4a70007000c01280a700c2005c00a800900ea01446ef8950802701343f94003802a01f4004803b003e22a441c8659013a007c01a80090076007c00a85a5164a1fec50589bd004a24140f8807d1152005c015800311b6123c37786f30946004c47e400383f21a3405c8207000500ae01280fa803f02040128061002e007c03e8447052e0e44078802b0136030445387f309560124216402b869a005c07780f10136056406087f3005611e2040c005001200542d28b250ff626f40128061002e007c03e8659011a111c04082a3069a0bba03ec025002e07ea015c009002a07941bd81f2804b0024015807d004a254203ec07d002e023a015c009005601f40c78015012a19dc26d85cf0d3a202c50580170662002414b81cf088e306c05e4095802e02fc047c18f00e900ae03e818f001200ec04a808f00a2027c00288a5105a002433b8015002e173c34e84a3116a00ac2a580e4813f005c1c8408f80fa005c047409580fa005c26d808f811a001404080510012196433980b517b502360c78075117902060c7807511ad01fe14b80bc80fb002401d8015014e01f445485a5164a20144fc80b5135a00d203ec017058a009c02880090a76005203ac61301cd000e09a8003009a0892013c905010222a200bc009002e00960528014802f01f44a8807d004a005c03a818f013205c4078809b18ce02a40138dcc80fb009400b807500bf0cd430980f7031e21dc0774025804a00d6004803b022a029a012c0a7001200ec48280751c160f8c00b88f3004a2a342c983f100be100c6bb81710a6a357200bc009007600d400b81131209005e01a8075002e0cd45198005046100d600b807d00ea0024252895b036a00ac07c80a111de06c401a407d80ea005c19a8a4b0012129401d8a3317721fb402f80a1036200d4205407580fa22cc03e8009007622a403a807d001200ec45e807f1152184c455809f114e00940158a9e80fb01f40468015011e0014053408d80fa002401d808d000a0452046c08f002901f600a81bb0012014432c82a3132a19ca03ac005114900d600485fd00a2196400a85d30d060d941bd8227178500ae3b4805f00560222012c01500120d941bd8035002a167c2a582ab00121a0c33185d3167e0dec2ca881d1042079c38f87a903c5004e2fb86c318861662004c00900260094253807d00ea02cc0468b8f101626f403e802500260cc400484a70162025c32f82c506ba0a5c0e7836b080e02541de880103de2812046c331019623940998a0480eb004c0fd8024808b04d4001804d0089009603a80b3002a002453084d5004a2b2203ac0b30026)) (q (ReplayFast.packedGroup 6 0x304194800b019a00e435a8075008e001402b8645098e04140a580d0801b000406080e70ca20ad405880448017000400381c3001a1a6400182c502ee012c02888051356046406740078016000c00380510ffa271c00880010056016463680db0025002e0038051100a26ac0018289005e00e454d83a5003a04f400080c3000e014440187ab0ff626f40018289005e00e40158c6d01b60b6412382a10bae311c02740078006000400585d700a21ff44e38c07000e012a008c02d1829001e207802d0d49000e00080c1000602bc003833f017e0c2428385190085001e003800106fa000c00880af0026025c08e80ab18cd004e01780390ce620144d5801111de000446b845304fe021a008c02f007219cc3fe89c7100a26ac0578001018200b454c80491bca20d446e86750e061a6c460834d00130ac4092811d16ca274a001c001005e0df400382c50072000c00b802d13362a62003c1fb000300e40178015015e19cc3fd8805138626ac4fc80070512002459e83a5153604f4000802300a63194164863b006e015417d40018002005400c80af008603340038289005e00e4339880513560e941a68029004222d2004c015000e0a2400c80af0002010c066802f007219cc40187ab100a26ac3fd89bd03e21ad42e183a51536188c314834d027a17dc0208b03033a20b408e8032800f000400a8019015e010c01f80cd005e00e433987fd0f6a20144fc80e30126036435a84c909c2001c011804d18ca0b240d88add0c7a023c1ed8030800f00540008019015e010c01f80cd01c61ad42708b15006a00940464001802a00bc01c8673100a27e44d587fb13861ff4057801300020a244ba8a9b027a001c011801b00a62cf463282c910be0bec31d8054800f004c00a802f007219cc40289ab000225d41448a9b10061eac3fd8019004204f41a68289137a02bc0038033009e175c4ad88d7048e07d4091800901e600445818a68800300bc01c8673100a27e400987fd0002006c029801f11ad000601080008007000c013401b836e006a004c24300110156131800880a736fc00d405193ae0022027cbc900110136032801a806f00dc004404b8006382a024c9f10035011e0018afa808b000c3fa40418bfe002201cc65b001100c6244801a805f168c004402d89b6006a011c0b50035005e00188da801f000c461400b80062412000c0090036168c32d8673100a27e400982a90ffa271c3fd89bd000e00cc000810b12b624541518dab17ba1ca43918cd5074602dc39389b5032e0512000c01b000e005400c80fb01ca00040fa812317ae003c02d802303da077c00b8085009a02cc005400f8012004c00a85a30cb619cc3fd89bd0066003c49280f911ad003e004801b002600542d1865b0ce620144fc8a27059202dc62c8001024600640fa87fb137a00cc15487fd138e270c07b87290e46335406580d30746003c0cb872707da051424b8c9b1bd9008e0918bd7010a016c0d3801780e60f5424b40138012006c00188bd105a22ac00a85a30cb619cc3fe89c7100a26ac0008019005a0c0c00b80e505fe03ec4538045010a016c03880b30122004a00ac01b0006007401188a9002a128c004801b000622a405a85a3005d005600d84a3000603ec0f888fd06c20054091806a802b002400180cd091e236c0e680150d7602b4034402f97ba0d82011c003115220e4479890500460024036801a8047000c48288a9003a008c004801b000620e447985a30cb614a43fd88050ffa270c4fc89c7036e335439480fb001e011c1f6806f04aa2a32011c003003a24140aa88a90ee2000c00d80090cee17f42d1811b0a5203ec3fd8803008e282c3d5827f17ee096431340218946006a00fc07700350076253801b8006029a00bc8ab105a22f40258302801f002439183a30e961d141548219035e1ab405480b7128e07aa002c00908460852001c00f002e017c0028009002e063c0078003003d005e0078017066a129c7064017800a002401289d7100a27e453084a7119a06b415180ad058e0c8c0d88052802b0db4004400f801e008c4a880171b99003e011802100120054017801d048a175c00781790036136c00485a3004a021c10784028043008c00485a30012021c010827f1bb1008e0028009002a063c0078003804a000a00ec01502f2063c00781f502461504051801d17a9000e07880030061005600a823c802f010404340158012196c00784d50b7a0082007c00f01320024011800f002e22f432d8061000a0094078801511ae085c04d80ad144e26cc02489ad12560342011c009002e22f432d800f00c2001401288d7042e026c15189b3009203444de87fb01e9005e00780230042013c00a800913ae1ff44e38c070072005a027c0090042168c07740238046008201ecd230011008e004865b0b46175c4cc899d002a19f4472400f894e254401080eb0012196c00781cb0bae168c011400f8012196c0c085d70b46003c011c11f11c9003e00485a30bae275c3fe8803138e1eac012805d1222212c156827f124604dc0078009817a002200ec1790256015c22481e8801302040048023013e037c01580a1013a01d401e812d0086020c027822900a200740668c6b01a90146015809f056a0622027c2b3130e138402a403d8012008c03f80a70002028407e8a8c80470204004807900a2) (q (ReplayFast.packedGroup 2 0xc144801d015e010c04a80cd00a220144d583a5069a00a40058021119d002e00280af00060a2400e800700860334028880513560e941a68029023200844734005803e000401580c1000e012c00680c501da0014359802500750016003801d001e000402583e300a21fec505803d008600fc4de82ab0056) (ReplayFast.packedGroup 1 0x600141448051100a26ac1d2834d000e02bc0668001018200240038001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482507 : (runProg 6 (evenMask 217) (s2482507,get4 s2482507 0) p2482507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h30 h44 h56 h58 h60 h64 h76 h84 h92 h100 h106 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2482507 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z1003 84),(R (R u100 (R Z1868 u68 68) 100) u108 108),(R u56 Z2815 56)⟩,⟨⟨(R u7 Z343 7),Z3975,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1184,Z2124,(R u57 Z3117 57)⟩,⟨⟨Z635,Z4073,Z635,Z635⟩,(R Z1469 u30 30),Z2394,Z3324⟩,⟨(R u76 Z796 76),Z1588,(R Z2593 u122 122),Z3596⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3884,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1064,(R u101 Z1899 101),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u65 Z422 65),Z4015,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1235,Z2222,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z685,Z4093,Z685,Z685⟩,Z1529,Z2439,Z3390⟩,⟨(R u65 Z840 65),Z1614,(R u60 Z2649 60),Z3665⟩⟩,⟨⟨⟨Z264,Z3914,Z264,Z264⟩,Z1106,(R u101 Z1940 101),(R u121 Z2935 121)⟩,⟨⟨(R u76 Z477 76),Z4034,(R u76 Z477 76),(R u76 Z477 76)⟩,(R u121 Z1280 121),(R u101 Z2317 101),Z3225⟩,⟨⟨(R u7 Z716 7),Z4128,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1545,(R Z2484 u108 108),Z3488⟩,⟨(R Z887 u20 20),(R Z1655 u92 92),Z2748,Z3754⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3936,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1145 7),(R Z2033 u36 36),(R u57 Z3010 57)⟩,⟨⟨Z538,Z4054,Z538,Z538⟩,(R Z1362 u28 28),Z2358,Z3261⟩,⟨⟨Z758,Z4148,Z758,Z758⟩,Z1564,(R u121 Z2532 121),Z3545⟩,⟨Z910,(R Z1734 u36 36),Z2778,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R u84 (R Z1020 u68 68) 84) u92 92),(R u37 Z1875 37),Z2845⟩,⟨⟨(R u71 Z364 71),Z4000,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u56 Z1197 56),(R Z2142 u58 58),(R u121 Z3136 121)⟩,⟨⟨(R Z649 u69 69),Z4081,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1473,Z2411,Z3328⟩,⟨Z800,Z1592,Z2616,Z3615⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3901,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1073 u69 69),(R u37 Z1907 37),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u65 Z431 65),Z4019,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u57 Z1245 57),Z2276,Z3188⟩,⟨⟨Z698,Z4101,Z698,Z698⟩,Z1533,Z2450,Z3427⟩,⟨(R u65 Z849 65),(R (R Z1630 u30 30) u64 64),(R u84 Z2677 84),Z3675⟩⟩,⟨⟨⟨Z287,Z3920,Z287,Z287⟩,Z1121,(R u37 (R u7 Z1962 7) 37),(R u121 Z2939 121)⟩,⟨⟨(R Z491 u106 106),Z4039,(R Z491 u106 106),(R Z491 u106 106)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2329,(R Z3234 u64 64)⟩,⟨⟨(R u7 Z725 7),(R Z4132 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1550,Z2488,Z3500⟩,⟨Z895,Z1659,(R u56 Z2757 56),Z3762⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3962,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1158 71),(R Z2061 u120 120),(R u121 Z3037 121)⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u108 108),Z4058,(R (R u76 (R Z594 u68 68) 76) u108 108),(R (R u76 (R Z594 u68 68) 76) u108 108)⟩,(R Z1366 u28 28),Z2370,Z3294⟩,⟨⟨Z772,Z4156,Z772,Z772⟩,Z1569,Z2553,Z3566⟩,⟨Z935,(R u100 Z1754 100),Z2796,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1025,(R u37 (R Z1888 u5 5) 37),(R Z2856 u120 120)⟩,⟨⟨(R Z386 u68 68),Z4004,(R Z386 u68 68),(R Z386 u68 68)⟩,(R u84 Z1209 84),Z2207,(R u121 Z3143 121)⟩,⟨⟨Z656,(R Z4085 u106 106),Z656,Z656⟩,Z1494,Z2420,Z3337⟩,⟨Z804,Z1598,Z2641,Z3619⟩⟩,⟨⟨⟨Z88,Z3905,Z88,Z88⟩,Z1088,Z1931,(R u57 Z2922 57)⟩,⟨⟨Z450,Z4024,Z450,Z450⟩,(R u121 Z1265 121),(R u37 Z2291 37),Z3200⟩,⟨⟨Z702,Z4116,Z702,Z702⟩,Z1537,Z2464,Z3447⟩,⟨Z864,Z1635,(R u37 Z2716 37),Z3692⟩⟩,⟨⟨⟨Z293,Z3924,Z293,Z293⟩,Z1126,(R u101 (R u71 Z1988 71) 101),(R u121 Z2943 121)⟩,⟨⟨(R Z515 u12 12),Z4043,(R Z515 u12 12),(R Z515 u12 12)⟩,Z1320,Z2341,Z3240⟩,⟨⟨(R u71 Z740 71),(R Z4138 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1555,(R u57 Z2499 57),Z3517⟩,⟨(R u84 Z902 84),(R u37 (R u1 Z1678 1) 37),(R u56 Z2765 56),Z3776⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3966,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1167 71),(R u57 Z2074 57),(R u121 Z3041 121)⟩,⟨⟨(R (R (R u76 (R Z598 u68 68) 76) u92 92) u108 108),Z4064,(R (R (R u76 (R Z598 u68 68) 76) u92 92) u108 108),(R (R (R u76 (R Z598 u68 68) 76) u92 92) u108 108)⟩,Z1384,(R Z2377 u106 106),(R (R Z3312 u120 120) u124 124)⟩,⟨⟨(R Z783 u12 12),Z4167,(R Z783 u12 12),(R Z783 u12 12)⟩,Z1579,(R Z2567 u58 58),Z3572⟩,⟨(R u84 Z945 84),(R u100 Z1799 100),(R Z2800 u120 120),Z3833⟩⟩⟩,⟨⟨⟨⟨Z35,Z3880,Z35,Z35⟩,(R Z1049 u5 5),(R u101 Z1892 101),(R u56 Z2863 56)⟩,⟨⟨(R u1 Z398 1),Z4009,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u84 Z1220 84),(R Z2218 u108 108),Z3158⟩,⟨⟨Z679,Z4089,Z679,Z679⟩,Z1498,Z2432,Z3384⟩,⟨(R u1 Z817 1),Z1603,Z2645,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3909,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1102 u30 30),(R u101 Z1936 101),(R u57 Z2926 57)⟩,⟨⟨(R Z462 u12 12),Z4028,(R Z462 u12 12),(R Z462 u12 12)⟩,(R u121 Z1274 121),(R u101 Z2310 101),(R Z3207 u122 122)⟩,⟨⟨(R u7 Z707 7),Z4120,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1541,Z2476,Z3469⟩,⟨Z881,Z1647,(R u101 Z2738 101),Z3713⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3928,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1132 7),Z2011,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u76 Z525 76),Z4049,(R u76 Z525 76),(R u76 Z525 76)⟩,(R (R Z1338 u92 92) u122 122),Z2347,Z3247⟩,⟨⟨(R u71 Z748 71),Z4142,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1559,(R u121 Z2519 121),Z3525⟩,⟨(R u84 Z906 84),(R u101 (R u65 Z1704 65) 101),(R u56 Z2769 56),Z3784⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3971 u106 106),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1174 71),(R Z2112 u106 106),(R u57 Z3110 57)⟩,⟨⟨Z609,Z4069,Z609,Z609⟩,(R Z1391 u92 92),Z2382,Z3317⟩,⟨(R u76 Z790 76),Z1583,(R Z2589 u122 122),Z3579⟩,⟨(R u84 Z952 84),(R u100 Z1856 100),(R u56 Z2807 56),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3862,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R u84 (R Z1017 u68 68) 84) u92 92),(R (R u100 (R Z1869 u68 68) 100) u108 108),Z2824⟩,⟨⟨(R u7 Z344 7),Z3978,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u56 Z1186 56),(R u44 Z2128 44),(R u57 Z3118 57)⟩,⟨⟨Z644,Z4074,Z644,Z644⟩,(R Z1470 u30 30),Z2401,Z3325⟩,⟨(R u76 Z797 76),Z1589,Z2594,Z3610⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1067,(R u101 Z1901 101),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4016,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1239 57),(R u60 (R u44 Z2226 44) 60),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z694,Z4094,Z694,Z694⟩,Z1530,(R u44 Z2440 44),Z3412⟩,⟨(R u65 Z843 65),(R (R Z1627 u28 28) u30 30),(R u60 (R u56 Z2652 56) 60),Z3666⟩⟩,⟨⟨⟨Z267,Z3917,Z267,Z267⟩,Z1108,(R u101 Z1941 101),(R u121 Z2936 121)⟩,⟨⟨(R u76 Z478 76),Z4035,(R u76 Z478 76),(R u76 Z478 76)⟩,Z1282,(R u101 Z2320 101),Z3231⟩,⟨⟨(R u7 Z720 7),Z4129,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1546,Z2485,Z3489⟩,⟨(R u84 Z891 84),Z1656,Z2753,Z3755⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3937,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1146 7),(R u100 Z2048 100),(R u57 Z3012 57)⟩,⟨⟨Z545,Z4055,Z545,Z545⟩,(R Z1363 u28 28),Z2359,Z3262⟩,⟨⟨Z761,Z4151,Z761,Z761⟩,Z1565,Z2537,Z3551⟩,⟨Z915,(R Z1736 u36 36),Z2784,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R u84 (R Z1021 u68 68) 84) u92 92),(R u37 Z1876 37),Z2847⟩,⟨⟨(R u71 Z368 71),Z4001,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u56 Z1198 56),Z2170,(R u121 Z3137 121)⟩,⟨⟨(R Z651 u69 69),Z4082,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1475,Z2414,Z3331⟩,⟨(R u76 Z801 76),Z1594,Z2618,Z3616⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3902,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1075 u69 69),(R u37 Z1908 37),(R u57 Z2919 57)⟩,⟨⟨Z436,Z4020,Z436,Z436⟩,(R u57 Z1248 57),(R u37 Z2278 37),Z3192⟩,⟨⟨Z699,Z4102,Z699,Z699⟩,Z1534,(R u44 Z2453 44),Z3428⟩,⟨(R u65 Z854 65),(R (R Z1631 u28 28) u64 64),(R u100 (R u84 Z2683 84) 100),Z3677⟩⟩,⟨⟨⟨Z289,(R Z3921 u106 106),Z289,Z289⟩,Z1123,(R u37 (R u7 Z1971 7) 37),(R u121 Z2940 121)⟩,⟨⟨Z493,Z4040,Z493,Z493⟩,(R (R Z1312 u28 28) u58 58),Z2332,(R Z3235 u64 64)⟩,⟨⟨(R u71 Z733 71),(R Z4133 u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1551,(R u57 Z2490 57),Z3501⟩,⟨Z897,(R u37 (R u1 Z1666 1) 37),Z2758,Z3763⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3963,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1161 71),Z2064,(R u121 Z3038 121)⟩,⟨⟨(R (R (R u76 Z595 76) u92 92) u108 108),Z4059,(R (R (R u76 Z595 76) u92 92) u108 108),(R (R (R u76 Z595 76) u92 92) u108 108)⟩,Z1367,Z2371,Z3300⟩,⟨⟨Z774,Z4157,Z774,Z774⟩,Z1571,(R Z2562 u58 58),Z3568⟩,⟨(R Z938 u20 20),(R Z1763 u106 106),Z2797,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1028,(R u101 Z1889 101),(R Z2857 u120 120)⟩,⟨⟨Z387,Z4006,Z387,Z387⟩,Z1210,Z2209,(R u121 Z3144 121)⟩,⟨⟨Z665,(R Z4086 u106 106),Z665,Z665⟩,Z1495,Z2424,Z3339⟩,⟨Z808,Z1600,Z2642,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3906,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1089,(R u101 Z1932 101),(R u57 Z2923 57)⟩,⟨⟨Z457,(R Z4025 u106 106),Z457,Z457⟩,(R u121 Z1268 121),(R u37 Z2294 37),Z3204⟩,⟨⟨Z703,Z4117,Z703,Z703⟩,Z1538,Z2465,Z3449⟩,⟨Z869,Z1641,(R u101 Z2729 101),Z3696⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3925,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1127,(R u101 (R u71 Z1997 71) 101),(R u121 Z2944 121)⟩,⟨⟨(R u76 Z520 76),Z4044,(R u76 Z520 76),(R u76 Z520 76)⟩,Z1331,Z2343,Z3244⟩,⟨⟨(R u71 Z742 71),(R Z4139 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1556,(R u57 Z2503 57),Z3519⟩,⟨(R u84 Z903 84),(R u101 (R u65 Z1692 65) 101),(R u56 Z2766 56),Z3778⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3967,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1169 71),(R u121 Z2102 121),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64)⟩,⟨⟨Z599,Z4065,Z599,Z599⟩,(R Z1388 u92 92),(R Z2378 u106 106),(R Z3313 u124 124)⟩,⟨(R u76 Z785 76),Z1580,Z2577,Z3574⟩,⟨(R u84 Z947 84),Z1817,(R Z2802 u120 120),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1051,(R u101 Z1895 101),(R u56 Z2865 56)⟩,⟨⟨(R u65 Z415 65),Z4010,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1222,(R Z2219 u108 108),Z3166⟩,⟨⟨Z682,Z4090,Z682,Z682⟩,Z1499,Z2434,Z3385⟩,⟨(R u1 Z819 1),Z1604,Z2646,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3910,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1103,(R u101 Z1937 101),(R u57 Z2927 57)⟩,⟨⟨(R u76 Z467 76),Z4029,(R u76 Z467 76),(R u76 Z467 76)⟩,(R u121 Z1276 121),(R u101 Z2311 101),(R Z3209 u122 122)⟩,⟨⟨(R u7 Z710 7),Z4121,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1542,Z2477,Z3470⟩,⟨Z882,Z1652,(R u101 Z2740 101),Z3746⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3929,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1135 7),(R u56 Z2025 56),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u76 Z526 76),Z4050,(R u76 Z526 76),(R u76 Z526 76)⟩,(R Z1339 u122 122),Z2348,Z3258⟩,⟨⟨(R u71 Z749 71),Z4145,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1560,(R u121 Z2523 121),Z3528⟩,⟨Z907,Z1712,Z2770,Z3787⟩⟩,⟨⟨⟨Z334,Z3972,Z334,Z334⟩,(R u71 Z1175 71),(R u44 Z2118 44),(R u57 Z3111 57)⟩,⟨⟨(R Z621 u5 5),(R Z4070 u106 106),(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1392 u92 92),Z2385,Z3319⟩,⟨(R u76 Z791 76),Z1584,Z2590,Z3589⟩,⟨Z961,(R (R u100 Z1865 100) u108 108),(R u56 Z2808 56),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R u84 Z1018 84) u92 92),(R (R u100 (R Z1870 u68 68) 100) u108 108),Z2832⟩,⟨⟨(R u71 Z362 71),Z3979,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u56 Z1191 56),(R u44 Z2130 44),(R u57 Z3124 57)⟩,⟨⟨(R Z646 u69 69),Z4077,(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1471 u30 30),Z2404,Z3326⟩,⟨Z798,Z1590,Z2601,Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3897,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1070 u69 69),(R u101 (R Z1904 u69 69) 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u65 Z427 65),Z4017,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u57 Z1242 57),(R u60 (R u44 Z2229 44) 60),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z696,Z4099,Z696,Z696⟩,Z1531,(R u44 Z2442 44),Z3424⟩,⟨(R u65 Z845 65),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u60 (R u56 Z2658 56) 60),Z3668⟩⟩,⟨⟨⟨Z284,Z3918,Z284,Z284⟩,Z1112,Z1957,(R u121 Z2937 121)⟩,⟨⟨(R u76 Z480 76),Z4036,(R u76 Z480 76),(R u76 Z480 76)⟩,Z1288,(R u101 Z2322 101),(R Z3232 u64 64)⟩,⟨⟨(R u7 Z722 7),Z4130,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1547,(R Z2486 u108 108),Z3491⟩,⟨(R u84 Z892 84),(R Z1657 u92 92),(R u56 Z2754 56),Z3756⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3938,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1148 7),Z2052,(R u57 Z3014 57)⟩,⟨⟨(R u76 Z573 76),(R Z4056 u106 106),(R u76 Z573 76),(R u76 Z573 76)⟩,(R Z1364 u28 28),Z2365,Z3263⟩,⟨⟨Z762,Z4152,Z762,Z762⟩,Z1566,Z2541,Z3563⟩,⟨Z917,(R u100 Z1750 100),Z2786,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R u84 (R Z1022 u68 68) 84) u92 92),(R u37 Z1879 37),Z2850⟩,⟨⟨(R u71 Z369 71),Z4002,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u56 Z1202 56),(R u44 Z2177 44),(R u121 Z3138 121)⟩,⟨⟨Z652,Z4083,Z652,Z652⟩,Z1487,Z2415,Z3333⟩,⟨(R u76 Z802 76),Z1595,Z2619,Z3617⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3903,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,(R u37 Z1910 37),(R u57 Z2920 57)⟩,⟨⟨Z440,Z4021,Z440,Z440⟩,(R u57 Z1251 57),(R u37 Z2281 37),Z3193⟩,⟨⟨Z700,(R Z4114 u106 106),Z700,Z700⟩,Z1535,(R Z2459 u64 64),Z3443⟩,⟨(R u65 Z856 65),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u100 (R u84 Z2689 84) 100),Z3689⟩⟩,⟨⟨⟨Z290,(R Z3922 u106 106),Z290,Z290⟩,Z1124,(R u37 (R u7 Z1973 7) 37),(R u121 Z2941 121)⟩,⟨⟨Z509,(R Z4041 u106 106),Z509,Z509⟩,(R (R Z1313 u30 30) u58 58),Z2335,(R Z3236 u64 64)⟩,⟨⟨(R u71 Z736 71),(R Z4134 u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1553,(R u57 Z2493 57),Z3505⟩,⟨Z899,(R u37 (R u1 Z1672 1) 37),Z2762,Z3773⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3964,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1163 71),(R u57 Z2067 57),(R u121 Z3039 121)⟩,⟨⟨(R (R (R u76 (R Z596 u68 68) 76) u92 92) u108 108),Z4060,(R (R (R u76 (R Z596 u68 68) 76) u92 92) u108 108),(R (R (R u76 (R Z596 u68 68) 76) u92 92) u108 108)⟩,Z1378,Z2375,Z3306⟩,⟨⟨Z778,Z4160,Z778,Z778⟩,Z1572,(R Z2563 u58 58),Z3569⟩,⟨(R Z940 u20 20),Z1765,Z2798,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3878,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1032,(R u101 Z1890 101),(R u56 Z2860 56)⟩,⟨⟨(R u1 Z389 1),Z4007,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1213 84),Z2214,(R u121 Z3149 121)⟩,⟨⟨(R Z675 u30 30),Z4087,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1496,Z2427,Z3341⟩,⟨Z811,Z1601,Z2643,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3907,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1098 u30 30),(R u101 Z1933 101),(R u57 Z2924 57)⟩,⟨⟨Z459,Z4026,Z459,Z459⟩,(R u121 Z1270 121),(R u101 Z2304 101),(R Z3205 u122 122)⟩,⟨⟨Z704,Z4118,Z704,Z704⟩,Z1539,Z2470,Z3452⟩,⟨Z871,Z1642,(R u101 Z2734 101),Z3708⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3926,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1128,(R u101 (R u71 Z1999 71) 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u76 Z522 76),Z4045,(R u76 Z522 76),(R u76 Z522 76)⟩,(R (R Z1336 u92 92) u122 122),Z2345,Z3245⟩,⟨⟨(R u71 Z745 71),Z4140,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1557,Z2511,Z3521⟩,⟨(R u84 Z904 84),(R u101 (R u65 Z1698 65) 101),(R u56 Z2767 56),Z3780⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3969,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1171 71),(R u121 Z2106 121),Z3105⟩,⟨⟨Z602,Z4066,Z602,Z602⟩,(R Z1389 u92 92),(R Z2380 u106 106),(R (R Z3315 u120 120) u124 124)⟩,⟨Z787,Z1581,Z2580,Z3575⟩,⟨(R u84 Z948 84),(R u100 Z1845 100),(R Z2803 u120 120),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1054,(R u101 Z1896 101),(R u56 Z2866 56)⟩,⟨⟨(R u65 Z418 65),Z4011,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u84 Z1225 84),(R Z2220 u108 108),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z683,Z4091,Z683,Z683⟩,Z1527,Z2435,Z3386⟩,⟨(R u1 Z821 1),Z1605,Z2647,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3912,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1104,(R u101 Z1938 101),(R u57 Z2928 57)⟩,⟨⟨(R u76 Z469 76),Z4032,(R u76 Z469 76),(R u76 Z469 76)⟩,(R u121 Z1277 121),(R u101 Z2313 101),(R Z3210 u122 122)⟩,⟨⟨(R u7 Z713 7),Z4122,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1543,(R Z2482 u108 108),Z3472⟩,⟨Z883,(R Z1653 u92 92),(R u101 Z2742 101),Z3747⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3930,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1139 7),(R u56 Z2027 56),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u76 Z529 76),Z4051,(R u76 Z529 76),(R u76 Z529 76)⟩,(R (R Z1340 u92 92) u122 122),Z2349,Z3259⟩,⟨⟨(R u71 Z751 71),Z4146,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1562,(R u121 Z2525 121),Z3531⟩,⟨Z908,Z1729,Z2771,Z3789⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3973,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1177,(R u44 Z2119 44),(R u57 Z3112 57)⟩,⟨⟨Z628,Z4071,Z628,Z628⟩,Z1447,Z2388,Z3321⟩,⟨Z794,Z1585,(R Z2591 u122 122),Z3591⟩,⟨Z969,(R (R u100 (R Z1866 u68 68) 100) u108 108),(R u56 Z2811 56),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 (R Z1019 u68 68) 84),(R u37 Z1873 37),Z2843⟩,⟨⟨(R u71 Z363 71),Z3999,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1196,Z2135,(R u121 Z3132 121)⟩,⟨⟨(R Z647 u69 69),Z4078,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1472 u30 30),Z2409,Z3327⟩,⟨Z799,Z1591,Z2615,Z3614⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3898,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1072 u69 69),(R u37 Z1906 37),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u65 Z428 65),Z4018,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u57 Z1244 57),(R u60 (R u44 Z2235 44) 60),Z3186⟩,⟨⟨Z697,Z4100,Z697,Z697⟩,Z1532,(R u44 Z2448 44),Z3425⟩,⟨(R u65 Z847 65),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u100 Z2676 100),Z3670⟩⟩,⟨⟨⟨Z285,Z3919,Z285,Z285⟩,Z1117,Z1958,(R u121 Z2938 121)⟩,⟨⟨Z483,Z4037,Z483,Z483⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2325,(R Z3233 u64 64)⟩,⟨⟨(R u7 Z723 7),Z4131,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1549,(R Z2487 u108 108),Z3495⟩,⟨(R u84 Z894 84),(R Z1658 u92 92),(R u56 Z2755 56),Z3757⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3961,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1149 7),(R u100 Z2055 100),(R u121 Z3036 121)⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u92 92),Z4057,(R (R u76 (R Z593 u68 68) 76) u92 92),(R (R u76 (R Z593 u68 68) 76) u92 92)⟩,(R Z1365 u28 28),Z2369,Z3293⟩,⟨⟨Z768,Z4153,Z768,Z768⟩,Z1568,Z2542,Z3564⟩,⟨Z932,(R u100 Z1751 100),Z2788,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1023,(R u37 Z1880 37),(R Z2855 u120 120)⟩,⟨⟨(R u71 Z370 71),Z4003,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1203 u20 20),Z2188,(R u121 Z3142 121)⟩,⟨⟨Z653,Z4084,Z653,Z653⟩,Z1489,Z2418,Z3335⟩,⟨(R u76 Z803 76),Z1597,Z2639,Z3618⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3904,(R Z87 u68 68),(R Z87 u68 68)⟩,Z1080,(R u37 Z1913 37),(R u57 Z2921 57)⟩,⟨⟨Z446,Z4023,Z446,Z446⟩,(R u57 Z1253 57),(R u37 Z2285 37),Z3198⟩,⟨⟨Z701,(R Z4115 u106 106),Z701,Z701⟩,Z1536,Z2463,Z3445⟩,⟨Z859,Z1634,(R u37 Z2710 37),Z3691⟩⟩,⟨⟨⟨Z291,Z3923,Z291,Z291⟩,Z1125,(R u37 (R u7 Z1974 7) 37),(R u121 Z2942 121)⟩,⟨⟨Z512,Z4042,Z512,Z512⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2339,Z3239⟩,⟨⟨(R u71 Z739 71),(R Z4135 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1554,(R u57 Z2497 57),Z3506⟩,⟨(R u84 Z901 84),(R u37 (R u1 Z1677 1) 37),(R u56 Z2764 56),Z3775⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3965,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1165 71),(R u57 Z2070 57),(R u121 Z3040 121)⟩,⟨⟨(R (R (R u76 (R Z597 u68 68) 76) u92 92) u108 108),Z4063,(R (R (R u76 (R Z597 u68 68) 76) u92 92) u108 108),(R (R (R u76 (R Z597 u68 68) 76) u92 92) u108 108)⟩,Z1381,(R Z2376 u106 106),(R (R Z3311 u120 120) u124 124)⟩,⟨⟨(R Z780 u12 12),Z4161,(R Z780 u12 12),(R Z780 u12 12)⟩,Z1574,(R Z2565 u58 58),Z3570⟩,⟨(R u84 Z944 84),(R Z1787 u36 36),Z2799,Z3832⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3879,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1046 u5 5),(R u101 Z1891 101),(R u56 Z2862 56)⟩,⟨⟨(R u1 Z392 1),(R Z4008 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u84 Z1219 84),(R Z2217 u108 108),(R u121 Z3150 121)⟩,⟨⟨(R Z678 u30 30),Z4088,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1497,Z2430,Z3382⟩,⟨(R u1 Z814 1),Z1602,Z2644,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3908,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1100 u30 30),(R u101 Z1934 101),(R u57 Z2925 57)⟩,⟨⟨Z460,Z4027,Z460,Z460⟩,(R u121 Z1271 121),(R u101 Z2307 101),(R Z3206 u122 122)⟩,⟨⟨Z705,Z4119,Z705,Z705⟩,Z1540,Z2475,Z3458⟩,⟨Z873,Z1646,(R u101 Z2736 101),Z3710⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3927,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1129,(R u101 (R u71 Z2000 71) 101),Z2999⟩,⟨⟨(R u76 Z523 76),Z4048,(R u76 Z523 76),(R u76 Z523 76)⟩,(R (R Z1337 u92 92) u122 122),Z2346,Z3246⟩,⟨⟨(R u71 Z746 71),Z4141,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1558,(R u121 Z2516 121),Z3524⟩,⟨(R u84 Z905 84),(R u101 (R u65 Z1703 65) 101),(R u56 Z2768 56),Z3783⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3970,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1172 71),(R u121 Z2109 121),(R u57 Z3106 57)⟩,⟨⟨Z605,Z4068,Z605,Z605⟩,(R Z1390 u92 92),(R Z2381 u106 106),(R (R Z3316 u120 120) u124 124)⟩,⟨Z788,Z1582,(R Z2588 u122 122),Z3577⟩,⟨(R u84 Z950 84),(R u100 Z1847 100),Z2806,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1058,(R u101 Z1898 101),(R u56 Z2872 56)⟩,⟨⟨(R u65 Z421 65),Z4012,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1232 u120 120),(R Z2221 u108 108),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z684,Z4092,Z684,Z684⟩,Z1528,(R u44 Z2436 44),Z3388⟩,⟨(R u1 Z823 1),Z1606,(R u56 Z2648 56),Z3663⟩⟩,⟨⟨⟨Z247,Z3913,Z247,Z247⟩,Z1105,(R u101 Z1939 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z472,Z4033,Z472,Z472⟩,(R u121 Z1279 121),(R u101 Z2316 101),Z3211⟩,⟨⟨(R u7 Z714 7),Z4123,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1544,(R Z2483 u108 108),Z3475⟩,⟨Z884,(R Z1654 u92 92),(R u101 Z2745 101),Z3752⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3935,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1141 7),(R u56 Z2031 56),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z535,Z4052,Z535,Z535⟩,Z1341,Z2351,Z3260⟩,⟨⟨Z754,Z4147,Z754,Z754⟩,Z1563,(R u121 Z2529 121),Z3534⟩,⟨Z909,Z1732,Z2773,Z3813⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3974,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1182,(R u44 Z2121 44),(R u57 Z3116 57)⟩,⟨⟨Z631,Z4072,Z631,Z631⟩,(R Z1468 u30 30),Z2392,Z3322⟩,⟨(R u76 Z795 76),Z1586,(R Z2592 u122 122),Z3593⟩,⟨(R u84 Z1000 84),(R u100 (R Z1867 u68 68) 100),(R u56 Z2813 56),Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482507 ok2482507)
