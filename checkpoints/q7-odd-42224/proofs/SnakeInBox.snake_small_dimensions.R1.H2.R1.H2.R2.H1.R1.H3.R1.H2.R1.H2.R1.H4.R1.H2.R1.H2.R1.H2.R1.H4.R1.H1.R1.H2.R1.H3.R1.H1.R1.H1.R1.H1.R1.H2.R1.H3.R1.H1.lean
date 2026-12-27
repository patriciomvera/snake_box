import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s1859764 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 11068316686594672508964) (lf 13134550210374361710628) (lf 126454038577176)) (node (lf 11879587985) (lf 105015642841239) (lf 8523800679) (lf 12214632502)) (node (lf 119307280507017) (lf 106115624206496) (lf 3260687) (lf 119307280507017)) (node (lf 11476967587) (lf 8191327264458147414166) (lf 3457381) (lf 11476967587))) (node (node (lf 10000343173) (lf 35737416622125) (lf 57731273498665) (lf 136349911810076)) (node (lf 46732801155093) (lf 33539064504365) (lf 2039929) (lf 15033958464)) (node (lf 10478020867438799962132) (lf 12027736546106338197510) (lf 3227943) (lf 10478020867438799962132)) (node (lf 99517145063587) (lf 16711885015) (lf 3424633) (lf 99517145063587))) (node (node (lf 22541666230281) (lf 3959857203) (lf 13503516619794991923246) (lf 12080021548)) (node (lf 99516339626117) (lf 106115691405495) (lf 70927023726655) (lf 14362992726)) (node (lf 12819095707) (lf 778319) (lf 3522869) (lf 12819095707)) (node (lf 127005338443943) (lf 14967070931) (lf 360455) (lf 127005338443943))) (node (node (lf 1695889) (lf 1482805) (lf 811091) (lf 13893009460)) (node (lf 118209782161559) (lf 7084410014100092207262) (lf 70927023808577) (lf 126458199326806)) (node (lf 106113677910169) (lf 8043744303020015894674) (lf 3195211) (lf 106113677910169)) (node (lf 97318121824421) (lf 140202833862875) (lf 1835143) (lf 97318121824421)))) (node (node (node (lf 1597573) (lf 4228243495) (lf 61029808365607) (lf 10469343260)) (node (lf 3422740499) (lf 1107989974220161174) (lf 7986798647) (lf 13087752250)) (node (lf 972861642219094152) (lf 581699) (lf 3227927) (lf 972861642219094152)) (node (lf 8338730055520019054755) (lf 9076798001593970114710) (lf 3244399) (lf 8338730055520019054755))) (node (node (lf 13221666949) (lf 35737416572945) (lf 1908967) (lf 102265856147496)) (node (lf 46732801122309) (lf 35738221912093) (lf 1693419988264484952) (lf 14227767363)) (node (lf 2214846491) (lf 14564335753) (lf 3424553) (lf 2214846491)) (node (lf 1368103) (lf 123709622493337) (lf 3187075) (lf 1368103))) (node (node (lf 92919001325701) (lf 3691405347) (lf 140203773452463) (lf 1597484)) (node (lf 1237015) (lf 106115691372719) (lf 115457138711704186634747998) (lf 1695844)) (node (lf 14966841503) (lf 1827023) (lf 3359035) (lf 14966841503)) (node (lf 127005875364007) (lf 1843419) (lf 12214255623) (lf 127005875364007))) (node (node (lf 1695903) (lf 1387141674136010772) (lf 2023651) (lf 12080414772)) (node (lf 7895918115861830975622) (lf 1581121) (lf 3326211) (lf 15436873830)) (node (lf 106113677893777) (lf 1531272257522515988) (lf 3473749) (lf 106113677893777)) (node (lf 1044931881915957412) (lf 140202699612375) (lf 16644104312) (lf 1044931881915957412)))) (node (node (node (lf 1597587) (lf 16040468655) (lf 9076870068535266394310) (lf 10469531676)) (node (lf 14161207443) (lf 94905178124558541550665770) (lf 16712130775) (lf 117660227125306)) (node (lf 10404369013426501148690) (lf 1728707) (lf 3424537) (lf 10404369013426501148690)) (node (lf 29140078370853) (lf 66526426882073) (lf 3482023) (lf 29140078370853))) (node (node (lf 188423) (lf 12953460911) (lf 2040041) (lf 13892911144)) (node (lf 99516339626131) (lf 35738356244511) (lf 16712122584) (lf 1835203)) (node (lf 2080595991) (lf 1044953874766020744) (lf 3522861) (lf 2080595991)) (node (lf 56628540153895) (lf 15101272217) (lf 3383707) (lf 56628540153895))) (node (node (lf 11342585993) (lf 12282405043) (lf 130857454665904) (lf 1835052)) (node (lf 47832446984211) (lf 140200686117023) (lf 115457138711701987074490430) (lf 117661971955796)) (node (lf 35736342749209) (lf 1712273) (lf 3375425) (lf 35736342749209)) (node (lf 1384489) (lf 1843357) (lf 1597447) (lf 1384489))) (node (node (lf 2214731789) (lf 99517749035156) (lf 1859763) (lf 102266795671606)) (node (lf 48929945346057) (lf 11806208975238779502624) (lf 3482023) (lf 17046683748)) (node (lf 123708011454617) (lf 1761367) (lf 3539287) (lf 123708011454617)) (node (lf 1044931881915941000) (lf 1013431976446263456) (lf 98966247473176) (lf 1044931881915941000)))) (node (node (node (lf 2483101701) (lf 12819226791) (lf 9076870068535266164902) (lf 116558702215196)) (node (lf 46732801122323) (lf 102816283967642) (lf 17114783927) (lf 136351925076026)) (node (lf 120409073868947) (lf 55531042021381) (lf 3522845) (lf 120409073868947)) (node (lf 55528088969221) (lf 136903762043093) (lf 3506547) (lf 55528088969221))) (node (node (lf 1237127) (lf 12953460881) (lf 7449960547) (lf 11275108392)) (node (lf 117108525703317) (lf 69823350956063) (lf 8523833435) (lf 16644595832)) (node (lf 10805829783) (lf 1794255) (lf 3391797) (lf 10805829783)) (node (lf 88859811120685952352403462) (lf 12765696389844703002650) (lf 10469212167) (lf 88859811120685952352403462))) (node (node (lf 9664831620) (lf 12550856883) (lf 974899) (lf 17046683692)) (node (lf 84023517546408279781031942) (lf 140200551866543) (lf 140204243271870) (lf 136353669906516)) (node (lf 35736342700049) (lf 5704933395) (lf 3547567) (lf 35736342700049)) (node (lf 10920940892388331929636) (lf 69825364451415) (lf 14227767303) (lf 10920940892388331929636))) (node (node (lf 3288604689) (lf 11437512784544503578662) (lf 8523817079) (lf 13893025846)) (node (lf 10330573015638421454856) (lf 11806492703664705503264) (lf 3227913) (lf 10330573015638421454856)) (node (lf 1335331) (lf 103367511432038939215151126) (lf 3342687) (lf 1335331)) (node (lf 12483674283) (lf 6778806307) (lf 116558433779736) (lf 12483674283))))) (node (node (node (node (lf 1106053) (lf 3288719399) (lf 1603338648727093284) (lf 136349643374616)) (node (lf 14027071633) (lf 105015642742935) (lf 8523800663) (lf 126456051843126)) (node (lf 720660063086346376) (lf 12953452704) (lf 3293455) (lf 720660063086346376)) (node (lf 15235063971) (lf 9076798002144061571222) (lf 3506533) (lf 15235063971))) (node (node (lf 11074084997) (lf 35737416622121) (lf 66527500754985) (lf 11274649640)) (node (lf 29139004465157) (lf 33539064504349) (lf 13872528070710259417176) (lf 126456722931776)) (node (lf 10478020867438799912972) (lf 15503909063) (lf 3309863) (lf 10478020867438799912972)) (node (lf 99517145063557) (lf 14564384921) (lf 3449251) (lf 99517145063557))) (node (node (lf 9739988966106397196292) (lf 3557187619) (lf 17114718439) (lf 12214255660)) (node (lf 117110136283269) (lf 106115691405487) (lf 70927023595583) (lf 1835087)) (node (lf 14966579355) (lf 909391) (lf 3359031) (lf 14966579355)) (node (lf 127005875314855) (lf 14967070875) (lf 1105964) (lf 127005875314855))) (node (node (lf 1302663) (lf 1387141674136125476) (lf 811059) (lf 116560312827956)) (node (lf 118209782145171) (lf 9371810785588751483038) (lf 3195139) (lf 136353804124246)) (node (lf 123705863954585) (lf 1744981) (lf 3244363) (lf 123705863954585)) (node (lf 128104447402149) (lf 140202833862871) (lf 819207) (lf 128104447402149)))) (node (node (node (lf 1204359) (lf 7449468967) (lf 108203214782563847118798886) (lf 98966515908636)) (node (lf 10134659219) (lf 1107986125593821334) (lf 7986667575) (lf 12482895930)) (node (lf 972865490711134344) (lf 680003) (lf 3277079) (lf 972865490711134344)) (node (lf 1351717) (lf 1777753) (lf 3285391) (lf 1351717))) (node (node (lf 13221798021) (lf 11215841098488869093392) (lf 15638257833) (lf 11274838056)) (node (lf 86321931657363) (lf 1564735) (lf 1693423836756508760) (lf 14228676692)) (node (lf 2214846487) (lf 1044953874766020804) (lf 3457321) (lf 2214846487)) (node (lf 30239321546787) (lf 14564368537) (lf 3219847) (lf 30239321546787))) (node (node (lf 10268778629) (lf 3691405331) (lf 1144045712428351662) (lf 1695788)) (node (lf 30238247673875) (lf 106115691372703) (lf 115457138711704186634747966) (lf 15436734566)) (node (lf 1318945) (lf 1958095) (lf 3440955) (lf 1318945)) (node (lf 6715398561535624495238) (lf 1794261) (lf 12214919222) (lf 6715398561535624495238))) (node (node (lf 1695919) (lf 12148162724) (lf 2023635) (lf 126455917625396)) (node (lf 7896026205551422750854) (lf 35738356260897) (lf 3350935) (lf 16644833400)) (node (lf 123708011454621) (lf 12544182333624451366932) (lf 3490133) (lf 123708011454621)) (node (lf 8560081976655523119240) (lf 140202699579551) (lf 17046757502) (lf 8560081976655523119240)))) (node (node (node (lf 1597603) (lf 11745452199) (lf 9076870068535266394278) (lf 13087506460)) (node (lf 1220629) (lf 94905178124558541550665754) (lf 16712130743) (lf 15033909306)) (node (lf 102815008792731) (lf 1859779) (lf 3490073) (lf 102815008792731)) (node (lf 55528357437477) (lf 66526426865689) (lf 3359091) (lf 55528357437477))) (node (node (lf 319495) (lf 106114751733905) (lf 16712016041) (lf 116559507521576)) (node (lf 117110136283283) (lf 69823350956091) (lf 136905708339416) (lf 819267)) (node (lf 4228112407) (lf 1044953874766004360) (lf 3178801) (lf 4228112407)) (node (lf 56628540203047) (lf 136904298930329) (lf 3441023) (lf 56628540203047))) (node (node (lf 11342651529) (lf 12550840499) (lf 1007735) (lf 819244)) (node (lf 47832447049751) (lf 105015911309487) (lf 115457101795695841518534718) (lf 15034122324)) (node (lf 18143888220177) (lf 15101206673) (lf 3408193) (lf 18143888220177)) (node (lf 22542605918217) (lf 1745053) (lf 1105987) (lf 22542605918217))) (node (node (lf 3288473613) (lf 12148048020) (lf 1728691) (lf 12214362166)) (node (lf 18143619751945) (lf 11806492703664705601584) (lf 3514795) (lf 136354877866086)) (node (lf 123708011454609) (lf 48934106488855) (lf 3359067) (lf 123708011454609)) (node (lf 1400875) (lf 1859683) (lf 100065759117336) (lf 1400875)))) (node (node (node (lf 4630585349) (lf 16040583343) (lf 9076870067985174806694) (lf 15033663516)) (node (lf 29139004497941) (lf 35738222026805) (lf 16577781975) (lf 13087801408)) (node (lf 981871590655615122) (lf 14295801989) (lf 3178785) (lf 981871590655615122)) (node (lf 29140078338053) (lf 119311441764505) (lf 3252619) (lf 29140078338053))) (node (node (lf 1368199) (lf 864788446912512144) (lf 7449960491) (lf 126455112319016)) (node (lf 99516071190661) (lf 69823216705591) (lf 8523833403) (lf 17047249022)) (node (lf 12819112095) (lf 1794243) (lf 3424565) (lf 12819112095)) (node (lf 100616656707747) (lf 1827035) (lf 10470088732) (lf 100616656707747))) (node (node (lf 9961593105864873607174) (lf 12282388643) (lf 1007715) (lf 100067638165556)) (node (lf 100615582834835) (lf 140200551866527) (lf 140204243140798) (lf 139652204838996)) (node (lf 10625473221738958618640) (lf 14430150867) (lf 3211591) (lf 10625473221738958618640)) (node (lf 10920940888539839889416) (lf 69825364418591) (lf 14228185172) (lf 10920940888539839889416))) (node (node (lf 10805715081) (lf 11437512784544503578646) (lf 8121147495) (lf 116560447045686)) (node (lf 10330573015638421438472) (lf 11806492703664571285536) (lf 3162383) (lf 10330573015638421438472)) (node (lf 2886000675) (lf 103367511405016791359471638) (lf 3514795) (lf 2886000675)) (node (lf 26941055131685) (lf 15504007331) (lf 117657945423896) (lf 26941055131685))))) (node (node (node (node (lf 1204357) (lf 4228259887) (lf 1892455) (lf 139648178307096)) (node (lf 1543675923) (lf 855784546461073558) (lf 8523800631) (lf 136351656640566)) (node (lf 7969714099905612644488) (lf 1597507) (lf 3326223) (lf 7969714099905612644488)) (node (lf 11476983971) (lf 9076770979996205891734) (lf 3539301) (lf 11476983971))) (node (node (lf 13221568645) (lf 35737416605737) (lf 66527500738601) (lf 98967321215016)) (node (lf 46731190509573) (lf 35738221977645) (lf 1693423836756623464) (lf 136352327729216)) (node (lf 10537361557) (lf 8486466157489704943750) (lf 3326247) (lf 10537361557)) (node (lf 92370051022980) (lf 136903762043033) (lf 3473785) (lf 92370051022980))) (node (node (lf 9740061023700435124228) (lf 3557187603) (lf 16040911023) (lf 12482723884)) (node (lf 7822122132367603810436) (lf 106115691405471) (lf 69827243532351) (lf 1835215)) (node (lf 12819095703) (lf 1712335) (lf 3408183) (lf 12819095703)) (node (lf 100617059360931) (lf 14698569883) (lf 12080021511) (lf 100617059360931))) (node (node (lf 1433735) (lf 1387141674136125460) (lf 679987) (lf 117659824472116)) (node (lf 118209782210711) (lf 9371810785588483047582) (lf 3227907) (lf 139652339056726)) (node (lf 123708011454623) (lf 48933972369477) (lf 3375445) (lf 123708011454623)) (node (lf 97318121808009) (lf 123710025162911) (lf 1106020) (lf 97318121808009)))) (node (node (node (lf 1335431) (lf 11879702695) (lf 108203214755541699262988326) (lf 100066027552796)) (node (lf 10403094675) (lf 1107989974220062870) (lf 17114800375) (lf 13893058618)) (node (lf 972865490711117960) (lf 1614019) (lf 3375385) (lf 972865490711117960)) (node (lf 29139809902627) (lf 66526426882133) (lf 3309935) (lf 29139809902627))) (node (node (lf 1105927) (lf 106114751783081) (lf 136904835915945) (lf 13087604776)) (node (lf 99516071190675) (lf 35738356244535) (lf 136905708339416) (lf 14362894422)) (node (lf 4228128799) (lf 972891882010476680) (lf 3522857) (lf 4228128799)) (node (lf 30239724216359) (lf 136903762026649) (lf 3416479) (lf 30239724216359))) (node (node (lf 92919001391241) (lf 3959840803) (lf 1958065) (lf 14227767340)) (node (lf 30238650343447) (lf 140200686117047) (lf 115457138711704186634616894) (lf 16644694136)) (node (lf 18144022470681) (lf 1843409) (lf 3522875) (lf 18144022470681)) (node (lf 8486285992611741450374) (lf 1794205) (lf 12483354682) (lf 8486285992611741450374))) (node (node (lf 927837191354318982) (lf 12148162708) (lf 2023603) (lf 136351522422836)) (node (lf 1253401) (lf 70922862583869) (lf 3416479) (lf 17047486590)) (node (lf 106113677861009) (lf 1531270608053633044) (lf 3539285) (lf 106113677861009)) (node (lf 1044928033423917192) (lf 8265145767599913156766) (lf 92369177608216) (lf 1044928033423917192)))) (node (node (node (lf 873787397950718084) (lf 12819226795) (lf 8781695141208057757862) (lf 10469629980)) (node (lf 46730922074131) (lf 104466155454634) (lf 17114783975) (lf 12483067962)) (node (lf 102814874558611) (lf 1613893) (lf 3522841) (lf 102814874558611)) (node (lf 29139809902597) (lf 123709622509781) (lf 3391859) (lf 29139809902597))) (node (node (lf 581639) (lf 12953460905) (lf 1908905) (lf 117659019165736)) (node (lf 86321931657349) (lf 69823350956087) (lf 16712007896) (lf 1597540)) (node (lf 6375596055) (lf 876635) (lf 3244337) (lf 6375596055)) (node (lf 88858040197222780681601030) (lf 16711884953) (lf 3539327) (lf 88858040197222780681601030))) (node (node (lf 6198790635083801870468) (lf 12148170915) (lf 974947) (lf 15435874348)) (node (lf 84022336846697872777953286) (lf 105015911309471) (lf 140203773386943) (lf 14227898452)) (node (lf 35736342732825) (lf 5839167571) (lf 3440961) (lf 35736342732825)) (node (lf 26940786647049) (lf 123159933780124) (lf 1597575) (lf 26940786647049))) (node (node (lf 2214731785) (lf 1499191) (lf 135255098540210) (lf 13087719478)) (node (lf 10330573015638421454868) (lf 11806492703664705601568) (lf 3547567) (lf 139653412798566)) (node (lf 8264866511433774596240) (lf 52232641372183) (lf 3277151) (lf 8264866511433774596240)) (node (lf 32438613270563) (lf 6913040483) (lf 13087473688) (lf 32438613270563)))) (node (node (node (lf 4630683653) (lf 1450033) (lf 1908841) (lf 10469802012)) (node (lf 46731190542357) (lf 35738222026797) (lf 16577781943) (lf 13893107776)) (node (lf 1286173) (lf 116561454579844) (lf 3359011) (lf 1286173)) (node (lf 55528894341157) (lf 15101272279) (lf 3375481) (lf 55528894341157))) (node (node (lf 1630343) (lf 1466419) (lf 1957999) (lf 136350717116456)) (node (lf 117108257235077) (lf 69823216672815) (lf 2089087) (lf 14227767375)) (node (lf 14966595743) (lf 14631420098) (lf 3473717) (lf 14966595743)) (node (lf 127004935774371) (lf 1794259) (lf 11274616839) (lf 127004935774371))) (node (node (lf 1302673) (lf 12282388627) (lf 1007699) (lf 13087703092)) (node (lf 100615985504407) (lf 140200551833775) (lf 140203706269886) (lf 15034138710)) (node (lf 88521357631641) (lf 14698602707) (lf 3227975) (lf 88521357631641)) (node (lf 10920940892388331929608) (lf 12913148743045081579550) (lf 14362402902) (lf 10920940892388331929608))) (node (node (lf 11879456905) (lf 11437512780695877238806) (lf 8121147479) (lf 117659958689846)) (node (lf 84122774184073) (lf 12953567408) (lf 3211535) (lf 84122774184073)) (node (lf 87650737709102135901454371) (lf 118211661586583) (lf 3375461) (lf 87650737709102135901454371)) (node (lf 26941055082509) (lf 1603338648727339076) (lf 15033630744) (lf 26941055082509))))) (node (node (node (node (lf 1335429) (lf 7449485359) (lf 57731273252903) (lf 92369446043676)) (node (lf 1812127763) (lf 1107989974220161190) (lf 7986798679) (lf 139650191573046)) (node (lf 972865490711134356) (lf 565315) (lf 3211543) (lf 972865490711134356)) (node (lf 12013887651) (lf 9076798002144061472918) (lf 3359079) (lf 12013887651))) (node (node (lf 11074183301) (lf 35737416605713) (lf 16712016103) (lf 100066832859176)) (node (lf 46732801187861) (lf 35738221977629) (lf 1693423836756623448) (lf 139650862661696)) (node (lf 720662262378037388) (lf 14027382921) (lf 3408169) (lf 720662262378037388)) (node (lf 98967120789636) (lf 136904298930389) (lf 3539321) (lf 98967120789636))) (node (node (lf 92918464454789) (lf 3959873587) (lf 17114718383) (lf 548908)) (node (lf 7822230220957683957892) (lf 140200686117051) (lf 69826438225983) (lf 819279)) (node (lf 14966579351) (lf 1695943) (lf 3522871) (lf 14966579351)) (node (lf 127005875298467) (lf 15101288661) (lf 12080701492) (lf 127005875298467))) (node (node (lf 1433759) (lf 1387137825643986964) (lf 13651140118577370775602) (lf 15033860148)) (node (lf 6715326495144419672198) (lf 9371806279240076607646) (lf 3252619) (lf 1835108)) (node (lf 88521223381137) (lf 1531272257522516036) (lf 3391829) (lf 88521223381137)) (node (lf 792726454291169416) (lf 140202833862815) (lf 15436144742) (lf 792726454291169416)))) (node (node (node (lf 1335443) (lf 12819243183) (lf 128108608413863) (lf 102265050841116)) (node (lf 10403111059) (lf 9076653868811560468630) (lf 16712130791) (lf 116560715481146)) (node (lf 1269787) (lf 1630403) (lf 3408153) (lf 1269787)) (node (lf 55528088969251) (lf 48934106603545) (lf 3342703) (lf 55528088969251))) (node (node (lf 73735) (lf 11879702697) (lf 15638257833) (lf 11274936360)) (node (lf 117108257235091) (lf 35738356244527) (lf 16712122600) (lf 1835075)) (node (lf 6375612447) (lf 1044953874094915720) (lf 3440941) (lf 6375612447)) (node (lf 56628003282983) (lf 16711950553) (lf 3359103) (lf 56628003282983))) (node (node (lf 10268844169) (lf 3959840787) (lf 1908913) (lf 14362001452)) (node (lf 47832447000599) (lf 140200686117039) (lf 115457138711704186097745982) (lf 17047347326)) (node (lf 35736342749213) (lf 15101206673) (lf 3350935) (lf 35736342749213)) (node (lf 8486322024707295297670) (lf 1843413) (lf 12886007872) (lf 8486322024707295297670))) (node (node (lf 1187857) (lf 99517749035156) (lf 1859795) (lf 139650057355316)) (node (lf 18143619768341) (lf 70922862583841) (lf 3449251) (lf 15435874404)) (node (lf 123705863905425) (lf 972894631594852500) (lf 3359063) (lf 123705863905425)) (node (lf 1044931881915957384) (lf 9371954918371161129118) (lf 10200907800) (lf 1044931881915957384)))) (node (node (node (lf 1089541) (lf 16040452267) (lf 9076843046387410583718) (lf 13892812828)) (node (lf 29139004465171) (lf 104466155454618) (lf 17114783959) (lf 126456320278586)) (node (lf 120409073885339) (lf 55531042086981) (lf 3244315) (lf 120409073885339)) (node (lf 55528894308389) (lf 14564384981) (lf 3424627) (lf 55528894308389))) (node (node (lf 1122439) (lf 11879653521) (lf 16712016041) (lf 15033761832)) (node (lf 99516339658901) (lf 69823350956079) (lf 8523833451) (lf 15436636262)) (node (lf 6375858207) (lf 12175328519692063703106) (lf 3375413) (lf 6375858207)) (node (lf 88859811084653856798556166) (lf 1794139) (lf 10201653272) (lf 88859811084653856798556166))) (node (node (lf 24740957921293) (lf 12148170899) (lf 974931) (lf 16643981356)) (node (lf 84023517438318590189256710) (lf 140200551866551) (lf 140204243271902) (lf 126458065109076)) (node (lf 35736342732817) (lf 6107603027) (lf 3522881) (lf 35736342732817)) (node (lf 10920688686960707141640) (lf 1826911) (lf 1695879) (lf 10920688686960707141640))) (node (node (lf 3288473609) (lf 11437260579116744491030) (lf 2023543) (lf 12214460470)) (node (lf 10330573011789929414664) (lf 96718788228421268288176160) (lf 3178761) (lf 139654620758136)) (node (lf 8265006124671624773776) (lf 103367511432038939215151174) (lf 3318163) (lf 8265006124671624773776)) (node (lf 11678343330) (lf 7181475939) (lf 13892780056) (lf 11678343330)))) (node (node (node (lf 4630814725) (lf 26941189365801) (lf 66527500755045) (lf 126454307012636)) (node (lf 46730922074117) (lf 35738222026781) (lf 16577650871) (lf 117660629778496)) (node (lf 85835946946058649289785356) (lf 1630279) (lf 3211559) (lf 85835946946058649289785356)) (node (lf 55528894275589) (lf 123709622509721) (lf 3408249) (lf 55528894275589))) (node (node (lf 1122313) (lf 3691421747) (lf 69826438291503) (lf 139649252048936)) (node (lf 117110136316053) (lf 69823216672799) (lf 70927023824991) (lf 14228774996)) (node (lf 10671579287) (lf 647239) (lf 3506485) (lf 10671579287)) (node (lf 100617059377319) (lf 1794203) (lf 11275395112) (lf 100617059377319))) (node (node (lf 1433745) (lf 12550824083) (lf 1007667) (lf 12080242740)) (node (lf 118208171548823) (lf 140200551833759) (lf 1148553160883421374) (lf 14362116182)) (node (lf 106113677910173) (lf 14430134419) (lf 3342663) (lf 106113677910173)) (node (lf 10920940892388331913224) (lf 123710025195735) (lf 1835015) (lf 10920940892388331913224))) (node (node (lf 14026940553) (lf 11437512784544503480342) (lf 8121147447) (lf 15033876534)) (node (lf 119307280507029) (lf 12953567392) (lf 3244303) (lf 119307280507029)) (node (lf 11208532131) (lf 9076798002144061571270) (lf 3391845) (lf 11208532131)) (node (lf 90671650296583557193433100) (lf 1603338648727339044) (lf 10201366552) (lf 90671650296583557193433100))))))
set_option maxRecDepth 524288 in
private def p1859764 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xbc02247ff871e20423cbc49b0f2d1f8621a87e086370eac18d479b883e1e6a3ccc30f0f311dfe12c877e8f1b091c3c641b9806606e20dac0330369035601880d4836f00cc0db4441868611021eec34107b9010e0178042864300d419040d98062036206bc03101ad137e16b84de8e3f124c38f4211869608423afc30f0ebd015601b805481d300e407440eb807203aa073c03901cd073601d81cc839700ec0e541cf8076073a3d3c7ff0da50fbe1a483ee86c30c441b043ed86920fb2192c30f0649112e1a5844a842f085c0fb4125824a1e9a268c34909a1204e1fa840a90230d5406783788a03140402d44df8932137a407c2450486065427244e389c600023a4c04703cd15362ac854c8a9316c42a4408181021d22406c3e109b513de2d884f6901716bc2ce4809893e039414445678776136a2a0c5a70b3e15642d685410ace1eb413245a9807200ec2f58499051d146e0708380858f0b1c26e44fb87b60f642b0446b80b613ec2d4851a870f0d241a283f087030e042358386900f126c19183868b1700fc08245018b1614021bac3750819158e23c8562900b0e4c2fe4803832e194a400c23f0f651ffe1c686dc8ffb0efc14b47fb88fa11fc33e47ed8fda0cf218ec30d06391fe6214844308a11cce1aa838d0e66129a3fbc35506d10ef61de83bb06fd1ef623c87bc8feb0b2c164806c8fe70d2c1a486790c621b2c26e82ab0f651fc60ce81910c711fbe23f86828fdb0c34187832a8fd70b7416f806c8fd3038408547e786960d1422847e586aa0dea3f1c45908ae14123f0c23700a207ba27cc59b09f11cce39983668fbf125422184108fbb0e141c3835d07dd1a1e37a84890d0d1f6e372848b0d0d1416132850506d11f66253859f0b5a159c05387ad0e011f5e1fa84210f5e149c1ff47d584820a6c13242a3854609923a3c28b051208643a347d388621d723e8c45d06d1032e06680cb09cd1f3e0cb87528f9b099c3d6c46506d11456067848b04f514462d1851089eb13d428a44fd89fa016a2d2c7ad095114ae2d2852a89e313c429547198e3212a22bfc21b08a115a623e835509521ccc1b445298b4614a2276c57f09da167c254845508ae10042b4836a8f97038c14547c9853e1f222b1c47f0d0d0cde2b183368f93055417a457f8ace15fc3e245938b26159a293c7430a4d0ece1d986048f8f03841c247c5880211841b543b387661bb23e1c2ab050d1f061d284b08f7f0ecc25847bd88f61bd23ddc0e105111ee6050836a8e031c0425347b783760a1a2bdc29d05e5144e2bd851282df058c0b747b581c20a2a3d9c489036209e2380c70104c91ec624e849f0dae0e3437047af884206c40ec4725847e0a9439247ad8e02098a3d5c0a104d115be2d8856e8f53096416082968f4f02341df811a87bf11e427084a6865f0f7c1ae837e8637012c18d832e8f4b0f8c3d1c44309ad08c611c823100d91e861a8806c8e0f185c309870686a70d4c1f8421181020844036479f81c20c8c1c2479d84820a6c131479b87ea0ffa3ccc42f06491e5e191876308de105a3cac07700ea0be23c9c43907f913460a183c307dd133e1aa837888a7134422984ce8f2312ec148478f88b2117c266478d890a0aec13d478b876a1e2621884b48f0f127c144478586460e22387c70f094d0b6616c82db00d91e0e1f1849709b51cfe1e8867e858b0eac39f42c385860b123c0c2d705111dfe0df82d305091df621884ac8ef710dc3ae477988fa1b723bbc3b50dd51dd61d586d285a30b3c168806c8ee707bc0bf81f08ee30b04144476f8a0a0daa3b6c47f094a1c043a9476b838607b23b4c4950ecf110c26c473f87160ec41d186d30e7e1b722c0c581094a169627885a48ecb167c25147638646126c1c2470f8e1e0bea3b0c2ad0d251d7e247849106491d761d784b48eb706ec12d828a8eb31c741334757876a1d5621b84b48ea708fc133475187ea107c200474f859a126426c474d802a1646186830f065d0b16162806c8ad316042c88568851b11b4146474b8376096c1424749841e1d1e09d806c845f08bc0364745868a0d1c198451989ea1462381c7030afd1d0e2d6857e8e830684135473f86aa0daa39ec497070514ee19184168a5f14ec2d1852e8e770c74197473984ae02b413647378dfe154a39ac3ab015e0422399c7090b3d1cc621a81ec8d571aac00a4689869a0cc22e6c6890b9a0052397c3e3092e135a396c23508a11cae24984b08a87150c2d8850c8ac3016c19b84fd0b561582394c48f084e12b2393c48d095d1c9615a87158e2a0bca391c3ad09651c861ad83848167095c059826c8a8f13d42a345af8b6216ba38fc251051116862d185a08e3b13d42a0471b86b60dfa29cc5390b2716b4287450589e614fa0b7c16f00d913de2c98466808b016c02284fb0b5213da275c05b09d614122b5c19104c513ce279856a8e331c4c2ce471789120fd40c981b107fe102c2be85878b62161a38ac2790aa21c4e2d885428e23001400781a4886710cc257470f8b42168c2aa44e78002016c27185ab09f9139600084e709c91c3629e870b8b2216022abc4f50aad1c262d685668e0f0f2419e470580020cdc272859b0ac513be277853a8e0716b42cf47018b3e1bfe2d685388a67016c11584fb0b5214ca37ec42b038607ba37dc18103ed1be61bc846504f5) (q (ReplayFast.packedGroup 6 0x1976366865c8833126c21783230831226619e801100260c44187859907c6125c1c4837f073e039a0e9c1d304f911861b5846107f91c0e22c84630e0612a2390c0e1093e0e6c3904449892a1122295c1d90a5612a23b3c887092a1d9c11882cf04211c0e38183fe8893112416784d8912f127c3dd489581ba042a449c10d02720422448c1c303de04340848139045d223e1038203081522360e1849d050d222e34985938d1a164a444c09704c905a613184630801057e0b4815e8f431a341e686b082bf057c03642118ff2221c3d0413d859a126417f82fd027a0842443c443092a135c0a484d8910b11ec21184a491071ecc0d88463081522063cd887f8e0612a243ec09d0ad112ce11f826287330e64259484d843a07ba2e6c5cd03422132273c1ad0356139a0e9c1d301ed0d7e1f1837f07020d7c073814509b501561d7834d06560cc4012805500f601f41f883bb0e7521ee07b8879812a027c2714877892610ca09ec13d09b5021604280d490eb11bc23487c6895b10c425648738fa61a4a3eec381070a1f742398149101112e625b84b88ac30d541bb44b989721582438c0bd06de0094084486f88621d7a413c197104d192623284570c9121b6247842d095d206e0b4823306051d7e248875e8bb702842ed459387921ac22c1c0a10b050de604e815506d2164c07a421386f2206c07a40c7821604240b380c6830b084c0c2419f833e099a435c25f022a0a5a434c485014e21a20c2c18503ed08be11b822e90d30a9c15a85da90cf08fc15a827a90cb009c062477184b21dc22c1c1970b06118c230876f04cd160e0cb858286670d3419942a381360a8a431c45f09952186128828a90bf092412584e290bb064c3eb40e381c60d7c3b1485b84a209ba42ac6c310a9216619186dc90170fdc41242b190161332094c2b102520bd2149c20b040e0762094c1290525088e11182b705e5215e24e83fb038e104a2e6c26b04e6095c12a85cc8f8b1d0c384831903321f1242ac5df0d5e1582060c22902b20bea058c61b0162030400a485386160c1c1b3418f87f2063a428c82d107a15823c2c49b0f090b2e18182cb05fd192613c864904f5213e1eb84cc8b871afc2e141538082054c07d45778d92004c0048576857f11f426742bd857e0af427e418f831e0ffa426c0b10b9b03042e6484b848609140ca84e510512126020815901f507760ec801903b9211e159857a908b081c26540f9806200bc07c484384a209b2420c311062611d241fc8390a0215d43fb83dc907b0c2c183836a907708740ec42af84460abc179483986ae0da241bc0a10fa920d6096812f099913261a18341099120ce18c84e28abb18c42ae482b853620aa2aec009002600442ae452183f61e42165c2cb046106e629081b89063120c37147c987fe07641f981a90825170e00485c28f730acc3e44583880216142c1871d09e6099c23287b8905f124c25745a38d3a168a415c7d5056620aa356c0090d5912b61d784ac90070644401482d806200bc07b482b8e6e0bd2414c2b7057213a2413c3f508420ffa40bc493102d166e330859a904b064c1ff4823819203da410c08b01d1207e0aa861a903b19e40098009002216aa40dc56f0a19073610c81cc903309441354817886212ba40ac4e90a620c22358c0090d611976004865c90230e3c3fb46b78c96002435b4577802215da1acc35906d1166e00980110012166a2d1c013002200242d1456b8aa61bfc2b547ff814209923f6c6010f33123c213475f874212b235dc05b0b1a110235cc381070600f41ae835f00260c42213c427095d1ade00880130ab11ad6237837e8af708942bd46b1802600442e646ad802600442ca45c38026170a324c1ad0c911aae28a85b705560f5c26d469b8dc60e74375467581ea033c36e465d802600442d646498356032a316c29f05521912309c48504f117d637384250c6d17a6317862b09cd179e09f808f01d5177635786c30bbe139a1c8c6dd072217f22edc23f0ba609942a2c6ff0a89175e121824509c9175623c87bd038e15ca2e7c5cf052d174e11f827a8ba308fc13c4415882a11a420c45cf82320cea2e1c0110b7516de24587fe802b178400a45b18b6e16c22d6c5e90b5916ae2e585aa8b47173c2d1459b8b8e166a2ddc5db0d5516662ee85988b2f179c2cb45958b7616522bbc5e50aed15ce2f585728abb16fc2ae45598b8615622a7c3470f310cf62eb833c805b00b42a7430f807a0c3a182c5d306090c961a3875e86430d1c1924309867e0c24190433d8baa0cf2009c01306790026004833c8023004419e40158d6200522d8c5f5002916b635c80148b5719d400a45a38d3600522cdc65d0029166635680148b2f1adc00a45958c2600522bbc6b5002915ce35d80148abb18b400a45598c9200522a7c5d100290cee19d8014861f0c3c00a4305860a0052188c31100290c36186801486270c4c00a40018a9e0002292c54f0a49016e2bb805a8a43166c29045098b361422298c59b0ab9138e2d584e28a5b1564296451d8ab214c2281c5a30a0513fe2d684fe877316c41dc417d8b6205f2233c59908cd140e2cb846689ff165423343b98ae60ee20bec51d02f9016e281805a89d313fc02d400189d2000239dc7e70fd9032e01880ca8e4b12143924569871a15a22c8c5910e751c5e2108716808b) (ReplayFast.packedGroup 6 0x1a603486cf08f211ac1c586c5030a0f3c45d40f18d92064c20e86cd03a219e423f81fb0d9e1b1421486cb03621e6c0c3871708d615f42c284c107161c4c296818504ee076c07885f683f7228424a86cb03f61fd43cd4201892e0d7a0fdc6790f3a1fcc123868c80d30d241a5806883f307dc366806103f21b2421283450696114410e864b03260804365847b0f361d0c2cf84a903f61b12100c6c9084a07441a3834b08921e7c36781a908f21b1429581fb879e19620fcc06103a223120c2c171070d04960cb81da80d708043674069859a1372030c631068a0d2c0fc818503ee1b3403083390aee0ba4325806903f608b4330406980d601a41a4834b0d9e228426e8201092a0b8409286ca845b06740d4847909c2061c365842b03861f9c33c821d0e4907ee21a87e703c207ec135834700d60d2c238825104aa10440e741fb83c211b413541e5847e0ad430941858c9622fc3658061067215dc0928184830f107c29741858d1a061434e88bf0d9601ac03481870cc207dc366847b083e07ec33c825104021b3c17184e1050e0a1424f84350fce08b40c581e50f361d143a1838b0ec908b60f6826f00a62082100c499114107ee20f868d0d3a0a74035806906920d2c13a8247055a0b8426e86cf0976138434c859d0b4e167c2a485570e860a4417981fb0f3507de3e986c4830f0fd40ce81870e1a0ffa0c2c345069607da092c069030a19841298299024a09b20c2c345069606140fcc69d03ef10d4396418587ea06740c383ff0b0a1c7415284b3030a19e20c3c19d068a0d2c20e841f0e5a1b3434e88b710ee1d5c3af82a50cf217dc360823f09660ad412f418586920d2c26f88770d9e1b34240841f0f3613842c04061867201ac1a2834b03e61adc2bb81f903ee06140078187030208040308631117e1b2c21a872d0d3a08b4366841f09c21b3c362872f0d820f3c1e886bf051a15a404980a704e21982116c33900d601a445b8877097a0b94362829707a2046a030c0610d9610a43cf4061832607440358061068a0d2c116869d0476089422888c306920d2c27086cf0fae137c33c422d88420fd40c98347067201a41a4834b058e1b3c240822d0d9a1e6c2be86c50e26161c1e8811b052e1ea41558679036211ac13b840d071603241b983810d8108b61a58349058e1b3c240822d0cf206c41358661104e1c5c2be84c10e261742100c2010c62064c460879f0d9622f42c287430a5a167c46287e7043a2214366822d0f5e19e2462c06b00c20d141a5823b08a122f6318882711792306318819308521b2c46088c388621b32460c6310f361d0c2cf88848403080436588bf88561e7a100c435040114be2c0879a84030d141a5872d0d3a22fc36687e710ee087433c87410cc2067415284b30a5e080245fc47b083e12942cf87430f36067445ec26b0cc122ee35f83930bed1e761a4834b058d19661c586588e1b1c343ce48b9879a004a45bc3b3116b0d2c1a484d70d9d1c560d487149167229c459806c915319a431284250cd909fe09980f484ef09fc22c8276913b18cc36a84250db114e629c80f49123120c332422d892608b2231c46308aa09e23dac4930f6906e60dc8828910708fc28a487f8576184a051c0a30bad219e38182668f8b027c3e24359812a0d620cdc19b0bad1d663ac85a6907f0c0c17f823905a11f3638487cc822f045c14b40d98a02142c06c43a78de20ad43404189914e0a1c0c4821505c506561d3872a831b06540c684e48893125420a841107f61d3c22481ca88d70fd443f882482b711ac0ad45438a8609ea40dc78f0f65202638588268feb151c2c2477d890a219a399c47d0e651ac624f86b0864b0c943be4005801600123e3c03b007a10523cfc347069610523aec341107d1be621588908c93122c37c44e78066139a185c30b0c911d26244888289f70d0427d45e98b7a17a23a3c1e90e8d1ac61d1879e8d3311fc252405588620152151c2410545196644e87448c2f127c3e342bf871a0afa2eac5d50ac5173e24f86168ae71a34358454f807a153a192c03d06490c8601e83208a8b21cc34c41498d9e00240a4453b87620cca1d9c4310a8a0ecc24685eb064a0744076853a8a8b123431f848d086e1d74376453b80aa1bb2022c075008911a615286588783022c08543b3886212d424683b2858302ec0d1826e84bf151428a41498d9e004c0088572823305241e083ee800b046412f800f000a173c4548298846708cc3a4422d858209641434051885e12740e1832300a2105c119822d101101460e1842f0a7611c423481c3085e01420afc15f10361fd2404c4710fea202403648b384b206fc1698286808f08cc02381f082bf0bf417f822d02bd0e66248839891630e9c2fe48a785160514143444b88961142074c25d01d11ede0d081a3062107a601c803b0515008e0f4802303dd096e12d87b6827f070c145408f811e04fa028c8a7050e07bc02887f4915f120415b843f09951d0612a8740915b094c14b48ab86320112454c21503ed229e01b803b03dd229616082fc91470b3c22384d891430d2c1a484d6913f17f4369838f0db922761a28347004a0caa09fc13f01d1226e12d81c705151f2e083802102150096012831c8d5b096c187407d83d201f40f6461784ba1f2a146c6170d590a161468284856311e41ef82b50561))) (q (q (ReplayFast.packedGroup 6 0x144448866e80a311dc0288347094211ec23f80e903d61ef430086830dd20f8c070839f070200f426b878304360d4a1f5c3eb09b50f1e0ce8650859b03841cd872110e20c3a09ec2cd0bb604f21cbc00900260f1a074c563085a0e5c21680e900a20e8c2fe442d81d20d1c23e80510bf60ec42c040e98b0603a42b1834708fe11dc2e8842d01c21982216c3e30e7a0d74004842c8ba3160c1a3864b0ac5160e2c080e9068e11fc33f83470ac611f442c8875050516063bc834681d301441a3847d0bf6158c1cb80e88ac70d1c23c847d0dca01443028563073e1bb22b1c34708f21604028860508fa1b942b180e108f211f437285630852038c3cb83c9001217522c0c34708f21bb22a7c1c3050914be1a887f887d70fac0364347868e103a256c16d02c201b2238c0e10ee1104e37684830db9103e1a286ea87cf0fa426b43c7802216c21d0c00909590e661cf86ea872b08bc37e4353882205bc1a94387838e105a1a3c3470ba20e1a0bbc05f02ed0e1e297805108ee1f042fe4385809e01b21c1c6870902121434143498fb61214241867c862b01243e581090102009c0f340e980a217f2072c7e100d9026e070839906b61c84438840f04021ed2047c5810902120c370407f8c0a12043004051874211dc03f808f070e11ec23f8051013607ac34183e301c9026e23b80ed013601fc047838700a21e9423b80e90ff501461a4809b011e0e1c2b187bd08fa1b942f5805081d3070c16680e5050a0a1c1f380e881cb0b3426d408f811e0c541c3847b01ca11c436b40e5862a0e1c23d847f0d0601fc1a483a10b0607ac1f1809b08ee0e541ad83850706039421a834d045e0f1c39d438787420d1403f435f8836153c209431580fe11dc2fb835f0f4a0c5404d435f80fe0e8423b835f0742023c37183870db202841c787e28bef0d241d086f7011e0e1c36d847181420e4c3f14387879e01fa047c07f011e11c41c3847b0fdd11c61a483a1011e160c0f5807f08e211ec351829b0d2e0b5c3c145838f7a1bda243c3d10c190e1e1d086a5054e0f44310408f80fe026c1d0834901da11dc1c384710f4a023a238c4710d49023e23e808f0d3d11c6152865686970f3432e41eb83d611ec23e86e083d71b8c24386f2804711c40e184170046080203fc58308f61ba423f867f013617dc18a842b08861f1c13084770386215c26c84d7046e0fa4228807f0012069c0f543158856110c3e387fb0ed2221c16e822f0421023e23e847b08ee1fec37081c305361a4416b8259052e023c147420184ba1ab204dc3a106920d2c100863d0c7e11f423f86350c4e0b343c1809a8403026c1a583150cb2080222cc39d07e108061d080ed08b21b8c3c182cd0d0a12241ce86f30646080222cc3a1090e122c37984590d090c5618a809a8cb311fc32c8783059a19861e4881c8cb311f423b87fb059a18c640686138012004400985988b2f0044004801300291166166876888af004400980090b2d0e5e221872e86970e5c22b809b06960e4c3094457872e026c1a5845708b1187e12c878088b311f434f83e308f61a8c23b87a288af0d2c04d83970c96026c1a583e30c6202841cb847b08ae116423b84d708860f4428282a70c3d192e23e847b08ee1fec37084290886215c26b83e1002200242cc4631872e026c1a5861388f611dc309847d079e1b42309c3e309ae0f3c22186d6872f0e8404d83458792197204dc34b0136160c36980a108fe19fc23d86e90c6e11f422c86e70bea21640cb82670a7a110c214876909e21f1c20a82dd042206a441d428388521f7a04dc6370b0611ec374858308fe0d2c309839706b61164191876305061b9c0cb83d30c36026c133853d0e160d12141c41d084a1a043b4844305061052309c7790b070e84375434b869218fc2fb831586920f3c36d834907421bdc1c9847d0dca0e743de832306960c5437884250b0517de1a486ec870b00e401e838489b3104426d84d907d6111c036413d827a1d3a2edc03900760a121d0c47709620e842e8c477084d161636983d10c31160637a84870dc9157e37484890cfd0e861d083af0a5f1ba424386dc8a4f1fc4401862280c3018445c44df80c222ca028c06100a11306030883e895b018444c415f80c2057a108c061042111a603087dc88ab018437c444980c21d9a117c061045d0b2e03082ca80130184004401180c20042216c0610d71004e030801281030184040441180c21faa16cc06105b10b4603082d0881b01843a3423180c208c20b7c06102dd0b0e03082c280db0184036438788d21a9a1b9c3d10e0d0d7e1ce835e86930d242408373068e1ba21b9c7290742120c1d786dc86930d2423c84830dc6120437986eb08ee0d7e191832f0cb90d2e214834d06550d2623c84830d350d1e23b84ac868b11541ff430b85660c2a19cc25905150c2e14d82f4858f10b42478722857b0ab4179425f893e09643dd40018002157a12ac0cf0bb5028e0518268847702dc42141db8a4e076a116c4f9008507ee05d827283f3203c3d541f7808613e427441878d6a106a0c2c1b104ed03c627182bd061501ae123887e80d32064432884280c307e40fb80610d9201a434e864b03261b34364822501e210a436587d7030e19e4270806a81e311dc23c88b480d31b240fc841d03ee1b3403083390d6e03c403484290d95) (ReplayFast.packedGroup 6 0x52c415869304be0aac04082f50aa6155437f85a104d212940c5841d03e1018e37586a10bc2001c03883df0b4e1c7403186d3015e0c84039c0bd01b6037403940bd80a6042439a8093017a00543ea80e4815f127c070804b06b61d6c05782cc80c713840b340178dd6001c0388063002e0f4c3d3401787a601c400380630dba1ba437586670d421b4c1aa828507b6022437386a107be169c38e841f002e024c1e38268802f1a842708053038e037409783df0b4e155c086801702960c2c349428587be16742b784e1099e032402981c78212042c049851d029620ac072c0e50d25018e24f806283230fec0e340ab8386127407080c70b9e153c3ad8315061d018e02580ab00c501ce0298435045e0c6c03940b5845e07ba039c7730e99019619c80730509018e070804b018e1d6c05a830e807700e401d806300ca176c19c82e2825f036c0558108800f001c24980710961031e0708468800f01c406386e90c6e1a84375812f000e02fc42141298aaa16842708190800f0b4c27087a707be169c2ab800702521a4a097c6eb0d42138409781918bea1292097c6670d421bac27086370bbe1abc36180ed0b4e155c38e852d025e194435086eb0c6e177c36185f503210b4e128849d01c204442348387058b02b4157c0bb061d073612880e102220e1c169400784a21274241826b001e001c1fd8181039a11d414c83c506c108062ab871d025d073624e80e108d20e1c18741c58b4e12920ddc71d0aae1af42ec86a9025d046608c8296818f18dc35086eb09c2031c34988850b4e155c094c8470ca1031e03886a10dd604a40498637084606ec33380bf0da615a420280c70db904a631b85df0d5e1b0c07681c50d2604a4421866682531384442859d0b4e15242ab871d025e04a20e2c63704b206ec13686668377138421185df0d5e1b0c07688850b4e155c38e852d055e04be1538177025e091444441778446063417a81f305f5012e24f80e108d20444025810882bb089432240c784b2127c07081e9039a0ce4144800f000e07140bf82d500da00dc13580c68097012c1004111893e0384084810700f61032080c2a90a1103fe0ef814b0b15025e281854a80e31bb4038887701fd01ce09d817705c501c603980ff00a601c405680bb010a00540dd873080e301c435080730dd61384374838b10b6062c373841f0946167c3a1879a810b06840d1801480e71a8437584e10bbe1abc36180710dd203fc1c58667094e16742d3859f0ade16bc2ab871d0a321c240ae80c901c2036c06e81010dba0eac3698355057e0f641ed80850c360a9c05380970faa1c0413482c508be090c00f88af09ca177428b818d02220bec039811e810b1a84270838b094e169c2ab859d0b5e177c36180ed023a102c34984bb05660a6c18588af0109102e0f386a10716022400b41e7883e1b9a00bc259023a1a8427084a70b4e155c2ce85e10bbe1b0c13a80ed002e00540dd8651036a0aac205822f03cd102e0c08294836b0bd417980790442056a00bc11d0b0e177c35781d1002e147c15b84c7098a1b9c1fa84f70816090c12281b48a3f177c36182f505e601e40ad86e707ea223a0aec6eb09c20e2c253859f0e120e8c36e815d01260eac3fb86d28a3b02d428e40e58efe17840dd874b05aa03920aec6eb09c20e2c25385a70aae17841d580530da6040c0a5830b0d261dfc0ae861b02cf0a9c3ec415d82ce05720dac4e30a3e06d228ec0ab002912ae0d081a30b7507fe0d081a30b3105760ae806c82cf01340b3810281ff1bb435083b50c6e01c437481ff07161bac27084230956169c2ab82510476210c30d80ad017603fc00a86510552089417982ab050a05fc13541ff83fe1dda1c2c3cd0b2d073612c8339039a0a220ffc6a100e20e2c33386ed0d861abc2ef863709c20f7c2d385570e3a0e1430d82a7012e04bc11181fe870b0e2c376866707be169c29685570c6e1ba421185df0d8603b408e82af8ca2064627082a5044a0d7c0c8850904460ae40ef807580ea056a094c4bb04820a6c18582af0252056c159807905e500de01b838486bf0a9411282f2838f086c1af407180e2071c4214509844a0bea241c25103d2210c216c0ad01762102147c0c9057d01c603886a081ab10b42134071851e1bb427086670716129c2d3871d0aae01c406a8426885b0a9c1528608884f070c24e8053085e1dac0f7818b043a098c179823d0f8501c6350828f00e21dd20ffc18d0e1e0bd40f9c229105106360a7815709d104be0c680a2812f091404b8700810b0bcc03c815a80e31bb4270838b0cce035403887d90c3501c6270838b0cce129c2d385570c6e088c2ce856f0bbe1b0c202827501da0e8c36e80710e1e0bd411482b910520cfc28480850fc901c608e84e10716129c2d38557044614742ef86af0d861014076812f02b608a403882f305560acc3498259052a19440f9819103fd04be27084a70b4e155c111871d0b3a16bc15c812f106a114c3c784b70e02098c2208099031a162206ac66701130a943284085810a03540448700867f0cfc40a40a38146098a1c4c30f07110e1e24e889a85a702b405d85ac838f127405680bb01fe00540e38860851f1bac24e8426839312740e482d3051d0e0615382688313070c12883fb034206221a9c3fb070d0d1e36d84830da107ae41886f681d3)) (q (ReplayFast.packedGroup 6 0x5e406680cb0eba006c158845d06d501661298271010a068c08a886b0532085402c41298cfe0ad4375880507be167c38485a70a5a155c2ce85af09c2177c3618637044a211c17c869302b2054405e812f012604a2079c6eb009220141ef859f0e861c242d3852d09ea155c2ce84e1026a18dc0798225108e0aac15c82b70d26050442485df0dd61d74456810f026a18dc35786c30dce17d440584ed062e12e442883570771050631b809f012a1b9c2fa81df0082063c2ee413584a21d04058826c81e71bac024880507be167c38485a70a5a155c2ce85af09c2177c3618637044a0be40ac8151025e04d407981298fa2132c2fa8128826b18dc37585f503bd04be2668453096e04bc07987d0825f075c0ef820b08461aea094c1df052603cc3ae41199086023408c41278e7e183208cc493103200ec0138181108104362e6826c820b211429941038172199a07fc0490bf902e635086d3009202e432885fd0dce0224050819d04d214fc27984310ebe204436e40eb8ffe066c3d540d58ffa0f5205fc6ff0f9902e6375804909c217f436980a1100a129c044854080931bb406d804b01721d54350803900961bac06a86670cfe0ad405f8693048e10d427080eb0c360a7c024874101a503ae05b873901cb021413940d58dd600e433f823f0da61a8427080b90dce035430d80a710d20a9c380826501921e9c29b86ff0e26167c0f286990352107420f87970dd1035635080390cfe0ad42ef86c301da047432882a5033a12cc29b84ef0e2615542e982f5025606d205cc3b5017101260d1804903e207b410e871481a71ce400a40b987161b4c35080390cfe012c37584e1094e16742d3859f0e2616bc2ab870901a60d5405c866701aa024c1b440d580a60ad405e86930976091c035878d099613fc0d480c90812040c374814b085e213417c40b98d4213841c580390cfe129c2ce8713056a177c36180ed047e174c0f280890171034e1d186dc817f094c3a087390582005205cc4a70b4e155c17982f50e02080c03c812b014e056a057c0a906321dbc054819e81231d0439c85bb095607ea039c3430682114a038c2530e8209b416080ad0b55018e15482f4809702fc3c486510d421bac270804b0c6e00e433f82b507a6186c09480c68097012c05f8788809703b436186af0bbe00e433f86370d421bac369804b0dd202fc03180710cce1b9c2fa80910f4e02fc01c867f0c6e1a8437586dd0ca21384252859f0e86169c29685570b3a15bc38982b50bbe1abc11281931016031c17c80730102077c30d814b035a00fc3ca80b7020a13ec05c40918d421bac27084a50b3a16bc38982b501a501c603180ed0d861abc2ef80390cfe18dc35086eb0da6012c37484e1017e1b9c2fa8197094a1db42ce85a7012602a438985570efa01c406487630db9018e01c867f0c6e1a8437584e1056a02bc3338063016e186c2fa80d50949018e07686c30d5e177c01c867f0c6e1a84375804b0dd2138405f86e70bea12942ce85a70aae14b4031865108e619fc15a884701ca1a4c04880eb0bce051414b4063856a018c32880e5844a064c07f82f880c716bc38980c906fa0392025c4e1056a108c442859d0b4e018c296804a815f1bac35084e10c6e00e433f82b5047e02bc32840d7892212c2069c7630646034a007c10d001e035a086c25301ae09ac0c1818108ea0a5414c835d0282046a083c1b1102502ae0d8806a80bb080c103886304f1016617280ab00ba0164093406583320192069c0c901c901c611f82b50efa0324069810700e2052c11482f881cb126c13b827b0352117c3c784cb07ae10f40c340dd900e1d8c26884730231036e1e58596817f0ed405f40d784a610b413640bf8d4218dc01c867f056a02fc30d838b0dd6138425380d58b4e155c32880c7844a0aa41794033806200cc13b40bf87560ed435086eb09c20e2c01c867f0c6e1b4c25385a70a5a1c742ab859d0e260ad435786c3017e199c11f85d307461b7406985f50dce065c3e780a900e208a43ca81de817f02dc13682530d2615ec32840bd84a609b205cc0c90c9100060008308815f0a942b5835e815704ec1724081862e1cca039c4e1094e167438982b50e0609e2031c5870e2606c42118063030a118c1ba404b8b0e1c4c15a81b10f66018c0c287490492092c09a843f01ae141c285804b09c501c613c827b01a2139a032c3190801018e38985af1035013615a82b30ce1012e280822903b900e600386ec802f094402980630071001e0038053002e0944003807100c600e4025849d038600ec4538394807302fc084826f058200e40d087b7061a0dba025c071000e005c128804b093e0c8416084350b21012e0388007002e018c01d804b0642094421a804d0b22068c0f8404b81c2012c063875b055d018e05680db02110136117823701ba103444a4017800e1d5c00380710d4217843758667002e12740e180ab009a01cc1ef87a70102018c03240818bc202e422a40738bc202ac02686a109c2169c2ab871d00e60352032c065021501ce2f081c700c703741ca404d838612742f08049009a018c06d80dd002a01b40c8825a80c712741c3828b04ba005200bc6e90dd6199c35084e10bc2001c03880170c36018c04080af06421b9c20f84a50b4e1c740394081854e13842f086d30f4e029c07080530216) (ReplayFast.packedGroup 6 0x23e15b82b90aae14b4100808f05f502de1d8805301b21dac06f8320802f0ec4029825f111a03fa003c017000e19b402884bd05d2180c1a2804881370adc0dc407f845a063201cc7370965005e0038017007201fc1748051097a062203fc2e9097a062425e8481090a03a4335809b0cb500e600b807f00a20ba425e803880ff001c03f8662802f001c2f885fd00a206441e785f8800f098403f84bd05d2001c00b80b70db21a142428188816f005c00384bd05d202dc06b87d3009212141c182c70c4d035e00b80b7075a001c25e82e903a21f4c02580d7069102de130807f002e001c25e82e90cf6121401cc7d30091005e003826100fe17e430180170bda22c43aa40178fda17cc2ff81790bdd001e130807f097a0ba40ac80b700721b6431e801707360ea40f58006807302dc0ac826100fe0ba40ca8493097a18cc43687bf0dae120401c415984c201fc25e82e903a202dc0ac86d903421bcc0f281cd03d606220f2c4bd07360ea40f5804a834312f4174848103130f3c0244159816e0744130807f097a0ba424981590f7e012c0c48195875a1caa0c4c6d7068e0e941694159897a0ba42408159009102de130807f0bf2180c0ca85fc80fb127405b80ad0176181c2ca842b038606240d0807d03c9008608483b1086a00840f841418c6a014c07f408f805e077a043c8850b3e1d0c21183f500ca169c29685570326089408081df02ae010a03fc4bd010e1204242807f0cda180c0f586f30d0a0e640e6407f810e12f43cc847700fe1f0404741238246154406582f505e6053c11084eb00b615e42c78523012e16d42a3854d0281025e26584cd08820cd421d843907ba1e441aa80968247091c38985490b5e01ac3c884cb041610ec0a084410a4a163a043c191068a006a018c131010e00c2075c45f0991015e153809d02aa03ac414805702450436159804d0c1e0944086413f893a04fa101c543033107fe0048013108104ae095883508be09ea0a0c2470976050403541fb84a60b0439c87410ab101c6038865a83c70384403412983c604a20f8c05303e107b623d81ec83cb09640f241078912041a0fcc49f08e1007e183801e8253070c09441f1802e16420f6c42108d5062624e818883d3126426c41e583d2137a0f0c49f08d1077602885a483af014438041078842041a011c46d0045026e1d2809a8393122c12a4035806a0cfa0e3c0510ba507061e780da837f09640e441bd892e0f9a0dbc4990c3d025624e835280c7018c04a41b587a218220d9c099048a099208dc23b0235060615380a70e3a09942328829030218ac00f836c8303029c100830706d9046e12c88ad10860a5439c85db012a02ec0c0833b0236019c37d41a382ae0bea00fc0a3003e09920cfc85f04f506660aa809d01e901d61c984a6805f00bc03a41918fa6006a0c3c09503fe0f2400840f382a203ca0c1c23f0ffd0156076805482ff094c1e883c90022002400981a5018a09c20bdc2ab009a22b41df881c82f3089442e416f879215da0b3c3c9072d056e1e8860a804b0094198415989261efa02ac3af064a0152097c557025d0506148817b036d04d60fc87fe803f007c2eb412f8e3a03043ff884b0f5504a60df81e1089504261d8805301b204240708320811b014c1d8842b03e207b4117889301760232031c73900c5046602983b1086a036429d832101be042e0d1831c81bf10d402983b103da07c4106822f02de037c08541158e120d541b3410384a20e7c24f80e1022204543ad82c481970aa40ab8102801f08ec1d88251093e038401d828910c2003c10c816f05c6042c1f280cb064e0fc208ac251073e127c07081110c2e00ec3ad80bb015a0c42081c22705ed03fe19080d9886a1a22065c39f0a3502e62bf806c811b172c0e081bd02de0f042d5408b87ea1084412402986aa0e341b44021804200a419940638c4606840d185588037036431b84bd05d20d8c05c8667009217f4328801b011a062c04586eb100a1384253859d0b4e15242ab8063023a032c09a86930cfe0a7412385210579032e17484bd06c602e433380ff0119018e30d881f00c5022e065826a803712f417483630172199c15582b3056a1a4c33f82530116006c07fc18b012903ce0ac84fc81b3036432881930dcd036625e82e906c60232045c81909261c7c4218287004e022c0bf8014812b094c135403180620362046c04901fe040c00d8059012a02740aa808d10ee19fc32882a901e621b437484330eaa12441c586dd0dce0d5406783f501ea084c286850f0a22144c25f83db0e261c242aa846704ee0dac178824b049206cc18c82270bb903ce154815510ee19fc17a85550a2210cc3aa8491071619d2065c46d0865025615582b5056619fc4398251115a046414a408d8c6e02740aa88170cfe1944154822505e21554288886f113e19d202cc3850c35006e37580ff009220141ef85a70aae1384081801b02aa1ee434982530ca20aa408082f50c6e0aac45680bd04d60234042401b8dd603fc024880507be167c384859d0b5e1c4c27085df02061944079867f056a04a400d815902a201643e884cb099a1d7410587ad04f1016604f809501de09ec13b845f0492132c10585dc803719fc15a861b07be167c38485a709ea155c27085df0d5e1b0c17c82f50442089c14e869300b2024c05880fb01ea)))) (q (q (ReplayFast.packedGroup 6 0x1c27084790726129c2d385190aae055404e82f5055622b40878120803f001c23c801b003e0aa404a401f800e11e400d8707000e11e41e8801a802f029c00f8188801f003c00b802b0c31005e00785f9002e05e4017863300720a9c154862d03f6198a01cc64d0daa18cc00386a90bb21af423c84e1097a0ba401e8663033a010c2d384a5094e107420f86d700a600ec03180390cf500ee1c587b1007603a41ca40438aae1c7417982f5014608840c6403d812218ca017c007001e1b5400b847909c2109425285a70aae031c326402b87a205e2007c00f02de05e2013c3d10c0d003e007837302f1003e00b800f004e059c01582a7055218b431181fb0c8100ae0158017001e009c0b3800708f205e4270802f007a1294253841d083e0e2c1c68043069a014c19886550646193a021c63b00b618d201ec59d0b4e1c4c2d78557008500be0158017001e009c0b3800708f205e4270802f00e20ec41a6843500a60cc401e80630aa6155437f85a1094e0e3402e819d0041017633583230cc900f621a834d0762014c198803d000e11e42708119064601742a885550e2616bc2d0803300e6129c03e838d030e1a42031c34d0762018a03ec00708f2138425d8247024501c6003847909c2107c25285a70aae0176179821d07620d3421a805c805f001c23c84e10c5e16f431583b1069a00bc20e841f0c76016c31a838d094e169c2ab806385e6087402ec3c90e75016e1d8849b06460cbc2ae402f800e11e427084a50b3a169c2cf85af0aae1d0c17982f5019608840a5814f07e200bc4274043800e1384039803308f20bcc17a8157029e0174299402f88b612e418b83fc8057005c007802702ce05e43138487000e11e427080d70cb601c433884bb005e132c2d985a1094e00ac1c5838d01b21a0a017c0d70cb6172c003802f083a107c3418053011a042c29d402f81ae01c433884bb0c860aa432d86730b9219dc003847909c212942ce85a70b3e16bc2ab874301960bcc17a8207029e140402d84fd0aea16340158441012e1e4c127824d106500ae2e584050231009e00384e108f21094252859d0b5e05e438985a70aae14b40138487012a001c2708073084a11e40c9822503b20be40ef81ad025600ba013c179000e138423c8425094a169c2ab80b4801f05e4007808105d212f400384e108f205e40b3800f002e00ac31c80270b4e1c742ab859d0b5e1b1c35985e3008619a405382a70042099417982f508be055c0a784cb040e06340cd853280870ba425e800709c211e40bc8167001e005c0158639004e169c2ab85e500c60bcc10e811904a2210c09f80fd0df9009e2f284a5094e10741c5838d0dbe127c07081030086037c3ad8109004e069a015c00708f2138403e85a7005602061e8861c80fb179425284a7110a10741c5838d0dde010c36f402b800e13842ab80c70ca5003e0b3800708f2005c0bc84e1097a0ba4047859d0b4e16bc2ab871d001e00ac03e809b012a001c23c84e105e60bd403c81b3033a08841348263012602a422f8243106a17a4213810880fb00840ce80948057001c270835f012900860538380801f038c007815b097a0ba411d8607020600ac1908020805701f4421400f81c6169c2ab859d0b5e003c31285c7076210d402980b701d214ec07f802b034d003e00384e100e611e425e82e900c60bcc17a821d0296055c0a7809507620d3411083c907e21cec1eb8435085213342de862b001e050404084b880c70aa4031862c81c7038c0ad823b0e0d038e2d38557000e138405ac0c7012b0f2435b408f894a129c20e841f084a0e2c1c687b1011e16fc31d80430c69023e20e803b069a014c05b80e9025202d2021c49f0d62038c191847306ba02540048840802f010c2c2800700860aac15a867b0bf20acc347811b0cc609640bc847909c2056400b84a50c6606ec2d34043856a05e425e80430be60e9c047865b090e035e003847909c2029c1d880d70b4e1294253841f084a0e34341862701b319f4029832301b1035e153871d04d20674321408f856a05ea021c2b30086222a043c3d10c1d010e0bc82ab0566059c0c8800708f2138412c80430bc61acc363866907a218741d8834d002e18e410085a7094a129c442841d071a1bbc04386de808709640bc82ab0566059c0c880070086056c00b852707a2181c212809b000e11e427084a50b3a169c2cf85af0e3a1d0c134826302d202a422f830709920f4430385b9011e175c0f940438762096400384790556138402180a7054e0d3400b852704d21bfc2cf84a5094e107420f8425071a18ec31a808782c6078a021c25905560acc0c880070942197c2e280170c4a22a432082a9000e138423c84a50b4e155c0bb84f901ae14b40438193044a0c6402181de81370a940da4087800e138423c84a50b4e155c06b817709f2001c2708479094a167c3a185a70a5a0ad40c98225010e10040ec83f90135064608d859282cf059c0bc418986d611940eb4179800e11e425e82e90092006c2fc4163876203841f28323037e00dc198408f800e11e4270808e82b3096425080171139023e04781c480ab0d2c3104007881e001c0b181c100a9001e0e0886f000e05620b1c4370ebd015602a8159897a056202ac77b000f015400341598826064436940ff886a08bc3b940e982c6225206bc2290345) (q (ReplayFast.packedGroup 6 0x3d400f820903a60064022403380a2090425d84f680630c0c17e816d058500be06783550b3a15bc1bd85b70b4e13d4389827d0a2a06ac0d881ad026e00d4184804110f6156a013c38b004e126c1ad83230ec61c6c0a383bb07dd00ae120819d0542098a000c38d06aa00041ec83370e0a14c4068830906f500061c68355057e0ddc0688000804f0e443754007804e015c0158006804f001c1e486b705520dca00bc219039d001e00b80070051005e0198055004e00c401780170aa6155437f87430a2214a42f081990192013424c80430ed2110c16e82d70d2620dc3338251027e18dc1088429043a194437385f503261f22026c027005e015400b85550a220664030867f0886033c36e8039837a165a00bc055004e00bc0188155002e0bc410e85e10072010c3b482dd042100e602a8027023a0d8c01c84950886013426b4043808615542d086e908f6016a021c055013a055400b82f10d861ba423d86510dce07b4110841f0952169c2cf84f50a321c243a1819901f61e6c23081fd008604c408f4061804e00c401780390aaa16842af86e900b7079c254403980aa009c018802f02aa005c178855f0dd200e433f404d87760f5201cc6c3013a055432886e703da088420f84a90b4e167c27a87090e86066407d8461019a010a018c6eb004f01540138039068a0e4c04e83c90932184c018835504a2018c2cd403b87920cf201cc49907c61e0c1e480310022004c004847305020e22013c40f00721fec3308393004e0f24232803b0c25009e1c98055002e080c067802680730ba43c183e3092e135c10d805b009a00e202dc78306e20b6c1e483a080af0f441c2405586e60162026c13b05c100ee067803a80730d341f18458806710c4393402f87261baa014c0290dd9005e00380170dda005c00380298792052200bc02f071e0d54003801707660aac250802901420134175803300ae096401c4033800e00a400b802f009a0bac0198155024d0136014802f071e001c00b83b30556136c1eb8355014201442508213019201540db85450536013202ac02f005202841aa8051071e001c00b83b30556136c1eb8213019e016c33f402f802e001c1d982ab005e21bc36e402f8f0618c200bc02901420144017838f002e0bac17780550a82129a02ac01702aa015200bc029014200bc1c78051002e0bb41528657094e167c3848810802f00bc01482ab002e0184050835500a20e3c24c84db07ae084c0648289071e0d540508063847a1412030c6610cfd017638181dc80b7203440e40578a8a01361208504805f00bc01ec0270db900ce0c185370ade1c4c11f83b30d5500ae30d82a90ca100a601580330cce00ac01980290cb61264155880d0b3500a60158033019e00f4246866d0cce0e3c1e8860b013a06642878709005100f601580330556199c067838f09b60f5c2db857109ea06640ad40398ace00c2019c03904a20aac019403986e20aac01e803908da19fc156804d06c60354349404d8f420f344568295022601841f6821709b900e615584db00721d8433f403d8cc2033c1c7835500770de41b9403984a622b41e18031867a00c2019c0070b521264019402b80560ab4155802f0cfa126431886dc805f0aac01740338ace00c600881fe805f1e0c017402b855600ac332869104a61ff4309402b855600ac155802f892e136c1f4859680571e0c013c3c90c25007e096827e802f02840c1838f019e14e2003c00709c211e41c984a70b4e1c7400d802b003e00e400b801f8056009c00384e108f20e4c25385a709ea16743898031021a007c019882d0b92024c421401f803e001c27084790726129c2d385570056009c018810d05e616742d781d105ea01e40a8803b044201cc2cf87090a921c4c079802f01de214c04f809310f2067c01e88430ce100f612681f50f2100ee03986450b8212ec08240318056009c0e8801f000e138423c8393094e167c2d384f50aae055404e87b903320bd417d80fb0d16032415582b9056e013412887870d2a1a440218114805700c4015801f000e138423c8393094e169c38e801b036a056c3d5819d010100c60158017804e074400f800709c211e41c984a70b3e1c242d3851909ea155c0aa809d0332005c17a82fb01f60ad415b8077007600f432f80290061010e03b88aa807b001c27084790726129c2cf8709013a20f42d384f502aa03e400f855705ea146438e859d0b5e1ffc0758056807702740904017803e001c27084790726129c2cf87090b4e13d438e855702aa027417a82fb01f203ec15c82b700ee08ac2998535002e197a015c00708f2006c0158372805f11e43e8875d0999009e00f800709c211e41c984a70b4e155c00d802f004d00e60ad8837010d009e01c8027000e13840438847036900e600384e102aa1ee417d815d0c5100be0038479003600e4013802f003e001c27084790726129c2d3871d0aae16742d780c1044600ec03982f305ea08940a886410b82191c09a84e88077001c23c801b09c20e4c25385a7003e00bc01c83d10c2a18442dc812f0c1500e6017801f000e138423c8393094e167c38485a709ea155c0aa809d05ea0bec07c80fb00ee00e4312862f030100e600384e108f20e4c25385a709ea02740aa80fb003e155c17d871d044a07543d58640805f001c23c801b06c603b40bf402b803e) (ReplayFast.packedGroup 6 0x169c2cf85570a5a1d0c0ef8499084a136c26b800d055603dc1fa81af05e201bc032807e80470e8c088402188fa0e34254852b0b3a06a42b7828f10c1001e00381c10da5002e00186670476002a00dc0050c6e109417486ed09c211e402584a5003617f42d386d30aae0f4c30d881f02010066174847f070a186c15480210dda012400d85fd0da6207c00c4021870a001431b8193044a1f5c06d801f812a0f541dd801d801a135a002c0050006199c3a08739003a039200cc47f094212f427082b505ea15542d083df094a107c013400b8bfa001c1e986d2800b000c3338741000a1a842fe80070da6000c0058666800b000c3338741003202c408e801d046a0c0c17e8055027601b403d8083003e001409e803501a90016036823505fa0084046872d0b2e003400282e6804301f43f0401f8006199c3a08019003a02c408e800b00d203140428047046601f4046401d8006199c05d80d28033000c333826d04e6095c042400b8166005404280428007070400c86eb00061a840058637003e008c01087a70da6014400d86ed0ca21b9c00e819d0d26017420f80bf017203d408180d680431b4c028801b0dda001c2fe802104ca14f438586510b2e1b9c0de819d0f360032011c00301121a82010c23f048219fc34982d704bd007e02c86d2803b1b4c028801b0dda067401585370a7a15bc385879b011a025400680bf0172135c08183d7018208640398597037a0c7c05a87a70ac1002e369805900f21b4c02880030d42006c37680190dd6002c2d3871d0ea6099c3ea80210cfe08f4349861b05ae045c2cb400b8da60144350801b0dda001c2fe800b09521e9c00e87530faa008433f869300b6186a00ec0510d42006c376800b09520e341c580070bbe1b0c29b853d0e261b9c00e81090cfe033405f80b5003d007638585fd06a2013c00e879b0101007640480b50661002e0e885f48007000c00c86eb003a18dc36983930142014403c80670da617d406f400380321bac00e86d3072602840288235006619fc001861b114a1a4c151853f0dfe144c2cf80df083a079c04b80870046002c145803f104500ce11a80a101da014413a823f00661bb401c807501be165c3738651083e06743a985370e2615bc2d780610d26001403880770dba145426185b680ef0d741dd80ca80e3039c0a281390601018602884bb05760a84035878d039206a406486dd01860d7421e80e9019500e62d3871d007100ce11f80a100a200cc01cc753078e1b9a019c6ff0066167c36e80df03ce003401c4033819e0e4c29b86ff0e2615bc2cf86ab04fa1f9406f8407012900762fe801d006618da01dc0ff05fa0b240854033846a0c0c17e810b0432014c038401d8bfa1b4c00c86eb00a2177c36181d100f2007401986dd0f4e0d5437385f5095202dc2ce85a70e2614b401d813d0cfd00ee11f80af00ed00ce24b88a30216125c451806104720c0a00ec38500a207442fe85f5003a12a43d386d3071a0e2c03c86e70dda177c361861b014e026429b853d0e1600ec34980a30cfe03840f080b50ea20fd41b28032814714dc389806b0f1a03340d480c90102028a01dc5fd00f201440e885f5003a12a43d386d30c36029c04c853d0e1614dc389838d07161b9c2ef86c303f219fc11f80cd010202d406e8091019209f41ff81a907e600ea066c53d0e1613c429b87130ea20c6403b401d83a217f42fa86e700f21b4c2d3871d003a1e9c04c8059814e016204cc75304ce19fc12081f90d2500762cf87430b4e1c7403c85df0d5e1b0c0c7840307fe219c2cb801d062e0fdc04c83b70e0901e60cb86e6803f08fc24b838b00a20aac13c81c70352032400f80cd08de135403c401983821b4c3c585fd01421b0c43786dd113e205c33f8019102101de0d8823f00a209f440081330f5e0494102807703ed000e001815e802f000c00b406180060182018c0030061042e00184ac81ab000c06a4109800607a2082c0030981030600180c0816f000c05b4103800608ba07fc003059503f6001830c81f7000c18940f980060c4207bc003082103d600182d881e7000c11840f180060b0a036c00300d9037e1c984a8801f037c0e0800e81df16c406fc00701bd03ae0468087012e00ea074c3d709a5038e2d8839301bf00541e785ba80bf111c16784dc802f101400b4035880a017a013c0270069037606e803481b30e1c01a4023804600d206bc52f006903561ca803481a30a0c01a40cd900e00d2065c7850069031e43680348187106401a40c1842200d205fc769006902e64438034816f112401a40b590b200d2054c7df0069028e3cb8034813f0c8c01a409b888a00d204bc1c30069025624a80348123126c01a408f891e00d2046c42f0069021e24e8034810310a401a407d880a073a03cc41b006901ce20a80348077105c01a400d888600d2005c6fd0069000e0068003001600ec00a4071886a07ba033c0bf0b3d018e1d187e8802f10d411a82fd0606018c3b9801703dd018e09d807b065202e2030c49705a20faa02fc35100be10d4225405b85ae096424c829709b6045c12f814307d9015602f806702e90136066814d01e901063e281df03b201040d580f0808b0fe40d581f502f9010e0618272806b1ba41e48456803f1d8c3744019819e028411f80510aca15b4389871d09ea220c13e826701ee))) (q (q (ReplayFast.packedGroup 5 0x103a00ac015006200e400c81ed000a004c0048011008a1574187800a80630704002802700260024008838d0062125c2cc401d88f6220200ac01d002a004c004801101f60c3c068403181f20c3c1c5838d00821662011c23500460c0a006c00d006208e4078400d85fe0034018404580260112023c0050b450116008800901dd008e00b80810045010e0028396807300142bb403780ae0a3201ac017010200d2015c02105fd007e2118038803707040134019800a1ada005c43500a6006c0154001803e005c005801900be00dc000404180160dfa015c0170661000e21880030969003e002800e804f00142e14025802e020400f809f004a00d2011c027004600aa00ec095003900ee050875901bd00e623c87190155003e2d18011002600240074037804601b200cc019004e000201ac09f003e0caa019c41f0aed00ae03680f301361142000c3f10001009e0b9800080470594000402182e2000200fc39d0001006e1d8800080330d3c0004017869a000200ac3e10001002e1f18000800f05ac000400587920002001c3af0003000437580030f1617f2001c003000e1a82001c00300021e2c3754003800600043c486ea8007000437585fd0382000c31b886f0dba1b4c3738431070a186c04e88110aca161c2b7871300021bac4178727095e19fc376808f019e16dc08384c70309000e0638437105e005a000c38500161a8406d80030cce001432880010cfe206407f80150e2201a200ac03b001b05840794001800a18dc23f800d0002108c00a84a90b3e1d0c04586e680030034002863708fe186c06d86d30006199c2ef86af0d861b9c2fa819300321b743d383550ad212a404980a50b3a167c2b787090e860d9c405826d017a0c5c11e8693008a000200cc3710c6e11fc30d86d30bbe1abc36180190dce17d41c583a3032612a42fe859d0b4e167c04e871309ea14b4384874306d213b40a9804d06b220e44058041062e087c42a4015800a18dc00586a101b61b4c40280150dcd006605a8091077a0f5200ac193011606c43eb857d043a1c4c018806b0d250036002863701b61bb43738597003e07b438b87a7087a06f2005c6510dce001431b80030cce006433f801b0016186c00385fd0382008c05d80ad002a003423d847d01b2038436e400d8bfa0aa41288193084a089400681d90a5614a43d38555112e0aac16e82df05e200dc0a58062801b1b4c2fe82a90932064c21282250bbe1b0c0d4886101c21b743d38021001a12a2011c1c10da6006433f80030cce001c2fe801b0016186c154849904a2001431b8193084a08942ef86c300461b743d3847d004212a4295800d87ae) (ReplayFast.packedGroup 3 0x170c01780250c250036004801300220c3c07d8577003203ac2ae81a50326206438180150b35001e00480130022002c0718577003200740f6818b033a15742cd823504e60c0c00381c10189002e0098009002203f418780f90aee00640e085c3001a0e2c1c686130c2e00d400b800b065a20741fa855d007e20940c981b103b500360108009002600441878001005200ac07f8303001a2074226844f041e08d42b9855d0396007c03940158076006a000c0150006001432e85770026002400880fb061e00c40218001083a107c0544001800a0704013803710fa000401e4031802a008408240158062005402340318006)) (q (ReplayFast.packedGroup 1 0x1572004c0230066001e001865d000e0024011855c8013000401484790016010c00480130022038c003800d103a15dc254802d060a00640c987030382) (ReplayFast.packedGroup 0 0x140018001001e00a2001c0030cba00240038039084a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1859764 : (runProg 6 (evenMask 217) (s1859764,get4 s1859764 0) p1859764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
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
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h48 h58 h92 h94 h100 h110 h120 h122 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u118 := (R (R u126 (R (R (R Z3206 u94 94) u122 122) u125 125) 126) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u102 := (R u118 (R u110 (R u101 Z1939 101) 110) 118)
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have good : Claims4 f s1859764 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1098 u54 54),(R Z2565 u58 58),Z3955⟩,⟨(R u71 Z368 71),Z1379,(R u57 Z3010 57),(R Z4044 u114 114)⟩,⟨Z581,(R (R Z1656 u94 94) u128 128),Z3386,Z581⟩,⟨(R u65 Z843 65),Z2218,Z3780,(R u65 Z843 65)⟩⟩,⟨⟨(R u65 Z63 65),Z1184,Z2651,Z3977⟩,⟨Z456,Z1505,Z3052,(R Z4072 u48 48)⟩,⟨(R Z675 u46 46),(R Z1788 u36 36),Z3501,(R Z675 u46 46)⟩,⟨Z892,(R u100 Z2257 100),Z3860,Z892⟩⟩,⟨⟨Z158,(R u57 Z1242 57),(R Z2829 u56 56),(R Z3999 u86 86)⟩,⟨Z483,Z1580,Z3220,Z4117⟩,⟨(R u71 Z745 71),(R u37 (R u7 Z1973 7) 37),Z3570,(R u71 Z745 71)⟩,⟨Z950,(R u101 Z2313 101),(R Z3901 u86 86),Z950⟩⟩,⟨⟨(R u71 Z322 71),Z1288,(R u57 Z2926 57),Z4024⟩,⟨Z529,Z1600,Z3271,Z4142⟩,⟨Z790,Z2112,Z3663,Z790⟩,⟨Z997,Z2411,(R Z3926 u48 48),Z997⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u7 Z1146 7),Z2607,(R Z3961 u86 86)⟩,⟨(R u1 Z401 1),(R Z1390 u92 92),(R u57 Z3014 57),Z4052⟩,⟨(R Z596 u92 92),(R u37 (R u1 Z1672 1) 37),Z3425,(R Z596 u92 92)⟩,⟨Z859,Z2222,Z3821,Z859⟩⟩,⟨⟨(R u65 Z70 65),Z1199,(R u120 (R u100 Z2679 100) 120),Z3983⟩,⟨Z460,Z1514,(R (R Z3076 u28 28) u58 58),Z4085⟩,⟨(R u7 Z707 7),(R u100 Z1862 100),Z3510,(R u7 Z707 7)⟩,⟨Z917,Z2262,Z3866,Z917⟩⟩,⟨⟨Z181,(R u57 Z1250 57),Z2850,(R Z4004 u86 86)⟩,⟨Z493,Z1584,Z3232,(R Z4121 u114 114)⟩,⟨(R u71 Z751 71),(R u101 (R u71 Z1999 71) 101),Z3589,(R u71 Z751 71)⟩,⟨Z961,(R u126 (R u110 Z2358 110) 126),Z3905,Z961⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1314 u28 28) u58 58),(R u121 Z2936 121),(R Z4028 u114 114)⟩,⟨Z541,Z1606,Z3327,(R Z4148 u48 48)⟩,⟨Z798,(R (R Z2140 u46 46) u58 58),Z3712,Z798⟩,⟨(R Z1018 u92 92),Z2420,Z3934,(R Z1018 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1165 71),Z2641,Z3966⟩,⟨(R u65 Z428 65),Z1469,(R u121 Z3028 121),Z4057⟩,⟨(R Z625 u5 5),(R u101 (R u65 Z1703 65) 101),Z3434,(R Z625 u5 5)⟩,⟨Z875,Z2233,Z3830,Z875⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z1217 120),(R u120 (R u100 Z2690 100) 120),Z3989⟩,⟨Z472,Z1556,(R (R (R Z3101 u92 92) u122 122) u128 128),(R Z4090 u48 48)⟩,⟨(R u7 Z716 7),(R u100 Z1869 100),Z3534,(R u7 Z716 7)⟩,⟨Z926,(R u100 Z2267 100),Z3881,Z926⟩⟩,⟨⟨(R u100 Z186 100),(R u121 Z1265 121),(R (R u120 Z2910 120) u128 128),(R (R Z4010 u48 48) u86 86)⟩,⟨Z509,Z1589,Z3236,Z4132⟩,⟨Z764,(R u120 (R u100 Z2056 100) 120),Z3614,Z764⟩,⟨Z970,(R u126 (R u110 Z2371 110) 126),Z3912,Z970⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z1339 u94 94) u122 122),(R u121 Z2943 121),Z4034⟩,⟨Z555,(R Z1627 u28 28),Z3335,(R Z4157 u114 114)⟩,⟨Z803,Z2170,Z3724,Z803⟩,⟨(R Z1022 u92 92),(R Z2486 u128 128),Z3942,(R Z1022 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1172 71),Z2645,Z3971⟩,⟨Z450,(R (R Z1498 u94 94) u125 125),(R u121 Z3038 121),Z4062⟩,⟨Z644,Z1732,Z3458,Z644⟩,⟨Z880,Z2252,Z3840,Z880⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z1228 120),(R u37 Z2712 37),(R Z3993 u114 114)⟩,⟨Z479,Z1563,(R u57 Z3117 57),Z4098⟩,⟨(R u71 Z736 71),(R u101 Z1895 101),Z3564,(R u71 Z736 71)⟩,⟨Z943,(R Z2299 u46 46),Z3897,Z943⟩⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),(R u121 Z1274 121),(R u57 Z2922 57),(R Z4016 u86 86)⟩,⟨Z519,Z1594,(R (R Z3259 u125 125) u128 128),Z4137⟩,⟨Z775,(R u57 Z2074 57),Z3620,Z775⟩,⟨(R Z992 u28 28),Z2394,Z3921,(R Z992 u28 28)⟩⟩,⟨⟨(R u7 Z342 7),(R Z1363 u28 28),(R u57 Z3000 57),Z4040⟩,⟨(R Z571 u28 28),(R Z1631 u28 28),Z3353,(R Z571 u28 28)⟩,⟨Z811,Z2193,Z3757,Z811⟩,⟨(R (R (R Z1073 u69 69) u86 86) u117 117),(R u57 Z2497 57),Z3951,(R (R (R Z1073 u69 69) u86 86) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u7 Z1135 7),(R (R Z2567 u54 54) u58 58),Z3957⟩,⟨(R u71 Z369 71),Z1384,(R u57 Z3011 57),Z4045⟩,⟨(R Z593 u92 92),(R (R (R Z1658 u92 92) u94 94) u128 128),Z3388,(R Z593 u92 92)⟩,⟨(R u65 Z847 65),Z2219,Z3782,(R u65 Z847 65)⟩⟩,⟨⟨(R u65 Z64 65),Z1187,Z2656,(R Z3980 u86 86)⟩,⟨Z457,Z1506,(R Z3073 u58 58),Z4074⟩,⟨(R Z678 u46 46),(R u100 Z1799 100),Z3505,(R Z678 u46 46)⟩,⟨Z904,(R u100 Z2258 100),Z3861,Z904⟩⟩,⟨⟨(R Z163 u36 36),(R u57 Z1244 57),(R u120 Z2837 120),(R Z4000 u86 86)⟩,⟨Z486,Z1581,Z3221,(R Z4118 u48 48)⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1974 7) 37),Z3572,(R u71 Z746 71)⟩,⟨Z952,(R u101 Z2317 101),(R Z3902 u86 86),Z952⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1310 u28 28) u58 58),(R u57 Z2927 57),Z4025⟩,⟨Z535,Z1603,Z3319,Z4144⟩,⟨Z791,Z2117,Z3665,Z791⟩,⟨Z1000,Z2414,(R Z3927 u114 114),Z1000⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u7 Z1148 7),Z2616,Z3962⟩,⟨(R u65 Z415 65),(R Z1391 u92 92),(R u57 Z3015 57),Z4054⟩,⟨(R Z597 u92 92),(R u37 (R u1 Z1677 1) 37),Z3427,(R Z597 u92 92)⟩,⟨Z864,Z2223,Z3823,Z864⟩⟩,⟨⟨(R u65 Z71 65),(R Z1205 u56 56),(R u120 Z2680 120),Z3985⟩,⟨Z467,Z1553,(R (R Z3078 u28 28) u58 58),Z4086⟩,⟨(R u7 Z710 7),(R u100 Z1865 100),Z3512,(R u7 Z710 7)⟩,⟨Z919,(R u100 Z2264 100),Z3868,Z919⟩⟩,⟨⟨(R u100 Z182 100),(R u57 Z1251 57),(R Z2858 u117 117),(R Z4007 u86 86)⟩,⟨Z496,Z1585,Z3233,Z4123⟩,⟨Z758,(R u101 (R u71 Z2000 71) 101),Z3593,Z758⟩,⟨Z964,(R u126 (R u110 Z2361 110) 126),Z3906,Z964⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z1336 u92 92) u94 94) u122 122),(R u121 Z2937 121),Z4029⟩,⟨Z545,Z1609,Z3328,(R Z4150 u48 48)⟩,⟨Z800,(R Z2141 u58 58),Z3713,Z800⟩,⟨Z1019,Z2427,Z3938,Z1019⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1167 71),Z2642,Z3967⟩,⟨Z440,Z1470,(R u121 Z3029 121),(R Z4058 u48 48)⟩,⟨Z628,(R u101 (R u65 Z1704 65) 101),Z3437,Z628⟩,⟨Z877,Z2239,Z3833,Z877⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1225,(R u120 Z2691 120),Z3990⟩,⟨Z476,Z1557,(R (R Z3102 u92 92) u122 122),(R Z4091 u114 114)⟩,⟨(R u7 Z722 7),(R u100 Z1870 100),Z3545,(R u7 Z722 7)⟩,⟨Z935,Z2268,Z3883,Z935⟩⟩,⟨⟨(R u100 Z187 100),(R u121 Z1268 121),(R u57 Z2919 57),(R (R Z4011 u86 86) u114 114)⟩,⟨Z512,Z1590,Z3237,(R Z4133 u48 48)⟩,⟨Z769,(R u120 Z2057 120),Z3615,Z769⟩,⟨Z973,(R u126 (R u110 Z2374 110) 126),Z3913,Z973⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z1340 u92 92) u94 94) u122 122),(R u121 Z2944 121),Z4036⟩,⟨Z557,(R Z1628 u28 28),Z3337,Z4159⟩,⟨Z804,Z2179,Z3733,Z804⟩,⟨Z1023,Z2488,Z3943,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u71 Z1175 71),Z2646,(R Z3973 u48 48)⟩,⟨Z452,Z1501,(R u121 Z3039 121),Z4066⟩,⟨(R Z647 u69 69),(R u100 Z1753 100),Z3469,(R Z647 u69 69)⟩,⟨Z881,Z2253,Z3854,Z881⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1229 u86 86),(R u37 Z2716 37),Z3994⟩,⟨Z480,Z1566,(R u57 Z3118 57),Z4102⟩,⟨(R u71 Z739 71),(R u101 Z1898 101),Z3566,(R u71 Z739 71)⟩,⟨Z945,(R u110 (R u101 Z2304 101) 110),Z3898,Z945⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u121 Z1276 121),(R u57 Z2923 57),Z4017⟩,⟨Z522,Z1595,(R (R Z3260 u125 125) u128 128),Z4139⟩,⟨(R Z780 u48 48),(R u121 Z2093 121),Z3644,(R Z780 u48 48)⟩,⟨(R Z994 u28 28),Z2401,Z3922,(R Z994 u28 28)⟩⟩,⟨⟨(R u71 Z365 71),(R Z1364 u28 28),(R u57 Z3001 57),Z4041⟩,⟨(R Z572 u28 28),(R Z1632 u28 28),Z3382,(R Z572 u28 28)⟩,⟨(R u1 Z823 1),Z2194,Z3763,(R u1 Z823 1)⟩,⟨Z1077,(R u121 Z2529 121),Z3952,Z1077⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1137 7),Z2594,Z3959⟩,⟨(R u1 Z389 1),(R Z1388 u92 92),(R u57 Z3012 57),Z4047⟩,⟨Z594,Z1659,Z3390,Z594⟩,⟨(R u65 Z849 65),Z2220,Z3783,(R u65 Z849 65)⟩⟩,⟨⟨(R u65 Z65 65),Z1193,Z2662,Z3981⟩,⟨Z458,Z1511,(R (R Z3074 u28 28) u58 58),Z4076⟩,⟨(R u110 Z685 110),Z1817,Z3506,(R u110 Z685 110)⟩,⟨(R (R Z913 u86 86) u114 114),Z2259,Z3862,(R (R Z913 u86 86) u114 114)⟩⟩,⟨⟨(R Z164 u36 36),(R u57 Z1245 57),(R u120 Z2839 120),(R Z4001 u86 86)⟩,⟨Z488,Z1582,Z3227,(R Z4119 u48 48)⟩,⟨(R u71 Z748 71),(R u101 (R u71 Z1988 71) 101),Z3574,(R u71 Z748 71)⟩,⟨Z954,(R u101 Z2320 101),Z3903,Z954⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1311 u28 28) u58 58),(R u57 Z2928 57),Z4026⟩,⟨Z538,Z1604,Z3321,Z4146⟩,⟨Z794,Z2119,Z3707,Z794⟩,⟨Z1008,Z2415,(R Z3928 u114 114),Z1008⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1161 71),Z2618,Z3963⟩,⟨(R u65 Z418 65),(R Z1392 u92 92),(R u121 Z3026 121),Z4055⟩,⟨(R Z598 u92 92),(R u101 (R u65 Z1692 65) 101),Z3432,(R Z598 u92 92)⟩,⟨Z866,Z2226,Z3824,Z866⟩⟩,⟨⟨Z88,Z1213,Z2682,Z3986⟩,⟨Z469,Z1554,(R (R Z3099 u122 122) u128 128),Z4088⟩,⟨(R u7 Z713 7),(R u100 Z1866 100),Z3515,(R u7 Z713 7)⟩,⟨Z922,Z2265,Z3875,Z922⟩⟩,⟨⟨Z184,(R u57 Z1253 57),(R u120 (R u118 Z2889 118) 120),(R Z4008 u86 86)⟩,⟨Z499,Z1586,Z3234,Z4127⟩,⟨Z759,(R u120 (R u100 Z2054 100) 120),Z3596,Z759⟩,⟨Z966,(R u126 (R u110 Z2365 110) 126),Z3908,Z966⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z1337 u92 92) u94 94) u122 122),(R u121 Z2938 121),Z4031⟩,⟨Z546,Z1610,Z3331,(R Z4152 u48 48)⟩,⟨Z801,(R (R Z2142 u46 46) u58 58),Z3715,Z801⟩,⟨(R Z1020 u92 92),Z2430,Z3940,(R Z1020 u92 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1169 71),Z2643,Z3969⟩,⟨Z444,(R (R Z1495 u94 94) u125 125),(R u121 Z3036 121),(R Z4059 u114 114)⟩,⟨Z631,Z1712,Z3439,Z631⟩,⟨Z878,Z2250,Z3835,Z878⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z1226 120),(R u120 (R u100 Z2692 100) 120),Z3991⟩,⟨Z477,Z1560,(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z4092 u114 114)⟩,⟨(R u7 Z723 7),(R u37 Z1885 37),Z3547,(R u7 Z723 7)⟩,⟨Z938,(R u100 Z2269 100),Z3886,Z938⟩⟩,⟨⟨Z188,(R u121 Z1270 121),(R u57 Z2920 57),(R Z4012 u86 86)⟩,⟨Z514,Z1591,Z3257,(R Z4134 u114 114)⟩,⟨Z770,(R u57 Z2067 57),Z3616,Z770⟩,⟨Z982,(R u110 (R Z2377 u102 102) 110),Z3914,Z982⟩⟩,⟨⟨(R u7 Z339 7),Z1341,(R (R (R u121 Z2945 121) u122 122) u125 125),Z4037⟩,⟨(R Z569 u28 28),(R Z1629 u28 28),Z3339,Z4161⟩,⟨Z806,Z2188,Z3754,Z806⟩,⟨Z1028,(R u57 Z2490 57),Z3947,Z1028⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1182,Z2647,(R Z3974 u114 114)⟩,⟨Z453,Z1502,(R u121 Z3040 121),Z4069⟩,⟨Z652,(R (R Z1763 u102 102) u114 114),Z3477,Z652⟩,⟨Z882,(R u100 Z2254 100),Z3858,Z882⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1235,Z2806,Z3996⟩,⟨Z481,Z1571,Z3211,Z4114⟩,⟨(R u71 Z740 71),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),Z3568,(R u71 Z740 71)⟩,⟨Z947,(R u110 (R u101 Z2307 101) 110),Z3899,Z947⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z1277 121),(R u57 Z2924 57),Z4021⟩,⟨Z525,Z1597,(R (R Z3261 u125 125) u128 128),(R Z4140 u48 48)⟩,⟨Z785,(R u121 Z2102 121),Z3645,Z785⟩,⟨(R Z995 u28 28),(R Z2404 u48 48),Z3924,(R Z995 u28 28)⟩⟩,⟨⟨(R u71 Z366 71),(R Z1365 u28 28),(R u57 Z3002 57),Z4042⟩,⟨Z574,(R (R (R Z1654 u92 92) u94 94) u128 128),Z3384,Z574⟩,⟨Z833,Z2211,Z3775,Z833⟩,⟨Z1088,(R (R Z2562 u54 54) u58 58),(R Z3953 u48 48),Z1088⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u7 Z1139 7),Z2604,Z3960⟩,⟨(R u1 Z398 1),(R Z1389 u92 92),(R u57 Z3013 57),Z4049⟩,⟨(R Z595 u92 92),(R u37 (R u1 Z1666 1) 37),Z3424,(R Z595 u92 92)⟩,⟨(R u65 Z854 65),Z2221,Z3784,(R u65 Z854 65)⟩⟩,⟨⟨(R u65 Z69 65),Z1196,(R u120 Z2678 120),Z3982⟩,⟨Z459,Z1512,(R (R Z3075 u28 28) u58 58),Z4078⟩,⟨(R Z699 u94 94),(R u100 Z1851 100),Z3509,(R Z699 u94 94)⟩,⟨(R (R Z915 u86 86) u114 114),Z2261,Z3864,(R (R Z915 u86 86) u114 114)⟩⟩,⟨⟨Z179,(R u57 Z1248 57),(R u120 Z2841 120),(R Z4003 u86 86)⟩,⟨Z491,Z1583,Z3231,(R Z4120 u114 114)⟩,⟨(R u71 Z749 71),(R u101 (R u71 Z1997 71) 101),Z3579,(R u71 Z749 71)⟩,⟨Z958,(R u110 Z2356 110),Z3904,Z958⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1312 u28 28) u58 58),(R (R u57 Z2929 57) u58 58),(R Z4027 u48 48)⟩,⟨Z540,Z1605,Z3322,(R (R Z4147 u48 48) u114 114)⟩,⟨Z795,(R (R Z2138 u46 46) u58 58),Z3708,Z795⟩,⟨(R Z1017 u92 92),Z2418,Z3930,(R Z1017 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1163 71),Z2630,Z3964⟩,⟨(R u65 Z424 65),Z1393,(R u121 Z3027 121),Z4056⟩,⟨Z599,(R u101 (R u65 Z1698 65) 101),Z3433,Z599⟩,⟨Z868,Z2227,Z3825,Z868⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z1215 120),(R u100 Z2683 100),Z3988⟩,⟨Z470,Z1555,(R (R (R Z3100 u92 92) u122 122) u128 128),(R Z4089 u48 48)⟩,⟨(R u7 Z714 7),(R u100 Z1868 100),Z3530,(R u7 Z714 7)⟩,⟨Z924,(R u100 Z2266 100),Z3880,Z924⟩⟩,⟨⟨(R u100 Z185 100),(R u57 Z1254 57),(R u120 (R u118 Z2898 118) 120),(R Z4009 u86 86)⟩,⟨Z503,Z1588,Z3235,Z4131⟩,⟨Z761,(R u100 Z2055 100),Z3613,Z761⟩,⟨Z969,(R u126 (R u110 Z2367 110) 126),Z3910,Z969⟩⟩,⟨⟨Z334,(R (R Z1338 u92 92) u122 122),(R u121 Z2942 121),Z4033⟩,⟨Z547,Z1616,Z3333,(R Z4153 u114 114)⟩,⟨Z802,(R Z2167 u122 122),Z3716,Z802⟩,⟨(R Z1021 u92 92),Z2432,(R Z3941 u86 86),(R Z1021 u92 92)⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1171 71),Z2644,Z3970⟩,⟨Z446,(R (R Z1496 u94 94) u125 125),(R u121 Z3037 121),Z4060⟩,⟨Z635,Z1729,Z3445,Z635⟩,⟨Z879,(R u100 Z2251 100),Z3837,Z879⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z1227 120),(R u100 Z2693 100),(R Z3992 u48 48)⟩,⟨Z478,Z1562,(R u57 Z3116 57),Z4094⟩,⟨(R u7 Z725 7),(R u37 (R Z1888 u5 5) 37),Z3563,(R u7 Z725 7)⟩,⟨Z940,Z2276,Z3896,Z940⟩⟩,⟨⟨Z261,(R u121 Z1271 121),(R u57 Z2921 57),(R Z4014 u86 86)⟩,⟨Z515,Z1592,(R (R Z3258 u125 125) u128 128),Z4135⟩,⟨Z772,(R u57 Z2070 57),Z3619,Z772⟩,⟨(R Z991 u28 28),Z2382,Z3920,(R Z991 u28 28)⟩⟩,⟨⟨(R u7 Z340 7),(R Z1362 u28 28),Z2999,Z4039⟩,⟨(R Z570 u28 28),Z1630,Z3351,Z4166⟩,⟨Z808,Z2191,Z3756,Z808⟩,⟨(R (R (R Z1072 u69 69) u86 86) u117 117),(R u57 Z2493 57),Z3950,(R (R (R Z1072 u69 69) u86 86) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1183,Z2649,Z3975⟩,⟨Z455,Z1503,(R u121 Z3041 121),Z4071⟩,⟨Z673,Z1765,Z3500,Z673⟩,⟨Z884,Z2256,Z3859,Z884⟩⟩,⟨⟨Z141,(R u57 Z1239 57),Z2824,Z3998⟩,⟨Z482,Z1572,Z3214,Z4115⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1971 7) 37),Z3569,(R u71 Z742 71)⟩,⟨Z948,(R u110 (R u101 Z2311 101) 110),Z3900,Z948⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1280 121),(R u57 Z2925 57),Z4023⟩,⟨Z526,Z1598,(R Z3263 u125 125),(R Z4141 u114 114)⟩,⟨Z787,(R u121 Z2106 121),Z3651,Z787⟩,⟨(R Z996 u28 28),Z2409,(R Z3925 u48 48),(R Z996 u28 28)⟩⟩,⟨⟨(R u71 Z367 71),(R Z1366 u28 28),(R u57 Z3003 57),(R Z4043 u48 48)⟩,⟨Z576,(R (R (R Z1655 u92 92) u94 94) u128 128),Z3385,Z576⟩,⟨(R u65 Z840 65),Z2217,Z3776,(R u65 Z840 65)⟩,⟨Z1097,(R (R Z2563 u54 54) u58 58),(R Z3954 u114 114),Z1097⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1859764 ok1859764)
