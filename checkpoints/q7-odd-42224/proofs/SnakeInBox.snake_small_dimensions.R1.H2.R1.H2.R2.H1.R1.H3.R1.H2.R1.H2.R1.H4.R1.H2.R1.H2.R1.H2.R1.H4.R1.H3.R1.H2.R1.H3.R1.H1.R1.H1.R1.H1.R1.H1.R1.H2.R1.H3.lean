import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2462697 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 6107603027) (lf 12482723847) (lf 1161964990027153414)) (node (lf 121508719763613) (lf 1062977070777794724) (lf 12483084346) (lf 121508719763613)) (node (lf 7449468967) (lf 208915397312572) (lf 983142) (lf 7449468967)) (node (lf 35738356260897) (lf 3244363) (lf 35738356260897) (lf 35738356260897))) (node (node (lf 1155085) (lf 1540282755446358038) (lf 10201096216) (lf 1155085)) (node (lf 35736342700049) (lf 7315742821) (lf 1695811) (lf 35736342700049)) (node (lf 132504104607913) (lf 3350935) (lf 132504104607913) (lf 132504104607913)) (node (lf 1613893) (lf 3318163) (lf 1613893) (lf 1613893))) (node (node (lf 1812127763) (lf 6241820749) (lf 1278031) (lf 1812127763)) (node (lf 6644129827) (lf 1974385) (lf 704591) (lf 6644129827)) (node (lf 66524279021593) (lf 3408153) (lf 66524279021593) (lf 66524279021593)) (node (lf 8560262142083443769540) (lf 3408241) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 10256524826167014998022) (lf 1585320401457250336) (lf 11274993704) (lf 10256524826167014998022)) (node (lf 10920724719606218129416) (lf 25233924152) (lf 14227914836) (lf 10920724719606218129416)) (node (lf 12953559197) (lf 3522861) (lf 12953559197) (lf 12953559197)) (node (lf 1695823) (lf 3375485) (lf 1695823) (lf 1695823)))) (node (node (node (lf 1613989) (lf 1744981) (lf 14227767303) (lf 1613989)) (node (lf 4228128799) (lf 13208364209366475784230) (lf 12885450816) (lf 4228128799)) (node (lf 4362477615) (lf 1720444884832075838) (lf 1032312) (lf 4362477615)) (node (lf 11806208975238779568160) (lf 3178833) (lf 11806208975238779568160) (lf 11806208975238779568160))) (node (node (lf 9961593105864873607174) (lf 123709622493337) (lf 116558433779736) (lf 9961593105864873607174)) (node (lf 10625612834976808763408) (lf 925805) (lf 835651) (lf 10625612834976808763408)) (node (lf 3959840803) (lf 3178765) (lf 3959840803) (lf 3959840803)) (node (lf 125908377215173) (lf 3490145) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 151738241949714) (lf 53332690034775) (lf 15033663584) (lf 151738241949714)) (node (lf 6778331173) (lf 9445818464107210014928) (lf 15301640271) (lf 6778331173)) (node (lf 94905178124558541550600218) (lf 3195163) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1695949) (lf 3391859) (lf 1695949) (lf 1695949))) (node (node (lf 31337759301653) (lf 6913040483) (lf 131952670539816) (lf 31337759301653)) (node (lf 7181131819) (lf 1040507) (lf 15033172054) (lf 7181131819)) (node (lf 69823350956091) (lf 3350935) (lf 69823350956091) (lf 69823350956091)) (node (lf 909391) (lf 3473789) (lf 909391) (lf 909391)))) (node (node (node (lf 581639) (lf 1531270608053633044) (lf 835591) (lf 581639)) (node (lf 6375596059) (lf 132506789159081) (lf 116561118134336) (lf 6375596059)) (node (lf 7583703081) (lf 17248944320) (lf 7583703081) (lf 7583703081)) (node (lf 106115557105825) (lf 3424597) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 113261375897744) (lf 6376104027) (lf 131951596797976) (lf 113261375897744)) (node (lf 106113677910169) (lf 893005) (lf 13422420040) (lf 106113677910169)) (node (lf 1540260) (lf 3244303) (lf 1540260) (lf 1540260)) (node (lf 56630687899719) (lf 3457381) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 14295441557) (lf 69825364451415) (lf 1278072) (lf 14295441557)) (node (lf 1368103) (lf 9445818463007429755056) (lf 16107823216) (lf 1368103)) (node (lf 1548349) (lf 3211553) (lf 1548349) (lf 1548349)) (node (lf 5436448837) (lf 3408249) (lf 5436448837) (lf 5436448837))) (node (node (lf 10330428900450345598996) (lf 1603340847750594596) (lf 12482797626) (lf 10330428900450345598996)) (node (lf 7315365925) (lf 8523833451) (lf 1032278) (lf 7315365925)) (node (lf 69823216705567) (lf 3522881) (lf 69823216705567) (lf 69823216705567)) (node (lf 1958095) (lf 3383707) (lf 1958095) (lf 1958095)))) (node (node (node (lf 40134926082057) (lf 118761551593620) (lf 10470227992) (lf 40134926082057)) (node (lf 12819112095) (lf 109412288176133265261609002) (lf 12885737536) (lf 12819112095)) (node (lf 62126769446953) (lf 3227907) (lf 62126769446953) (lf 62126769446953)) (node (lf 1153027620096835744) (lf 3490135) (lf 1153027620096835744) (lf 1153027620096835744))) (node (node (lf 3288604689) (lf 6510321755) (lf 12483526714) (lf 3288604689)) (node (lf 123708011454621) (lf 69826438324327) (lf 13422755912) (lf 123708011454621)) (node (lf 12752044182) (lf 3326229) (lf 12752044182) (lf 12752044182)) (node (lf 1477224663142154308) (lf 3359083) (lf 1477224663142154308) (lf 1477224663142154308))) (node (node (lf 14295474325) (lf 53332690051105) (lf 11274838056) (lf 14295474325)) (node (lf 1384489) (lf 811059) (lf 1695870) (lf 1384489)) (node (lf 532541) (lf 3424553) (lf 532541) (lf 532541)) (node (lf 7315497029) (lf 3506553) (lf 7315497029) (lf 7315497029))) (node (node (lf 720660063086346376) (lf 129757943210180) (lf 116560715481146) (lf 720660063086346376)) (node (lf 11068532865974057336844) (lf 8255283261) (lf 15301656676) (lf 11068532865974057336844)) (node (lf 12953575599) (lf 3227975) (lf 12953575599) (lf 12953575599)) (node (lf 101553901283135817486237712) (lf 3539327) (lf 101553901283135817486237712) (lf 101553901283135817486237712))))) (node (node (node (node (lf 1351821) (lf 5704933395) (lf 12885426183) (lf 1351821)) (node (lf 8117414157133615890572) (lf 61029808365639) (lf 131953878499386) (lf 8117414157133615890572)) (node (lf 7449600047) (lf 208914457788476) (lf 1032294) (lf 7449600047)) (node (lf 35738356162593) (lf 3260747) (lf 35738356162593) (lf 35738356162593))) (node (node (lf 147339658526733) (lf 1540278906820018198) (lf 109961363914776) (lf 147339658526733)) (node (lf 53328528744465) (lf 893035) (lf 14227767363) (lf 53328528744465)) (node (lf 132503030800529) (lf 3416479) (lf 132503030800529) (lf 132503030800529)) (node (lf 55531042054213) (lf 3342687) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 1220629) (lf 12839366271999406669900) (lf 1695900) (lf 1220629)) (node (lf 1351717) (lf 62129856946225) (lf 1695830) (lf 1351717)) (node (lf 1405189058262794264) (lf 3424537) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 8560262142083443769480) (lf 3457393) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 10256777031044682629126) (lf 1585320401323032608) (lf 123156577386536) (lf 10256777031044682629126)) (node (lf 1044931881915941000) (lf 25233924152) (lf 131955623329876) (lf 1044931881915941000)) (node (lf 1564735) (lf 3309881) (lf 1564735) (lf 1564735)) (node (lf 663631) (lf 3391869) (lf 663631) (lf 663631)))) (node (node (node (lf 73735) (lf 51132995624981) (lf 704519) (lf 73735)) (node (lf 6375612447) (lf 132506789388489) (lf 109964048269376) (lf 6375612447)) (node (lf 35737416622121) (lf 1720444884831944766) (lf 35737416622121) (lf 35737416622121)) (node (lf 11806208975238779502624) (lf 3211601) (lf 11806208975238779502624) (lf 11806208975238779502624))) (node (node (lf 1433745) (lf 119311307448473) (lf 123155503644696) (lf 1433745)) (node (lf 10625756950164884619280) (lf 7315693645) (lf 16107044931) (lf 10625756950164884619280)) (node (lf 3959840787) (lf 3326221) (lf 3959840787) (lf 3959840787)) (node (lf 14295834821) (lf 3514795) (lf 14295834821) (lf 14295834821))) (node (node (lf 10537345173) (lf 69825498701915) (lf 15302099044) (lf 10537345173)) (node (lf 1384613) (lf 8892402629997261095088) (lf 15302516836) (lf 1384613)) (node (lf 94905178115550791936065562) (lf 3277083) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1794255) (lf 3424627) (lf 1794255) (lf 1794255))) (node (node (lf 31338296188951) (lf 6778806307) (lf 11275272232) (lf 31338296188951)) (node (lf 7315218469) (lf 1007723) (lf 15301640278) (lf 7315218469)) (node (lf 69823350956079) (lf 3375425) (lf 69823350956079) (lf 69823350956079)) (node (lf 1712335) (lf 3506557) (lf 1712335) (lf 1712335)))) (node (node (node (lf 1122313) (lf 1531274456545656852) (lf 16107044871) (lf 1122313)) (node (lf 4228112407) (lf 7449976939) (lf 12885606464) (lf 4228112407)) (node (lf 4362477585) (lf 17248813248) (lf 4362477585) (lf 4362477585)) (node (lf 141300197728433) (lf 3359063) (lf 141300197728433) (lf 141300197728433))) (node (node (lf 5435957261) (lf 6241869907) (lf 10201530392) (lf 5435957261)) (node (lf 123708011454623) (lf 1957999) (lf 13893173320) (lf 123708011454623)) (node (lf 1540244) (lf 3260687) (lf 1540244) (lf 1540244)) (node (lf 98531217785703672605851654) (lf 3359079) (lf 98531217785703672605851654) (lf 98531217785703672605851654))) (node (node (lf 14295441557) (lf 69825364418591) (lf 1278078) (lf 14295441557)) (node (lf 56628003282983) (lf 1007715) (lf 983119) (lf 56628003282983)) (node (lf 4362575931) (lf 3326241) (lf 4362575931) (lf 4362575931)) (node (lf 6241787981) (lf 3424633) (lf 6241787981) (lf 6241787981))) (node (node (lf 10330428896601853558792) (lf 1603336999258325028) (lf 109963645616186) (lf 10330428896601853558792)) (node (lf 11068316686594471133196) (lf 8523833403) (lf 125359358771296) (lf 11068316686594471133196)) (node (lf 12953575611) (lf 3547567) (lf 12953575611) (lf 12953575611)) (node (lf 1712209) (lf 3408255) (lf 1712209) (lf 1712209)))) (node (node (node (lf 11342651529) (lf 120960574849172) (lf 92369177608216) (lf 11342651529)) (node (lf 1318945) (lf 16040960235) (lf 131954281152576) (lf 1318945)) (node (lf 106114751783081) (lf 3252619) (lf 106114751783081) (lf 106114751783081)) (node (lf 565315) (lf 3277149) (lf 565315) (lf 565315))) (node (node (lf 5436088337) (lf 6241869909) (lf 12886179904) (lf 5436088337)) (node (lf 106113677861009) (lf 69826438291503) (lf 13422805064) (lf 106113677861009)) (node (lf 35737953443865) (lf 3211543) (lf 35737953443865) (lf 35737953443865)) (node (lf 1477220814650114056) (lf 3211631) (lf 1477220814650114056) (lf 1477220814650114056))) (node (node (lf 1745045) (lf 53332555735073) (lf 11274936360) (lf 1745045)) (node (lf 10920724719606218145828) (lf 679987) (lf 14227783764) (lf 10920724719606218145828)) (node (lf 12953559227) (lf 3457321) (lf 12953559227) (lf 12953559227)) (node (lf 5167947789) (lf 3539321) (lf 5167947789) (lf 5167947789))) (node (node (lf 972865490711134356) (lf 129757943210148) (lf 12482953274) (lf 972865490711134356)) (node (lf 7449485359) (lf 7315628093) (lf 131956697071716) (lf 7449485359)) (node (lf 12953575583) (lf 3490121) (lf 12953575583) (lf 12953575583)) (node (lf 132506252353737) (lf 10200743943) (lf 132506252353737) (lf 132506252353737))))) (node (node (node (node (lf 1351829) (lf 6107619411) (lf 548871) (lf 1351829)) (node (lf 2214846491) (lf 1612349146651181126) (lf 12483231802) (lf 2214846491)) (node (lf 1450033) (lf 69826438225983) (lf 16107110512) (lf 1450033)) (node (lf 35738222010401) (lf 3293515) (lf 35738222010401) (lf 35738222010401))) (node (node (lf 139271) (lf 1540282755446259734) (lf 10201194520) (lf 139271)) (node (lf 53330676293657) (lf 7584194661) (lf 704579) (lf 53330676293657)) (node (lf 132504104607889) (lf 3482023) (lf 132504104607889) (lf 132504104607889)) (node (lf 55531042086981) (lf 3375457) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 46730922074131) (lf 123709890928797) (lf 14228357204) (lf 46730922074131)) (node (lf 2751766563) (lf 1657386792662171696) (lf 15033172047) (lf 2751766563)) (node (lf 94905178124558541550665770) (lf 3490073) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 876635) (lf 3482023) (lf 876635) (lf 876635))) (node (node (lf 1253401) (lf 8302034753247350751392) (lf 125355600674856) (lf 1253401)) (node (lf 3959808043) (lf 25233924152) (lf 14228062292) (lf 3959808043)) (node (lf 35738356244527) (lf 3359035) (lf 35738356244527) (lf 35738356244527)) (node (lf 647239) (lf 3416479) (lf 647239) (lf 647239)))) (node (node (node (lf 188423) (lf 1531274456545771588) (lf 15033171975) (lf 188423)) (node (lf 2080595991) (lf 132506789388457) (lf 12885549120) (lf 2080595991)) (node (lf 4362477609) (lf 1720444884026638398) (lf 4362477609) (lf 4362477609)) (node (lf 11806208974138999439392) (lf 3342673) (lf 11806208974138999439392) (lf 11806208974138999439392))) (node (node (lf 1695889) (lf 123709622395033) (lf 125354526933016) (lf 1695889)) (node (lf 10625756967207516225552) (lf 893029) (lf 983107) (lf 10625756967207516225552)) (node (lf 12684927125) (lf 3162383) (lf 12684927125) (lf 12684927125)) (node (lf 15369576645) (lf 3391845) (lf 15369576645) (lf 15369576645))) (node (node (lf 117108525703317) (lf 69825498701911) (lf 1278054) (lf 117108525703317)) (node (lf 15369314469) (lf 9445818464107209818288) (lf 1695846) (lf 15369314469)) (node (lf 94905178124557991190806554) (lf 3326235) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1925327) (lf 3252619) (lf 1925327) (lf 1925327))) (node (node (lf 18143619751945) (lf 7181492323) (lf 11275321384) (lf 18143619751945)) (node (lf 4094042149) (lf 1007707) (lf 835670) (lf 4094042149)) (node (lf 69823350956063) (lf 3408193) (lf 69823350956063) (lf 69823350956063)) (node (lf 1695943) (lf 3539325) (lf 1695943) (lf 1695943)))) (node (node (node (lf 22541666230281) (lf 120960776315076) (lf 983047) (lf 22541666230281)) (node (lf 6375596055) (lf 7449960547) (lf 123158187999296) (lf 6375596055)) (node (lf 7583834161) (lf 3187075) (lf 7583834161) (lf 7583834161)) (node (lf 1153027620231151792) (lf 3408215) (lf 1153027620231151792) (lf 1153027620231151792))) (node (node (lf 2214731785) (lf 1810525) (lf 10201579544) (lf 2214731785)) (node (lf 123705863938201) (lf 69826572574823) (lf 116561655005256) (lf 123705863938201)) (node (lf 1343636) (lf 3326223) (lf 1343636) (lf 1343636)) (node (lf 1687751) (lf 3424615) (lf 1687751) (lf 1687751))) (node (node (lf 1286293) (lf 105784551419033653416149022) (lf 102265856147496) (lf 1286293)) (node (lf 10846892702916925472774) (lf 1007699) (lf 1695864) (lf 10846892702916925472774)) (node (lf 4362575931) (lf 3227943) (lf 4362575931) (lf 4362575931)) (node (lf 7315529805) (lf 3449251) (lf 7315529805) (lf 7315529805))) (node (node (lf 10330428900450345598984) (lf 13134568224772871192612) (lf 12482895930) (lf 10330428900450345598984)) (node (lf 11068532865974057386020) (lf 8255266875) (lf 15033368672) (lf 11068532865974057386020)) (node (lf 106115691405487) (lf 3178821) (lf 106115691405487) (lf 106115691405487)) (node (lf 53331750363153) (lf 3441023) (lf 53331750363153) (lf 53331750363153)))) (node (node (node (lf 13490135177) (lf 990910679573102740) (lf 102264782405656) (lf 13490135177)) (node (lf 35736342749209) (lf 1941613) (lf 12885884992) (lf 35736342749209)) (node (lf 132504104607919) (lf 3285391) (lf 132504104607919) (lf 132504104607919)) (node (lf 581699) (lf 3342685) (lf 581699) (lf 581699))) (node (node (lf 5436219409) (lf 6510321749) (lf 1278019) (lf 5436219409)) (node (lf 123708011454609) (lf 110620845065368920025317422) (lf 14227767375) (lf 123708011454609)) (node (lf 66524816023593) (lf 3277079) (lf 66524816023593) (lf 66524816023593)) (node (lf 1477224663142154248) (lf 3285391) (lf 1477224663142154248) (lf 1477224663142154248))) (node (node (lf 1237015) (lf 1585320401457348688) (lf 13892911144) (lf 1237015)) (node (lf 10920724715757726105608) (lf 1666398938913718322) (lf 123159530176596) (lf 10920724715757726105608)) (node (lf 106115557187741) (lf 3522857) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315628109) (lf 3187075) (lf 7315628109) (lf 7315628109))) (node (node (lf 972865490711117960) (lf 127558718357668) (lf 123157785346106) (lf 972865490711117960)) (node (lf 4228243499) (lf 208915397443676) (lf 15301804132) (lf 4228243499)) (node (lf 1581121) (lf 3162443) (lf 1581121) (lf 1581121)) (node (lf 132505178546321) (lf 1277959) (lf 132505178546321) (lf 132505178546321))))) (node (node (node (node (lf 1613973) (lf 5839151123) (lf 1695751) (lf 1613973)) (node (lf 2214846487) (lf 1612345298024710182) (lf 12483280954) (lf 2214846487)) (node (lf 3288719401) (lf 1720444884832075870) (lf 16107159664) (lf 3288719401)) (node (lf 11806208975238779568176) (lf 3342667) (lf 11806208975238779568176) (lf 11806208975238779568176))) (node (node (lf 253959) (lf 123709622493385) (lf 13892780056) (lf 253959)) (node (lf 53330676293649) (lf 7584194661) (lf 15301640259) (lf 53330676293649)) (node (lf 864788446912512144) (lf 3547567) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 11953940561512800755778) (lf 3408225) (lf 11953940561512800755778) (lf 11953940561512800755778))) (node (node (lf 151734215417874) (lf 1826911) (lf 1278038) (lf 151734215417874)) (node (lf 55528088969251) (lf 1657386792527724592) (lf 15034081376) (lf 55528088969251)) (node (lf 94905178124558541550665754) (lf 3522841) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12175328519692063703106) (lf 3359091) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 18143619768341) (lf 9445746397716005126304) (lf 11275124776) (lf 18143619768341)) (node (lf 3959775267) (lf 25233924152) (lf 14228111444) (lf 3959775267)) (node (lf 35738356244511) (lf 3440955) (lf 35738356244511) (lf 35738356244511)) (node (lf 778319) (lf 3441021) (lf 778319) (lf 778319)))) (node (node (node (lf 319495) (lf 1531274456545771540) (lf 15301640199) (lf 319495)) (node (lf 4228112411) (lf 128108474212521) (lf 13893107776) (lf 4228112411)) (node (lf 3288670225) (lf 141303419248833) (lf 3288670225) (lf 3288670225)) (node (lf 106115691421857) (lf 3391829) (lf 106115691421857) (lf 106115691421857))) (node (node (lf 1695919) (lf 123159866572952) (lf 10201382936) (lf 1695919)) (node (lf 106113677910173) (lf 7315693645) (lf 1032259) (lf 106113677910173)) (node (lf 12617810068) (lf 3211535) (lf 12617810068) (lf 12617810068)) (node (lf 15369674949) (lf 3424613) (lf 15369674949) (lf 15369674949))) (node (node (lf 1253525) (lf 69825498701855) (lf 16107405424) (lf 1253525)) (node (lf 1876133) (lf 9445818464106941382832) (lf 16107044943) (lf 1876133)) (node (lf 104466222637210) (lf 3178785) (lf 104466222637210) (lf 104466222637210)) (node (lf 128657491869900) (lf 3375481) (lf 128657491869900) (lf 128657491869900))) (node (node (lf 31338296188949) (lf 1603340847750594628) (lf 105565599039546) (lf 31338296188949)) (node (lf 7315365937) (lf 1007675) (lf 983126) (lf 7315365937)) (node (lf 69823216705583) (lf 3440961) (lf 69823216705583) (lf 69823216705583)) (node (lf 1827023) (lf 3359103) (lf 1827023) (lf 1827023)))) (node (node (node (lf 40134926016521) (lf 120960776315028) (lf 1032199) (lf 40134926016521)) (node (lf 10805829787) (lf 7449960491) (lf 125357211287616) (lf 10805829787)) (node (lf 35737416572945) (lf 3195139) (lf 35737416572945) (lf 35737416572945)) (node (lf 1153027620231151776) (lf 3424599) (lf 1153027620231151776) (lf 1153027620231151776))) (node (node (lf 5435957257) (lf 53332555817045) (lf 11275567144) (lf 5435957257)) (node (lf 106113677893777) (lf 69826572574767) (lf 125357748158536) (lf 106113677893777)) (node (lf 12617810068) (lf 3195157) (lf 12617810068) (lf 12617810068)) (node (lf 44535120453701) (lf 3506535) (lf 44535120453701) (lf 44535120453701))) (node (node (lf 14295474325) (lf 1843297) (lf 105564391079976) (lf 14295474325)) (node (lf 10847144907794593103878) (lf 811091) (lf 1032271) (lf 10847144907794593103878)) (node (lf 499771) (lf 3408169) (lf 499771) (lf 499771)) (node (lf 6241755205) (lf 3473785) (lf 6241755205) (lf 6241755205))) (node (node (lf 10330428900450345582600) (lf 1603340847750348836) (lf 13893058618) (lf 10330428900450345582600)) (node (lf 11068532865974057385996) (lf 8255283293) (lf 15033417824) (lf 11068532865974057385996)) (node (lf 106115691405471) (lf 3227973) (lf 106115691405471) (lf 106115691405471)) (node (lf 101553310987325458780586000) (lf 3506559) (lf 101553310987325458780586000) (lf 101553310987325458780586000)))) (node (node (node (lf 110512261243017) (lf 1540282755446358086) (lf 105563317338136) (lf 110512261243017)) (node (lf 53330676293663) (lf 7584194667) (lf 12885934144) (lf 53330676293663)) (node (lf 106114751733905) (lf 3326211) (lf 106114751733905) (lf 106114751733905)) (node (lf 680003) (lf 3211615) (lf 680003) (lf 680003))) (node (node (lf 1543675923) (lf 6510321741) (lf 13423050824) (lf 1543675923)) (node (lf 2886000675) (lf 131407344681134) (lf 14228774996) (lf 2886000675)) (node (lf 66524816023577) (lf 3326231) (lf 66524816023577) (lf 66524816023577)) (node (lf 1477224663142137864) (lf 3342703) (lf 1477224663142137864) (lf 1477224663142137864))) (node (node (lf 47830433718291) (lf 1585320401457348640) (lf 116559507521576) (lf 47830433718291)) (node (lf 10920724719606218145800) (lf 3080313) (lf 125358553464916) (lf 10920724719606218145800)) (node (lf 12685107357) (lf 3457325) (lf 12685107357) (lf 12685107357)) (node (lf 7315496973) (lf 3219847) (lf 7315496973) (lf 7315496973))) (node (node (lf 1270064574955216914) (lf 129757741613220) (lf 125356808634426) (lf 1270064574955216914)) (node (lf 4228243495) (lf 208915397443644) (lf 15301853284) (lf 4228243495)) (node (lf 35738356260921) (lf 3195211) (lf 35738356260921) (lf 35738356260921)) (node (lf 5839167571) (lf 11274616839) (lf 5839167571) (lf 5839167571))))))
set_option maxRecDepth 524288 in
private def p2462697 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x106095804080bf0dcc1cf838706a6050417383f107a214641ed8327079e14e42e480ad02de0e0c2b7830b04aa07fc294805f03d915162e080e0880b0f44291851907b60c9c28d83cf0a720e4c0a082ef02aa16ac17f8301047a077411d82a30b5e17442ea85c90416175c0b481890616019c2ec8011080a088c2a245d9879e0e4c2a38369033a088a2ebc417095e151a2eac1170ba702840c645d183d2135c2e7c16906110c7618e82428b97050417782e707a2148c19fc1570b9502362d88387062a0cfc1ba81a7042214a416d820300c6024c04681468b9b0154224426b80da1682063c26b018d172e15482fe8b930f7c2d885468b8f1324253840f0a8d077e0b0817b833205ec0cb40f582c6065a079c0c501ce03d407981df0045075e0eb83868b8b168418c43f187b60c9c1e7853907e1170e0368262808301040a545c181860ee22bec12b063107de2be81f68b7f02940c4410185e605bc08383090202036a063c0c704e116f617183db0a3616ee0b481528b7308dc12f45b7801a002c03a45b583a6074410941ed870e0c540008375025207b40d345b383c6079c13041d7841e075c10845b1833e066c10845af813a059c0c445ad86ea069a2d5c10b02ca061a1f8c2f30b4e0fc403845a9813a02540384201840208c410743f185e602541f845a78112022c18545a583d2079c18345a385e6093c1f845a1818a03822cfc2f302de0adc184417b82f60df22adc1610a69145e1008237041d0fc60b8830a87df000c04143e580aa11421efc00d001601ca1eec16b02da0c7a1eac2f302d2155a1e6c0c904e10f061e082c4835b06b414043cb82a204ca1cbc307072e087a1e4c18707de0f1615a83088787005405180768773015409b43ab8406083a1d0c0c30a2d054e086815287330324070431b88b6116418d436985d20f3c1ed83d10a72146c291858f0312061c180808b0462095401c8321074507b613583ba836b07b40da41b383ca06740d9400186d200021a9c36906a50d361b4834c867f0da419f433986d20ce2195c3690655071e1d081c686ab0f341aa4379879a0de21b9c3df0ab50c5e1ef8316866f0f7c19b402987ba00a21aec37306b90d861b9836085bb0f5416e432d87ca0cb21c2c3ab07310dee1d5837a86630f141e1429987e20a6216ec3cb05b90cb61e482dc85330ee414c41c7870a071a014c32d00510c7e198802880030c7c000437f83d20dfa1a2c1410689035e00780d681ab003c06a4061801a01820fcc1e303f1069e0cd81a6857b07a415e425583ce09520d9c011036507de0f181f680c7003403142bf83e20afa2ccc30f08910cce19980288a8b09540e38545073d0c5e18b8000878f08f42cc436587e20d921ddc3f1078d0dfe0e382bd06fe0f7c1dd459d8a720f3a2aec55d0601166e174859985c2165e28782fc8b2b094c1288546869f0d3c01441b784ba06dc10f40a9805202a41a7c32d07ba0d3a1dec2e906010cce1de833287c711f4243824d08f50f4e0ff820e86470c8c1f1411f82f605e4018411b823e046a1c7c3d307a20f541f283e7071e0c0416a820c8b2707fc111451185d209262888300840b0814124821e8b230f9c17e458f85d20c2a1bbc3cd06ed0e1e1c381c683eb07d40de458d821a0dc22c5c161025d16261d882708b0f057c0984585847a083a2c1c2d5041d09be0d1826e8abb1574107450d85fe14fc16343b18a1a0ec21a3c2a505fd0d0e1ea8342864f0c9c1a3432f865e00a22c0c0530aff032c09a435b80b204ca192c32506b515f6014838907ba0cb21d6c2df075a15921acc3d506b115ee06681308af300640704577818604c22bac3d105c915ce065852c87030e040e3426f84d209ba2b8c0a500e10e6e0d182128707006403b42d185220b420a9c153030d0c761cd81c7063a0e0a1a2c01905ce0d14039456f85ce01c41a2c3d907560d122b6c27105a60bfa2a1c0a50a860bfa1c9c3f1072515ae0ad81308ad30a942b3c2df0a1e0bfa1bec125023a00c218ac31506fa071a2b2c26904e1158e17482fe8ac307fc1104037837600dc0dc455f85e605122aec3e707230f541c84279835209e22adc37f038d1566066813682ef033409a417582ea05da2abc24d061515561d882e1064b0c941eb432386460f4416f452185d214821b8c3710319154e17783008aa30b54180435f81f20d7c17f450d878a0fa2139c26904e505de0bb803086bf0fa41e2835e875b14341d6411b823600c21e0c3c10a9f0f941d6452983fe08421b8c3710a520b821a4c3df0691153611584e4875f0f541d7454b8a720e922a4c0530265151e01481c7065e15161ef837e8a8714940c643a987560ea22a0c05b026914fe29183c08a63054409843ef8a620fba1dac3d5076914f606781348a77033c098453987e20fba29bc1510a6b04c4002c005026514ce1ea83d2872f0fd41ea83968a630fc41b5452f819a14b60278134878f0f1c16e452b80b204da19ac15f026d0c860148321066914a619383da8a4f02940c483010a4b0db4291c3e507c5148615682fe87670fc41d9451f85ca06241e983d506dd0c6e0008029062e0f7c197431980020c6c18c451d878a0ec228dc32706e114661f2838e8a2f010c09b4515834a00040e38319079a0e02289c2ff0a230b84287c3e30a1b0f941e8450b819604c210ac1a90429) (ReplayFast.packedGroup 6 0xecc1748547063e0a8415c829906aa0a2405f80d4874b05ac15d830880d30934034439f854a03aa1cbc15f026503f62e6813480df0684294406b819604ba034c1ff00d201bc03580fd0b090e560ac852080d308f412f83a5074e0e4c28c856100d20f4a1a5c115092103f607e8560857f05cc0ca429b85360afa071c01f01c50bd6199834b0a8e01fc17a814685a7110c0e740ff8362093407f82d305ae0e5a1c5c58305f90e0617582a105fd0c962c4852081b7036c19282e486ef143c2b140af816e02bc01843758aaa159203bc09b00ed0d5e175839e86a7148c28c823d0aa216121a8c239047e0dca17bc23505ed0d16052823d04bd0ce6185854b04bd0c5e02283168657148c1ab425984b20c02194c0a70a8d0c6602d8132810f021c23742fb82d605b42a342f78342086a14fc29f05d60bfa0d5c1ab04390b6e154856284fb14e42c7427580b615fa060c269018109ae1d8826e848f00fc030422185a608462cb82de8417153c06041e580a604d20efc2b501d507660ac8186804700a41948022834f07fc10f416f809604ca0a5c26908fd051616b8274821f05442bb4101809e04ba07fc285076e0ed41c283f5043e0b5406240fd8a320e5207bc09f031103d608a82a90316149417f40f3835209f2075c5630a7e0b12063c0c1055a14741f482fe818b093418340c1855a0f32051c1610265023e15481110a19023602a844c80cf08f40ff824d0b0a0884033825e810b08f4293407386420ac4151823b070d012611e8248804f04342a14025804a10740248027010a01cc043c161087101ce0a082e707a2148c23b8101055201ca042c08505da0bac16a802508de009c20e814108f20b9c1e8851907b60d7423a84710802021c17b838f041e07640228387000204341358370810f009404282ed05d610740a0802708f20b9c1ed851b08de17541e8852306c211d423884010606090418a8329021a0dc40c3809d0046151c07e80f6810b009420e8141004e11e417383db0a3611bc2ea83d10a4614641ae847508e2100418082ff0476090408682a3055a0dc40c38315070e02741ba854701fe037c06d801900da03140d3800104060842038c5d50671009e0128049004e01c4174848680e3054420e847908ee01c4039c17b090501c60a082e707ae0cc41e88523079e14e4154811105fa0b1c11e81f308fa099c123848701ea163a02fc0c70a29009e060802580920094013842702ae017c21881df0831017e17782a90acd010629982de804f028c21440258092009401385cb00820584222404189c612fc0bd4027877600960a0804905ce0f4402f820b0552021c02080250a460bbc29b8300804b01140a082e707a20a740be83d906f614641ed832706ba0d841e7836505de0bec11e823b04820a8c0138025099e1324067816e804f10f40b084ab094205ea012c1410702009c0128015021e1712013c37306a20504013808f011901060a082e707a2148c17780f3010e082c0be82ef05f608f411d8241054601040f084cf03be1102020c14105ce0f4428c85b107b60c9c1ef835d079e0d941c08071010a00e400a85a101c201cc0758041063102b609582030659021e156820a804f009c05685b6810b16c41b98071010e0d4410880ad05b602240428146810f16c41b9831500e20d441ba80ad010e069a083c0fb06fd021e0a08345010e0e0a079c1570601023e1c080f3008a0c6409480e70296023c0a240f3870e01c404480850292051c073812b000102361c3835306560e0419080ad020e01c402280f3063101c60a08071070602320b7c1e503c605ba109c0550373033c09b416f84fe09ec0d0828b037212c2072c3fd087a151a024c049083a050423c80e5042605bc241830f08fa121c1a6c23d0a2105be154816e842705bc0a082e707b20ea41e8851907b60d741548483061e11f424382ad05620bec23a8471054603bc07880e1003200541098517049601b412f421387020dcc1bb838b034e07e42e1821282df050417383d10a4614dc08040e582de012420e814105ce0f6c28d80e5069a144424343c3814a06321a6c46f083a11e40ee82a30baa11d423884010476121c19cc10b0a8e02740b681888217042c0b5818682df012420e814105ce0f4429180e50203158c24340e5809203060ac846e8093012421480a30ab61062051c41f027a0b9c20f8155027a10941fd842105de0f3c1ed83d10a72146c29185ab05fe0c040ee823b086a05a42e78189030e0a4c2d381170a8d01260a082ef0b960d3420484a3097a138c17383cf07b60f441b2853906ba0c9c29183bb061e137427385a3018214dc18081dd04720a8c1c383810672039419080150786028c03a803f009103960b7810101ca03142be81448777050417383d10a460f6c28d83cf0a7212f4251840905de12440aa85ab0b5e175417f8301064207741dd83870462139c0b4858e877712440aa82ef05ce0f44291839f85460bfa1a6c14105de0b9c1e8852300be14dc180823d0a6a05842cc844e841705040f6c2e707a2148c060c2ef0a6e0bfa02fc14105ce0f4429183cf06ca0bbc202848d0912100c0ab82ff060208f40ee823b093e0a8c1c3834d00be0114105800102520eec060814b028a023c03f405f870e050417383db064e0d741e7836500be005403b80730072168407080eb0002)) (q (ReplayFast.packedGroup 6 0x118c11bc4f5027a0b9c1ed851b046e1122199c0f508910816102846b040a0ccc22f805308c204cc02083d5066b11540af8436808301041fa4333840a08240b181550653115412fc0f5086d081612f8329066614042a684e50972014c07f81b102660ae415d845102a2105425684d302be12140b483d5021a0fe41f983f70a36148c1bd83850316005c102809f0a8e08fc1de4333849a04f40d983cf07b60f441ec83930a72146c291837b033a0b340b7810b01ee0ccc115805302660cf4126844d088210fc144851103620ae411f8334867b0f5409e815f08ea120423982e90a220bfc0d8835705620cd611c80170a8d0cce09e84e1097a0a2428882b9047e08e42a3832d822e029c1b8416f82a215240a8816f08890ca6277825f027a06cc1e783db07a214e428d85230816130425284ed09b60ba402983a50266054428880f7047e08e419441f185ce16740f8425f84be09b60ac802884bf13bc12ec13d02b20d320c0c26d05720cb41c44103805208f40c040a98206097c12e85a7007602a20cfc1870312045c05541818b1e060412f419d833a067c252824d043d0ca61ab832905910c1e199833d00c10b4e01a80aa859b003400882248597167417042c9827a0996086818c848705440b740db827a04d406180da83eb0ba42c781f507c6118426d8155027a012211bc0f50b7611f20a9c0f502a6121a0a6c25f029a08dc1b940f782da03da0d3c24d034d08ce00680110b26102a0f8c44707aa10e206dc10d01b502ee11c823f055202ea0f7c48507aa0fcc29181eb872a079606784fc83c3012c29e416388c200a422f40bb82060dfc1834031817602c401841078526041a08dc0d102c604e200dc01b023502be00d80ae82f7006c0bd411f8036047a0e6c01b06f905d600d81748063006c018414d84be074c130401b803605320e5c3230779019e06685408037019c26c801b099a0ad4075c11501d507260d8821e8327050417340eb855203aa0c2c04b0b15053624781cb039a07242ad82d2824f01741124067839607340e48151076204ca017c159018d00b60c2817f0671006e26a83cd09a207ac0f880670596006c213802d028204fc22e8121091d00b600d842703e207ac1e684d100ce0b2416584d5039607340e4802d098e00bc247819309b20b9c17483d105a6148c093847702ae012429084bf0996016429e41278392072c0e682d305d2161c1ad84bf078e0ab406784ca805f0414052815906e100b600d842703e207ac1e684d100ce0b24165810509aa128420381e1061e123c26c82e902b20b8c0f7851106e20f3c1ed83d1014202741c985390a36148c0ec856306ae05ac1588547064208ec1ce83bf04ae12fc1218227038a08cc11884c309660c1c10f81b10579006e0f881eb079a134403382c9059613540f2830f091e136400d822d029a07c40f583cd09a20b24187802d059600bc093414d89660ba40ac84cd029a14bc265401b839607340e4826508ba0b4c05a804b003601f2132c02f005a036409341ef83d607bc2888371046a026c13241e583e207ac1e684d100ce0b24165807103260c4a038c04f0265019e26a82cd00ce05641e084d100e2117414682910996133425984d9029b0ab41ca851307ce04fc1d7842704de159425f80c303c901c609e83c10942101c0f081cb039a0724170851307b60f4428d85230602077426c8335097e08ec16985bb06ae053403880f5084d0cd609e82e107820f442918301046a131c086813d05c20f6c1ae851b039607340f581ef0392061c0c68169013605341328229044e109c259801901c20b4c0618334859b0b3426c433580b20cd2172c0a706410b3612b806702fa0f3426881eb03e20c4c16684d505ca05f4017802d00d6132c146812680d701ac17042e5827a117414684cb03230b7c035c159069d019e26a83cd09a207ac0f8848f00ce117414682910242132c26684b3059a0c3c26c84c705be0f4428c854f0a46099c03584bf047a068c0c8839a80d7099c02d806a84cf05442904191874209ca033c4d5091e0ff41f884270322131c26184d905ce0f641d483d10a320f3c1c981cb039a0724169826700ce12fa133c0590145064626881eb079a07c418782cd07e2109c1fe830f05ca0f4429183db06ba136408281eb03de0ed415684cb051612cc00c80e1018603c428882350262064413343fd8282109c1f8c1cb039a072416983df8096028a1e9c3230a410f3626a829d09b214dc1db43c185d213621ddc1130a8d0ede1918562876b0ba40e581cd03d607bc0e482fd046a0b4c05c82668763015416943ab827a144a1cbc15903b20e2e292852086bf0d7c2b2438987e60c221bbc37705c10a9627e82a50a0907d61748556802f005c0fa4379808a0eaa1afc2b507810d3e2878520842308f4108431f855a03241af41038616040c183427d8a32148c1c5406386660cf403141b78b7e09f41b541b3827a0b9a07ac04b072d02ae1a780aa8127056407a4029847a0ba418083e10a7203141c981ff049a087c1f38391041a0fac1d481b70aae040c2b0809303d2003412f825d00760c7c1bc81b303a200a41c482b503f101c609d80708637079c2ca40e58882039214cc3ff0635039e09480e6839f04ec2ea414d88ee073a073c2ef01ce053207ec0cb01f90a26174830681ab05642a940bf84d2) (q (ReplayFast.packedGroup 6 0xde1f28134803f0e54156826a802700f42b98013003e04f4233401f8a02004e01e8069001a04c409c8013007e14bc006832300f208b400f8037072a13ea03cc395096d00fe25c8505007708b400f8037852207ec0da81c2802704e401e852f02720364174803d00d200340a182df079e0f6c1e883d9072614e428d854f0a460dec03d858f06120e9415c8233006e02d402580bf03fe06c4111803f00ba090403c8013037606f40cd831b022600ec0ac818a817f0e542754037889610f422381a304de06c41288253055600dc05f41438272036403484fd02860d8c1ca84d3095a0ba41f083e70a720ebc2c7830904de0ae415581c704a213ba09cc03d0272051409e814d83c210da0a2c1e108a104e609c839507ce0ebc29980c105be11aa09cc465027a13f2098c2e9078a0fcc094c523024f056416d410583fe072201ec03d0151040e11d830081270324153835e80d301a4049807081a7032c235409382d2024c069810302be032c22a4103819610da069c169027a1214062c15f08a1024e296806982d2031420e400d801a01a407e846280d305f40068009085604ec034810d072e13cc2e6853c810b02841974069801a05a423e853502be112201ec13b027a10ca006c093018601a401e82e9001901a6034803d82fa0024219823d012a072a006c00d0a620212006c0a5047a0ba40b5816d01a604d409885b3068a098c0218151049a0d4c2ae836d0682080c1e18571007a0032049c17d0125018e1ff829902520bd2006c00d00c5036e15482c481a708f41d385230a6e0ef2062c09f0831025620c80550795024e00480d3012605fc04a8069827e01a42774095886608f40e540938626036c052813f0276134c256841508d60ba411e81590672024c1de824f0a0a0f841f683eb0a72146c1d483090316098c15981050212044c0f98095018a0b3a06dc009086608f40ac81ca81ab01542bf40d382b20d3412c40c5851a13f204fc15f000a161a04ac321071a08f4174813904c602542a381f90542068c04f82fc812b0aac2c881d103aa025205dc043037102a620d80a90afd02b6149837e8153015420c40a786ae0eea04fc3e7012b0ebc1c88145041901ee0f481e70619018604f82e4808f04340ec402f807602aa004c02f0b0200bc004849f08da1424029813302a213dc229813d09ae12bc20b80f5090e0b8c177810d014e0f6c1e883710a36148c04f85ab06ae0c041a8832e805f0024273804f0afe00ba01fc1ff03620b7c1e783d107261464111821f041e025401f8247008e0cdc19d402f81aa00262b98008802f06c416f8017079d00b6134802e805310dc2268269018d005e1c9812701a500260048463046e1252004c06100ca0024246848908061274249824d002e1244029813302a20b7c17483cf07a20f6429c8523075202a42b183570175005e1268403091a0194174823d05be0f3c1ec8539075202a2004c00909de09740298135049607ba004c04f002e00242308029005a04cc0a8843702be11541ea83f30a460ef4290823508ca06bc10e402d85d21184126845f02c608f4016402988c20b8c1e7853907aa0ca2004c13d05c201ec09e801703e20f3c29c83d10a4600a41a683bd046a02b410e8009026902b60fa816908f100a60a8815506b600a423c40a7827a0cb203dc13d05c20f4429183db0a3604f403d80db02de03dc08580f50a220b241ab8239047e029c072407b81ea111a030c061092a13d423184e9066611f403284c5081a05a4179813d02aa0b841e783db0a72146c1d2830b04a6067a030c10300c2012c21d406182061274244848d002e054c237849300c2124409a80c3019e125c16f83d10a9e09cc0d0821880c30934179806505be0f3c1e883d9072614e41d485a3034e1584062828300ba0ae4056807b00c2026c0a6833a82a7040c07a843a8207040c0a9820500a6121427783d507e6148c0f58134840b040c02981530266097c0a8813d04c2089423a840108e20812130c13d0b7a11ea12fc45508c201041ea41538206014c0a9824b81ea11420e0c0c109f906760d4828b0381054e12f813301ea054409e82e7079e0e4c0ce8447049a0b3422082048207013c125402982060b8c09e845508c205540144103879e0f6429c83a90206054c0fa424b84960976272825984da13ba125c24b08be12f420484a309b604f40b782048497097423083cb0051036e12680da844b0b2c1ea420585d209341718511079e0f6c1ec823f047214e428d83a9074a0a2407b82b90a8e029c0c6803d04c1054e0b4847a8273092c2dc411b85ba0d9a081c24d0205034e29c80d281ff0c8c18040db87b20ea41e785390205005e2b9801681a70e4c1d9821f05aa0b5c185811b050d03460688138802f03fc281846d093e142410284e708a613c411584bb0362014c099815109ee04f417383d10a460f6c28d84d7082e01940a980f501b6121c06982ef02ce005c12c82c8840b03fc06ac509093e13dc11e845308da04f417383d10a4603d406a848681ff081424e82050932125422b834f092208ac0298493091604cc07f846f040f057c21d40ff81fe0aec12681b10082100c24680650b460b7c00bc3cf07b20e4c1bd821f044a005c1038306869f081424a8403091a019416f83cf07b214e41d482e9047a124c12680a8867b013c29e4205840a) (ReplayFast.packedGroup 6 0x5640098026801f00440078014801b05f4004800d08510046000800f002100b601684df001e13e2016c15900d2009e000802185d20ab42894001805a00840ac8035000213d4277824d004e06dc09d846b08a2033402c8134804f00b40108169013e1212010c4fd006a000427a802d05d2009c054400180420564000802d05d200d401d806d08d604ec03d85050286140203dc22703f606d40ce406d82d21214010809f005900ee14780cd01e5008627e806d005a008401d80a88043056429083ed0a3601b401682e902d212140548159021a0c7c0c680210136114402c824502be020a036c035018a00b601684e5026204e40368159000203ac282828b008e0db42918563053a033c0d6406d82d201ec242402d89ca003427284fd027213bc0ff803504ae03ac17484d3082a12b4016853708a204540af848502d214841cb810907c20fb41f3811306ca14e428d83270722163c0c485af04a20214190834907460efc073807f02560de4022811b015a090403640e783fe052407380e9062e075a016c2e9005a1402070c15f0889035e1748346818b04ec054c27508d5022e2b183bd03ba08c4083403d847202a200fc0cd0b0d000600f803d000208240458485006a11ac26984ad09de05540b4813b0b760dac1b685390a460f542c78251017f158c1de835703ba0c72000c4e509de00d4174808b090a05a4235813b02aa12e400c84d3082a12b408685bb06d60db41b785390a460d0c1ac858f0ac60ef41ab825103ba02a42d08373000202141d2850080030e0c022800081530ac41518386813f114404ac15f019e14aa045c01f00f7054c228407982be06e200fc07909fa12e4280801f04ea139203cc46b097213f403c8035027600ea03cc4fd00f200d400c813b03060e54195839880f305641c58159006a04ec132406f82be0d6a013c13b02b20ab40134051855a0c9201fc051035500ee0868396806b00fc01a843309ca160423540358a020ba401f803509ca014c09a802d03c900d6174803f0852106402c802d024d00562b98466802310bc00682570272005400882e2802b03d4226401187b6146c1e78539090205a40aa85ab00f5003e01f809f001e004400a857302990056007800d002a0ba401a81590076003412b813905c20f3c1ed83d107260ecc29c851b0a4616941d28079046602fc08281b101160c140b4814b050900d609c845b07fe116422a816902aa00a606282e0802300fc04f800f01ea15cc21b400f812a04e4171800f05d204e41ed851b07a214641ae83cf0a72003412b85a50022011c085816d02d210e4025813501860434164800b01c1004609c810b001a095c07a810d008e0b24289816d00160a740708447018604d4021806f04fd003e174813905c60f3c29c800d04ae1694007802d081e11fc0b480d6801f062c09c82e3079e14e42d283b301b2003412b8269001e035c014813905c60f442a78101018609cc0d28523077a0e0411d8034801f00440078286806b04e417183db0a36042c1e8854f06ba0f3c1c9816d0202030c139819b06e608cc1978117031a00d4070402982be00a204fc03f015204e4171809505d2106421283fb001a095c09c80d702d2027c20e41278a7a10b208dc30906160af40e28297052a09542af81ff023500fe2808129086603ac006812f028a00fc00f8126828b12141798155001a04e4235814506160fe428d8046828b11ac219850109a6105412b817f06da05142a781c0825f05a42428129849610ca093c52f09f9046604d83ee822b015409740eb8582005203dc07b08221204179830b011706240c380390115018e22d8062814f042405340938222024a056c2f10301018e22c8062814f0564053402f83c600ba00ac0150a0a12ac2678413027202b406fc2e302b2031617483cf0a720c241e8852307b6146c09c800d04ae03140c380fb06d103161de823b04820ba409c82e3079e0f6c29c851b0b1e0c240c3825301f6029a056c01502d2058c241406d8b5208042e440158272005403640ab86e2028417d406d82b204540cf4015802a04a40b48485018a142a00ac0ab02720ba400a84690956141403682e3079e0f6c1e885390a36148c0ac81cf0a22042c2b182410476037c056830881bf12ac267841305460bea036c15902721414218846900da133c20982e9001a095c17080d7879e0f6c29c851b02fe0c2a036c169090603d422740158272068c06f80ab027203ac09c800d04ae00540b78046802b0ba42698415023205ac0b68159024e0fb428d81cf031a0f741aa83e707220fb41ae82a9011e01b400a85a101ad037e09c80df034703ac23540df8272037c07581a28017002c16941a3867a10ca06fc13901d6037a094c13901d70b8409483d081bf04e4006825709fa0a940ac84d3082a0464174839f0ac6143415b83ed0a36061c0c6816d005d02ae09c80eb08d2141417183db0a36113c04f85bb090502560a880710129021604e80848117022c055406d87da0f9c1f4835d07220cc406f82c7002b002c03685b5002901f6027807c833f05bc0c3418b81ea112a00ac015003207da0bfc10b0312022c0cf416f8a4a049a0b1c09f089d03ae15a80ea82a7057c29d40eb82b203aa0a1c119079104e609c8142825f034c0974143802604fc09d80d3026904e6009813f07c904c6235803d819a)))) (q (q (ReplayFast.packedGroup 6 0x14423c815900421112028c5bd000100c600d8031019a0a34022c099050100ce09f80a68063006c248815900020a7417483ab08be0334055849102b2000414e83768057055c222804508f1006e03780310852139400d814109be0324054401b88be00cc25a801b00a2048c015405189ce139426f82df07a2148c02883950921014600d84df0242047c13381948063019401984b50036139c00884910062117c14881210196038a018c0650022124426f826900360324018815100a100ce26d84e709ca137c0198191092100ce272801b006601e42224033849a005a00dc01b09c9008e29c836502ae0ba40648111011e031c18f807f05b200cc2cf80630045006e042847909be138c05680af02e60afc0cb805f0036117c273809300dd02be24884df09ce022400840ad810a038423c4085810a138a055c13f026a013c2144021800204f4010815309bd02a61568374814f0cf42144091867a13fa03cc161012205ea00fc159003e063200ac01500f100f600a803c803f005400f400b802a002a051c015017d018600a8060804700540114031806205ea04cc00702ed01060a08382802b134c26b8041002900260bd80a30012073408f819480c70bcc031405f8132017a01fc22b007d002605e8008814702cc00440a1845a002204fc2450011027605a8008812f0c3c004409584520022048c0b900110236113800881170d2c271407985c614441ed83d1047208fc28d852301ee029a02fc097029d0026004842b00f2125400984dd09ea04fc0ac80fd08c60b8c1ed83d10a36017c22484f309ee16ec04a847c811304fc035408585de0222004c08500110226191833e80e701cc16f408587be1122018c03101620732018c17b032a05e4018407988921734051404582ba011405b80af02ea01e2022c197033204940ba402b83fa00ac14882cf0536011203cc11d032900160ad80050ad501be046813302a204d4280806f085e032c2338141010901be03783df089901be281849900de1384007c013001d01be02d8501093201bc2178133026a16040a880cf08ce13e409e807880e7017c1e8406f8932140409f850309520b84039844d00de1202042c079019e13e203cc05f0ae9007e17083d706620f4429182a9053e144c18182c705da096c00f403d860200f417f405f8a46153c064802c805300a424b81e100bd00a60148491047a021411082df04160f4202fc0850052124411e80d908061234244841f004e0f1c16a82ef05d60bb4171846f07a214642a7827d06f20834021807900be125a042c029092203642468489055a0a8c1588497010a0224013808b00920544109408b847a0be417682e3062a16b41c74089855a125c12180890052124411e80fe810b0ab424b81e1010902260258088810b0ab424b8029092208f406c841f004e0b9c1ed83d106ba148c02a808506020226177807908dd021607780f10af100a606c8089004e0b8c1e8854f00b2021401480d9004e01640d4821b046a022c2cd849e81170a7415482790516126a042c0d90112009c02c825705ce0f44291808502a2057c23782ef060208d41178216810b0364044802705ce0f4402c854f037200a624b8029055a021417b82768113095c0044085844209c203fc2af01f2076c13b407b80b614f2039c16902aa01b617483cf07b60f4429c851b0a46163c18481870ac60b0c0454069801a00040be8275004d0036006842880170224005406382e2051c048830a80af015c10d402d855a15b2014c4970192115a013c02708ae050420f4027827e04f420d401f83a60c72009c5370026007c09f8508803f00b400984af09ae105c01382e300520f6c1e8809d003d01160fe82d08053009c28f401f8a36148c0c38029003e029a01dc0d508a500de06a844e806b034c01b4027804e004c016813f090e05940b382e70026121c1778155095e135c20b83db07a2146c291801f0602090401a403987ae0cc406d4035827e0d5c05385d30a8d00b600985088053090401440278026009c29a402985620c0a013c15f08a5007e1768102802714dc000813f05c60f6c28d801f0312027404d81870072004c1e78539002a0f442918519064e0d94104806505d214442b18309046a08ec12080fb052600942e48043008a0e542e3817700c6115200fc013000204fc17183cf0a72005429b8169080211c4288823b048205b4000813f05c60f442918357014e02aa009c537000204fc17183db0a36004c0c4809d030e00e41e78539002a0f442918519064e0ba42888563061208d411d824101f60a4c2e480e50086057c08c81368027000409f82e3079e14e400a801302d605b429b83d10a4614641ed83270a3614441ab83950476090400f80a101ca17242e3815f0086156200fc357031a044c072801f0b8d005617485a48027004c050816b02da14dc000813f05c60f44291851907b60c9c2888357072a08ec12080e50b8e17240af80ba802705ac0b68537000204fc17183d10a460f6c193851b031a16dc164811308b6116428880730ac5003e007800d82b2109421083fb0002004c0148419002205a420e800d003e106a006c10d02d210740b5816d083210940008013001a095c0af82e307b6146c1ae82c900161512008c1590022137c29083e70a660b7c000401180221324253840f0002004c01680de8023) (ReplayFast.packedGroup 5 0x6c1888159001604fc174828d019a144c14e804480170cf4005404380aa001a01ec083000d002604b800880770f940994029893a00a422b403380021272018c0310056115c000801480631184003816108ae009c19a803102a2116417183cf07a214e4291801507aa05a42c78251014500c60188209001e0052018c02b08ad00b60258006804f05f4013804f05be0f442a785230a7a119409a813301860544016402f813a001a002c005090900ae0b08006804b0134003401f813e001a00ac015000e00ec01983df093d00560038509007611b416f84af086a0054283855b093e004c00f402180b2001a00cc55b000f006422980250896114400382e707a2148c1334019805604ca003c007088a1144010843702821064029813302a201cc00c402b800e016c2224025800e01ec222401f827a0f6c28d810d003d008600382750889001e003843b0412003c2294019867a112a003c45108a6001c010801900e1008620c817d004200ac29a4021800e114c010845102ae07b41e98141089615ec21b402188a2001c229801982a20eda003c2ad089614f401082ad08960aa4227815b02a20a7422982e9025a010c2288209009e001c20c8281051a0a2c16f80ff086e10fc1ed823502820064193807700490086156853b0895005601e8015014a011a00ac4530a12005401d846d004200c427f4015805e139c00a8453035e015a010c49f012e01e200ac01500260084273403d8a1200ec236819307b6146c01e8047893e156c229403d82b20b22017c013002b127c04b807908a5003626f8051092d002e0ac806900160fec210800105c200341e8852307b6146c1748015007a01840c6400d879e14e417483a502d601b2005c05d083601a400082e107b6146c023815902160b241e8852307f6002c0b6802f08320034290842d07b20dec1748249046a017c21181bf0342015a02ec00102b201a417083d10a46148402e842c80bf023410a405d80ce0032028c0130859010607780ed0ac9008e0ab80d707c20fb41f38361075e008a019c0910a1211b4018c13d05ce0f442a780c100dd00a6014843a8057021c0ad82068043027c229401b80360084045849102b2138c154806f03be139a010c55b0889006e273801b00421394174803108be00cc145802b00a20cf425a84290282064c00c83db01fe0c9c1ae8235004a026c02080750086017409a81330186063c06880dc80a3056c0bd82bf00be0732019c01b019e006c272803108be00cc214814100a205441dc844480a30ddc14e827a806700840c2844480630084272801b019a0a34015827b053a0eda010c01b09220004019803108be)) (q (ReplayFast.packedGroup 3 0x4c2c6400389fa0564005846502fa0434003842d02760034171837107b6026c28d8003002211fc2dd84fe8007000c09b400b82fa00342bf40078ae613f400384b7002a01bc00784eb002e0934012400782fa003427e8159004e007c003800b00920bbc23f80110265001e2a4822b007e001c00e401f805e028400e400d805a0084006401382fa004c00d80a5003d000e001803c801300ac0044025812a009400f8216803b007403e40078102001a013c13d004d003e007800a8037002c248401182be001a005c0150002002c008808909bd002e000800b027e006c22f819307b6146c2dd800702a611e200dc17d0002) (q (ReplayFast.packedGroup 2 0x240378015000600cc15683d3021e0eb2007c00f0032126a007c0150006009c035400d80320034005801b0632005400181510a420f9c2998275006206cc014400d802a0ba400182ad0422002e00a8001093a00ac01d4007856a00e416f40038a6a000c01584968007001c216800b08ca04ec27e81590006) (ReplayFast.packedGroup 1 0x10c29e800105be0f442a7806f002a0ba40008003001215a4020800680030054000849d0012000c20a803500460012004c009001600dc0074009801a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462697 : (runProg 5 (evenMask 217) (s2462697,get4 s2462697 0) p2462697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h22 h44 h52 h58 h62 h64 h66 h90 h91 h92 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462697 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u57 Z2070 57),Z3907,(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z694,(R Z2593 u122 122),(R Z4060 u115 115),Z694⟩,⟨(R u7 Z1148 7),(R (R u62 (R Z3181 u58 58) 62) u64 64),(R (R Z4159 u115 115) u124 124),(R u7 Z1148 7)⟩,⟨Z1609,Z3665,Z1609,Z1609⟩⟩,⟨⟨Z247,(R (R Z2193 u44 44) u59 59),Z3946,Z247⟩,⟨Z775,(R u62 Z2758 62),Z4082,Z775⟩,⟨Z1226,Z3328,Z1226,Z1226⟩,⟨Z1712,Z3756,Z1712,Z1712⟩⟩,⟨⟨(R u1 Z398 1),(R u62 Z2346 62),(R Z3969 u14 14),(R u1 Z398 1)⟩,⟨(R u1 Z830 1),Z2859,(R Z4116 u107 107),(R u1 Z830 1)⟩,⟨Z1414,Z3433,Z1414,Z1414⟩,⟨Z1865,Z3827,Z1865,Z1865⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z2460 u44 44) u64 64),(R Z3991 u107 107),(R Z514 u27 27)⟩,⟨(R Z996 u52 52),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R Z4135 u115 115),(R Z996 u52 52)⟩,⟨(R u90 Z1538 90),Z3534,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z1958,Z3873,Z1958,Z1958⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z2117,Z3921,(R u66 (R u65 Z71 65) 66)⟩,⟨(R u7 Z713 7),(R Z2620 u59 59),Z4065,(R u7 Z713 7)⟩,⟨(R u22 Z1184 22),(R (R Z3233 u59 59) u64 64),(R (R Z4166 u124 124) u127 127),(R u22 Z1184 22)⟩,⟨(R Z1629 u64 64),Z3689,(R Z1629 u64 64),(R Z1629 u64 64)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z2262,Z3951,(R u7 (R Z317 u5 5) 7)⟩,⟨(R Z779 u14 14),(R u62 (R u22 Z2768 22) 62),(R Z4093 u115 115),(R Z779 u14 14)⟩,⟨(R u57 Z1253 57),Z3372,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1752,Z3762,Z1752,Z1752⟩⟩,⟨⟨(R (R (R Z465 u2 2) u14 14) u26 26),Z2383,(R Z3973 u14 14),(R (R (R Z465 u2 2) u14 14) u26 26)⟩,⟨(R u22 Z877 22),Z2906,Z4120,(R u22 Z877 22)⟩,⟨Z1471,Z3443,Z1471,Z1471⟩,⟨(R u101 Z1889 101),Z3835,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z549,(R u57 Z2490 57),Z3995,Z549⟩,⟨(R u22 Z1032 22),(R u62 (R u57 Z3106 57) 62),(R Z4140 u107 107),(R u22 Z1032 22)⟩,⟨Z1557,Z3613,Z1557,Z1557⟩,⟨(R u37 (R u7 Z1974 7) 37),Z3877,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z2141 u44 44) u58 58),(R Z3929 u115 115),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z720 7),Z2692,Z4070,(R u7 Z720 7)⟩,⟨(R u22 Z1195 22),(R (R (R Z3312 u124 124) u126 126) u127 127),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z1646,Z3710,Z1646,Z1646⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u37 Z2278 37),Z3956,(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z790,(R u62 (R u22 Z2773 22) 62),Z4103,Z790⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z3385,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122)⟩,⟨Z1773,Z3780,Z1773,Z1773⟩⟩,⟨⟨(R u66 Z481 66),Z2394,(R (R Z3977 u14 14) u124 124),(R u66 Z481 66)⟩,⟨Z917,Z2911,Z4125,Z917⟩,⟨Z1500,Z3470,Z1500,Z1500⟩,⟨(R u37 Z1906 37),Z3859,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨(R Z569 u44 44),(R (R Z2563 u52 52) u58 58),Z4051,(R Z569 u44 44)⟩,⟨(R u22 Z1094 22),(R u57 Z3116 57),(R (R Z4146 u107 107) u127 127),(R u22 Z1094 22)⟩,⟨Z1569,Z3619,Z1569,Z1569⟩,⟨(R u101 (R u71 Z2000 71) 101),Z3881,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩⟩⟩,⟨⟨⟨Z161,(R (R Z2167 u105 105) u122 122),(R Z3939 u14 14),Z161⟩,⟨(R u71 Z739 71),Z2722,(R Z4074 u115 115),(R u71 Z739 71)⟩,⟨Z1200,Z3321,Z1200,Z1200⟩,⟨(R Z1658 u92 92),Z3722,(R Z1658 u92 92),(R Z1658 u92 92)⟩⟩,⟨⟨(R u7 Z342 7),(R u62 Z2332 62),(R Z3964 u14 14),(R u7 Z342 7)⟩,⟨Z800,Z2817,(R Z4111 u124 124),Z800⟩,⟨(R (R u91 (R Z1388 u89 89) 91) u92 92),Z3420,(R (R u91 (R Z1388 u89 89) 91) u92 92),(R (R u91 (R Z1388 u89 89) 91) u92 92)⟩,⟨(R (R Z1839 u44 44) u52 52),Z3801,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩⟩,⟨⟨(R u90 Z485 90),Z2439,Z3985,(R u90 Z485 90)⟩,⟨Z970,(R u57 Z2927 57),(R Z4131 u127 127),Z970⟩,⟨(R u62 (R u22 Z1515 22) 62),Z3510,(R u62 (R u22 Z1515 22) 62),(R u62 (R u22 Z1515 22) 62)⟩,⟨(R u37 Z1911 37),Z3863,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z2588 u113 113) u122 122),Z4056,(R Z593 u92 92)⟩,⟨(R u22 Z1102 22),(R u62 Z3167 62),(R Z4153 u115 115),(R u22 Z1102 22)⟩,⟨(R u91 Z1584 91),Z3645,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2034,Z3886,Z2034,Z2034⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R u57 Z2074 57),Z3909,(R u66 (R u65 Z67 65) 66)⟩,⟨Z704,Z2606,Z4061,Z704⟩,⟨(R u7 Z1149 7),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R (R Z4161 u115 115) u127 127),(R u7 Z1149 7)⟩,⟨Z1614,Z3666,Z1614,Z1614⟩⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u14 14),(R (R Z2194 u44 44) u59 59),Z3948,(R (R (R Z269 u2 2) u5 5) u14 14)⟩,⟨Z776,(R u62 (R u22 Z2762 22) 62),Z4085,Z776⟩,⟨Z1227,Z3331,Z1227,Z1227⟩,⟨Z1726,Z3757,Z1726,Z1726⟩⟩,⟨⟨Z440,(R Z2351 u14 14),(R Z3970 u14 14),Z440⟩,⟨Z864,Z2863,(R Z4117 u107 107),Z864⟩,⟨(R (R Z1418 u26 26) u27 27),Z3434,(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨Z1869,Z3829,Z1869,Z1869⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z2461 u44 44) u64 64),Z3992,(R Z519 u27 27)⟩,⟨(R Z1022 u92 92),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4136,(R Z1022 u92 92)⟩,⟨Z1553,Z3586,Z1553,Z1553⟩,⟨(R u37 (R u7 Z1962 7) 37),Z3874,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2124,(R Z3923 u107 107),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z714 7),Z2685,Z4067,(R u7 Z714 7)⟩,⟨Z1187,(R (R Z3234 u59 59) u64 64),Z1187,Z1187⟩,⟨(R Z1630 u64 64),Z3690,(R Z1630 u64 64),(R Z1630 u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z2264,Z3953,(R u71 Z321 71)⟩,⟨(R Z780 u14 14),(R u62 Z2770 62),Z4095,(R Z780 u14 14)⟩,⟨(R u57 Z1254 57),Z3380,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u66 Z1753 66),Z3763,(R u66 Z1753 66),(R u66 Z1753 66)⟩⟩,⟨⟨(R u90 Z478 90),Z2385,(R Z3974 u14 14),(R u90 Z478 90)⟩,⟨(R u90 (R u66 Z904 66) 90),Z2908,Z4121,(R u90 (R u66 Z904 66) 90)⟩,⟨Z1472,Z3446,Z1472,Z1472⟩,⟨(R u101 Z1895 101),Z3837,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨Z552,(R u57 Z2497 57),(R Z3996 u124 124),Z552⟩,⟨(R u22 Z1083 22),(R u62 (R u57 Z3110 57) 62),(R Z4141 u107 107),(R u22 Z1083 22)⟩,⟨Z1562,Z3614,Z1562,Z1562⟩,⟨(R u101 (R u71 Z1988 71) 101),Z3878,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z2143 u44 44) u58 58),Z3931,Z141⟩,⟨(R u7 Z722 7),(R u37 Z2703 37),(R Z4071 u107 107),(R u7 Z722 7)⟩,⟨(R u22 Z1196 22),(R (R (R Z3313 u124 124) u126 126) u127 127),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z1647,Z3716,Z1647,Z1647⟩⟩,⟨⟨(R u7 Z338 7),(R u37 Z2281 37),(R Z3957 u124 124),(R u7 Z338 7)⟩,⟨Z794,Z2806,Z4104,Z794⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z3386,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122)⟩,⟨Z1788,Z3784,Z1788,Z1788⟩⟩,⟨⟨(R u90 Z482 90),Z2401,(R (R Z3979 u14 14) u127 127),(R u90 Z482 90)⟩,⟨Z924,(R u57 Z2923 57),(R Z4126 u124 124),Z924⟩,⟨(R u22 Z1502 22),Z3475,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u37 Z1907 37),Z3860,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨(R Z570 u44 44),(R (R Z2565 u52 52) u58 58),Z4053,(R Z570 u44 44)⟩,⟨(R u22 Z1097 22),(R u57 Z3118 57),Z4147,(R u22 Z1097 22)⟩,⟨(R u91 Z1580 91),Z3620,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2011,Z3882,Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u66 Z181 66),(R (R Z2168 u105 105) u122 122),Z3940,(R u66 Z181 66)⟩,⟨Z758,(R u101 Z2729 101),Z4075,Z758⟩,⟨Z1213,Z3322,Z1213,Z1213⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3746,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u7 Z343 7),(R u62 Z2335 62),(R Z3965 u14 14),(R u7 Z343 7)⟩,⟨Z801,Z2824,(R Z4113 u127 127),Z801⟩,⟨Z1411,Z3424,Z1411,Z1411⟩,⟨(R (R Z1842 u44 44) u52 52),Z3820,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩⟩,⟨⟨(R u90 (R u66 Z486 66) 90),Z2450,Z3988,(R u90 (R u66 Z486 66) 90)⟩,⟨(R Z992 u52 52),(R u57 Z2928 57),(R Z4132 u107 107),(R Z992 u52 52)⟩,⟨(R u90 Z1527 90),Z3512,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u37 Z1912 37),Z3864,(R u37 Z1912 37),(R u37 Z1912 37)⟩⟩,⟨⟨(R Z595 u92 92),(R (R Z2589 u113 113) u122 122),(R Z4057 u107 107),(R Z595 u92 92)⟩,⟨(R u7 Z1139 7),(R u62 Z3178 62),Z4154,(R u7 Z1139 7)⟩,⟨(R u91 Z1585 91),Z3658,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2054,Z3895,Z2054,Z2054⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R u57 Z2076 57),Z3911,(R u66 (R u65 Z69 65) 66)⟩,⟨(R u7 Z707 7),(R (R Z2615 u52 52) u59 59),(R Z4062 u124 124),(R u7 Z707 7)⟩,⟨Z1182,Z3231,(R Z4162 u124 124),Z1182⟩,⟨Z1618,Z3668,Z1618,Z1618⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z2195 u44 44) u59 59),Z3949,(R u7 Z303 7)⟩,⟨Z777,(R u62 Z2764 62),(R Z4087 u107 107),Z777⟩,⟨Z1228,Z3335,Z1228,Z1228⟩,⟨Z1729,Z3758,Z1729,Z1729⟩⟩,⟨⟨Z444,Z2368,(R Z3971 u14 14),Z444⟩,⟨(R u22 Z865 22),(R (R Z2881 u52 52) u64 64),Z4118,(R u22 Z865 22)⟩,⟨Z1469,Z3437,Z1469,Z1469⟩,⟨(R u37 Z1885 37),Z3830,(R u37 Z1885 37),(R u37 Z1885 37)⟩⟩,⟨⟨Z546,Z2483,Z3993,Z546⟩,⟨(R u22 Z1025 22),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R Z4137 u124 124),(R u22 Z1025 22)⟩,⟨Z1555,Z3589,Z1555,Z1555⟩,⟨(R u37 (R u7 Z1971 7) 37),Z3875,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z2138 u44 44) u58 58),Z3925,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z716 7),Z2686,Z4068,(R u7 Z716 7)⟩,⟨(R u22 Z1193 22),(R (R Z3236 u59 59) u64 64),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R Z1632 u64 64),Z3696,(R Z1632 u64 64),(R Z1632 u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z2267,Z3954,(R u71 Z322 71)⟩,⟨(R Z782 u14 14),(R u62 (R u22 Z2771 22) 62),(R Z4097 u124 124),(R Z782 u14 14)⟩,⟨(R u90 Z1331 90),Z3382,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u66 Z1754 66),Z3776,(R u66 Z1754 66),(R u66 Z1754 66)⟩⟩,⟨⟨Z479,Z2388,(R (R Z3975 u14 14) u115 115),Z479⟩,⟨(R u90 Z905 90),Z2909,(R Z4123 u115 115),(R u90 Z905 90)⟩,⟨Z1473,Z3449,Z1473,Z1473⟩,⟨(R u101 Z1896 101),Z3854,(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩,⟨⟨Z557,(R u57 Z2499 57),(R Z3998 u127 127),Z557⟩,⟨(R u22 Z1087 22),(R u62 (R u57 Z3111 57) 62),(R (R Z4142 u107 107) u115 115),(R u22 Z1087 22)⟩,⟨Z1563,Z3615,Z1563,Z1563⟩,⟨(R u101 (R u71 Z1997 71) 101),Z3879,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩⟩⟩,⟨⟨⟨Z158,(R (R Z2164 u105 105) u122 122),(R Z3933 u124 124),Z158⟩,⟨(R u7 Z723 7),(R u37 Z2712 37),Z4072,(R u7 Z723 7)⟩,⟨(R u22 Z1197 22),Z3318,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R Z1654 u92 92),Z3718,(R Z1654 u92 92),(R Z1654 u92 92)⟩⟩,⟨⟨(R u7 Z339 7),Z2329,(R Z3959 u127 127),(R u7 Z339 7)⟩,⟨Z797,Z2811,Z4105,Z797⟩,⟨(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z3390,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122)⟩,⟨(R (R (R (R Z1817 u67 67) u97 97) u107 107) u115 115),Z3787,(R (R (R (R Z1817 u67 67) u97 97) u107 107) u115 115),(R (R (R (R Z1817 u67 67) u97 97) u107 107) u115 115)⟩⟩,⟨⟨(R u90 (R u66 Z483 66) 90),Z2404,Z3983,(R u90 (R u66 Z483 66) 90)⟩,⟨(R Z938 u27 27),(R u57 Z2924 57),(R Z4127 u124 124),(R Z938 u27 27)⟩,⟨(R u62 Z1504 62),Z3501,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u37 Z1908 37),Z3861,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨(R Z571 u44 44),(R Z2566 u58 58),Z4054,(R Z571 u44 44)⟩,⟨(R u22 Z1098 22),(R u57 Z3123 57),(R Z4150 u124 124),(R u22 Z1098 22)⟩,⟨Z1581,Z3632,Z1581,Z1581⟩,⟨Z2029,Z3883,Z2029,Z2029⟩⟩⟩,⟨⟨⟨(R u66 Z182 66),(R Z2169 u122 122),Z3944,(R u66 Z182 66)⟩,⟨Z764,Z2753,(R Z4076 u124 124),Z764⟩,⟨Z1217,Z3324,Z1217,Z1217⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3749,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u7 Z344 7),(R u62 Z2341 62),(R Z3966 u14 14),(R u7 Z344 7)⟩,⟨Z804,Z2829,Z4114,Z804⟩,⟨Z1412,Z3427,Z1412,Z1412⟩,⟨(R (R Z1843 u44 44) u52 52),Z3823,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩⟩,⟨⟨Z493,(R (R Z2456 u44 44) u64 64),Z3989,Z493⟩,⟨(R Z994 u52 52),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4133,(R Z994 u52 52)⟩,⟨Z1529,Z3515,Z1529,Z1529⟩,⟨(R u37 Z1913 37),Z3866,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z2591 u113 113) u122 122),Z4058,(R Z598 u92 92)⟩,⟨(R u7 Z1143 7),(R (R u62 (R Z3179 u58 58) 62) u64 64),(R Z4155 u124 124),(R u7 Z1143 7)⟩,⟨Z1606,Z3661,Z1606,Z1606⟩,⟨Z2056,(R Z3897 u14 14),Z2056,Z2056⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R u57 Z2080 57),Z3918,(R u66 (R u65 Z70 65) 66)⟩,⟨(R u7 Z710 7),(R (R Z2618 u52 52) u59 59),(R Z4064 u127 127),(R u7 Z710 7)⟩,⟨(R u22 Z1183 22),(R (R Z3232 u59 59) u64 64),(R Z4164 u127 127),(R u22 Z1183 22)⟩,⟨(R Z1628 u64 64),Z3670,(R Z1628 u64 64),(R Z1628 u64 64)⟩⟩,⟨⟨(R u7 Z311 7),Z2260,Z3950,(R u7 Z311 7)⟩,⟨Z778,(R u22 Z2766 22),Z4091,Z778⟩,⟨(R Z1229 u86 86),Z3339,(R Z1229 u86 86),(R Z1229 u86 86)⟩,⟨(R Z1735 u2 2),Z3759,(R Z1735 u2 2),(R Z1735 u2 2)⟩⟩,⟨⟨(R (R (R Z461 u2 2) u14 14) u26 26),Z2382,(R (R Z3972 u14 14) u107 107),(R (R (R Z461 u2 2) u14 14) u26 26)⟩,⟨Z868,(R (R Z2885 u52 52) u64 64),Z4119,Z868⟩,⟨Z1470,Z3439,Z1470,Z1470⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3833,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨Z547,Z2485,(R Z3994 u115 115),Z547⟩,⟨(R u22 Z1028 22),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R Z4139 u127 127),(R u22 Z1028 22)⟩,⟨Z1556,Z3593,Z1556,Z1556⟩,⟨(R u37 (R u7 Z1973 7) 37),Z3876,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z2140 u44 44) u58 58),Z3927,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z719 7),Z2689,Z4069,(R u7 Z719 7)⟩,⟨(R u22 Z1194 22),Z3310,(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z1635,Z3708,Z1635,Z1635⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z2274 u107 107) u124 124),(R Z3955 u115 115),(R u71 Z332 71)⟩,⟨Z787,(R u22 Z2772 22),(R Z4101 u127 127),Z787⟩,⟨(R (R u90 (R Z1335 u89 89) 90) u92 92),Z3384,(R (R u90 (R Z1335 u89 89) 90) u92 92),(R (R u90 (R Z1335 u89 89) 90) u92 92)⟩,⟨(R u66 Z1758 66),Z3778,(R u66 Z1758 66),(R u66 Z1758 66)⟩⟩,⟨⟨(R u90 (R u66 Z480 66) 90),Z2392,(R Z3976 u14 14),(R u90 (R u66 Z480 66) 90)⟩,⟨(R u90 (R u66 Z910 66) 90),Z2910,Z4124,(R u90 (R u66 Z910 66) 90)⟩,⟨(R (R Z1496 u89 89) u125 125),Z3469,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3858,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩⟩,⟨⟨Z558,(R (R Z2562 u52 52) u58 58),Z4050,Z558⟩,⟨(R u22 Z1091 22),(R u62 (R u57 Z3112 57) 62),(R (R Z4144 u107 107) u124 124),(R u22 Z1091 22)⟩,⟨Z1568,Z3616,Z1568,Z1568⟩,⟨(R u101 (R u71 Z1999 71) 101),Z3880,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩⟩⟩,⟨⟨⟨Z160,(R (R Z2166 u105 105) u122 122),(R Z3937 u127 127),Z160⟩,⟨(R u71 Z733 71),(R u37 Z2716 37),Z4073,(R u71 Z733 71)⟩,⟨Z1199,Z3319,Z1199,Z1199⟩,⟨(R Z1655 u92 92),Z3719,(R Z1655 u92 92),(R Z1655 u92 92)⟩⟩,⟨⟨(R u7 Z341 7),Z2330,(R Z3960 u14 14),(R u7 Z341 7)⟩,⟨Z798,Z2815,Z4108,Z798⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z3413,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩,⟨Z1819,Z3791,Z1819,Z1819⟩⟩,⟨⟨(R u66 Z484 66),Z2435,Z3984,(R u66 Z484 66)⟩,⟨(R Z943 u27 27),(R u57 Z2926 57),(R Z4130 u127 127),(R Z943 u27 27)⟩,⟨(R u62 (R u22 Z1509 22) 62),Z3509,(R u62 (R u22 Z1509 22) 62),(R u62 (R u22 Z1509 22) 62)⟩,⟨(R u37 Z1910 37),Z3862,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R Z572 u44 44),(R (R Z2567 u52 52) u58 58),Z4055,(R Z572 u44 44)⟩,⟨(R u22 Z1100 22),(R u62 Z3166 62),(R Z4152 u127 127),(R u22 Z1100 22)⟩,⟨Z1582,Z3635,Z1582,Z1582⟩,⟨Z2033,Z3885,Z2033,Z2033⟩⟩⟩,⟨⟨⟨Z187,(R (R Z2191 u44 44) u59 59),Z3945,Z187⟩,⟨Z768,(R u62 Z2755 62),(R Z4078 u127 127),Z768⟩,⟨Z1225,Z3327,Z1225,Z1225⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3752,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u1 Z389 1),(R u62 Z2343 62),(R Z3968 u14 14),(R u1 Z389 1)⟩,⟨(R u1 Z823 1),(R (R Z2858 u115 115) u127 127),Z4115,(R u1 Z823 1)⟩,⟨Z1413,Z3430,Z1413,Z1413⟩,⟨(R (R Z1844 u44 44) u52 52),Z3825,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩⟩,⟨⟨Z497,(R (R Z2458 u44 44) u64 64),Z3990,Z497⟩,⟨(R Z995 u52 52),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4134,(R Z995 u52 52)⟩,⟨(R u90 Z1532 90),Z3531,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u37 Z1915 37),Z3868,(R u37 Z1915 37),(R u37 Z1915 37)⟩⟩,⟨⟨(R (R Z621 u5 5) u14 14),(R (R Z2592 u113 113) u122 122),Z4059,(R (R Z621 u5 5) u14 14)⟩,⟨(R u7 Z1146 7),(R (R u62 (R Z3180 u58 58) 62) u64 64),(R Z4157 u127 127),(R u7 Z1146 7)⟩,⟨Z1607,Z3663,Z1607,Z1607⟩,⟨(R u57 Z2067 57),Z3899,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2462697 ok2462697)
