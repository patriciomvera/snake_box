import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1851835 : Store4 := (node (node (node (node (node (lf 155653) (lf 1564735) (lf 68726792429613) (lf 16107233392)) (node (lf 1220629) (lf 1925327) (lf 1859795) (lf 16913465468)) (node (lf 53330676293661) (lf 136904298930391) (lf 3195139) (lf 53330676293661)) (node (lf 11745452199) (lf 15772475619) (lf 3342667) (lf 11745452199))) (node (node (lf 4630814725) (lf 140200551866527) (lf 130307497500845) (lf 12215287860)) (node (lf 47830433718291) (lf 1695943) (lf 8523849851) (lf 47830433718291)) (node (lf 55528894341157) (lf 15101288605) (lf 3260687) (lf 55528894341157)) (node (lf 11879686289) (lf 131407143526599) (lf 3473761) (lf 11879686289))) (node (node (lf 40133852274697) (lf 1728707) (lf 140203773485231) (lf 2031798)) (node (lf 102815008792731) (lf 6107603027) (lf 208915598884972) (lf 102815008792731)) (node (lf 1450151) (lf 53332690034775) (lf 3391773) (lf 1450151)) (node (lf 169328347856932) (lf 136905372803301) (lf 3375473) (lf 169328347856932))) (node (node (lf 9961593105864873607174) (lf 8486430125394151096454) (lf 9445818464107209818288) (lf 15033172047)) (node (lf 2080595991) (lf 119311307415701) (lf 9445881521099733975230) (lf 2080595991)) (node (lf 59926672416805) (lf 1585320401457250336) (lf 3506485) (lf 59926672416805)) (node (lf 11585104749883086422042) (lf 16040943843) (lf 3539325) (lf 11585104749883086422042)))) (node (node (node (lf 1204357) (lf 69823350956079) (lf 132507057873069) (lf 12215058456)) (node (lf 29139004497941) (lf 1679437) (lf 17114800375) (lf 29139004497941)) (node (lf 2617548835) (lf 136903762026697) (lf 3350935) (lf 2617548835)) (node (lf 16040452263) (lf 13134568226422340206660) (lf 3490133) (lf 16040452263))) (node (node (lf 13221798021) (lf 1581121) (lf 69826572574827) (lf 12886392896)) (node (lf 6715326495144419672198) (lf 53331750395977) (lf 8523833435) (lf 6715326495144419672198)) (node (lf 15369281699) (lf 15101239501) (lf 3490065) (lf 15369281699)) (node (lf 1466419) (lf 1908841) (lf 3391845) (lf 1466419))) (node (node (lf 13490069641) (lf 125907840344261) (lf 1974385) (lf 16644522042)) (node (lf 981871590655615122) (lf 14430150867) (lf 17249050861) (lf 981871590655615122)) (node (lf 1908901) (lf 69825498701855) (lf 3359011) (lf 1908901)) (node (lf 12819292311) (lf 16712016101) (lf 3506545) (lf 12819292311))) (node (node (lf 3288473613) (lf 12101532530700077023300) (lf 1007699) (lf 2031823)) (node (lf 10671579287) (lf 52232641372183) (lf 141304359002337) (lf 10671579287)) (node (lf 130303739076749) (lf 193520556703776) (lf 3244351) (lf 130303739076749)) (node (lf 9224227824150619963546) (lf 1941613) (lf 3441023) (lf 9224227824150619963546)))) (node (node (node (lf 1335443) (lf 11732696719070832476190) (lf 139104396091621) (lf 116558702215196)) (node (lf 29139004465157) (lf 1712333) (lf 17114783975) (lf 29139004465157)) (node (lf 87650737709102135901454371) (lf 12765696389844703002650) (lf 3514795) (lf 87650737709102135901454371)) (node (lf 62126769446959) (lf 1062977070778040484) (lf 3424599) (lf 62126769446959))) (node (node (lf 319495) (lf 1441187619047604256) (lf 69826438324327) (lf 1491023)) (node (lf 1261025489527685140) (lf 62127843385361) (lf 16980599003) (lf 1261025489527685140)) (node (lf 15369281669) (lf 15101173917) (lf 3375385) (lf 15369281669)) (node (lf 12282405043) (lf 62129454227529) (lf 3359079) (lf 12282405043))) (node (node (lf 9887797121270329483268) (lf 125908377182341) (lf 62129722499121) (lf 14228676692)) (node (lf 1279039888305635348) (lf 14430134419) (lf 2089087) (lf 1279039888305635348)) (node (lf 32438613270563) (lf 140202833862875) (lf 3309863) (lf 32438613270563)) (node (lf 1499289) (lf 16175145161) (lf 3187075) (lf 1499289))) (node (node (lf 82209907429036952849055752) (lf 8560262138234951729288) (lf 679987) (lf 16644735060)) (node (lf 14966841503) (lf 1540282755446259734) (lf 141304224751857) (lf 14966841503)) (node (lf 8707709976289488486540) (lf 1859683) (lf 3440961) (lf 8707709976289488486540)) (node (lf 103916399599773) (lf 68726792478821) (lf 1491079) (lf 103916399599773)))) (node (node (node (lf 872488965) (lf 105015911309487) (lf 139104396091565) (lf 12215222316)) (node (lf 117108525670533) (lf 663631) (lf 16577650871) (lf 117108525670533)) (node (lf 1351717) (lf 14967070875) (lf 3195149) (lf 1351717)) (node (lf 11216124826914795126800) (lf 1892455) (lf 3318163) (lf 11216124826914795126800))) (node (node (lf 1630343) (lf 680003) (lf 140203907735787) (lf 15033876576)) (node (lf 1269787) (lf 132506252353737) (lf 17114816699) (lf 1269787)) (node (lf 15503515811) (lf 16980287645) (lf 3522841) (lf 15503515811)) (node (lf 12550824099) (lf 15638257893) (lf 3539303) (lf 12550824099))) (node (node (lf 112711552835717) (lf 1630279) (lf 13577312605488242360368) (lf 2031683)) (node (lf 12684861581) (lf 186922681647124) (lf 1720444884831944766) (lf 12684861581)) (node (lf 129205167038635) (lf 140202699579551) (lf 3375413) (lf 129205167038635)) (node (lf 2039961) (lf 7181459499) (lf 3416479) (lf 2039961))) (node (node (lf 10134659219) (lf 1695949) (lf 2023603) (lf 16644833376)) (node (lf 53330676293663) (lf 9076798001593970114710) (lf 9482770506746634698944) (lf 53330676293663)) (node (lf 4228259887) (lf 6913024035) (lf 3547567) (lf 4228259887)) (node (lf 7084401006900703232156) (lf 62129722662957) (lf 14228185172) (lf 7084401006900703232156))))) (node (node (node (node (lf 286739) (lf 35738356244527) (lf 68726792233005) (lf 2031623)) (node (lf 29138736029715) (lf 1794243) (lf 1859763) (lf 17047683198)) (node (lf 35736342700049) (lf 136903762043081) (lf 3227907) (lf 35736342700049)) (node (lf 12819226795) (lf 15504007331) (lf 3391829) (lf 12819226795))) (node (node (lf 13221568645) (lf 140200551833775) (lf 139104127393965) (lf 116560312827956)) (node (lf 47830836387863) (lf 1827023) (lf 8389615723) (lf 47830836387863)) (node (lf 55528894275589) (lf 16980336853) (lf 3293455) (lf 55528894275589)) (node (lf 16174686381) (lf 9076870068535266394310) (lf 3490145) (lf 16174686381))) (node (node (lf 9740205138888510980100) (lf 1859779) (lf 8855513644349823500462) (lf 16912924796)) (node (lf 102814874558611) (lf 5704933395) (lf 25502392442) (lf 102814874558611)) (node (lf 1908903) (lf 69825498701915) (lf 3440925) (lf 1908903)) (node (lf 169328347856916) (lf 132506789388489) (lf 3408241) (lf 169328347856916))) (node (node (lf 1302673) (lf 8486466157489704943750) (lf 9445818464106941382832) (lf 15301640271)) (node (lf 4228112411) (lf 14295802005) (lf 9408965512754617893054) (lf 4228112411)) (node (lf 59926672416781) (lf 193520556818464) (lf 3522869) (lf 59926672416781)) (node (lf 7010609527555859234970) (lf 16040943787) (lf 3359103) (lf 7010609527555859234970)))) (node (node (node (lf 1335429) (lf 69823350956063) (lf 139104127639781) (lf 10201096216)) (node (lf 46731190542357) (lf 5436448837) (lf 16712130791) (lf 46731190542357)) (node (lf 2885984291) (lf 136904298930377) (lf 3416479) (lf 2885984291)) (node (lf 16040583343) (lf 13134568226422340206628) (lf 3539285) (lf 16040583343))) (node (node (lf 7231862348606289805445) (lf 1441187619047604256) (lf 69826572574823) (lf 1491011)) (node (lf 7895918115861830975622) (lf 62128917192781) (lf 8523833403) (lf 7895918115861830975622)) (node (lf 11611185285) (lf 16980386005) (lf 3211543) (lf 11611185285)) (node (lf 3959857203) (lf 62129454243941) (lf 3424613) (lf 3959857203))) (node (node (lf 1155085) (lf 125908377215173) (lf 62129856946225) (lf 116561118134336)) (node (lf 1286173) (lf 14698586323) (lf 17249050813) (lf 1286173)) (node (lf 1450121) (lf 69825364451415) (lf 3178789) (lf 1450121)) (node (lf 9076653868811560468630) (lf 15638241481) (lf 3359091) (lf 9076653868811560468630))) (node (node (lf 3288473609) (lf 12101532526851584983048) (lf 1007667) (lf 125358553464916)) (node (lf 12819095707) (lf 1540282755446358086) (lf 141304358969585) (lf 12819095707)) (node (lf 6936768500368374268044) (lf 15101321433) (lf 3277119) (lf 6936768500368374268044)) (node (lf 9224218816401005428890) (lf 62129722712165) (lf 3539327) (lf 9224218816401005428890)))) (node (node (node (lf 1597587) (lf 106115691405487) (lf 132507057823949) (lf 117658213859356)) (node (lf 46732801187861) (lf 15906513101) (lf 17114783959) (lf 46732801187861)) (node (lf 15235063971) (lf 1827035) (lf 3547567) (lf 15235063971)) (node (lf 35737416605713) (lf 1044961022799544484) (lf 3490135) (lf 35737416605713))) (node (node (lf 581639) (lf 175926222913568) (lf 69826438291503) (lf 1695926)) (node (lf 1261021641035644936) (lf 62128917192721) (lf 16980598971) (lf 1261021641035644936)) (node (lf 1368103) (lf 16980385949) (lf 3408153) (lf 1368103)) (node (lf 12550856883) (lf 132506789404901) (lf 3408231) (lf 12550856883))) (node (node (lf 95117487743109) (lf 7822338331541218279556) (lf 13577312605488510992464) (lf 14362001475)) (node (lf 1279039888305586188) (lf 8043744303020015894674) (lf 69826438225983) (lf 1279039888305586188)) (node (lf 10994736874783114616866) (lf 140202833862871) (lf 3195179) (lf 10994736874783114616866)) (node (lf 2039991) (lf 16712016073) (lf 3219847) (lf 2039991))) (node (node (lf 7674638256168252833928) (lf 8560262142083443769480) (lf 1666398938913718322) (lf 131955757547606)) (node (lf 18144022470681) (lf 9076798002144061571270) (lf 141304224751841) (lf 18144022470681)) (node (lf 8707709974640019669132) (lf 6913040483) (lf 3473729) (lf 8707709974640019669132)) (node (lf 139100906021037) (lf 59930565189677) (lf 1597575) (lf 139100906021037)))) (node (node (node (lf 2483101701) (lf 105015911309471) (lf 132507057627309) (lf 116559775957036)) (node (lf 117110136283269) (lf 778319) (lf 17249018089) (lf 117110136283269)) (node (lf 29140078338083) (lf 14698569883) (lf 3162383) (lf 29140078338083)) (node (lf 11879702701) (lf 13208364209916567371846) (lf 3375457) (lf 11879702701))) (node (node (lf 1122313) (lf 811075) (lf 140203907735783) (lf 15302312036)) (node (lf 32437673631771) (lf 132506252353681) (lf 16846250171) (lf 32437673631771)) (node (lf 12282355879) (lf 16980222109) (lf 3195163) (lf 12282355879)) (node (lf 12550824083) (lf 136905372803303) (lf 3359083) (lf 12550824083))) (node (node (lf 112711552966797) (lf 56630687899719) (lf 13577312604388730732592) (lf 2031811)) (node (lf 1302559) (lf 1531270608053633044) (lf 1720444884026638398) (lf 1302559)) (node (lf 1053937981860438178) (lf 8265145767599913156766) (lf 3391797) (lf 1053937981860438178)) (node (lf 1531963) (lf 109412288176133265261609002) (lf 3441021) (lf 1531963))) (node (node (lf 10403111059) (lf 1679555) (lf 2056419) (lf 16644866148)) (node (lf 35736342732825) (lf 123709622509781) (lf 9482770504547611443392) (lf 35736342732825)) (node (lf 7449485359) (lf 15504023779) (lf 3408201) (lf 7449485359)) (node (lf 9298023808194401697964) (lf 68727060930637) (lf 14362001415) (lf 9298023808194401697964))))) (node (node (node (node (lf 9518817198302440767492) (lf 35738356244511) (lf 132507057873125) (lf 2031751)) (node (lf 29139004465171) (lf 1925339) (lf 1728691) (lf 29139004465171)) (node (lf 53330676293657) (lf 123709622493385) (lf 3252619) (lf 53330676293657)) (node (lf 16040452267) (lf 15772442787) (lf 3424597) (lf 16040452267))) (node (node (lf 10000375941) (lf 140200551833759) (lf 1957999) (lf 16644472884)) (node (lf 10256777031044682629126) (lf 1958095) (lf 8389615707) (lf 10256777031044682629126)) (node (lf 10773348923200854310916) (lf 14698586269) (lf 3326223) (lf 10773348923200854310916)) (node (lf 132503030833297) (lf 9076870068535266394278) (lf 3514795) (lf 132503030833297))) (node (node (lf 9731907717) (lf 1613893) (lf 9372026984762365821102) (lf 17047142526)) (node (lf 120409073885339) (lf 6107619411) (lf 208915598884972) (lf 120409073885339)) (node (lf 1450149) (lf 69825498701911) (lf 3490077) (lf 1450149)) (node (lf 1387137825643986964) (lf 16175145189) (lf 3457393) (lf 1387137825643986964))) (node (node (lf 927837191354318982) (lf 1646665) (lf 9445818463007429755056) (lf 16107823216)) (node (lf 4228112407) (lf 972894631594852500) (lf 141304359002361) (lf 4228112407)) (node (lf 130304812884139) (lf 1585320401457250336) (lf 3359035) (lf 130304812884139)) (node (lf 9224227824150620029098) (lf 15772442795) (lf 3383707) (lf 9224227824150620029098)))) (node (node (node (lf 1597573) (lf 69823216705583) (lf 130307900350637) (lf 16644243480)) (node (lf 29138736029701) (lf 7315529805) (lf 16712130775) (lf 29138736029701)) (node (lf 6644080675) (lf 1794139) (lf 3449251) (lf 6644080675)) (node (lf 1450033) (lf 13134568224772871192612) (lf 3359063) (lf 1450033))) (node (node (lf 73735) (lf 175926223028272) (lf 62129856897071) (lf 1597622)) (node (lf 1253401) (lf 62128917192777) (lf 17114833147) (lf 1253401)) (node (lf 15369347237) (lf 15101239453) (lf 3227927) (lf 15369347237)) (node (lf 3557187619) (lf 57731273498697) (lf 3457381) (lf 3557187619))) (node (node (lf 24740957921293) (lf 117111478853765) (lf 62129856913457) (lf 16644571200)) (node (lf 10477894764999764770828) (lf 14295916691) (lf 16980484285) (lf 10477894764999764770828)) (node (lf 1908913) (lf 69825364418591) (lf 3211559) (lf 1908913)) (node (lf 1499317) (lf 136905372803273) (lf 3252619) (lf 1499317))) (node (node (lf 5435957257) (lf 8560262142083443769540) (lf 811091) (lf 126458065109076)) (node (lf 14966579355) (lf 1540282755446358038) (lf 141304358969569) (lf 14966579355)) (node (lf 8707709976289488486564) (lf 17248821471) (lf 3375425) (lf 8707709976289488486564)) (node (lf 9224227823600260169882) (lf 68727060930667) (lf 10200743943) (lf 9224227823600260169882)))) (node (node (node (lf 1597603) (lf 106115691405471) (lf 132507057823917) (lf 123155772080156)) (node (lf 117108525670547) (lf 1679557) (lf 17114783927) (lf 117108525670547)) (node (lf 11476983971) (lf 2056411) (lf 3178761) (lf 11476983971)) (node (lf 62126769446957) (lf 1062975421309026468) (lf 3359067) (lf 62126769446957))) (node (node (lf 1237127) (lf 565315) (lf 110621361578709332567638062) (lf 14228570196)) (node (lf 1261025489527685128) (lf 132506252353741) (lf 17114816747) (lf 1261025489527685128)) (node (lf 1324083581831888902) (lf 16980287693) (lf 3424537) (lf 1324083581831888902)) (node (lf 12282388643) (lf 136904835916005) (lf 3424615) (lf 12282388643))) (node (node (lf 95118293082253) (lf 8412634141899923931268) (lf 13577312605488510992432) (lf 15033983072)) (node (lf 12684894365) (lf 1744981) (lf 1720444884832075870) (lf 12684894365)) (node (lf 102816082665643) (lf 140202833862815) (lf 3309867) (lf 102816082665643)) (node (lf 2039989) (lf 1925227) (lf 3375485) (lf 2039989))) (node (node (lf 1204243) (lf 8560262142083443753096) (lf 2056439) (lf 16644751446)) (node (lf 35736342749213) (lf 9076798002144061571222) (lf 141304224686305) (lf 35736342749213)) (node (lf 8707709976289488437388) (lf 7181475939) (lf 3506497) (lf 8707709976289488437388)) (node (lf 139100906021021) (lf 68726792478765) (lf 1695879) (lf 139100906021021)))) (node (node (node (lf 4630585349) (lf 140200551866551) (lf 139104127590605) (lf 123156845821996)) (node (lf 6641530511650192507012) (lf 909391) (lf 1153058410315186392) (lf 6641530511650192507012)) (node (lf 55528894275619) (lf 15101288661) (lf 3211535) (lf 55528894275619)) (node (lf 132503030849709) (lf 13208364209916567371814) (lf 3408225) (lf 132503030849709))) (node (node (lf 13745036271621) (lf 1614019) (lf 140203907735727) (lf 15436529766)) (node (lf 10404368998033204142098) (lf 8855446076609906966672) (lf 16846119099) (lf 10404368998033204142098)) (node (lf 15503646887) (lf 1135030266031079580) (lf 3244315) (lf 15503646887)) (node (lf 6863008549520194945170) (lf 136904835915977) (lf 3285391) (lf 6863008549520194945170))) (node (node (lf 918820095555379332) (lf 127008023060679) (lf 9445818464107210014928) (lf 16644636744)) (node (lf 2214846491) (lf 186922681532436) (lf 9445881521099734106334) (lf 2214846491)) (node (lf 1417261) (lf 9371954918371161129118) (lf 3424565) (lf 1417261)) (node (lf 11585104751532957909034) (lf 16040960235) (lf 3473789) (lf 11585104751532957909034))) (node (node (lf 14161240211) (lf 1925325) (lf 2056403) (lf 16644882534)) (node (lf 53328528777241) (lf 119311441764553) (lf 9482761497348356702400) (lf 53328528777241)) (node (lf 7449468971) (lf 15772459235) (lf 3195211) (lf 7449468971)) (node (lf 9298023808194401697948) (lf 68727060930605) (lf 15033171975) (lf 9298023808194401697948))))) (node (node (node (node (lf 1106053) (lf 69823350956091) (lf 139104396091627) (lf 17046757502)) (node (lf 46732801122323) (lf 1053962173398220994) (lf 1126035161941164210) (lf 46732801122323)) (node (lf 53330676293649) (lf 136904298930389) (lf 3293443) (lf 53330676293649)) (node (lf 12819226791) (lf 8634112179769926238370) (lf 3473749) (lf 12819226791))) (node (node (lf 13221666949) (lf 9371810785588483047582) (lf 62129856929895) (lf 12483739706)) (node (lf 118209782145171) (lf 1712209) (lf 8389615675) (lf 118209782145171)) (node (lf 11611185315) (lf 16980336797) (lf 3457297) (lf 11611185315)) (node (lf 16174686353) (lf 9076843046387410583718) (lf 3539297) (lf 16174686353))) (node (node (lf 13490004101) (lf 55531042054213) (lf 9372022478413690945710) (lf 123157785346106)) (node (lf 120409073868947) (lf 5839151123) (lf 25502392428) (lf 120409073868947)) (node (lf 1351817) (lf 53332690001951) (lf 3522845) (lf 1351817)) (node (lf 169328347742228) (lf 136904835899593) (lf 3482023) (lf 169328347742228))) (node (node (lf 1187857) (lf 44535120453641) (lf 1007715) (lf 2031695)) (node (lf 6375858207) (lf 1761367) (lf 141304359002353) (lf 6375858207)) (node (lf 103915728511141) (lf 1585320401457250336) (lf 3522875) (lf 103915728511141)) (node (lf 9224227824150620029082) (lf 9224444023324234498218) (lf 3408255) (lf 9224227824150620029082)))) (node (node (node (lf 1335431) (lf 69823216705567) (lf 139104127639725) (lf 12215091228)) (node (lf 46732801155093) (lf 14027432133) (lf 16712130743) (lf 46732801155093)) (node (lf 2886000675) (lf 6376087579) (lf 3482023) (lf 2886000675)) (node (lf 35737416622125) (lf 1062977070778040516) (lf 3408215) (lf 35737416622125))) (node (node (lf 188423) (lf 175926223028256) (lf 69826572574767) (lf 13423263816)) (node (lf 10330320810210796666888) (lf 53331750363153) (lf 16980599019) (lf 10330320810210796666888)) (node (lf 15369412773) (lf 16980385997) (lf 3277079) (lf 15369412773)) (node (lf 3557187603) (lf 62129454243913) (lf 3539301) (lf 3557187603))) (node (node (lf 24740957888517) (lf 125908377247941) (lf 62129856716849) (lf 14227767363)) (node (lf 10477894764999764770828) (lf 14698602707) (lf 1153060609606910140) (lf 10477894764999764770828)) (node (lf 32438747504683) (lf 105785658223678075989245982) (lf 3227943) (lf 32438747504683)) (node (lf 1581239) (lf 16712081641) (lf 3449251) (lf 1581239))) (node (node (lf 5436219409) (lf 8560226109437932765320) (lf 811059) (lf 131955623329876)) (node (lf 14966579351) (lf 1540278906820018198) (lf 141304358904033) (lf 14966579351)) (node (lf 8707655931444491223180) (lf 17248821457) (lf 3408193) (lf 8707655931444491223180)) (node (lf 139100906021045) (lf 62129722712109) (lf 1490951) (lf 139100906021045)))) (node (node (node (lf 873787397950718084) (lf 140200686117047) (lf 139104396091597) (lf 16644276252)) (node (lf 117110136283283) (lf 1941709) (lf 16577781943) (lf 117110136283283)) (node (lf 8338730055520019054755) (lf 1794203) (lf 3211529) (lf 8338730055520019054755)) (node (lf 62126769446929) (lf 1062977070777794724) (lf 3277151) (lf 62126769446929))) (node (node (lf 1368199) (lf 581699) (lf 132507192090855) (lf 14362787926)) (node (lf 1261025489527668744) (lf 132505178579089) (lf 17114816731) (lf 1261025489527668744)) (node (lf 1324114368627269638) (lf 14295867549) (lf 3490073) (lf 1324114368627269638)) (node (lf 12282388627) (lf 128108608659657) (lf 3506535) (lf 12282388627))) (node (node (lf 95118293049477) (lf 8412670172895966150788) (lf 13577312605488510795824) (lf 16107724912)) (node (lf 12684861589) (lf 186922681647172) (lf 1720444884832075838) (lf 12684861589)) (node (lf 102815948431523) (lf 140202699612375) (lf 3178801) (lf 102815948431523)) (node (lf 2040001) (lf 7449960491) (lf 3391869) (lf 2040001))) (node (node (lf 1812127763) (lf 12175328519692063703106) (lf 2023651) (lf 131956428636256)) (node (lf 35736342749209) (lf 9076770979996205891734) (lf 141303956250849) (lf 35736342749209)) (node (lf 3288719403) (lf 6778806307) (lf 3522881) (lf 3288719403)) (node (lf 139100905906333) (lf 68727060930661) (lf 14227767303) (lf 139100905906333)))) (node (node (node (lf 2483134469) (lf 140200551866543) (lf 139104127590573) (lf 16644407340)) (node (lf 1237015) (lf 1712335) (lf 2056315) (lf 1237015)) (node (lf 29140078338053) (lf 16980386011) (lf 3244303) (lf 29140078338053)) (node (lf 16174686383) (lf 13208364209366475784230) (lf 3440993) (lf 16174686383))) (node (node (lf 40133852209157) (lf 1630403) (lf 140203773485287) (lf 16107618416)) (node (lf 10404369013426501148690) (lf 5839167571) (lf 2072701) (lf 10404369013426501148690)) (node (lf 1368229) (lf 1826911) (lf 3277083) (lf 1368229)) (node (lf 1482805) (lf 16712016103) (lf 3342703) (lf 1482805))) (node (node (lf 385041) (lf 7896134315035445444742) (lf 9445818464107210014896) (lf 14228774996)) (node (lf 4228128799) (lf 14564368581) (lf 9445881521099734106302) (lf 4228128799)) (node (lf 26941055131661) (lf 1843297) (lf 3473717) (lf 26941055131661)) (node (lf 11585104751532957909018) (lf 15906726059) (lf 3506557) (lf 11585104751532957909018))) (node (node (lf 7748434236364146507923) (lf 1794255) (lf 2056371) (lf 16644964464)) (node (lf 53328528777233) (lf 136903762043093) (lf 3162371) (lf 53328528777233)) (node (lf 16040468655) (lf 15369789603) (lf 3244363) (lf 16040468655)) (node (lf 9298023808193998979228) (lf 68726792429645) (lf 15033491552) (lf 9298023808193998979228))))))
set_option maxRecDepth 524288 in
private def p1851835 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x54143400d801a0a1a009c013050d005e32b80168b27195400b454f8cb6005a2a4c62d002d0a0e1418016847f08fc00b42418482005a13dc27b002d08f611e80168487090c00b40618b320182002c599000914b62e6854e8a53173429645018ba6140228cc5d30a31147e2d2851e8a4f16942c940718b8e01c2291c5c70b890f6e2f283da8623179418841118bca04421edc5bb07b50c462ca83108223152408840718a4e01c228fc52900e1018629180608a0f147c03040058a0e0012231c76d08c508660d98218896308f4258451b897a1c6a23fc02d0a35110e121868e826b00c409a4137806204da21ac29d08690d3e14d834e808700b402140a5805e029214fc29f08fd0d7611f86ec84a708f412942bd853e0af2055c035015502a601a80a8854b0a9422142a385460d72169c24105a5095611e8254888b0a94222438784860e1a1adc2a306b5098e11f826284bf08fc12f4447854a111a130c23f04c106160c2876484d70a8c135457988560dcc1ce45218a420182295c0050e3a14aa280c5010009159e2bc85668acb17942b2447383421c120d2c5e508e506760d2819d00c9154e0ab81e48a7b12ec0f24503817a0014281853c8a77174c29d8553017a000c0a94673857e19ca18ac315062613823a8c7510385181e35481c6806f00d401b8607092a072a3bdc1b303e21dea3bec1b30ef712ec0ac81e48ef310e426f472189760f741ef84df08f207921a6c34d069615f220ac415025a0e5a370c43f09bd16f621284588a4316f4290447f85220af20f4c43b0e421b820f1c1e908fe078a3b9c315062e079a231c77308c5095e11e82568eef128426146fd825a1bf22aec4a10ab9118e2318465052e0f7414347758a1a07023b9c23d047e09b2112c223044a01923b8c4050edf0df41c8476d854a0a7c231476b857e0bba3b4c3c3071d1c5e1bd86e08abb157438b84c28ecf027c19f82f48ecb0f8c0ad4763824e055c0b5476182ae045a3afc2c506820baa2e8c4a109b113fe2e884ff00091b86248843b0745175e37085d68ebb070c2c0c5cb05b109de2c082768d671acc057475b8266072a3abc0b70a6f1d5c29b4759811e070a3abc5a50ac2070a3aac3f7098d161e15f824705b6161c1c4475388d20b623a0c2470e811d4623882d88dcf027c19f82f888b71304361845a8b5b1b9c2d646e38dc614da2e7c3f7098114d62e785348a730efc24e45138a2614e228ec51d00c11d3e35980b68e9b0dcc1cd474b877a12723a4c5710d091d1e1d983908e8b0ab41b4457f8afe09da3a1c0fb045d1d061b983888e7f023c39ec10501611cee12386dc8e73091c16e4737895a1a0c39ac1d30c891cce1858731878e1272396c08f05b51a662d285368d1f0df4347450f8d3214d2286c55d0abe143428785db0b5a1cb2397c69d04591cb61c5846709811ade23586b68963133c14a84b08e57041436784c08e53023c0e3458d8bca16322b5c061042214842de856a876f0dec12583b707251c9e09882510725067e0cf80648e4b0df41c74723870604e41d3472188f6137a38fc2450db91bde25686f68e3b174c280471b83ce0c6427147198942130238bc5cf0bb509ae076831906b901b6135806d04d11c5604781c308e20b6a389c4ab03b91c4623584d88e1f176c2c2c5cf0b091c3623584c28433086403285458182086c0f3421982aa08640f245118a2215120e2c1ab0389087e10f822100c91c2e274870986a6124c270421582ae07aa109c21304291c1e1a284d88e0b066c03246f58dea0332381c3cd093912c625784b1050d1c0624484e5093917661bd838e883f107c1c845418bb2150237fc6d7038d1bf61bd83928df710441c846f98346106423246f78876137a2adc1c70a17142c2ad46f58d4208ca379c4b903d9142e28586c68de3128420084c08ddf129c26146ed8916123413146eb88ee0e42374c47503cd1b9e2e385dc8dcb092c1c94215842a01922c3c5ad0b8e161a371c5a50bbd151e28985468b87170c2d4c5d90b511b86285859d06d11b7e20c84ce8dbb0afc16d46db89260bd236cc5d30a751b5e2ab856e8dab174c2a946a18d421502328c651002d09ce15c82728b57173c2d546b78d6e08b2369c48b076a1272064c0ed019115f603082770a3a174c2be4285850a0cf2368c3c109391b3e34e82328d9b0d8c365c5750b4716942d146c986c6175c2ec859c8d8f15bc11946c585920bda361c69b0b85170635f85c08d6f135c2f1c6b70bc516d62e785b48d830f241c846bf8bca178a35ec4b3090d1aee1bd83b907491ae61a283628b2317a42e7859085970b2c24346b78bca15b22b1c5130ac51ad616482f28d67156c2ec85328b9716242b044738b9611ca358c2bf05b1146e03080430a36174428a452580aa05d2284c0610a121492357c12103811ab61e0841507211aae082822e8d531a2c2ed45898a221622353c1ab03851a961e784648d471a7411746a18bb215ba34fc22f09861a762b7869b8bb2175a2d8c5e50b611a662e785708d2f001403085010ba61472282c0050a07141428146958b8e16b2349c1ab038115de28985768d23074c3174217842e08740fc45838bb2160a347c31f065e0a1a346c00504ee140c2e6857e8d1714342ae45578bb2156a0ccc0610332146c2e885568d130aac1b4468786820d8a342c1950459) (q (ReplayFast.packedGroup 6 0x1fd609083f90fe91bb61fb863b07d20ff4376812d0c3110761d7842b0839200e157810706d1200615783668fff0d14383846905d51f2613582f88baf1c9c1be8337064a00321c4c2e5048a1f241c4425585ca0a5412a40fd855a03f42eb47f780f616922eec3f70bba1fda1f8c3e303d90f6e1f4838e84df0ff438c40e9854e00ec137407b80f603a2087c3730b6212842be850707e210c41ed852d073e043c09a42bd841210cc26b429385260af216cc10105b11ff61f487188ff710ac1d583f708a91fe632581950c3516b61fb85ad0fef0fdc3fac37307560e2a16cc2d906c50e761b983ab0739113e34d86ee851f0a3c22783da8fe7125424c8683068a19d2074c0e901550d46046803f016d095e1a884b709c1008e0118256836b06d411f47ed868a04042c8c4a10d9113562ab869b0fd9107612d834509aa119c2368590830f19a4205841d0be9060e3348417080e17d208bc183030e045a0dec01503791fc6009800d013906f6009800d050e06f412044a389460fc426047ef824210043f6c1c10fd711ac26047e982f20da41b1806f01ce141a3f3c06901a51c5e12382da8def139c24886f6810b047409185990a0202140e140cf817e033a1d9c3b30e2d03c621d849109ba03c426f45d78bae131a3f2c1d30c4d1f8e2b187d08fc3046c3e847df89460fd426047dd820a08ca3edc48909da12722d6c5ad0e3117462e885cd8bc61aaa1fdc19707f61732189c2ff091a062436282a381de0c4c15147d789ee17023afc4a50ebe1f5c26147d9894a130a2f2c48b0bc91f5e34d858e86830d1c1a0857c8d671acc0e347d5811203ec3a7c74f038d1f4e0e381c1011a1662381c3090e051f4628e85070a02166404181c28f9f0ff42634581811e16042f085db0ac616143a84581811e1c34261875908d216021a5c2c5069610ac12d859087db0fb425184c08d931b2426147cd81fa0d8a3e5c7a30bbd0b6616c859c88b70fdc1d8845a8e9b0eac215874c8af30eac2bc47c98b5a131a3e3c345068e15aa3d6c3cd0f591f1612283888f870bdc17980ef00f202a22dbc5b70d551b2e36583668f771bb43dd838e8f830ab41b347bf8b36169c35f857709b61134118442f832e08ca079c209085e064407984da8b9308240c88230888f0acc08381970b920d9a155c46d07350a3e15982aa82ff0f041c7828f08ca11740bf84468f7b0a543ddc02904a51ee604485378a6e02c23a5c25b07351b5e26e84df067e08041b385e98d9608c22dbc6d7038516d624583090e950b662c182d88a4f158c0e344d5873616dc2da85270bd20bac23484d48f6f12bc267462d891a18b23dac2bf05b20bac2c1858e8f67155c3ac47b1834a15623d7c2ed0e0a02c23d6c30b09391eae27985c08963104426784b108f60e3a3d4c4e509bd14e62458538874f0dec1d346fb878a1bea3d3c627094e190a07cc0f9045d143e11786d70f11062624682ff0d6906060c3818909bd006e046855b0466006c2874115830204522a9c1b90aa5056e0dd80c303cd045608a815a833f069c0cf43bb89ee12741dd83cd04c11e960e9864288b315b42b885730b6214d4291839b016e099c22c47158aae160c38a47a38d32168c058876706c51e860da81b704791e7e05180a10d2d1b3e12586cf07251de625d84ef043a12543bc46cf89020b92361c6cf098d115638c86c308a9177634a85dd098113561a284d48f3b130436184528b831234180849c85af0b0416b84c281e7170422c40bb817603cc06842d78bb6161416b428b851615fa06ec205045e03740ef479b887212d426e4799808202da3cbc58d05dd1e5608185068ccb03dc117465f87ae054a1aec65f06b9005e20c84230cca00540068013002d1e4e2cc857e8f230404117402d805e00b405a42418482090c243478f85320a6c1b3478d847208d416d478b81ee08141174789811e1a9a295c52b01491e1e14e829b09a908ee11c823b0349083e2558349041d0836255820d085e135a3c2c08f0e611ba610386e88b93172422c43eb86ce113c26d437587d60dd41c54783813e02c23b4c2c105b1083e10784d8849309243b4478189d219e21aec00d06b91cc635382070e611dfe244848f0c8902ce017802d01651db628586a68ecb1a9c08287318dae08ba38ec2090416141a38dc4ab040e1c1a30ac10501f61852319c633002a003400985488e0b163429846f38b8611522e4c5a30b911bb61bd83b507211ba625586568d1f1c1c31b444587460e9c0c484448b2313542c882ea8cb712ac103822d0bc6195a154c2af0552194232bc42b09ad195618187308beb00342fa465186860d242be462d86061272155c2ab0af90016002855502a51806245874a86bb00541ae45ff840217e619f84e08beb0054009854e8a1f143c05b45f3891613c42f2c3bb0939174e08080d08b9b06441f6857c8b8f0aec27784648a4b07c429245c582ae14f400a45bb86fa121a2d2c1b3043a1bca141c1bb03720a0a2ccc1ad035e14122cac1b3043a12e40f2454b88f21ba20f1c0c103c50ffe0dc81ea818f031c141435d80260d72092c4ff0a0a152c2bf83ff024908660f88218802f180400b45938bfe164a2a7c6050a9d15262f8854886bb17e432842878bea0a1a11fc039047d0a86150835c84c70a84131425f8542097a130c2a104c10a1e2f98286802b) (ReplayFast.packedGroup 6 0x1074317465b85aa0f9a1efc3df0c65021628e8507010a0242325c11b0a0109ae13581ec8bd3192c0fa81f70fca1fe432d440b86fa102c1c845cb8b960b721e0c087078101be0378368853b06542f4874485370a7414d84da9073076429ec1d10c81066e0cd853c8dbf166408d81c085471234172824b04c2062415182f68d4706ec24344078dbe18fa1f5c56d0d7e1a3a1c1c38303721af2080c1010d450d761f5823083d71fa42678327080e0d72061c1bb018607ac00944c389e2130a1e0c2c30eb90e9627883c107491a8e35187768f9306ec41c42d1840e189a03fc2d10f9201fa41cc2d1107105a621581689077092c1e58270905f187c0f98653081e1d8a400c22f0ada15bc35f85570e22070218dc0e505d90b4e18d82d28ed71a1c2be475183420192329c4b3105d178e324871b0bc60e122fdc5570b061d42019c02f00660bc22aec41107860e4207fc0ff100103e610580f8846f1afc2c682370ffe194a1dac02f00661dac2fd4091812207021d1c3b5074506de3be8472813706dc16880a70aba01fa04bc0970136090241cc0c300fd024e04982d8906f0c7c31946e1896a1b8241ac4b706ae138a419c4b902b520c6100822e883f04b420f467789d613b433b482f83e6133a416c61d081e164a3d4c4ad0f51108619485f4872b0e54210840d063a17d2415c1d10c1920a61df83d304c1201618e846289630c742584095812a2012413c327067618ca0e7c1cf0c992096193833b0be9208e20583949043056c2a4481f864a17d240ec7c305c906d61dc837b0e4e06d4243481b843a06cc0e541b5827a06d41d346e7896e093c1c946b58dce1f020dac1b7036912c619482fb09620034009823f0d69164e009800d002a164a406c23d0725093e128824f050e004c00a823c8feb093c21083968fe30cd419184390be91d9e19b85f48ec71fa419185f48e830c7c2fa46f383ea192201cc4b90366121a01ac03500720bda365c22509c2137c1ac86c1887a019234ec011015119a60ca87dc82270b7c1cb838f0226120c1be8013050e003412045d7820a1b2c11740098592002417b45c387d20e420c5c11f0fc1002e0c5800a8963062c406444383161fc20dec18b037910fe0c585d6874b062c258419f8316067a006c18b0019004e0c58012802b062c00a42258316089210fc18b043d06760c5819c8703062c221421983160862032c18b00c909e621f838102b209e41d2455d84d60bd2296c18b0ee6004c00682870481142e2e58716894b02c43b387c088e70c8c19a85f488a706542858758881315740e043ff870212ec20443f987821f5a1f3c6430c6a0ce430743bd8ce2185c19c8680870b081c11743018e82170c22942818a5a1c7213fc11d0fa1041e083842e84f305040b54275832a0ff422a422784b60baa048c091038d085634d877682eb04ac0ba42138ac61a4a0c5c18b0cd1055e1bf8156831709fc140827903a618ca0b4c19507f205a20b9c307077505a63fa83ab0de5055e09486c0824f0c2c180825e80b708b434e86f0801f0394058400b801607c40ab805b024e0a5c0b9400b83e2003c005821502ae016c00a816907fd04e618583bd04e903ae2ed846f0b560e2a02dc00f001608540f8805b01d61292077c13901dd05a6060800f08e61d8a08bc67b0cfe0fdc34040eb82ae003c005821503e206e402d8055002a084c10f838507fe12ec0758219044e045c0c5816907cd1a3e34786388133093404c82e48fd71fac0e14819811203ec2ad481789ca12b43f4c297099d1f1e32284ed0c711e7e341867909de19fa32ac5570d3612f638681c2850b09f4142446186460cd431940918122166210ac1f1018a12f41418214880b101421c846082eb015c0ba41c5880204840e243ff89760ffa262c337064a18ca0e2c4a7038a1aa4262453d82aa05aa297c4bd018a079a1efc3df0a79130e267833b064e101c319447d880e133a21bc1230249043e10386270966190c0878345020a127c36442f38b460d8a087c2070c4e12cc25d84bd0c661344114847b06be18dc087863b049213e432a8640821f18dc3208303040e189c2598643097612f43198105051218c42f7862b0416082424f847508fa130c36485d50bc2177c19f83430aee168c179836904b2097431e810f00de1f7212ac5210a5e0292077c1b90706049c3b0400985921ad43e180ef04aa0024054440982b2102421b83e688270f3c24e43bb8efe12721d1c48b074505fe209817e85430a841dd4459875e1162147c299051d1e3e3c787e885530a6c154465185361f1a1a0c29b06811716017879e869b0a6c1a644a9853619421a5c4a9069512960dc85c483d312440f443bb80720eea16bc4a505ad1d061d687408e8f0dec3a347ad89ee1eb2124c41304911fce24787f2802f103c00b4655891a19522fac6690be90a8601c82a084c700e4131426180720982324c7e50c911c7e2c1871e8dbf13c436f443588ee0f1c37241eb82b207aa1f9c3f3086920560828813832a1b0a408c40f099d203e35484c6901b0c741948014851f1144147480b8ce20b2433a480986e60eb41c542ab875e096c2c685b105560bba403c13d092e0e9a2b3c5eb0ace1c4a402c0990a9d1c5e04787168e4b092c1e58724874f0ee41d347bb826209441cb43a386f60e8c222827d07ba1eea12fc03904bd))) (q (ReplayFast.packedGroup 6 0x15ee17f848d001115161a285d08a7701b432745298fa616643d8449788e21022210c31d084110a621583af07350d36269839a821304241a6430f89ee1792169c69b0ffa1baa15ac4f70da10a6619b820d864a030a0bfc17f00da125c16982b50c92180c33387890f0a12ac2fb81ab0ab203ec07b85650d7e1c4c0ef820d09ae13641878299085214ea24bc2d3040e192209ec497027a072a169c2d306621c4403683330c2d03860708077005d0b4e15a808b0e9214a4169853d8bf615ba169c2b501f60b4c117452980da1892169c2b501f61724119806d0c06199c15a87490c4a196419884b30c8206cc10081950c3e07cc0f380b90c1614cc0cb871d056a022c07d80910b16082c05882d3047308e401742d381161ac203ec07d05a50056006801504810ee605387c8874f0ee41d3426f83e209ba0dac4970369124624a86ca891313d43db41eb867207aa11ac1f3046911360d98544818707c40614039892a00e2219c3b90df910c62458722883f124c41a43f989121ea21dfc49510350a8624886e0824f049c15043a786f6107a146c685032a15b42b786bf0aae071c0e1812108d61adc33d86570519021e04381af03850d3629e860c8123158c2a380910386033400f8598866301b4180c2810d010ad6036864100da20aa146c67d084a14a2140c17f00da0a042c0860c850301b429e427d8206065c118426f8a5e07940ac83310be909a62ea85e10d7e15dc26b844d0459089e0ca872f04dd05fe261806d8e220b5403683c902fe089c27b81d304d220f4208883f02620efc1328253056a05160a2846484d30424388806d044e13dc0e983f90792095413e848b06f61b4c09383a7027e190c31b82bf04d109f60e9817f0c79089e0bf806d0e22134416a822709e6074c1df826504fa18f2113c7a5021209540bf806d03a60f2431e863f06f61bb438c85e10ac61d643948471023209a20bfc06d0e22134416a8399044e13dc1fc82630b0a20f441f8131070205fa134c39107260fa412287190e1e1cb2113c71100da0f242c284f304d209540e981d90c12023c3d5863f0c6e18640ca82270c5e0ccc399860f08ee03ec40c8233023215bc38f839284d30e0420f42278e2209542c281d303b2182431f842b011e0654199860f01f6114c119846f08b105fe0bf82530616051c139406d885e1c442c284f304aa0a041e781d30f5601b41df8109011e18dc39d858b0ac61e2439487e50242186420c865280db1c442c28281079e1eac0e981d904aa0b541cc826300da18bc011c3cf004501b61238609011e1c542d9858f0af60ed412383ad06e618ac31b825b0b0e089c1cd806d04d210c4219828d06990a0612a858506020a040e983bf8e2213cc317830b0b590a0638881d302120a043d583bf0c790a0612387150bce15bc04781bf0c7e18c431b83b10e76162c2b18759050211ac237822d09ae112c2c343018e22161412a830103a619cc3d586e987a618ba339c71103a61d6c1b984f30f3a1f9425581ab0f12156435f81a50dd219ca3cec7110c7e05a430c8653081e108c41b43018e22161412a810903a6091c38a85e70a6616cc279863f0dd21f94199808f075a18fc307842b02d21d3407d8619016e194c13383e906011d6e0ec86088c270ccc309402386160ae4139826d052a008a2c2c7a50b0a09522d6c6010c7916162c081088af30754310442f83a618ea14cc0f710710a06104820b0c4217bc31587290eb2048c08e85990fa21e54217410983b2167a07ac5770ac608b41178197032203d2018c3ab08560fdc25087190b5a1fec3ce85d5032e064414c85b10d7e15e426b803102120a021d1c42b08b109f61d186d282ff09f40bf44378eb60e7a1e6c58b0b0a158c2ed87590e521c6437884a3035a06bc21b432186420ae418583cd09ee08b40c684628f2b03dc3ca43a3824e0e8a421c6bb0465008601085988187030c25d80128dc71b8c0584281850204d2420c12f10791ede197831f0bea060c3db483f878a10441c0838e84e70f441394227857e089a41ec3810df520e6081851c8d43041404586a08e93075439f471184520b54388425583aa1cf2017c02f04a9130e39f8624895f130c2578838898718fc261860e8e231c440ea87489073209c3074407880e1862350c2330d4203423a4c7110e7f0734320471181f21c4439ec1d30c411c4607c86248137126404d470787a618b2326c4290afd03e607c862901f21932205c3c9081518a60e986288d7719542b741eb896607d40f5464f83a618d207cc0a50c6a074c07c42c185820b0c05e45f78f12081c3458748814b029407c85ed83a618e211ac40f02b205b2052c235041617dc082808f107217ec2b785330b3a08cc2f680a48c17023c2fd434983a6183a159c2b306d108d62fb8839020a023c11785b70ada15bc2b8846b08e206b40d786bf0aae160c29a870709b21cb439482350bda1cf41a480210a5517de41c80f90b3f074c3044529892e04f435d43c18ada1afc388435d8a6214d435f85710b3e0d7207cc8390c1a19e4338808f020a180c2fd856f0a66167407c86ab0466029639e83630f1e0d1429480a5047306bc1e0418b83161f4a11ac239046a193c396860a8bdb00bc2fb873f0bd9203e3578401101d1c8e1df872281eb03d4042482386fa208a3fcc2150bcd107631e863f0c6e) (q (ReplayFast.packedGroup 6 0x12c408086490cf206cc198418b817e00cc12f88070cfa042415586810942199c3018659039a18940c58215045e08b407b81030ff2195c15e8198842b08542b7418b88aa15dc2b1822f045a03dc081818f0316141a177c0fb05d7022415ac6bb045d0aae01980bf0d02197433386030cb2042410082070c9206cc15a82e709320bac338880b066219e408281cd0c4a0aac30b82f70412082c1778455020a15dc28987dd016e02d40c983fe85df0824105803f00821c743bb85e10ac61f843e942eb8732042215ac0bf0066097c403867d0cba042433a82070c9206cc34086670c0619641808671039a189415a8679079a187c096839104b6080407d808906f202dc3ab85310a6611bc238858d0b621a6c1a682eb05de1c641d484d3013e0fa4375843686f3022407d825b0412082c01f8041092e06b41bc81c30ab21a2c2d885710852066411943cd8412102422a8563079a040c3ca87d308b3047c08d8684879b144c1a883cc88ab17843bb43cd841215dc2898233016a064c38e83cd0b89102612d8209007e010438e83cd0b8a1a142828559058e1e5a1e6c599023610221ccc1cd06971604312427788060fd413b433185921084075c4bb0b7500ce05f8641017e1a0433d865d0cce180c32c810901d6042405f80330cf2041434084a10d3e06cc08480bf006619e4082867b0d02199c30186590452080419881cd0c4a03e416b82c90c3e1114155c4990b220aac19f809f05f204f413043318402042405f80330cf21a0433d86670c06196433a87ed039a1c4430b86250ce20b5c17bc0af0c3d00ce05f8641017e042432c86030cce1974340867b006603ae32480eb02ef073431240eb840e128422781ab00b60e143c5822d020605dc1fb80eb03221c64091811d0fc617820bbc19902f605dc2b384d6806702fc32080bf0cf61a0433386030cb204240e6862500660fec30b8301024d016e378812100b617840c786730aee1992093c32d0ce100ce05f867b039a18940d986810cce180c32c810904020b5c30f80330cfa04f404f81270c2e10bc19883370ce1049e08486590c06199c1e64033817e042432c86030cce1a0433d81cd0c4a0b5c30f8201024e1264173865d073209841a5867110160bec17b809f0066111630b80af866e10ba019c03105ae082410580fb011202bc04480fb00661aca1a5c5810211049e08480bf039a1894340865d0cce180c32c8675024e19c41a5843187f60e42217c1f103661dec29785f487f714a42c2434b8212196430186670cea049c33881b304020d2c33e813d013e0e441e6c0fb011202c429985570946071a1a5c1090cb2180c33381270ce20d2c1c8c32d0c2d0d2e12d83ad06e603ec044834d007e00cc08e85ac85af082410586f10242178433985770ac608cc0dcc7d30f29049e12382bf0e5a0b5c1e640bf8f4a049c084853b017e06e4324820703a618e422786aa83730f2426881d306960bfc164848d06260754130837b0e4e18e408286210c16183c1c881b9090d0e4625d84c48697074c30442d3820a12842d98636856b12842fb42ab81121b8c3bb40bf8a76049c0848255017e0aac32484b103a6161a155c3c906f61c9c18386d3061e122c0e984d104ea097c15581b9837606e411f4275891610c42228549097610ba05fc1270a760f240e98255021209841b680bf04ea1924258858684eb0c1c1e481d304ea161c07d8585045e046431f856f05a60ad213ac30703a618fc15a847706960cb430780fb011209d21a5c12d0d5909d630785ef0c5618c410081bf045218640ff854b017209d40c9804d0de909d6104820b0e3a02442f087190fbe1f64201857c817f042413a8207017d09d631e84a10cae17ac2f385770d3608bc11687190c5e18c431585ef0c6e03dc1a583fa817f042431786310c5617bc31e8637075e10ac13a8619025a0cb405f860e86db06241b685c0817f022407d842b075e02fc22a823307d211641b88390817f082410581970e3a147436c80be896303ec0448730889f113c2b742ab8592121c25d836d096102fe04480fb08560d2c1fd87190baa17841558091014202fa217c2cd0d45049e3d28127085d0ffe041802e824f14ec2c782ff091a0b2412a8109094202b4268822903a615ec317826110521274093863909f20414305860f0d3e18e42f7862b0c621284105820905a20ffc30c8401024219cc39543ff87fe1312093c5ef0c5618c425081270c7e0fdc075845b0e32048c08e85e10ac61794342c20b04121f42339c6f10326178428385630fa5182e04487cb0eed02be251856f0a6608cc05780410331128e08e81230242128a2c7c42f04aa14ec08481d30b1e182625086370c7217de08285b3868a1b222c7c62f0b1e048c08e85b30c5618c42f785e58a52161a2d9c4a104160824318862b0bde18dc196860f01f602242d6863d061e18fc1fb845b0e321aa404245ad86e6096c1d6849700820d322c7c58f0b0a161a2c7c0eb0c6218ac2f7863f061e18f401987d50b0f0cb43074529823a048c09080fb011208bc2b784a38aae1a6c0e1871909461f640d78124869b02dc3ab853108e216342d8834d05d5125e10485c50e3a166429b445b832e0ac422d40eb87ee0ec438c80eb0ee900ce1b984a1007e010438e84970a5100b601687050065161607d80890dfe08ba187c307061d) (ReplayFast.packedGroup 6 0x1fc1008585077901fe16481b309321af425981e507ca11ca03bc00501e6062c3128033045219c407c817f091219fa002c10901e6062c312865d0c061964019822900fe192410384ab035607ac33c81050d5615b42b885650d7e14d40ef8713041e135c26c835107ae05f41a18077014e187c00281f70216161430b40a782ba05440fc80cb0a0501de0418077016101fe01980ff021203cc0c58625009a181426884b303ea185c07d808902c607ac33c80a70d5616142b881190a6a02c404f81ef0cfe0f1420886fb0dd60e5c3a3848306fe094413082410d8a0b8403f41ef81e61974084803303ea185c07d81eb0cf2029c0f9829d0c3d029e07981eb0cf2058c0c58625021200cc0fa8617011203ec0f9861f0966013407f82c90cba13441008641093206cc0da86bd0b7619f4130837106fe07bc33f83c5082208dc05387bb0a9d08de0d9849903960be408a826a83df19a40ca83a283d700cc19580fe82c703cc0c58625021200cc0fa8617011203ec0f9861f01fe0134173865d0cce19ec09081c70ac2157c34586990a221a542b8832b0cf21aac40c80b10c8208041048193013e06cc09e80e10cfa03340b1880881ff0424079818b0c4a00cc114867101f205fc33f80ff0c921e242b085890c4a19c4047865d03d619ec41f824505b907ae047873881ff03cc019818b0c4a08a407c867102fe19fc32e810903e6187c07f867b107e1ef441e40ff811e048412385cb038d01c60bf8070809b03cc01981090cea0134324811f0cf203fc11b411f840e0d2207fc0f3031618940268649006619d432e86670cb2042407f861f03ee185c04480fb035612ac10385850e8615b42b885650d7e14d40ee84d706a202dc058817d021601042e240ff83160134019822902ba0ccc0fc4071908219fa026c0f3021219d401984bf0966094c33c8711020a0d1402683bd06c6169c2bb8791021204141a283630b4e151c10086410366079c05c80d10112130a026c0f304a619e408481eb0cba19d412f86670c06196401981ef03e607d4312861f0c2e1904403867d04b6013414d8790809b0d140268089020a09d40e3811f0236125a026c1050082064c157804d01fe01c42d04275868a0852129c0f30066094c11bc4890cfe05fc11b425381e6062c01981f303ea185c12980f30c4a0424044861f03d600cc2c28119107a1904146867e84a703cc0c58625021200cc0fa861703e6187c0f586750cba199c301865904ea19fc41f883d052a04c4195825284eb022407d8195103208cc00d811b0aea125c02082b1009a147a0f5c0f30cea04240f58679020a178c079867503d619e41a28109020a1c44114818b0c4a03e433d865d006612fc13a82bd0cfe0bb430f81a308e60ef411a811905010bb60908800857b0e0c33c4275821200cc07986750cf6062c31281eb0cf2041413a822901f2080432082bd036e187a15ec0f30cf604240198675031618940f58679020a1c4425f812105020ef213ac1f303ea187c30b8121050107ae01980f30212197433a867b031618940f58649046e0afc285878883d703cc33d80330cea062c31281eb046f0cac33841eb821203cc32e803302fe0afc33f87170b16158c39481190242187c0d1832f046a1d020c5c73f01e700cc08484d1031614ec07982ff0656074c18982610be607ac1d38639020a18bc31f829d0c3107ae08480330a7603cc19582ff09a2074c18982610be607540c583390c4218e4317863b0c6218ac2f7863f0c1e0ab41ba40f38a76062c019810901e60e2c11b82d503a609d427881eb0c2a08bc2ba85a30c6e1ae431c427583a60f2412f84d104ea0d3214dc56d0b1a1afc3ff40f383aa14ec0c5803302120e2c07982378c92074c255863907d61aaa079c2d501e613c40e981eb0463188431b863905da183a079c1d30c5e18fc0e983990c72041415683450f820d742cd85a70b3a1efc2c686bf046e15dc2d480f305361a3c26d86210c7609f4118846708d20d4415e439983a618da1c5c53b065600ca1c1c2ad0bad0de61bd826086eb0414044858501ea175c2db81230b4e17ac1a1846b0b321a2432684d6869b107431c43498b9a1c6a179c0f90c450bb61a280890f220f042db42bd88960e2c176811d0b89062e019810909a2081c324818b0792075415e848d0a761eac164831304c20dec1c187270d7a06ec11f42bd80da1cf432781d30c6e0cac31c8105068a0af427881eb0c1e118404483630816169c08c8526857b097c1e484d1083a09d61bd872704e9062e05681d50316123429d82ff0656074c31d8621001218e413085f30c7e0ce4307862f0556186408285ef0c5618c4104820b057a04641798233031a08d423042f3811215bc2b885570a6a1e6404242bd876202243a781c7008215842af85a30d2a1f04344837509510aae0ca81211031062e348853b0672075429d873d09660824105832b0c2a062c0e982ab0c3207cc20342ab8c7618dc31c81210c1e0a061a28089038e0856179856083170d2430a81d30c7618c431585ef0c6e18e41a287c10b4e15dc2b180bf820e0212019c0bf0c8202fc340810905560a0433882bd0c2e00cc1a68648806702fc084868100660aac1408671031612640d98214869b113c35582f7865a19e210ac3310cf2085435542bd817e1a040e68625021200cc0c584990556)))) (q (q (ReplayFast.packedGroup 6 0x18140d8804e810b0df4210406d800200c402d85e10aee158c1c8805d8212000433386030cb203ec0448233038e064c22c405b80021ddc340404f84960f2c09783930d9e11dc23d837f012d013600086410002042432c86030cce19ec340802d0c4a00c421880010212196430186670cf61a0401686250066187c0188201040e082c1048649015e185c07d8089009a08cc40c84a30add013600081090cb2180c33380330c2e017404480fb033201a422a854701a500ce16b805a806300041808670805b1cfc000c005021202b426883d300620c0c0ea853b059218b4000832b0626097401682a3066a0c8c19c84c90e4a110a016c109000a00c424681d50a76074c000832b00461344189825904ba188425f86310bde18ac31d863d0c7218fc082874d0b7215dc2b185c9005a03d432d402d8c5617bc318820b017e196a000c0310a760b240028303005a092c172808107a6074c24681d50212000432186210eee19542f0856f0ac6070c35381c70352192408c80eb0dca0e5c262847b06fe0a5c307852d01f620c2016c00500620c0c29d81d3021200cc16481d50c86188431885ef0c5618ec31c804d00b60fec355860f089e0cdc04c8649064a00b2026c00500620c0c29d81d30c5617bc31881d50c420b24084800104020b4408782d70c32154c023860f01322082023c2090416041407f4033800a0f4c018853b03a60db43eb825d013618fa018c00507a600c429d85b50066011c12584c90bb1011e29d80330656074c08486370c7218ec1a28047020a1b34117404783a60014018848b0a7600cc011863f065618e431585ef0c6207543108637097e01b408483e7020a013c0cb80848067074c0848643006600c4002853b03a616d4023863b04960edc0a3836f0271011e018853b03aa074c310830f0c7e18ac2f78631021201742c34031800a0f4c00082630a760c24018832b008e092c1d2883b04da012414f404783aa0014000853b00620cac0e98109008e18fc25784f10046032c23c847504621fa426783230099011e02381d3021218ec0ea853b00620cac05383390461029e0e981d50c4218f421581090c6e0d141d584470c5617bc3188105006212fc03683e7010b08241058345042a0212023c53b00620cac2f6403183a6042401880338c720b4c3214031800a14ec184826307a600c4125883b04da00cc18483d306de1272018c1d30a76098c31d8031008e075408486430c4218c42f7862b07f6161a023c1d5000a0c241e980010212080416886430be2188431885ef0c5618fc16b82b909ee1eb4139861908ea152c023814b0aa6031c231403183a618f40e98643006218ea04dc63b0c8600c431e404f8412082c08287dd0ade15d42ab85a305660212026c20107be0b42016c6190016030c2a44001800a029c00083d3099618b2011c4f10e0500060538023000a099408481d303aa026c310804d0c72041431b811f068a1924016863b0c6207cc0fa86190462183c090820b041202243ea8819038e01ac2b0847f0a3a14442d18001009e1b6434380ce809b0c241e984cb0099026e114809a814f1e9400283d30046134411480f3061203e4164862d0626075427c825d014e092c15180d7082a07fa053c1090046074c0ea8639020a188431d80a70c92113c1c240a78c5617bc318812907f6016c05341298c5617bc31881050416082416b861903e2183c07fc0890eee19542f0856f0ac6151c11987e7010903e60e9810900461822079c0230452075404dc06d05e501de3bb80890c0d01362da824b093a098c1388033828e10d2011c00500da0134279803300460f1c195866f057210440a2883c804700cc002804d00da0cac18584f30c020f4c3d58263004619ba019c005009a13cc03b832b00661cca03bc04d06560014185804d09e6180412a806d021208a4336866b0bd205a4308861b096207cc324404d84aa001429d804d03a60f4c04d8619025a1fd4372837d063a18ca026c1d30c86074c12a81bf0452013403b864903fa0b44002844f01e501de0e9863100ee013412a800503a604240df82290c7603e40ae86f103fe17842bb80f3864218fa03bc04d000a14ec0e983d304aa0c2c084863b0c7e18c42f7862b05ae0ae427b861903462012026c1d3021209540df8229009a03cc32481fb05a2113c3c5815d045a09f40c8863b00ee15542f7806080ef06ac25083f70b9e175413485650d7e01dc3ba40f3809a03cc11380f8809b12843c38663009a179a07cc61903e2183c2c2863b0c5617bc29440f38c7618c42f7862b00ba0b5c053c60f03e2186204dc1bf0452057419681fe80ef1c4c26b811d0cbd017625085cf0bc2158c2bb80fb07f608cc2e4820b032e0212026c69b0b9d00ce247806d0c69001608480f30cb2180c32e818b0c4a00143248207095606ac0198679020a1aac2b685750aca1afc2d1871309ae13641eb817d05520da2019c033065601da002c4d101e608a408480330316001403b832b009a187c239840f0ca613ec2248625097e0b541de815906720cd43338603034605b40b88119025601742c2881900ce082c1048198809b03cc019804d000a01dc19584b309a208a4053832308e6061c1be84cf09f61bec1e2813102520e3c2a782df05c6026c32040a781e6062c312810900660134002807705aa12fc33d81210c82) (q (ReplayFast.packedGroup 6 0xc063808f000200543bf8201012e1cdc27284e10c72095c064833f09ca0a8431e836b0f6a1c0412d86e88007000c0e980148007031c0df8097002a00043bf82010e6e139427083f9003a192410187890c6e18c431585ef0ac21c2c1ab83590d3218e40828021000618fa010c5f109ca10f421c8065013606f200ec0c7012e0054000877f04021cdc27284e1067e0fe4047801d0c6e17c4385835706b218e406181f30c3217ec2b7859d0cd20d8431f82a7087218cc20b8076803b139407d8105003a185419381f5102e133c3908592803b1c2c3094015805e125400a810501f6031c047801d057e000404b87370402185c33c84e909c2137c1aa803105ce02b40fa815b01560082017c015020a03ec04b860f066618e2010c60505ce0b5405283bf028604ec0a0802103e6013c2d2807d063203b4032835b00660a941f080388043165401783e30549005632c80c7003a023c15f807f014e000400a85330a6a155c2c185710eb21e2436e8233004205e42b48210802b031c047801d057e0054018c64903561d7200ac01d018e023c058809f0c820afc173809704020efc0a18141002a07d40f986170c3e00c433f81950a7a08ca018c4950c0a000439b84e709c2137c19f804f0062169433c831900ba00ce0c185c6802b0efc09d80a50366125400087370b2a079c05c802f0cfe005430b80370efa0a9427184df0a3603b4019403780021cdc30f804f032a1a843c084de802b16541df813b03661254226852f002a013c27184df006713a41ad402f8366079c2ca849509ce138426f831901da013c019835a803b000404b8737040200743858674803b00740828678802b07940ac81e7018220cc1df8037027e050403285250846005200ec0c7011e00742fd8532803b196433380c70c06023c00780b1016e00740bc806b0471007600d82330ade155c04380e50eb1000e04780b70162003c01e878903561db42ac856108a601ac2c4851d005e00743a986d500060b0c0a983d9034900f6000856b0422041c01e85690ade16643d94097812e037a072c1ad0a55025e04b87a4803b04142b085a30b121a642ac808f0002007206fc0970d01035e27384cf064e060a009c4df062a1fa426783dd00250326197863280270a1c00940c38fd2030a063c74904aa1892009c0130029030e26783dd0c65007629085970ed202dc3c6834f06ce1f0423f801d05b611a4236828e8137105c04d40bf80d61d5a04bc749012e074c1a540b3892a0804324856b03660efc033803703020192053c2e7076a1c1405940a5836604f203fc0e700fd003e06f800e81370adc03b40978e921604310407f81be03943d74077833e1a92038c3fd0d8501b62ee867a80bb13bc27084df06aa1b0202dc3190191013e1f18114808f038c034856a805b16741b1402180421ca2002c6df0a09000600080050c8100a64118472800b0004002802d0052011c1918473030e1c92026c089020a092c0ca8669103215c42ba81190a6a168c1db80b706ce098c0744047805a00a416a84bf00020ef4000867b005200b4302810901f6011c0e6862501121cc4324804f009a016c30f84730efa080410d8585033a046411a405b809a000433d8047039a189433c810901f602243988649005200b409081c70b0a158410085a300fe1ae433a404d800219ec02381cd0c4a19e408480fb01121cc4324804f036600a4016800503e6187c09083d1038e156c2b0818d0b461ae40268473099613341f0845e809f00b425980290002042426882290cfe13ec155882e809b0b5433a880b09321af2023c02d065600a60008641000219c401680290c2e0ccc3884029800219c438880010ce2042404580fb019600140bf867f008e0f0c01684110c0a08a427a82b909120e04232845d0aba09241c7818d0232059c01487a1009a18940fc87290966158434585110ae20c7c11580d10bea080405c83f0809b00b4023800100e219c2023c0010c8204240028001005a19c40bf867f039a189405284f50572011c1998617057213d43128819031a0f44232831f0305011e312867b0242187c1e886f8806706cc0f9877d065e1dcc2fa403181160b62016c0010c82000434080330212013433c8105006200b42a2822f0202113c30b80470c9100b6000803100661a04084804d0cf2041425082070c9200b430b85b3008f06cc16a86751016126419b80eb103d00b6103864903660804000802d0c4a04240268031000a00cc12586810cf2041416a807701121ddc3f681190caa178433a880b079615bc2b1854709320e5c372805d01a203ac14b847b06fe187c05c852d02ca07b2019c1090002013433c810500620b5434086670c06196433d802d0c4a00cc320861f009e011c2a2822f0202174433a880b089e185c19f87f30c920bd40e480ae808f000408486590c06199c340802d0c4a00cc30f8031009a19e43208201040e011c2228648809f000408486810062013433c81050942001417e85b30ce90136000804d0c4a013c320404d800a0004018804d010a092c084806d00b6187c1ca81190b0a0e4202dc06d000204240028031009a021412586810942199c3018659044e016c33f85d50bc20f0c35f85770ac60e4c26b822f045a04640bd81b880db00140008031009a0214125806d0c3e04b41ca404f800201340028031060a) (ReplayFast.packedGroup 6 0x1a0430b80fb0c3e199c30184d10f3e073431280890caa0ad42b782330326063c01f856b01c6174c2a185110d16177c25e403f8dde1aa4353400f8d02185c07d861f00ba1a04173861701f6187c00186710cb2199c30184d10cfe00fc33c804105fa19740e686250112195415a856f0a66167400782330162200c0c7878f01c215ac04885e10ddd010630b8681000619fc01f86790ce20b2407d861f0cb2180c24a81cd0c4a022432a82b50ade0804119818d008219741e88315067a0a4423140418caa167429987a306a21e3c2b08076807f01cc338403b855a16f436b402380761904011807f007a075430c8621032a206415581190c76102c230403789ca1c1c043402380761904002860f0c32075407d84e509a21dfc25680030c6a18ac2f786310c7e00dc31083cf009e008c1af808905fe022c31786370c7604840e387d50ab215842af868b007e01042d886990a221a542b880b10142028c04782010456063c2e285090a3a01840d683770b7e1b642a880930c7a04dc21d80f1022213741ad815102be0c340674093875a096c40483f30735023e1fc86f7084a18f41b983ad0e95022e19a84ad08220c8c089408785fe1c041e488290af500a61258028808b11f43b1403b800a190401d80870c86011430c40878c1e134400186350c3218e43e381730792075431d82ab0c4100ee32186190c8200ec03f84d1000618d431585ef0c62075431f8621009e022417f86550c6e15bc03580750fb901fe002860e80e7124c1a9879b084100e623d86e6800b00e40e9800480d701ac0394039800619c419c803880fb19d432c86670cba097c1568041100e115c2e2842d0cf900e630f800509a21a040e68625007219ec0908401000619c432c86670c060cb419b832509aa19e42fa856f0b3a041403583d50fba08bc40784c70326063c2b580e301ce11ac23784710baa17842ed831106ca158c2d587d305160e3201cc0050c3e000c3388681039a18941968337064a19e42fa8045007219fc32483c50ee21bbc08c82130bc100e600186710c06199c32c8681039a1894022867f078a10fc08284d103b600e433a807307ea100c03a87dd003615bc2ab869b00ee1f642bf40778b3201f203ac40307ea04140c9818f02c20d0410a8105038211ac3644073820a1b0c0828193031e01d403985590d1616342b885db045e1304328856b08d20c6a03ac10508d611c426085d50bc216342bb822f0ca20c6c2b54073838607040468083023617143e884ff068e145426385d50bc2177c2c685130b460bc405a836704ce010a01cc605059200e41bf8243012a0ee2035c1ab094e130439585d50bc2064c0c785650aee158c06e86a70d26147404680830c9501161fe8814800b000c00284bf01960f9a002c003008a041432086350c8618640ea862100d608bc2b785710aae1a6c29a87ef0c760f24039843f000a1f3c31f40058c6e1fbc31d87df0c6217bc31584d10efe13ac381862f04be0d441d9863d04b61d7c26383e90806055c2bf854900ea0012035c643000618d430c84d10efe0804035863b0802048403b863f09d60f3c381804f0c5e0bfc12f81e90c7a0eb4404850d0b56176c3f74077880219a40ca856f0e56155c23586ae80d7190c30c80030c6a04141e4843f00e601dc035407d80fa070a03bc6370402190c001863509a21dfc082835f09d61c0c317825f076618f412d875f00ee1f742ba85a306c60cfc3cd84e108f6127c25b872b049e0f6a03bc6430c3218c42f7862b0be2000c31a8193031e01dc32487a700620814284850704ee13042f085630a26070c1a8807d8106001203bc20109a21dfc0ed84b90ad6137c27080db06b6031414182cb03da0dfc0c240738c86000c31a810505fe013c035c63f00bb0ff4409404f89a21dfc2758412808b000c31a832d0c7100f60018634807719dc2688003006f18d431c863f079e05ca019c4950276088c0e5402f8016056c0f281e704f60554060875102e900ae167835705e9004e022812b0055000e00080030d06074c0008645000700bc009808b01f6000c019822f0ade17ec310402f83a600ba019c1d5005f004c04580fb00061904117856f0bf605da010c495044a0172009c003012e031c047801309ca13a433c853d0d55004e019803d004200cc0638001012e1cdc0018013007600bc3f287890d1615c435580370c3a07dc19d84cf064e20b201bc0030f121a2c2b886ab0bfa19842b085890ab215940478195006d00be001802f0f121a2c2b886ab0cf100ee01981d30075004e24a81f5043a06cc009403b8006025c0008737018e023c01980210bf615bc299859d007619fc06b804f0de500ee24a867f0c0a19e406b88250922041406a80d90f3602dc115833f007606341b082a700e5013e3c485610b12023c3588674805f191c082802e80430084019803d83a6185a01bc22b01ee040c0d5875303ba077c0a785210a7e0b043ae4033818e025c3078333011e000c2fd856f0d5618e2018c1ab0c4d00be001850f0c9100861998096803b0c2c1e987da802b187c0ca879e800700540e9800300021a0a00ac0010c8a000e00a81d30006031c04782bf0062000c0638001002a1dfc10080970e6e1394270833f003a0afc1fc802f07ba209c010402f80021cdc270833f057e133c0fa80218126183a00ec01503a6))) (q (q (ReplayFast.packedGroup 6 0x84274867909ce19fc39f86250c82041425f80030ce2199c301815d040200cc32481ab040608141de876d0d4e1d5c0cb85610a3a14442d1851901a61a2400c403383e606da017c089077900a60f9821d036d0086011800504521a0432081cd0c4a00bc010867909fa041401d86490052010a010c0030ce2008407d839080431344011835f0f3e13bc0178681000a19040e68625000619c401d822f0c9215bc2b884b9036608742ab869b0a6a0fb4010808904de185a010c6810cb2199c301815d0386071c23581ad035e04642608117004219741a887d9024900be001867100661a0432081cd0c4a1964333860309a200bc33c80450112195401f856f046605e400f85e10e1a070c2b0851101a6011c2e9401f82f202242b18547038e070c06985d3035a007c03480e30fa101160028641004608a401784fd0c2e00a4324820504061a0433c86ef0892199c301815d0bc2177c2bb85a3046601bc0cc402f8d02008c32081cd0c4a13441af879f005e022402286751086180c3338681009a022401f804b01ce1ee423887ae809b022401f80a31086012e0c881970ad501163408495039a18940178089007e1924001867109a20b2417d83530db6027c0e68625000619c40ed81b306621a043018667008a1784044867b0b9e11ac29b401980320142022c0890aee151c1198191032e15ac07180d0805f000c01740418dde06ac2ea85e10aca15dc2b182330382065c28e87d10db2043408581a503c20b1405e402f824e185a011c0030ce20014320802f095a073419c80230c4a185c0f980890c920cac33c8765000a190424a802f039a18940018671065619e419c8617011203ec256820109be138419f8041081e0f8c1b185a70aee158c2a38233038e034c0c68119009605ba020c0030ce211cc017c0030ce200cc0028641008200bc34081cd0c4a00ec324821d000619c4057804385d6185a017c0030ce200bc019c0fb020a0bdc30b402f8d02073431280030ce200bc25c84b7096a19242fa803f01120cdc30b402f805e080434081cd0c4a1254270833f0086185c044802d0cf200fc019402d811219540164033815a192401981b3039a189430b8089092a080426f842509c219fc00186710c0a0d5402280e300ca068402682a107c60f7433e85a500f6016c1df82cd026604fc2dd816f0cf6012c1ce80cd0a8e16e2026c49504ae189430b80890cfe196433386030bea013414485330a82155c34d80cd0386071c1f687d9003e1e4a019c1b302aa1fdc0194045811202b402281791085013624a86250c2e022426f82a50f060292022c6490cce181430184d10ad602cc033807b00ca05542d24043892a0804270833f005e1a040018671008a19242538127008501163028219036607c4031852f065a0d6a017c6810cfe07343128495005e185c0448045097200fc32440458402199c30184d109c21c2419f86790caa00fc2b7859d020e08cc1b2819108a215ac26380e30bc2151c2e9402f800619c4340802f000619c4100867f092a181426f84e106ae0d640578649094e1d9c15083e307ba110433e806500aa06840b78119025a01b2020c681008219040e6862505de0112020c681000a19040e68625008a03ec04484490cce180c0ae804d09720104324404d840219040e68625008a022424a84e1067e013433c86550b3a1f32026c49509be10e400184210ce101160028641000619c430b80290c920cb433c81050076185c0018671005e0112020c205040606ac0204045800a190430b80290c9208042538495000619c4270833f065a010e364867880831db405f81988077113c1174029843a00a2017c4b7096a1d9a014c605097206cc0f8842f083600ba011c8110ec500861e580850dc9006e04480158e8a19542ce400f87ee03f2002c00503a6008a002c023000a000c30186670cb219c430f861701f6003c33a8015004213a427386790cfe0654334856d0ae215cc2ba85b10a6a148c2d186870d12073431280890556006c40c80b1016e19ec08c811b01421a3428083ef0a2e153403e826507960edc02680430dca19f4174805f06e2109c09a839e804312b433a861701f6187c00186710cb2199c3018495039a1894044832b0cf2008433f81950cd22064155801b0ae215cc2ba811b0cf614d429185a3016202dc343868901421a341ea83ef0ec601f410b83cb0bf20132010c4ad092a01040224015801e19d4002861701f6187c32c86670c06008c26886810042073431280290f3e005403840218d02003c33a80050c2e03ec30f86590cce180c01184d1039a189401486790042017433f4021800600843384029811203ec035865500ea1b1a010c6170112008425a84208043181401081a7057610843bc84050c92071433d400f800a185c07d861f000619c401184950592003c256803b09d2139c33c867f0cd206542b885750a6a168c0e6862501120aac40c867b023206d401482fd0162197413086b480770014011800f095a000c33882c90c2e03ec30f849500c219fc0ca80730c4a0cac04486790cd20aac40c85710ae615d433d81190a6a148c2d181b50cfa00a417e865d075e00ea014c2c9094a00a432e4073839a008a030c4ad092a01140e68041842e1fc426f400f8c2e03ec30f8681001e06541fe82330ade155c34d81cd0c4a02243f5400f801e) (ReplayFast.packedGroup 5 0x13c268877f09da1f6c29c814307520f240a4814d0be218ac2f786310c1e190c31f863b0c7a0fdc1b98389059a00442a480070402087c07a8053002616bc3e24007800e12e412b802709c2137c029805906aa00342208064802312142408760801f000c010804f007a002c25c81db001206fc268877f000a02b404080110c2a18e400f812d07921fd400a800f08861c9c16581bb0139007e2f786310c1e190c31f863b0c6e0fdc01682b50d860d1c02540158c2a04b41e4837b04c618e400f86430c7e0054317401f849620ec1cb826d00920a4a008c00b007a06fc0108003015a009404e8011003d009601e800300421f6c1e4814d029213b4268877f009e002c0028025004e080431585ef0c62183c31f863b01ea17843aa8642804f12e412b84df065200340ac83dd02dd007e05681bf09a21dfc27680810972027416681bb090e00cc1f084df0402183c07d82b50c85002e0108005001607c414c8549000e04ac02b819b064a0cdc006815902d6068410f81e300c9002601e81bf000600842688005015a0bfc014804f09da002432480310c72009c00f860f0c86022401f4027820a008c0468643094e1bbc2ea85e1047615dc2b185ef045e1e2c11981c1040618c431f863b032e09fa011c03f0c85007e268877f025a0f243fa800f00720c940de400f881a1dba004c003015a1344010802909da0bfc027803d000a002430a8639001e009c011801f0c85008e25c82c909a21dfc17f803505ca0a1414a824d067a0d5c015831705060b2c0c4802f04ba088434e8386803f020431f82b50c1e19542b782330c5617bc318863b003e0fdc011402787a60024268802909da0bfc02782c90efe04b43fa86e50d9e0cf414284830f8600ac18b8079005e0884054400f89a2000c056802100520bfc02784ed000a002431c800f0792009a007c00f0c85009e00484b909a200a427682c905fe1dfc09687f500861f0c01380ef04c1010e25c82c909a21dfc17f803505ca0cf4128835705060b2c1bc8188805f12e4017841e804f00d43e1826108660dec0138487037608f2004c2c909a21dfc17f803500160cdc1068009013208f411f881c80130b24268877f05fe00d40058337041a0c940f880290936010c004823f04c204ac006805704f1010e096843f0486203201ec00303a600f2007c60f0c7e18bc007863a807b15e4001403389a213b40b983070a720f241c3402f890e07b41d08155054900a617f87070a720eec13083c90af5008e2f084c68043000c00cc1d30079000e0018021097e1cfc312802f004600842748679000a1cfc31280030ce2190400c80290eca192200cc0050046)) (q (ReplayFast.packedGroup 4 0x75c314800300021cd2001c1d903ae18a4001859e800b19040e8860d039e000434180038006074c0028003000e002412a801903aa134419c84ad0efe02b401b800b0c9200c419586150c720c8c19a81bd07aa18dc30780890c5617bc31881c30eda15840c881970a22168c05d86890ed5002e2728653081e1182004c007000a000c01e81d309ca006400481bf0c7e139425684d10efe10641e781a30646117c19a8439037900263298323002d001e00181d3007a002400386490016003431585ef0c62190c31f86390f4e18dc082802300760224046808304060814020400d801600f4003864900060084268877f09d6190c31c87a7020a00fc01d80890402183c00684b50989003608284e1067e1b22005c03d000e19240048003004213b418387db003a14e402783a9079200c431585ef0c62190c31f863b0f4e18dc317863d07ee1dd422d85cf04b60dcc091811d0baa17842d881a50aee0e6c163878b085a1a5a003c03d0042000c0058007060e0c2400686150c1e190c31f8639003618ba006c00b0042000c00383070c2a00f425c84d10efe13ac30786430c72022401685ff0569001e01e800b03b600240018021000a1344027800f000e18540068639003e0224307400d825a0f2436786390c1e190c31f862f011203f400a85c2800f) (ReplayFast.packedGroup 0 0xa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1851835 : (runProg 6 (evenMask 217) (s1851835,get4 s1851835 0) p1851835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h30 h44 h58 h59 h60 h64 h84 h92 h110 h122
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1851835 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1553,Z2771,Z3932⟩,⟨Z440,(R u101 Z1896 101),(R u121 Z2942 121),(R Z4165 u60 60)⟩,⟨Z774,Z2255,Z3319,Z774⟩,⟨(R u71 Z1167 71),(R u121 Z2525 121),Z3670,(R u71 Z1167 71)⟩⟩,⟨⟨(R u1 Z45 1),Z1595,Z2798,(R Z4017 u27 27)⟩,⟨Z497,(R u101 (R u71 Z1997 71) 101),(R u57 Z3106 57),Z497⟩,⟨Z882,(R u110 Z2359 110),Z3386,Z882⟩,⟨(R u84 Z1220 84),Z2632,Z3761,(R u84 Z1220 84)⟩⟩,⟨⟨Z159,(R u101 (R u65 Z1703 65) 101),Z2847,(R (R Z4047 u27 27) u60 60)⟩,⟨Z628,(R u57 Z2070 57),(R (R (R Z3180 u30 30) u58 58) u64 64),Z628⟩,⟨(R u92 (R u84 Z1001 84) 92),Z2383,Z3452,(R u92 (R u84 Z1001 84) 92)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z2684,Z3826,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1814,Z2909,Z4118⟩,⟨(R u7 Z716 7),Z2158,Z3260,(R u7 Z716 7)⟩,⟨Z1089,(R (R Z2457 u44 44) u46 46),Z3569,Z1089⟩,⟨(R Z1472 u30 30),(R u101 Z2738 101),Z3879,(R Z1472 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1562,Z2783,(R Z3943 u27 27)⟩,⟨Z452,Z1905,(R u121 Z3026 121),Z452⟩,⟨(R u1 Z814 1),Z2263,Z3328,(R u1 Z814 1)⟩,⟨(R u71 Z1174 71),(R Z2562 u58 58),Z3713,(R u71 Z1174 71)⟩⟩,⟨⟨(R u65 Z71 65),Z1606,Z2808,(R Z4035 u27 27)⟩,⟨Z540,Z2022,(R u57 Z3117 57),Z540⟩,⟨(R u84 Z894 84),(R u110 Z2366 110),Z3397,(R u84 Z894 84)⟩,⟨Z1235,Z2647,Z3776,Z1235⟩⟩,⟨⟨(R u84 Z186 84),Z1750,Z2859,(R Z4062 u60 60)⟩,⟨(R Z647 u69 69),(R u121 Z2093 121),(R u110 Z3198 110),(R Z647 u69 69)⟩,⟨(R u92 (R u84 Z1011 84) 92),Z2392,Z3477,(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u92 Z1373 92),(R u84 Z2688 84),Z3831,(R u92 Z1373 92)⟩⟩,⟨⟨(R u7 Z337 7),(R Z1839 u44 44),(R u57 Z2924 57),(R Z4127 u60 60)⟩,⟨(R u71 Z742 71),Z2188,Z3293,(R u71 Z742 71)⟩,⟨Z1121,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3609,Z1121⟩,⟨Z1497,Z2753,Z3883,Z1497⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1579 u27 27),Z2790,Z3971⟩,⟨Z457,(R u110 (R u101 Z1933 101) 110),(R u121 Z3036 121),Z457⟩,⟨Z833,(R Z2299 u46 46),Z3337,Z833⟩,⟨Z1191,(R Z2589 u122 122),Z3719,Z1191⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1631 u28 28) u64 64),Z2817,(R Z4039 u27 27)⟩,⟨(R (R Z569 u28 28) u44 44),Z2030,(R u121 Z3137 121),(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z906 84),(R u110 Z2370 110),Z3432,(R u84 Z906 84)⟩,⟨(R u121 Z1265 121),Z2659,Z3784,(R u121 Z1265 121)⟩⟩,⟨⟨(R Z270 u5 5),Z1758,Z2875,Z4086⟩,⟨(R (R Z675 u30 30) u46 46),(R u121 Z2106 121),Z3211,(R (R Z675 u30 30) u46 46)⟩,⟨Z1028,Z2411,Z3505,Z1028⟩,⟨(R u92 (R u84 Z1428 84) 92),(R u84 Z2692 84),Z3866,(R u92 (R u84 Z1428 84) 92)⟩⟩,⟨⟨Z360,Z1868,(R u57 Z2928 57),(R Z4137 u60 60)⟩,⟨(R u71 Z751 71),(R (R Z2195 u44 44) u59 59),Z3301,(R u71 Z751 71)⟩,⟨Z1126,Z2488,Z3616,Z1126⟩,⟨Z1534,Z2758,(R Z3906 u27 27),Z1534⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1590,Z2794,(R Z4000 u27 27)⟩,⟨Z484,(R u37 (R u7 Z1962 7) 37),(R u121 Z3041 121),Z484⟩,⟨Z864,(R u101 Z2317 101),Z3373,Z864⟩,⟨(R Z1205 u20 20),Z2594,Z3756,(R Z1205 u20 20)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u37 (R u1 Z1677 1) 37),Z2834,(R Z4043 u27 27)⟩,⟨Z599,Z2054,(R u121 Z3144 121),Z599⟩,⟨(R u84 Z947 84),(R u110 Z2374 110),Z3439,(R u84 Z947 84)⟩,⟨(R u121 Z1279 121),(R u84 Z2677 84),Z3792,(R u121 Z1279 121)⟩⟩,⟨⟨Z292,Z1765,(R Z2884 u64 64),(R Z4097 u60 60)⟩,⟨(R u110 Z698 110),(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R Z3234 u59 59) u64 64),(R u110 Z698 110)⟩,⟨Z1058,Z2427,Z3563,Z1058⟩,⟨(R u92 (R u84 Z1440 84) 92),(R u37 Z2719 37),Z3875,(R u92 (R u84 Z1440 84) 92)⟩⟩,⟨⟨(R u65 Z415 65),(R u101 Z1889 101),(R u121 Z2938 121),(R Z4150 u60 60)⟩,⟨Z768,Z2222,Z3314,Z768⟩,⟨(R u7 Z1137 7),(R u57 Z2503 57),Z3620,(R u7 Z1137 7)⟩,⟨Z1547,Z2766,Z3922,Z1547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1555,Z2773,(R Z3933 u60 60)⟩,⟨Z443,(R u101 Z1898 101),(R u121 Z2943 121),(R Z4166 u60 60)⟩,⟨Z775,Z2257,Z3321,Z775⟩,⟨(R u71 Z1169 71),(R u121 Z2529 121),Z3708,(R u71 Z1169 71)⟩⟩,⟨⟨(R u65 Z65 65),Z1597,Z2799,Z4025⟩,⟨Z500,(R u101 (R u71 Z1999 71) 101),(R u57 Z3110 57),Z500⟩,⟨Z884,(R u110 Z2361 110),Z3388,Z884⟩,⟨(R u84 Z1221 84),Z2641,Z3762,(R u84 Z1221 84)⟩⟩,⟨⟨(R Z164 u20 20),(R u101 (R u65 Z1704 65) 101),Z2855,(R Z4048 u27 27)⟩,⟨Z631,(R u57 Z2074 57),(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64),Z631⟩,⟨(R u92 (R u84 Z1005 84) 92),Z2385,Z3454,(R u92 (R u84 Z1005 84) 92)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z2685,Z3827,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),Z1817,Z2910,Z4120⟩,⟨(R u7 Z719 7),(R u110 Z2161 110),Z3263,(R u7 Z719 7)⟩,⟨Z1092,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3570,Z1092⟩,⟨Z1494,(R u101 Z2742 101),Z3880,Z1494⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1563,Z2784,Z3946⟩,⟨Z453,(R u37 Z1906 37),(R u121 Z3027 121),Z453⟩,⟨(R u1 Z817 1),Z2266,Z3331,(R u1 Z817 1)⟩,⟨(R u71 Z1175 71),(R Z2563 u58 58),Z3715,(R u71 Z1175 71)⟩⟩,⟨⟨Z87,(R (R Z1627 u28 28) u30 30),Z2811,(R Z4036 u27 27)⟩,⟨Z541,Z2025,(R u57 Z3118 57),Z541⟩,⟨(R u84 Z902 84),(R u110 Z2367 110),Z3424,(R u84 Z902 84)⟩,⟨(R u57 Z1242 57),Z2648,Z3778,(R u57 Z1242 57)⟩⟩,⟨⟨Z247,Z1752,Z2863,Z4070⟩,⟨Z652,(R u121 Z2096 121),(R u110 Z3200 110),Z652⟩,⟨(R u92 (R u84 Z1013 84) 92),Z2394,Z3488,(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1393,(R u84 Z2689 84),Z3833,Z1393⟩⟩,⟨⟨(R u7 Z340 7),(R Z1842 u44 44),(R u57 Z2925 57),Z4134⟩,⟨(R u71 Z745 71),(R (R Z2191 u44 44) u59 59),Z3295,(R u71 Z745 71)⟩,⟨Z1123,(R u110 Z2462 110),Z3610,Z1123⟩,⟨Z1498,Z2754,Z3886,Z1498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1581,Z2791,Z3972⟩,⟨Z459,(R u101 Z1934 101),(R u121 Z3037 121),Z459⟩,⟨(R u65 Z847 65),(R u110 (R u101 Z2304 101) 110),Z3339,(R u65 Z847 65)⟩,⟨Z1196,(R Z2591 u122 122),Z3722,Z1196⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2824,(R Z4040 u27 27)⟩,⟨(R (R Z570 u28 28) u44 44),Z2031,(R u121 Z3138 121),(R (R Z570 u28 28) u44 44)⟩,⟨Z917,(R u110 Z2371 110),Z3433,Z917⟩,⟨(R u121 Z1274 121),Z2674,Z3786,(R u121 Z1274 121)⟩⟩,⟨⟨Z285,Z1760,(R Z2880 u64 64),Z4087⟩,⟨(R (R Z678 u30 30) u46 46),Z2112,Z3231,(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1046 u5 5),Z2414,Z3519,(R Z1046 u5 5)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R u84 Z2693 84),Z3868,(R u92 (R u84 Z1429 84) 92)⟩⟩,⟨⟨Z386,Z1869,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4143⟩,⟨Z759,Z2217,Z3302,Z759⟩,⟨Z1127,(R u57 Z2490 57),Z3617,Z1127⟩,⟨Z1535,Z2760,Z3914,Z1535⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1591,Z2795,Z4008⟩,⟨Z486,(R u37 (R u7 Z1973 7) 37),(R u92 Z3096 92),Z486⟩,⟨Z869,(R u101 Z2320 101),Z3382,Z869⟩,⟨(R u84 Z1209 84),(R Z2615 u59 59),Z3758,(R u84 Z1209 84)⟩⟩,⟨⟨Z141,(R u37 (R u1 Z1678 1) 37),Z2837,(R Z4044 u27 27)⟩,⟨Z602,Z2057,(R u121 Z3149 121),Z602⟩,⟨(R u84 Z948 84),(R u110 Z2375 110),Z3443,(R u84 Z948 84)⟩,⟨(R u121 Z1280 121),Z2678,Z3801,(R u121 Z1280 121)⟩⟩,⟨⟨Z293,Z1773,(R Z2885 u64 64),(R Z4098 u60 60)⟩,⟨Z705,(R (R Z2141 u44 44) u58 58),(R (R Z3236 u59 59) u64 64),Z705⟩,⟨(R Z1072 u69 69),Z2430,Z3564,(R Z1072 u69 69)⟩,⟨Z1447,Z2722,Z3876,Z1447⟩⟩,⟨⟨(R u65 Z424 65),(R u101 Z1890 101),(R u121 Z2939 121),(R Z4155 u60 60)⟩,⟨Z770,Z2250,Z3315,Z770⟩,⟨(R u7 Z1139 7),(R u121 Z2516 121),Z3653,(R u7 Z1139 7)⟩,⟨Z1548,Z2767,Z3923,Z1548⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1556,Z2780,(R Z3934 u60 60)⟩,⟨Z446,(R u101 Z1901 101),(R u121 Z2944 121),Z446⟩,⟨Z777,Z2260,Z3322,Z777⟩,⟨(R u71 Z1171 71),(R u121 Z2532 121),Z3710,(R u71 Z1171 71)⟩⟩,⟨⟨(R u65 Z66 65),Z1598,Z2806,(R Z4031 u60 60)⟩,⟨(R Z519 u27 27),(R u101 (R u71 Z2000 71) 101),(R u57 Z3111 57),(R Z519 u27 27)⟩,⟨(R Z887 u20 20),(R u110 Z2362 110),Z3390,(R Z887 u20 20)⟩,⟨Z1224,Z2642,Z3763,Z1224⟩⟩,⟨⟨(R u84 Z179 84),Z1712,Z2856,(R Z4049 u27 27)⟩,⟨Z635,(R u57 Z2076 57),(R (R (R Z3183 u30 30) u46 46) u58 58),Z635⟩,⟨(R u92 (R u84 Z1007 84) 92),Z2388,Z3456,(R u92 (R u84 Z1007 84) 92)⟩,⟨(R (R Z1313 u30 30) u58 58),(R u84 Z2686 84),Z3829,(R (R Z1313 u30 30) u58 58)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1818,Z2911,Z4125⟩,⟨(R u7 Z722 7),(R Z2167 u122 122),Z3291,(R u7 Z722 7)⟩,⟨Z1111,(R (R Z2459 u46 46) u64 64),Z3589,Z1111⟩,⟨Z1495,(R u101 Z2745 101),Z3881,Z1495⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1568,Z2786,(R Z3957 u60 60)⟩,⟨Z454,(R u37 Z1908 37),(R u121 Z3028 121),Z454⟩,⟨(R u1 Z821 1),Z2276,Z3333,(R u1 Z821 1)⟩,⟨Z1182,(R Z2566 u58 58),Z3716,Z1182⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2813,(R Z4037 u27 27)⟩,⟨Z546,Z2028,(R u121 Z3132 121),Z546⟩,⟨(R u84 Z903 84),(R u110 Z2368 110),Z3425,(R u84 Z903 84)⟩,⟨(R u57 Z1244 57),Z2650,Z3780,(R u57 Z1244 57)⟩⟩,⟨⟨Z261,Z1753,Z2866,(R Z4076 u60 60)⟩,⟨(R Z673 u30 30),(R u121 Z2100 121),(R u110 Z3204 110),(R Z673 u30 30)⟩,⟨(R u92 (R u84 Z1014 84) 92),Z2401,Z3500,(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z2690,Z3854,(R u92 (R u84 Z1422 84) 92)⟩⟩,⟨⟨(R u7 Z341 7),Z1865,(R u57 Z2926 57),Z4135⟩,⟨(R u71 Z746 71),(R (R Z2193 u44 44) u59 59),Z3296,(R u71 Z746 71)⟩,⟨Z1124,(R u110 Z2464 110),Z3614,Z1124⟩,⟨Z1499,Z2755,Z3895,Z1499⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1582,Z2792,Z3973⟩,⟨Z473,(R u110 (R u101 Z1936 101) 110),(R u121 Z3038 121),Z473⟩,⟨(R u65 Z849 65),(R u110 (R u101 Z2310 101) 110),Z3351,(R u65 Z849 65)⟩,⟨Z1197,(R Z2592 u122 122),Z3733,Z1197⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u37 (R u1 Z1666 1) 37),Z2830,(R Z4041 u27 27)⟩,⟨(R (R Z571 u28 28) u44 44),Z2051,(R u121 Z3142 121),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z938 u20 20) u27 27),(R u110 Z2372 110),Z3434,(R (R Z938 u20 20) u27 27)⟩,⟨(R u121 Z1276 121),Z2675,Z3787,(R u121 Z1276 121)⟩⟩,⟨⟨Z287,Z1761,(R Z2881 u64 64),Z4090⟩,⟨(R u110 Z694 110),Z2117,(R (R Z3232 u59 59) u64 64),(R u110 Z694 110)⟩,⟨Z1051,Z2418,Z3524,Z1051⟩,⟨(R u92 (R u84 Z1435 84) 92),Z2700,Z3873,(R u92 (R u84 Z1435 84) 92)⟩⟩,⟨⟨Z387,Z1870,(R u121 Z2935 121),(R Z4144 u60 60)⟩,⟨Z761,Z2219,Z3304,Z761⟩,⟨Z1128,(R u57 Z2493 57),Z3618,Z1128⟩,⟨Z1536,Z2762,Z3920,Z1536⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1592,Z2796,Z4010⟩,⟨Z487,(R u37 (R u7 Z1974 7) 37),(R Z3099 u122 122),Z487⟩,⟨Z873,(R u110 Z2356 110),Z3384,Z873⟩,⟨Z1212,(R Z2616 u59 59),Z3759,Z1212⟩⟩,⟨⟨Z152,(R u101 (R u65 Z1692 65) 101),Z2841,(R Z4045 u27 27)⟩,⟨(R Z621 u5 5),Z2061,(R u121 Z3150 121),(R Z621 u5 5)⟩,⟨(R u84 Z952 84),(R u110 Z2379 110),Z3445,(R u84 Z952 84)⟩,⟨Z1282,Z2681,Z3823,Z1282⟩⟩,⟨⟨(R Z295 u69 69),Z1799,Z2906,(R Z4111 u60 60)⟩,⟨(R u7 Z707 7),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3258,(R u7 Z707 7)⟩,⟨Z1076,Z2432,Z3566,Z1076⟩,⟨(R Z1469 u30 30),(R u101 Z2729 101),Z3877,(R Z1469 u30 30)⟩⟩,⟨⟨(R u65 Z431 65),(R u101 Z1892 101),(R u121 Z2940 121),(R Z4159 u60 60)⟩,⟨Z771,Z2251,Z3316,Z771⟩,⟨(R u7 Z1145 7),(R u121 Z2519 121),Z3663,(R u7 Z1145 7)⟩,⟨Z1549,Z2768,Z3925,Z1549⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1557,Z2781,Z3938⟩,⟨Z450,(R u101 (R Z1904 u69 69) 101),(R (R u121 Z2945 121) u122 122),Z450⟩,⟨Z778,Z2261,Z3325,Z778⟩,⟨(R u71 Z1172 71),Z2537,Z3712,(R u71 Z1172 71)⟩⟩,⟨⟨(R u65 Z70 65),Z1604,Z2807,(R Z4034 u27 27)⟩,⟨Z535,Z2011,(R u57 Z3112 57),Z535⟩,⟨(R u84 Z891 84),(R u110 Z2365 110),Z3395,(R u84 Z891 84)⟩,⟨(R u84 Z1227 84),Z2644,Z3764,(R u84 Z1227 84)⟩⟩,⟨⟨(R u84 Z183 84),Z1726,Z2858,Z4058⟩,⟨Z644,(R u57 Z2080 57),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64),Z644⟩,⟨(R u92 (R u84 Z1010 84) 92),Z2389,Z3458,(R u92 (R u84 Z1010 84) 92)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z2687,Z3830,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z334,Z1825,(R u57 Z2923 57),(R Z4126 u60 60)⟩,⟨(R u7 Z725 7),Z2170,Z3292,(R u7 Z725 7)⟩,⟨Z1113,(R (R Z2460 u44 44) u64 64),Z3596,Z1113⟩,⟨Z1496,Z2748,Z3882,Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1569,Z2788,(R Z3963 u27 27)⟩,⟨Z456,(R u101 Z1932 101),(R u121 Z3029 121),Z456⟩,⟨(R u1 Z823 1),(R u37 Z2291 37),Z3335,(R u1 Z823 1)⟩,⟨Z1184,(R Z2588 u122 122),Z3718,Z1184⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2815,(R Z4038 u27 27)⟩,⟨(R Z567 u28 28),Z2029,(R u121 Z3136 121),(R Z567 u28 28)⟩,⟨(R u84 Z905 84),(R u110 Z2369 110),Z3427,(R u84 Z905 84)⟩,⟨(R u57 Z1245 57),Z2653,Z3783,(R u57 Z1245 57)⟩⟩,⟨⟨Z264,Z1755,Z2869,Z4085⟩,⟨(R Z674 u46 46),(R u121 Z2102 121),(R Z3206 u122 122),(R Z674 u46 46)⟩,⟨Z1025,Z2408,Z3501,Z1025⟩,⟨(R u92 (R u84 Z1425 84) 92),(R u84 Z2691 84),Z3861,(R u92 (R u84 Z1425 84) 92)⟩⟩,⟨⟨(R u7 Z344 7),Z1867,(R u57 Z2927 57),Z4136⟩,⟨(R u71 Z749 71),(R (R Z2194 u44 44) u59 59),Z3298,(R u71 Z749 71)⟩,⟨Z1125,(R u110 Z2475 110),Z3615,Z1125⟩,⟨Z1533,Z2757,(R Z3905 u27 27),Z1533⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1586,Z2793,(R Z3977 u60 60)⟩,⟨Z476,(R u110 (R u101 Z1939 101) 110),(R u121 Z3040 121),Z476⟩,⟨Z859,(R u110 (R u101 Z2311 101) 110),Z3352,Z859⟩,⟨Z1202,(R Z2593 u122 122),Z3754,Z1202⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u37 (R u1 Z1672 1) 37),Z2833,(R Z4042 u27 27)⟩,⟨(R (R Z572 u28 28) u44 44),Z2053,(R u121 Z3143 121),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z942 u20 20) u27 27),(R u110 Z2373 110),Z3437,(R (R Z942 u20 20) u27 27)⟩,⟨(R u121 Z1277 121),Z2676,Z3791,(R u121 Z1277 121)⟩⟩,⟨⟨Z290,Z1763,(R Z2883 u64 64),Z4096⟩,⟨(R u110 Z697 110),(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R Z3233 u59 59) u64 64),(R u110 Z697 110)⟩,⟨Z1054,Z2420,Z3545,Z1054⟩,⟨(R u92 (R u84 Z1438 84) 92),(R u37 Z2716 37),Z3874,(R u92 (R u84 Z1438 84) 92)⟩⟩,⟨⟨(R u1 Z398 1),(R u37 (R Z1888 u5 5) 37),(R u121 Z2936 121),Z4149⟩,⟨Z764,Z2220,Z3307,Z764⟩,⟨(R u7 Z1132 7),(R u57 Z2497 57),Z3619,(R u7 Z1132 7)⟩,⟨Z1546,Z2764,Z3921,Z1546⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1594,Z2797,(R Z4014 u60 60)⟩,⟨Z493,(R u101 (R u71 Z1988 71) 101),Z3105,Z493⟩,⟨Z881,(R u110 Z2358 110),Z3385,Z881⟩,⟨(R u84 Z1215 84),(R Z2620 u59 59),Z3760,(R u84 Z1215 84)⟩⟩,⟨⟨Z156,(R u101 (R u65 Z1698 65) 101),Z2843,(R Z4046 u27 27)⟩,⟨(R Z625 u5 5),(R u57 Z2067 57),Z3158,(R Z625 u5 5)⟩,⟨(R u92 (R u84 Z998 84) 92),Z2382,Z3446,(R u92 (R u84 Z998 84) 92)⟩,⟨Z1288,(R u84 Z2682 84),Z3825,Z1288⟩⟩,⟨⟨(R u7 Z305 7),Z1813,Z2907,Z4115⟩,⟨(R u7 Z713 7),(R u110 Z2154 110),Z3259,(R u7 Z713 7)⟩,⟨Z1079,Z2435,Z3568,Z1079⟩,⟨(R Z1470 u30 30),(R u101 Z2736 101),Z3878,(R Z1470 u30 30)⟩⟩,⟨⟨Z436,(R u101 Z1895 101),(R u121 Z2941 121),(R Z4162 u60 60)⟩,⟨Z773,Z2252,Z3317,Z773⟩,⟨(R u71 Z1165 71),(R u121 Z2523 121),Z3665,(R u71 Z1165 71)⟩,⟨Z1552,Z2770,Z3926,Z1552⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1851835 ok1851835)
