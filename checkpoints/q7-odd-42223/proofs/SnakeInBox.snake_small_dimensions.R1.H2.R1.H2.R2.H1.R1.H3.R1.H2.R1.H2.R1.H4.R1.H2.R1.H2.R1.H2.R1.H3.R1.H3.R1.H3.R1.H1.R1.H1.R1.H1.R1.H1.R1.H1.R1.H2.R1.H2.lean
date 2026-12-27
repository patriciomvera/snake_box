import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s1453877 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3473791) (lf 286739) (lf 286739)) (lf 127555161342088) (lf 121510330671253) (lf 132507192107241)) (node (lf 14026940553) (lf 11879686289) (lf 123709890977949) (lf 141304224653533)) (node (lf 10404368998033204142098) (lf 2089153) (lf 130307497681061) (lf 3326223)) (node (lf 106113677893777) (lf 8560262142083443769480) (lf 62129722662989) (lf 3391829))) (node (node (node (lf 13221568645) (lf 2080894) (lf 13221568645) (lf 13221568645)) (lf 1053944579064422562) (lf 122059885166742) (lf 811091)) (node (lf 99516339626131) (lf 1387139475112869924) (lf 69825498701915) (lf 1720444884563640414)) (node (lf 103914386186381) (lf 12953559217) (lf 108203214782563847118569510) (lf 3178785)) (node (lf 15235063971) (lf 7315496973) (lf 139104396091621) (lf 3514795))) (node (node (lf 10268844169) (lf 8707655931444491223180) (lf 1008925627771322520) (lf 16443416757)) (node (lf 1237015) (lf 1414197357163462698) (lf 106389051217826615441096736) (lf 141303419248833)) (node (lf 6375596055) (lf 117111747322053) (lf 128108608659657) (lf 3424565)) (node (lf 15369281699) (lf 53331750363153) (lf 62129856929895) (lf 3506539))) (node (node (lf 385055) (lf 1450033) (lf 68725718605909) (lf 16980599003)) (node (lf 10330573028833030774792) (lf 106115557138589) (lf 6913024035) (lf 3514795)) (node (lf 35736342732825) (lf 1646665) (lf 16040960235) (lf 3195205)) (node (lf 56628003266595) (lf 5704933395) (lf 1080995317913796782) (lf 3228023)))) (node (node (node (node (lf 1335443) (lf 1277980) (lf 1335443) (lf 1335443)) (lf 32438613270563) (lf 9002984002601856041108) (lf 9445818464107210014896)) (node (lf 7674638256168252833928) (lf 132503030833297) (lf 123709890928845) (lf 9445872513900345131228)) (node (lf 120409073901723) (lf 17114292399) (lf 9003074085041039229124) (lf 3408153)) (node (lf 123708011454609) (lf 1925325) (lf 62129722466349) (lf 3539285))) (node (node (lf 11074183301) (lf 24741897609229) (lf 48933972287513) (lf 2056437)) (node (lf 99516339658901) (lf 169328549208100) (lf 15101321435) (lf 17249067231)) (node (lf 6936696433977169445004) (lf 17248559265) (lf 131407143526599) (lf 3227941)) (node (lf 1351717) (lf 15906513101) (lf 139104396091565) (lf 3424613))) (node (node (lf 1155085) (lf 1433647) (lf 6376087579) (lf 2056315)) (node (lf 10671562903) (lf 12685107355) (lf 123710025212121) (lf 1157563658807279808)) (node (lf 14966595743) (lf 125907571875973) (lf 15638257865) (lf 3359035)) (node (lf 12148121765) (lf 123709085556937) (lf 69826572574767) (lf 3309935))) (node (node (lf 11678236816) (lf 35737416605713) (lf 68725987057749) (lf 17114816699)) (node (lf 119307280507017) (lf 139101174472861) (lf 15772475619) (lf 3178761)) (node (lf 35736342700049) (lf 99135754527527676485877828) (lf 16040943787) (lf 3490121)) (node (lf 1433767) (lf 1794259) (lf 1974385) (lf 3219847)))) (node (node (node (node (lf 2483101701) (lf 1572928) (lf 2483101701) (lf 2483101701)) (lf 58827831861283) (lf 14564253847) (lf 9445818463007429755056)) (node (lf 10403094675) (lf 8855301943827497320592) (lf 123709890863261) (lf 9335178535360133824700)) (node (lf 981886983952621714) (lf 1144019870952046750) (lf 9003074083391570215076) (lf 3195163)) (node (lf 8265006124671624741008) (lf 5436448837) (lf 68726792233005) (lf 3244383))) (node (node (lf 1122313) (lf 11068532859376786292772) (lf 14564368537) (lf 2056403)) (node (lf 99516339626117) (lf 103366241058964) (lf 15101321375) (lf 1153061709118554334)) (node (lf 8117414155484147122316) (lf 55530505183301) (lf 1071984270166769830) (lf 3309867)) (node (lf 29140078338053) (lf 15906611405) (lf 130307497500845) (lf 3359079))) (node (node (lf 9887797112474236461060) (lf 7449468971) (lf 14967070875) (lf 8389615675)) (node (lf 1302679) (lf 139101174472891) (lf 9445746397716005191840) (lf 3252619)) (node (lf 1302679) (lf 954875284611965060) (lf 16175145161) (lf 3350935)) (node (lf 15369412773) (lf 132505178579089) (lf 13503521126143666995246) (lf 3441009))) (node (node (lf 5435957261) (lf 11215908654132681342992) (lf 68725718556749) (lf 1711436586065690716)) (node (lf 972865490711134356) (lf 139100905906333) (lf 1876069) (lf 3178765)) (node (lf 87046200935750735069642768) (lf 119310502125765) (lf 1941613) (lf 3260747)) (node (lf 11879637157) (lf 51133264076869) (lf 62129722499121) (lf 3441021)))) (node (node (node (node (lf 4630814725) (lf 1867876) (lf 4630814725) (lf 4630814725)) (lf 129204227498147) (lf 122060287918278) (lf 974899)) (node (lf 945840594210685075) (lf 3959840803) (lf 139103053717661) (lf 14093884496544902529118)) (node (lf 1279039888305635340) (lf 175926222979104) (lf 108203214782563847118798918) (lf 3391773)) (node (lf 3422855203) (lf 6241755205) (lf 132507057873069) (lf 3375457))) (node (node (lf 1188989885118226436) (lf 130303739125901) (lf 123709622493385) (lf 16980549845)) (node (lf 6641530511650192507012) (lf 1098981675319459988) (lf 1843297) (lf 141304358772929)) (node (lf 2214846487) (lf 55531042086981) (lf 57731273498697) (lf 3178801)) (node (lf 10773132750418740527108) (lf 1712209) (lf 8855504637150434525356) (lf 3539303))) (node (node (lf 95118293082253) (lf 16040468655) (lf 1810525) (lf 8255266875)) (node (lf 10330428900450345598984) (lf 103916399599773) (lf 1859683) (lf 3350935)) (node (lf 35736342749213) (lf 21878079559) (lf 7315742763) (lf 3473729)) (node (lf 125905692565637) (lf 132506252353681) (lf 140203907735783) (lf 3359091))) (node (node (lf 9731940489) (lf 132503030849709) (lf 105180088500219139439820828) (lf 208915598770268)) (node (lf 1269787) (lf 9298010295745849426076) (lf 13134550210374361710628) (lf 3211535)) (node (lf 106113677910169) (lf 119310502125705) (lf 68726792478821) (lf 3178833)) (node (lf 96768164659336) (lf 1531274456545771588) (lf 111225344864161882050265136) (lf 3359103))))) (node (node (node (node (node (lf 141839281831940) (lf 3506559) (lf 141839281831940) (lf 141839281831940)) (lf 127555161325704) (lf 9003002018649834406084) (lf 132507192107217)) (node (lf 11879587985) (lf 16174686381) (lf 139103053766869) (lf 141304224522429)) (node (lf 87421711769747) (lf 1532079) (lf 125909316706469) (lf 3211543)) (node (lf 123705863938193) (lf 8560262142083443753096) (lf 62129722662957) (lf 3424597))) (node (node (lf 10000375941) (lf 1417261) (lf 1777753) (lf 811059)) (node (lf 117108525670547) (lf 169328549208114) (lf 69825498701855) (lf 14093884496544902529118)) (node (lf 121508719730843) (lf 12953559201) (lf 108203214782563297027211302) (lf 3359011)) (node (lf 15235080355) (lf 100344827939109294114897932) (lf 132507057823949) (lf 3539297))) (node (node (lf 13490069641) (lf 8707709976289488486540) (lf 1794139) (lf 1135041811574325428)) (node (lf 152834129715218) (lf 1414197357163462682) (lf 12986944728738600517664) (lf 1157564759124345056)) (node (lf 10805829787) (lf 125907840344261) (lf 15638257893) (lf 3473717)) (node (lf 99517413499043) (lf 62128917192721) (lf 69826572574827) (lf 3309933))) (node (node (lf 148437157003280) (lf 35737416622125) (lf 51133398294557) (lf 16980598971)) (node (lf 84122774184073) (lf 139101174472885) (lf 15504023779) (lf 3522821)) (node (lf 53328528777241) (lf 57729796874311) (lf 16846266603) (lf 3227975)) (node (lf 161631296610338) (lf 1745107) (lf 1144046262788374702) (lf 3252619)))) (node (node (node (node (lf 10872832132) (lf 1409068) (lf 10872832132) (lf 10872832132)) (lf 58827831877675) (lf 9003002017000365523092) (lf 8892402629997261095088)) (node (lf 1204243) (lf 12953460881) (lf 139103322218709) (lf 9445872513900345131196)) (node (lf 120409073868947) (lf 17114292383) (lf 9003074085041039229092) (lf 3424537)) (node (lf 7084274890716363292816) (lf 1925339) (lf 68726792429645) (lf 3244381))) (node (node (lf 13221666949) (lf 59926403964965) (lf 53332287234073) (lf 2007267)) (node (lf 99516071190661) (lf 103915996881045) (lf 140202833862875) (lf 17114816751)) (node (lf 8117288054694580748428) (lf 1153027620096835744) (lf 1071984270166999238) (lf 3211559)) (node (lf 29140078338083) (lf 14832738501) (lf 132507057627309) (lf 3457381))) (node (node (lf 24740957921293) (lf 3288719403) (lf 14967087323) (lf 8523849851)) (node (lf 1253527) (lf 12550758555) (lf 141302345490593) (lf 3162371)) (node (lf 10671579287) (lf 125908377247941) (lf 132506789388489) (lf 3391803)) (node (lf 11611185285) (lf 132505178579145) (lf 69826438324327) (lf 3342703))) (node (node (lf 1187857) (lf 62126769446957) (lf 53332555767837) (lf 16846250171)) (node (lf 88520954912905) (lf 103915996946589) (lf 15504007331) (lf 3211529)) (node (lf 53328528744465) (lf 99135164195684672269221896) (lf 15772442795) (lf 3539273)) (node (lf 15503581351) (lf 1728659) (lf 62129856946225) (lf 3375485)))) (node (node (node (node (lf 4630585349) (lf 1638472) (lf 4630585349) (lf 4630585349)) (lf 10994520702001000833058) (lf 14967005383) (lf 1007735)) (node (lf 14161191059) (lf 3959857203) (lf 139103322218653) (lf 9445872510601273245884)) (node (lf 1286173) (lf 1581121) (lf 9003074085041038983332) (lf 3244315)) (node (lf 8265006124671490523280) (lf 6241787981) (lf 110016382146554406048989228) (lf 3277151))) (node (node (lf 40133315338245) (lf 11068532859376786243596) (lf 15101272265) (lf 1859795)) (node (lf 117108525670533) (lf 134153036538020) (lf 140202833862815) (lf 141304359002353)) (node (lf 8117414157133615890572) (lf 55531042054213) (lf 1071983720075411622) (lf 3457325)) (node (lf 55528894341157) (lf 14832738445) (lf 139104127393965) (lf 3408231))) (node (node (lf 9887797121270329483268) (lf 7449468967) (lf 14698569883) (lf 8523833451)) (node (lf 1253401) (lf 103916399665325) (lf 9445746397716005126304) (lf 3285391)) (node (lf 1826975) (lf 1026932878649892996) (lf 1080992019110461640) (lf 3375425)) (node (lf 15369281669) (lf 132506252353737) (lf 13503584176538450182190) (lf 3457393))) (node (node (lf 5435957257) (lf 11216124826914795126800) (lf 51132995575837) (lf 208915598884972)) (node (lf 972861642219094152) (lf 7084401006900703232156) (lf 59930162274341) (lf 3195149)) (node (lf 88521357631641) (lf 128106595147973) (lf 62129722712165) (lf 3293515)) (node (lf 11208532105) (lf 12544200349672429731908) (lf 62129454063665) (lf 3473789)))) (node (node (node (node (lf 9592613182895642705925) (lf 1884262) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 129205167038635) (lf 122060287918230) (lf 1007715)) (node (lf 86321931657363) (lf 3959840787) (lf 139103053652125) (lf 1720444884832141422)) (node (lf 1279072873855819802) (lf 175926222913568) (lf 108203214782563847118798886) (lf 3440925)) (node (lf 2886000675) (lf 7315497029) (lf 139104127639781) (lf 3408225))) (node (node (lf 9731907717) (lf 103915460010125) (lf 123709622493337) (lf 16980549813)) (node (lf 7822122132367603810436) (lf 1368215) (lf 53332690051153) (lf 141304224686305)) (node (lf 6375612447) (lf 55530505150469) (lf 62129454243913) (lf 3309873)) (node (lf 10773348923200854310916) (lf 53331750395977) (lf 9298226494919463764140) (lf 3359083))) (node (node (lf 95118293049477) (lf 1433771) (lf 53332555817045) (lf 8255135803)) (node (lf 10330573015638421454856) (lf 139100906021037) (lf 6913040483) (lf 3449251)) (node (lf 35736342749209) (lf 21878325319) (lf 7449960547) (lf 3506497)) (node (lf 125906229436549) (lf 1080987069898653896) (lf 132507192058031) (lf 3391859))) (node (node (lf 10805715085) (lf 12953460911) (lf 105181121531399715726917660) (lf 141304224768237)) (node (lf 32437673631771) (lf 1581243) (lf 13134568224772871192612) (lf 3244303)) (node (lf 123705863954585) (lf 8560262142083443769540) (lf 59930565189677) (lf 3211601)) (node (lf 127555161342116) (lf 1531274456747122756) (lf 13577312605488510795824) (lf 3383707))))) (node (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (lf 1400875) (lf 8117540287063797563540) (lf 141303419347177)) (node (lf 14027071633) (lf 106114751766673) (lf 121510733455517) (lf 139104664527069)) (node (lf 102814874558611) (lf 1532063) (lf 130307766132901) (lf 3227927)) (node (lf 106113677861009) (lf 181426532859980) (lf 68727060930637) (lf 3473749))) (node (node (lf 11074117765) (lf 26941055131661) (lf 53332287332425) (lf 679987)) (node (lf 117110136283283) (lf 1387139475112869924) (lf 1576312652513886238) (lf 17249067259)) (node (lf 103914654638229) (lf 17248559293) (lf 131407277777123) (lf 3457315)) (node (lf 15235113123) (lf 14027432133) (lf 132507057823917) (lf 3375461))) (node (node (lf 13490135177) (lf 8707709974640019669132) (lf 6376104027) (lf 8523800679)) (node (lf 10268893331) (lf 11585104749883086422042) (lf 12986944728738332016672) (lf 1157564759124213952)) (node (lf 10805829783) (lf 112713432342661) (lf 132506789404873) (lf 3506485)) (node (lf 125905692565667) (lf 12396644407632368042000) (lf 69826572574823) (lf 3211631))) (node (node (lf 1302673) (lf 62125695688749) (lf 68725718605853) (lf 17114816747)) (node (lf 88520954929289) (lf 106115557073053) (lf 15772459235) (lf 3547567)) (node (lf 35736342732817) (lf 44535120453641) (lf 16040943843) (lf 3342663)) (node (lf 1368227) (lf 14698586323) (lf 1144046262788341934) (lf 3449251)))) (node (node (node (node (lf 1089541) (lf 1474612) (lf 1089541) (lf 1089541)) (lf 32438747488291) (lf 9003002018649834291348) (lf 9445818464107209818288)) (node (lf 1812127763) (lf 16174817457) (lf 123709890928797) (lf 9445872513900345000124)) (node (lf 837756402579759250) (lf 2089135) (lf 8707908163813707907236) (lf 3490073)) (node (lf 8265006124671624773784) (lf 15705260236) (lf 68726792429613) (lf 3277149))) (node (node (lf 13221798021) (lf 59926672416781) (lf 15101272277) (lf 2007251)) (node (lf 117108257235077) (lf 134702859460757) (lf 123710025195679) (lf 17114816735)) (node (lf 8117414157133615939732) (lf 1613893) (lf 1071984270166999206) (lf 3227943)) (node (lf 55528357404707) (lf 15906480325) (lf 139104127590605) (lf 3506533))) (node (node (lf 24740957888517) (lf 3288719399) (lf 14967070931) (lf 8389615723)) (node (lf 10671546515) (lf 1126003273486385306) (lf 9445746397716005191888) (lf 3195139)) (node (lf 1302683) (lf 125907840311429) (lf 16175145189) (lf 3440955)) (node (lf 15369347237) (lf 132506252353741) (lf 69826438324271) (lf 3375473))) (node (node (lf 1140957193) (lf 62125695672337) (lf 53332555702301) (lf 16846119099)) (node (lf 119307280490633) (lf 139100905971885) (lf 15772442787) (lf 3227913)) (node (lf 53330676293657) (lf 99135754527527676485877768) (lf 16846250155) (lf 3195211)) (node (lf 1892519) (lf 14698569875) (lf 62129856913457) (lf 3391869)))) (node (node (node (node (lf 2483134469) (lf 1736788) (lf 2483134469) (lf 2483134469)) (lf 10994736874783114616866) (lf 14161600663) (lf 974947)) (node (lf 10403111059) (lf 3557187619) (lf 139103053717709) (lf 2089087)) (node (lf 18143888236557) (lf 1441187618644951072) (lf 1892455) (lf 3277083)) (node (lf 1335331) (lf 7315529805) (lf 132507057873125) (lf 3318163))) (node (node (lf 40133852209157) (lf 130304007577771) (lf 15101272217) (lf 137455329886418)) (node (lf 117110136348821) (lf 134153036538004) (lf 17114587355) (lf 141304359002337)) (node (lf 1302559) (lf 46734143692805) (lf 1908841) (lf 3457327)) (node (lf 55528357404677) (lf 15906480269) (lf 9298240007368016167116) (lf 3424615))) (node (node (lf 86321394720901) (lf 11142328842871013457958) (lf 16846119067) (lf 8523833435)) (node (lf 31338296188937) (lf 103916399665309) (lf 9445746397715736690848) (lf 3293443)) (node (lf 1318945) (lf 1026937276964839556) (lf 1925227) (lf 3408193)) (node (lf 99517413499013) (lf 123709085524113) (lf 132507192090855) (lf 3482023))) (node (node (lf 3288604689) (lf 11879702701) (lf 68725718556701) (lf 208915598884956)) (node (lf 972865490711134344) (lf 9298023808194401697948) (lf 13134568226422340206660) (lf 3244301)) (node (lf 106113677910173) (lf 119311039013063) (lf 68727060930667) (lf 3342667)) (node (lf 15637733541) (lf 1531274456747122770) (lf 13577312605488510992464) (lf 3506557)))) (node (node (node (node (lf 10000343173) (lf 1966192) (lf 10000343173) (lf 10000343173)) (lf 129205167022243) (lf 118761350283414) (lf 1007699)) (node (lf 99516071190675) (lf 1482805) (lf 8265136760400524181660) (lf 1720444884832141406)) (node (lf 1279072873855819788) (lf 1441187618644951072) (lf 108202919607636519910162470) (lf 3490077)) (node (lf 87650737709102135901454371) (lf 5167947789) (lf 130307900350637) (lf 3440993))) (node (node (lf 10268778629) (lf 6936768500368374268044) (lf 119311307448473) (lf 16443547861)) (node (lf 7822230218758660702340) (lf 1360022) (lf 53332690018385) (lf 141304224686273)) (node (lf 2080595991) (lf 55531042021381) (lf 62129454227529) (lf 3375413)) (node (lf 11611185315) (lf 62128917192781) (lf 9298240007367613317292) (lf 3391851))) (node (node (lf 112711552966797) (lf 1433767) (lf 68725987057755) (lf 17114833147)) (node (lf 10330573028833030774806) (lf 139100906021021) (lf 7181475939) (lf 3457285)) (node (lf 53328528793625) (lf 15503794375) (lf 7449960491) (lf 3522881)) (node (lf 8412526040113556504708) (lf 1728595) (lf 140203907735727) (lf 3424627))) (node (node (lf 10805715081) (lf 16174686383) (lf 123709890978005) (lf 139105067049149)) (node (lf 32437539397651) (lf 1581231) (lf 13134568226422339960868) (lf 3260687)) (node (lf 123708011454623) (lf 7969930299079227113608) (lf 68726792478765) (lf 3342673)) (node (lf 1044931881714614408) (lf 121510599237829) (lf 13577312605488242360368) (lf 3408255))))) (node (node (node (node (node (lf 1335429) (lf 1245208) (lf 1335429) (lf 1335429)) (lf 32438747504683) (lf 9003002018649834406036) (lf 9445818464107210014928)) (node (lf 14027202705) (lf 132504104607917) (lf 139103053766813) (lf 139104127525053)) (node (lf 120409073885339) (lf 2089147) (lf 134705543946405) (lf 3277079)) (node (lf 123705863905425) (lf 1794253) (lf 68727060930605) (lf 3490133))) (node (node (lf 13221601413) (lf 59926672416811) (lf 53332287332377) (lf 13651140118577370775602)) (node (lf 86321931657349) (lf 169328347856932) (lf 1576329145188302878) (lf 17249067247)) (node (lf 121508719730837) (lf 17248559281) (lf 128108608413863) (lf 3178789)) (node (lf 1017906985415508131) (lf 14832771277) (lf 139104396091597) (lf 3391845))) (node (node (lf 900803498022609028) (lf 8707709976289488437388) (lf 6241869851) (lf 205617131085926)) (node (lf 10268893331) (lf 12685107371) (lf 12986944727638820388896) (lf 1157564758318907584)) (node (lf 1319071) (lf 125908377215173) (lf 16175145191) (lf 3522869)) (node (lf 125906229436579) (lf 12396716465226405969936) (lf 62129856897071) (lf 3285391))) (node (node (lf 1433745) (lf 62126769446959) (lf 53332555767885) (lf 17114816731)) (node (lf 119307817394327) (lf 139101174472877) (lf 15369789603) (lf 3383707)) (node (lf 53330676293661) (lf 57729796874309) (lf 16846282987) (lf 3375433)) (node (lf 15503515811) (lf 14295916691) (lf 1144045712696983726) (lf 3187075)))) (node (node (node (node (lf 872488965) (lf 1523770) (lf 872488965) (lf 872488965)) (lf 58827831894059) (lf 14564352151) (lf 9445818464106941382832)) (node (lf 10134659219) (lf 16174686353) (lf 139103322218701) (lf 9445872513899808129212)) (node (lf 981886983952629915) (lf 2089119) (lf 9003056068993060733092) (lf 3522841)) (node (lf 8265006124671624773776) (lf 1679437) (lf 59930162339885) (lf 3211615))) (node (node (lf 7231862348606289805445) (lf 59926403915789) (lf 14564368585) (lf 2056419)) (node (lf 117110136316053) (lf 134702322458773) (lf 17114603743) (lf 17114718431)) (node (lf 8117414157133615939724) (lf 46734412161093) (lf 1044962122311188646) (lf 3195179)) (node (lf 55528894275619) (lf 13758931085) (lf 139104127590573) (lf 3539301))) (node (node (lf 42334217805837) (lf 7449485359) (lf 16846151899) (lf 8389615707)) (node (lf 1237139) (lf 106115557187741) (lf 8302034753247350751392) (lf 3227907)) (node (lf 14966579355) (lf 125908377182341) (lf 15638241481) (lf 3522875)) (node (lf 12148056197) (lf 123709085556881) (lf 69826438291503) (lf 3408241))) (node (node (lf 3288473613) (lf 62126769446929) (lf 68725987057693) (lf 2072701)) (node (lf 720660063086346376) (lf 139100905971869) (lf 1053968771944571042) (lf 3326217)) (node (lf 53330676293649) (lf 99135754527527676485861384) (lf 9224444023324234498218) (lf 3244363)) (node (lf 15503515811) (lf 1744981) (lf 62129856716849) (lf 3416479)))) (node (node (node (node (lf 4630618117) (lf 1835104) (lf 4630618117) (lf 4630618117)) (lf 102815948431523) (lf 14966907031) (lf 974931)) (node (lf 14161207443) (lf 3557187603) (lf 121510330736797) (lf 69827243663455)) (node (lf 51129505521691) (lf 175926222979120) (lf 61029942616135) (lf 3375389)) (node (lf 2885984291) (lf 5436448781) (lf 139104396091627) (lf 3342687))) (node (node (lf 40133852274697) (lf 130304812884139) (lf 14564270233) (lf 16980549861)) (node (lf 117110136283269) (lf 134152566636692) (lf 1144037465621479582) (lf 141304358904033)) (node (lf 2214846491) (lf 55530236715013) (lf 62129454243941) (lf 3506479)) (node (lf 55528894275589) (lf 8707854109071898083468) (lf 9298240007368016167084) (lf 3457383))) (node (node (lf 95117487743109) (lf 1450159) (lf 9224371956933029675162) (lf 8523833403)) (node (lf 48932092911641) (lf 139100906021045) (lf 9445746396616225063072) (lf 3326211)) (node (lf 18144022470681) (lf 1630279) (lf 7449976939) (lf 3440961)) (node (lf 125906229502117) (lf 132505178546321) (lf 140203907735787) (lf 3539313))) (node (node (lf 5436219409) (lf 106114751783085) (lf 68725718491165) (lf 1711436586065690716)) (node (lf 972865490711117960) (lf 9298023808194401632412) (lf 13134568226422340206628) (lf 3162383)) (node (lf 123705863954589) (lf 128107668906183) (lf 62129722712109) (lf 3490125)) (node (lf 11879620745) (lf 1531272257522516036) (lf 13577312605488510992432) (lf 3539325)))) (node (node (node (node (lf 11074084997) (lf 2064508) (lf 11074084997) (lf 11074084997)) (lf 1053944579064430763) (lf 122060287819926) (lf 1007667)) (node (lf 117108257235091) (lf 1387139475112869924) (lf 1826911) (lf 1720444884832075870)) (node (lf 103914654638235) (lf 1441187618644951072) (lf 108203214755541699262988326) (lf 3522845)) (node (lf 11476967587) (lf 7315628109) (lf 139104127639725) (lf 3490145))) (node (node (lf 13490004101) (lf 8707709976289488486564) (lf 123709622395033) (lf 16443547829)) (node (lf 7822230220957683957892) (lf 35737953542169) (lf 12986944728738600517712) (lf 141304224555201)) (node (lf 6375596059) (lf 11953940561512800755716) (lf 132506789404901) (lf 3391797)) (node (lf 12148056227) (lf 62128917192777) (lf 1957999) (lf 3457387))) (node (node (lf 918828892453707908) (lf 1958063) (lf 53332555816989) (lf 16980599019)) (node (lf 10330573028832560988168) (lf 106115557138605) (lf 7181492323) (lf 3490053)) (node (lf 53330676293663) (lf 15436677319) (lf 109412288176133265261609002) (lf 3547567)) (node (lf 1368103) (lf 6107603027) (lf 140203773485287) (lf 3539315))) (node (node (lf 11879456905) (lf 12953460909) (lf 139103322218715) (lf 141304224719085)) (node (lf 50031738724379) (lf 1581215) (lf 130307766132963) (lf 3293455)) (node (lf 88521223381137) (lf 8560226109437932765320) (lf 68727060930661) (lf 3375445)) (node (lf 127554490237064) (lf 119311307415701) (lf 13577312604388730732592) (lf 3441023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x100a411c26b062d 0x11b42634825868e 0x126c1c64827877a 0x7b41004829890e) (w 0x73c005482b8a8e 0x1abc306482d837e 0x60c0bb8068905f 0x1bdc3f3873882ef)) (q (w 0x20ce3f7873e9063 0x20d61ec828f0c1d 0x1d0241bc6510ce5 0x122c34446db8db6) (w 0x1b3c3f1876e9073 0xe3241dc003070a 0x1e0241ec47f091e 0x21063aa883f8fde))) (q (q (w 0x210e180830705e5 0x211624184950719 0x1eaa3aec6e50eb9 0x21263a188478faa) (w 0xc367c6d10d9d 0x14c07e86f50da3 0x1be237ac11d0236 0xc03186cd0fd2)) (q (w 0x13407e80fb1097 0x13ba426c11d0236 0x1fec3d8484f8342 0x21461ec84d28f63) (w 0x1d54429c7ef0fd9 0x215e18c867510ab 0xc6242cc7ef0ea9 0x5b442b485b90aa)))) (q (q (q (w 0x90c0cf822090af 0xa4c151419f848e 0x217637087868487 0xfd242fc6db0fe1) (w 0x62403448419082 0x164044486182fa 0x219623784c290c7 0x1b6603186d90e01)) (q (w 0x16412347018eca 0x1bdc3f386e890cf 0x189a374c0630072 0x61c03448698fb2) (w 0x21b623a867490d7 0x1faa437c85d0e89 0x19d43ec88718ff6 0x15c433947d98c4e))) (q (q (w 0x21d63f7870890e7 0xf8c20c473f8e7e 0x1d1e372874690ef 0x2a43cc7fb0ea5) (w 0x14b20edc1c703b6 0x1ffa43dc4e30a86 0x1fe243ec7b50fca 0x3e4161487f8ff6)) (q (w 0x11ac0b384c29103 0x1ed63f287b49107 0x1a6c43cc8790ff1 0x221e05282b4910b) (w 0x1f3a444c87f0f99 0xf8c20e488b90a6 0x1fb43f7879a911b 0x1e7a447c4c30fdb))))) (q (q (q (q (w 0x22463ad879f8f42 0x101a449c855063d 0x126434648958916 0x22662468406912f) (w 0xe1437c87e90ed9 0x171c2e0889b80c6 0x227e2768634913b 0x1a643ccc87f0f31)) (q (w 0x228e43c831a9143 0x1ea2442c885062d 0xf9c04c47a98fca 0x229e1e984d6914b) (w 0x1c62454c43f102d 0x12b422b48ab90b2 0x22b63f4872e895b 0x3ca457c1cd03f1))) (q (q (w 0x1d5221ec43d013e 0xa7e14f88b19066 0x1c6c08e48b3862a 0x216642c87a6916b) (w 0x47245bc0a51149 0x197c42248b988de 0x22f60df82b29177 0x1f3c3d3c7ef0f4d)) (q (w 0x22fe13d80688f9f 0x1c7a399c7d50e65 0x7a4100471f8dca 0x51c03448c184f6) (w 0x1fd2462c2571187 0x1f543c248c78f42 0x212427c48c98f56 0xaf2466c2a51197)))) (q (q (q (w 0xd1c28748cf83ca 0x1f543f948d18c7a 0x1e0c3f2871a91a7 0x235e30e867491ab) (w 0x19ca46cc6510ce9 0x107246dc64b0b1a 0x197434448dd86ba 0x18ec17682b291bf)) (q (w 0xeb41d5868891c3 0x724141820291c7 0x135c0a4818a91cb 0x16a430848e7899a) (w 0x168428548e98506 0x23b62b8860a91d7 0xc7c477c8b10551 0x1c663f7871891e3))) (q (q (w 0xc7a479c5af0a15 0x7040ff48f59162 0x23e612d806891ef 0x131a47dc86f07ed) (w 0x21fc3f548fd88d2 0xe32480c69d11ff 0x241632f89038cc2 0x207a483c2dd0d19)) (q (w 0x9d403449098c76 0x23e60a388f884eb 0xb0a485c2170599 0x7e2373c6e70e92) (w 0x6f40d3490d837a 0x24463a382a6921f 0xc26184830b00d1 0x1c72185c1d1056d)))))) (q (q (q (q (q (w 0x1db41c246e18dc2 0x244e273850a8e3b 0x17d248ac62f0d21 0x11841fc49178b8a) (w 0xc14034491987be 0x187c33a491b8606 0x1a3c3148692923b 0x1a4e13f890c8d1f)) (q (w 0x1fc43c1c7e50f05 0x248602c891a923f 0x248e30c861f0d39 0x1a7a492c6570581) (w 0x146a34fc6a10c26 0x7b440d84db0c8a 0x18941fb46a183be 0x12da493c4290546))) (q (q (w 0x13d20a7c14f08a2 0x64a2abc5570ab6 0x240a0c6c18d00ca 0x1a3c34685970b4e) (w 0x156e0a6810c8327 0x19ca481c7e50fe1 0xa4c153892990be 0x24b632586729257)) (q (w 0x1a2497c2930541 0xd04201493187ae 0x24d60f6852e9267 0x1a249bc4e50a11) (w 0x159c31a427d84fa 0x1fe43fd873c8acf 0x24e61f284028ff3 0x21c649688710e91)))) (q (q (q (w 0x24ee25483e90831 0x18f40e9834f0a1d 0x24fe1a5838c927b 0x2506201865f0cc2) (w 0x25024a1c3e50815 0x74c0ff49418c62 0x250e2418942928b 0x224e0b688930ce5)) (q (w 0x221630f86191109 0x251e27b861b0ce5 0x19cc4a4c855062d 0x25362a181fa9297) (w 0x14ba480c9010ce5 0x1506271835d0a82 0x21aa4a7c0cb0579 0x841a8417b82f6))) (q (q (w 0x7fc285850f075a 0x912435c93d03a6 0x1a224a8c2db0436 0x18dc31784e5107a) (w 0x25563d0870c92a7 0x1dc20a5c14b0221 0x1e34369c3850da6 0x255e1a585108ee3)) (q (w 0x142a4acc5510c21 0x6a4152495b8a86 0x18a42a7850a92bb 0x9fc123495f8c5e) (w 0x109419983fa92c3 0x13e431083f692c7 0x258e235896292cb 0x37204ac0950295))))) (q (q (q (q (w 0x13f20a5c42702da 0x10724b3c3330a7a 0x197441049698196 0x25b626d84f492d7) (w 0xc623c0c8750f01 0x1dbc1c2487582c2 0x25be06782bc8edf 0x142a4b8c3bf098d)) (q (w 0xebc28849738a7e 0x25de0e882b292eb 0x18c3bc87e70ded 0x135c1d2840292f3) (w 0xad24bdc6310c52 0x2124153497d816a 0x25fe26d85189093 0x18a4c0c73f01c1))) (q (q (w 0x1b9438746f98df2 0x1c2e3f2870a8dcb 0x1c32387c57f0ce5 0xb7c159470d918e) (w 0x1eae46987aa9307 0x13d2469c163098d 0x20c403149858f56 0xa1413b80689063)) (q (w 0x261e48f83f484ef 0x127c21049898cee 0x18941fa498b8182 0x25b6199896c931b) (w 0x25da4c7c2bf0551 0x18741fa49778c7e 0x264e23483f49323 0x265626f84e11075)))) (q (q (q (w 0x10324cbc7ab09ed 0xac2202c4050c5a 0x1e74263440d85c2 0x106c1bc84209333) (w 0xaf412e88c286f3 0x266e24184569187 0x1cfe070873f0545 0x19d23bac7750709)) (q (w 0x267e328899d88de 0x12644d0c3e30815 0x21bc1fa49a38c72 0x12da4d3c2a3134b) (w 0x26a620e841f07d2 0x1bb24d5c4eb0c69 0x1b2c00146ed8fc6 0x5fc09949ad8fce))) (q (q (w 0x192c34e49af80b2 0x26ce3f886709363 0xa9a49ac62b1269 0x10c10049b58526) (w 0x14b24dcc28f136f 0x7ae31581eb0bb6 0x79c2edc217034d 0x8f24ddc62b037a)) (q (w 0x142a4dec1bd042e 0x179a4dfc63703a6 0x106a4e0c4e309ca 0xe0a4e1c0c1093e) (w 0x240c33a49c5865a 0x269a3a0c2a30e82 0x2512481c6190c2e 0x152c2844945807e))))))) (q (q (q (q (q (q (w 0x144c315850c938f 0x1e1c46386788a1b 0x1e1e30a84f68a27 0x222463c9c509f5) (w 0x32c07a49c58082 0xc3418780689393 0x22fe14588be9397 0x1a24e6c32d06f5)) (q (w 0x1a24e7c2ff05fa 0x15841c649d182a2 0x183c30883b113a7 0x27361ab89cc93ab) (w 0x10624ebc0c70835 0x166430649d986ba 0x176430749db8bae 0x16ac30649dd8a8a))) (q (q (w 0x6041eb886293bf 0x1f1c37e4287850e 0x1f1e32586748dfb 0x1c82431c5bf0bf9) (w 0x1c8603186f70fce 0x1fec10287490581 0x278e2d2850c93c3 0x27961d383b10c19)) (q (w 0x19d24f3c0cb083d 0x72c0fc49e9930e 0x19d442f82a893d7 0x27be4c682a293db) (w 0x1cbc08080010429 0x1f12000c7e90e22 0xe142e8876d0fd2 0x1cbe1ea84ce8e23)))) (q (q (q (w 0x40400186cf0e25 0x1c4e10c81a68d9f 0x9e6144827900d1 0x13323b6c7fb10d1) (w 0x1f1625783d30866 0x6ec36587e70e4d 0x18bc29646cb8006 0x27c627381a690d3)) (q (w 0x27ce09780910265 0x1d22462c0831189 0x1d7c3a747498ff6 0x27d63fb82c30e9f) (w 0x27de3a587ef0ff9 0xa4fcc03b03f1 0x11d43a046cd8d9a 0x1bf637e806293f7))) (q (q (w 0x19d2295c35d0a55 0xf5403449fd9322 0x221e320888693ff 0x7aa4a1c6391285) (w 0x167c4a841eb8a8e 0x266e1f2899a92a3 0x25ea4dcc5511371 0x1b5c001497b8912)) (q (w 0xe36a80028daf 0x6a36ac6df0035 0x1b8c00d46dd8dba 0x1b7e37d80628037) (w 0x18a371c6f700c5 0x1c940ce40638dfe 0x676391819c8def 0x95237dc73504a9))))) (q (q (q (q (w 0x1dcc1c242558e6e 0xe8e3bb83a2870b 0x157a37fc7bd0abd 0x1eec2af47238f7e) (w 0x157e3e0855e8e4b 0x189a39ac7db0c4d 0x1f7c31347378fba 0x191e3f086468c4f)) (q (w 0x1c920cec7fb0339 0x1f543db47258ff6 0x1dde3ea87d28ee7 0x1bda36ec7d50db9) (w 0x1f5437d46f78faa 0x1c8e3ea87228df7 0x1b523b4c7a10ed1 0x1e841d146d58f42))) (q (q (w 0x1d2e3f7874a8747 0x1cd237fc7ef0dfd 0x1f9439b47358fde 0x6e3af801a8e6f) (w 0x1bca371c7e70dc5 0x1fa43b046f38fd2 0x1b363f486cc8ebf 0x1d8a38ec7e90e39)) (q (w 0x1f8c38247618fc6 0x1ca63f187288e0b 0x191a396c7e30e59 0x1e5400146478fc6) (w 0x18e3ca80628007 0x1bba1c2c7950709 0x1d4436b46ef8ea2 0x1d46330899a8daf)))) (q (q (q (w 0x6ea3b1c6511255 0x1b44393876f0b16 0x18f428841bb935a 0x42423e84ac8e4f) (w 0x222084c3e50cda 0xeb420544ad8076 0xa5c36847958762 0x18f441247a1852a)) (q (w 0x1eee27286348f6f 0x12a422b47bd8c7a 0x42e336810b0f7f 0x7e23e0c66d08ad) (w 0xc0c03480410502 0x6f40f282bd0192 0x1f5614082748fa7 0x219a3cbc6d90f2d))) (q (q (w 0x1adc30847db85b2 0x15d444d47dd87b2 0x18c420347df84ce 0x16411e47e18c52) (w 0x59c08d47e385b2 0x9ac2ff47e588de 0xd6e380835a8fcf 0xe323f4c2071095)) (q (w 0x197c33087ef8b66 0x8523fdc68d0d1e 0xe32001c0030e62 0x226a412c41b07d2) (w 0x28415a484b877a 0x1f263e485d09257 0x2a4cdc58312cd 0xfd2058c0b10142)))))) (q (q (q (q (q (w 0x13840ce49ad87c2 0x128c44d419d8412 0x16a434744e18942 0x18dc40c4a0185ce) (w 0x16262c484e09407 0x147a0d0c1a10c69 0x171434d4a0589b6 0xeec2704a078c8a)) (q (w 0x21e45034a098782 0x281a43cc657062e 0x11ac1fa4a0b8cae 0x12dc20c4a0d884e) (w 0x1f3c2fb4a0f81a2 0x284e41f83fa9423 0xe3250ac5610bc1 0x13e250bc5ad0b36))) (q (q (w 0x15dc2c44a198f5e 0x283e507841c8b13 0x5b450dc8b10631 0x90a50fc243143b) (w 0x286c1214a2191ea 0xcac17f82769437 0x288e35a881684ef 0x271a444c8890bed)) (q (w 0x116c1fa49c78686 0x137427b4a2587be 0x191434c4a278ae6 0x2ec15b46998b8a) (w 0x28ae17382769453 0x28b619988fb054d 0xba517c5710d11 0x4741fd8049065a)))) (q (q (q (w 0x245648a8510805f 0x289c27e83390e39 0x195c2e4869a9463 0x195c251869c9467) (w 0xf7c22283f4946b 0x56c0a080dc888b 0x16bc31b8690946f 0x28ee0ad83189473)) (q (w 0x1e36369878d08f5 0xe661fa839907ed 0xe4e1c9839107f5 0x1a6a22dc45b0985) (w 0xe643c64a3d849e 0x29060b38318947f 0x134a521c7a10edd 0x77c28d4a4587a6))) (q (q (w 0x29262d6838c948f 0x1a22525c3cd09a5 0xc62526c6370b42 0x127c34e4a4f82da) (w 0x94c4bc83c494a3 0xfda129c5f70bfe 0x1dd436b8a5387c2 0x29562c0857309e6)) (q (w 0x289c51885810e39 0x295e2ae82149463 0x196432d83990ee9 0x21444e54a598c3a) (w 0x1b7a52ec4af14b7 0x219c4e74a5f82d2 0x14662e0851894c3 0x19c22e0c3e90c69))))) (q (q (q (q (w 0x11e2531c4710b0a 0x5a418f44798ee2 0x17362e6869a8ee3 0xe162c983850f85) (w 0x164e31f81d71305 0x1f0e27581ef0a59 0x260e2eb86650d61 0xb0a388c24f0e21)) (q (w 0x19444364a65826e 0x2996532831894cf 0x4e609c81410985 0x219a0a0c0290015) (w 0x1adc52e4285850a 0x1fc43c183f290cf 0x1fc43c183fa94bb 0x29ae316850894d3))) (q (q (w 0x215a536c8530ce9 0x109c4c9485788d2 0xf0c1de889c9327 0x46a537c5ff0bee) (w 0x23f20abc0fb02ae 0x23f621383c302d6 0x109c2348a690ce1 0x33c1f588dc94e3)) (q (w 0x12fe45084be94e7 0xf7c2308a5d0ce9 0x13d431083f29143 0xfdc3c080de94bb) (w 0x11d45348a6694eb 0x29de197889a94d3 0x289621283fb144a 0x29e6339888b0be9)))) (q (q (q (w 0x29ee42387f30ce5 0x1022445c88b0bed 0xd1c287862b0c66 0xf444ef4a7d8c7a) (w 0x8740d343d18512 0x277e065888c843b 0x134426b84b313fd 0x12241e684d68967)) (q (w 0x29fe015835293ff 0xe0a540c403080e 0x1c041ac4a8387a6 0x2a1630b8a0c8e03) (w 0x1d861ac87610edd 0x249a47dc8fb0549 0xaca543c833107e 0x1c22544c1c905a6))) (q (q (w 0x58415f80dd150e 0xa3c13e4a8b8852 0x4400988fa84fb 0x4e0db82a48023) (w 0x20fc152801907ed 0x4407087091066 0xf2e1e583b68023 0x286a47dc8b10485)) (q (w 0x21543394a8d857e 0x2a3e13585870636 0x261e23a898714cd 0x17fc548c7770eb1) (w 0x15344754a938636 0x2a5632f863491d7 0x2a54bc96b1499 0xb8c4bb4a99837e)))))))) (q (q (q (q (q (q (q (w 0x29405b800a9537 0xfd43c080dc953b 0x23241f94a9f82c2 0x2a8e32f868a9543) (w 0x2a960c0828b0655 0x17da553c83f07e9 0x22c41514aa98b06 0x1314448831c9557)) (q (w 0xd42556c6b1093e 0x2ac64718aaf805a 0x184430382590bcd 0x2ad631084fa9567) (w 0x101a425c3c31095 0x840794ab78906 0x18d255cc0ad0812 0xcc41b44abb89d2))) (q (q (w 0x226a1adc4e106b6 0xf8c20143698caa 0x2afe133831c957b 0x14ba1b4c65306d1) (w 0x2a442fd4ac18822 0x1bc40284a91863a 0x2abc28440518dc6 0x23860e488e0955f)) (q (w 0x26a620f81531351 0x1a6a561c8910989 0x212e2f7884b0ca6 0x1312555caab149d) (w 0x13cc33b44c5877e 0x1dfc3f582a707f2 0x189e313876d0e8e 0x263a3b6c32d09e9)))) (q (q (q (w 0x17144bf4ac59066 0xc424bfc5370c8a 0x106c15e825d02a6 0x281c43e8520958f) (w 0x2a9e553879a8a43 0x17242e1815d1449 0x1e7c2fa88fd098e 0x1fcc3fa87830eee)) (q (w 0x11a432586710fe2 0x97c188415d877e 0x216418d46a78d4e 0x21960b1886490b3) (w 0x23f6010802d03fd 0x289600e802903fd 0x19d2564c87f1361 0x170c44d488f911e))) (q (q (w 0xd1c2864acb8b92 0x2b3e3268672959b 0x2b4613387df1136 0x26922bac575159d) (w 0x247433a82a30c3a 0x1d1c3c189ee934b 0x26964d287f70fe2 0xa8a567c181139d)) (q (w 0x2b5636f8ad38f42 0xafc0b08981131d 0x2b6606082bc95af 0x1dba290c5c50a41) (w 0x19d4339839f08ba 0x2b6e327867488bb 0x222650385c51111 0x130a56ec0b51131))))) (q (q (q (q (w 0x130a3ccc69d0f32 0x5b456fc42708d2 0x9bc2c287de95c3 0x2b8e03380468fbf) (w 0x20fc23488d71325 0x1eac49648d790a6 0x2b9e2bf892c95cb 0x19ca574c16d063d)) (q (w 0x2b52575c64d0afa 0x23fc34d4aed8e8e 0x2bc61df86e895df 0x1ac2579c3b90c1d) (w 0x1ac257ac5d902a6 0x24c257bc4af0d6e 0x183a498c9dd15ea 0x5d403449dd87a6))) (q (q (w 0x1754274852a82eb 0x5d60c081748a57 0x138c57cc6370a11 0x6bc368453f8a7e) (w 0x2b4e0db8ad295f7 0x936127824d0a35 0xaa241cc6391071 0x122c201832d1196)) (q (w 0x51413e48cb8c72 0x7b410080f701e6 0x5160ef81fc81ef 0x2b6a57ec61f0ce5) (w 0x265c46d446588ca 0x32c218888c932f 0x2bfe14589ce95b7 0x117e22f84a10985)))) (q (q (q (w 0x13cc52a83df07ed 0x2c0e31084f49603 0x15e43394b0587ee 0x10e4453464d8c9a) (w 0xfb40488456914f 0x25d61da897487db 0xe322e0c6670b81 0xd742984b078cda)) (q (w 0x165c1c64b098a92 0x122c5404b0b8b4e 0x2a061f1842d0c72 0x2c360e981c10015) (w 0xc622b3c5670bc5 0x192c4ce4b0f857e 0x2c46237888e933b 0x2c4e0fd807f03fd))) (q (q (w 0x1b6c42e87f113f9 0x841aa4b158e8a 0x1714577892c962f 0x2c663258aef8c8a) (w 0x3d2293c52706bd 0x225258dc0f1003a 0x83c36f4895885a 0xd4070420f8ede)) (q (w 0x40432c82c2963b 0x40637e87151136 0x1b7a38ac0430405 0xb0418d824b00de) (w 0x1141014b1f8da2 0x136c29b851a9643 0x17143f587b11647 0x2c9e2b085e6964b)))))) (q (q (q (q (q (w 0x2c92386c70d01b5 0x192c3388b258c8a 0x15c43084b298afe 0x2a9e55384c29657) (w 0x2cb626d853709ed 0x2940054b2f8afe 0x2c541534b31880e 0x2cba599c625162b)) (q (w 0xd52572c57f15ca 0x1ea427d4b35875a 0x11d44f44b378fe2 0x11d428983f49673) (w 0x59c2358aa68a27 0xfc0e98202954f 0x19142e7869a9677 0x148c0cd81e2967b))) (q (q (w 0x15e42e587250e5a 0x1ec4325889b0dbe 0x1a9a0cdc4db0c8a 0x7b429682bd02a2) (w 0x2cfe02189ce8e5b 0x11a458a4b418402 0x2d0e2c3892c962b 0x2c5621382931629)) (q (w 0xaf2599cb3313d1 0xa043ed4b4583da 0xf9c047840a968f 0x2cc319840a9693) (w 0x72c1014b4b927a 0x8025a6c2810076 0x2cba5a7c1fb003e 0xa4253dc57f14f6)))) (q (q (q (w 0x19e2148c1fb1626 0x11bc3f6c4c70fda 0xeac1a94b2f82c6 0x19e25a8c409080e) (w 0x116427a87ab8f56 0x2d4e2048407065a 0x125c5aac4850719 0x24f41a78b4b09ca)) (q (w 0x2d2e15d8420927b 0x1fb623781670fd9 0xf9c5abc82d056d 0x11a43d5896c96b3) (w 0x2d6e24084568f57 0x2d763c187a91609 0x29725afc1b3054d 0x19dc3f887830f52))) (q (q (w 0x2d860d6883a94bb 0x2cbe21583bf165d 0x2cb25b1c4470585 0x2d962c181b31092) (w 0x2a4e0b683bf1525 0x1a2434582ef0939 0x17841c4838b0ac2 0x2d9e32e86b104be)) (q (w 0x11725b4c1510579 0x5bc263445d8c9a 0x33c210416f8782 0xcbc1fd43c187d6) (w 0x2db60a6831096d7 0x282a502c5391409 0xec1014b6f91fe 0x160c5964b718516))))) (q (q (q (q (w 0x23c0054b738366 0x2dd620184070056 0x7fe589804703fd 0x2dde03380471181) (w 0x160c5b987cf122d 0x2ddc00f81fa8f9f 0x9ee46081e904f6 0x2c02460cb4d139d)) (q (w 0x2a944e74b01835e 0x2dde051800a969b 0x153c49b4b798166 0x9942fb4937868e) (w 0x153c28442658b06 0x7b42a48b4096f7 0x25162a789449683 0x2df60e08b13139d))) (q (q (w 0x2a3b0c4a10ec1 0x2d3c0fd8b7f837a 0x2cfe59f86929703 0x2cfc005803f13d5) (w 0x106a4f5c27f12de 0x15c4e74b3f86ee 0x2e0e13f81cb048e 0x1ac4078a330db1)) (q (w 0x1ffc32289cf05f6 0x2d0440d897f0f6a 0x202c3b0877504fe 0x204c2c185810ae6) (w 0x80a2b9c4a30942 0xf041bc841b06ee 0x10821bbc0cf07d6 0xfa415d8761967e)))) (q (q (q (w 0x80c2cf85b3071a 0xddc005803f1706 0x98433c881f05ce 0x17dc0d4880b0976) (w 0x1f345968b730bea 0x1ecc3d887a710a6 0x19142e285371646 0x77c0f681e51036)) (q (w 0x9943804377893e 0xf0c3d887d112fe 0x2dcc3e787a50f52 0x2d02132c5c50a6e) (w 0x17de40d83c395fe 0xddc4f5880b04ca 0x99640984a30ae6 0x273c021828b0401))) (q (q (w 0x15ce43f869e86ef 0x1a843da87ff0d3d 0xbec407470193d6 0x25fe573881e8fa3) (w 0x1e945b987011015 0x206c2e285370ae6 0x204440982650786 0x72c4fc4265857e)) (q (w 0x1c065a2881a8ae7 0x1e1a4f5c9111009 0xa9c3a1869d108e 0x6cc29e86570526) (w 0xafc40887d10b06 0xccc1fb478784ca 0x29e653c881e9647 0x1d9c59fc7491249))))))) (q (q (q (q (q (q (w 0xd5c102876786da 0x1a4c29981a70062 0x15cc00584eb037a 0x273c34f85bf12de) (w 0xa4c34c881b03da 0x9fc17d880f0cae 0xafc40887871016 0x99429e83bf0856)) (q (w 0x27ac0d9880a8f0f 0x202415f881105ca 0x200c3cf84c502c6 0x159c2994b838856) (w 0x7b427582fd07c6 0x159c059800a8acf 0x1b0c4d186390146 0x203c1498b83169a))) (q (q (w 0x204425c85e905f6 0xcb40b18809057e 0xccc40a836d06ae 0x1e7c26280d506de) (w 0x14f44018769077e 0x25bc5c0436d8856 0x17f440582611347 0x154c2e287cf0d42)) (q (w 0x1dcc3bb836d1036 0x17a434a87871002 0x14f41df836109e2 0x2304005436d84ca) (w 0x202c13f8b8103ca 0xd7c2a987cf0782 0x1e1e27885e91036 0x1f3e0f68573139d)))) (q (q (q (w 0x178c29983570ecd 0x69c01882050432 0x13ac0de869305fa 0x203c14987cf0016) (w 0x10ac2f4869505f6 0x127c3c381ed12de 0x1a4e1b083bf0a7a 0x1d9e0d989110ed5)) (q (w 0x289c10587250f49 0x195c2c185c309ba 0x1dae48887d689bb 0x1724136876706b5) (w 0x13743b585f50bfe 0x14f41df842b0526 0x9b62c181b30946 0x9b4405827f0d25))) (q (q (w 0x1e1c28a82fb101e 0xefc29e836d093e 0xafc408826506c2 0x23f42b0850c84cb) (w 0x14b40058b0d0bc6 0x150c5be896f04f6 0x9b60f684e30786 0x273c13dc28b13f1)) (q (w 0xd6e4b7800b03a6 0x24921b6c5af048d 0x81426ec8050e9e 0x70427381a71416) (w 0xd6e40d829306b6 0xec1af83c10015 0x57440f45f58086 0x5762158571142e))))) (q (q (q (q (w 0x131c404846d09c1 0x1e740aa81751466 0x1e0c044855510fe 0xfdc1ed838d0efe) (w 0x14441968027069a 0x18b41ee83e902ba 0x191440a84410832 0x14d403581e91036)) (q (w 0x2c40983bf0856 0x80c2a785270782 0x79424f828b0bea 0x1a542f4826d06b6) (w 0x2044132881901a6 0x57625c880d057e 0xe3c1c6866114f1 0x146c51984df09c2))) (q (q (w 0x245c3e687b110fe 0x18d428885710ac6 0x57431e83e3069e 0x206c2e286450cae) (w 0xefc29a806b03be 0x149c1e0800b1026 0x7942fa82030a9e 0xa2c2f4826d06b6)) (q (w 0x99440c82bf1022 0x34c34a880d093e 0x1ce42c4827082bb 0x245c2fe8a330dc6) (w 0x1ec43da87cd0ffe 0xefc0ae84d90a36 0x80c29a854f1026 0x127c035828b0bea)))) (q (q (q (w 0x206c2e286450946 0x9b41ad81e503be 0x206406986950bd2 0x203415f881104ca) (w 0x203415f8811139e 0x6a44f58a0a82bb 0x34c136881b02ba 0xafc40885e90d2a)) (q (w 0x203414982651032 0x9c60d482a682bb 0xa2c38a434d8526 0x158e2a789cf0a4f) (w 0x18dc40a8993103d 0xdbc19685110e4e 0x3542b884d90c42 0x14ec26289170a36))) (q (q (w 0x158c409842b077e 0x1e7c3b98777069a 0x20043a3883f0ed2 0x77c40287fd1006) (w 0xd6c32285c50d32 0x1a54069826d1036 0x206415f88110bd2 0x57432b880d04ca)) (q (w 0x576051880881ab 0xafc40880d50fa1 0xb9453040d5901a 0x201c4ef881484cb) (w 0xd36211842b084a 0xd6e26d853909ed 0x27521b7c3e31029 0xf6426a84cd0106)))))) (q (q (q (q (q (w 0x109c23489a48b13 0x1226244838c8bfb 0x167c345469388fa 0x1d9e10d82cc8e73) (w 0xada3b5c7a509f1 0x1e960558787839e 0x14623e7c475153d 0x1b5c3b2877506b2)) (q (w 0x2a1acc3df07c2 0x8241624519820a 0x19ac58342c58ca2 0x1f5e35e8a008ecb) (w 0x14fa3f7c59f0fdd 0x1514295453f8b42 0x42e1f5810a8a57 0x271a142c2e50509))) (q (q (w 0x18dc47548c18b46 0x23f6271897291d7 0x2cea44ac6391129 0x14e44b649738a9e) (w 0x24de31e893692db 0x6722b9c2810ae5 0x18dc48a419d8532 0x228632788a0922b)) (q (w 0xb1249ec63d1279 0x251443542c58532 0x25163208b3090d7 0x1eaa4c9c63316e9) (w 0x151c07b47ab8a72 0x271e15f8aaa81ef 0x2b424efc63b16cd 0xe242de49eb84de)))) (q (q (q (w 0x13b410e45b78b6e 0x16f61f18894843b 0x264a44ac2bf0485 0x1adc2c449938c56) (w 0x27e602080ee8b13 0x25ac31c84830d11 0x289e3198a6a9403 0x15ba3e0c1070f81)) (q (w 0x166610d85990baa 0x176a2eac153096d 0x5c22edc4eb037a 0x96c18841718e42) (w 0x1d4a12dcb69034e 0x30a390ca4f1592 0x275a383c6fd0e0e 0x1fc4e849d787d6))) (q (q (w 0x1a2a03fc32b04ae 0x1540994a618b2e 0x217c33b40558302 0x142a42fc651136a) (w 0x6cc42f4a6b8b2a 0xccc52e485f8b1a 0x3e43734a798b1a 0x2a7e1498b5e8dcf)) (q (w 0x289a564c1b10f41 0x18f44d04a278a96 0x183c1d4860895a3 0x124c4b5868c960f) (w 0x2cee2e28a109663 0x2c060098b010549 0xb64083866d1215 0x214c48e82a2820f))))) (q (q (q (q (w 0x1adc40e490b9066 0x19ca48ec821102e 0xec43464b678c26 0x5844784b758d16) (w 0x2bf657e82a296fb 0x2e0e1a084970805 0x255e0e285b112ad 0x2e163318639112d)) (q (w 0x206440e857f103d 0x26f63ea89bc970f 0x9120f3c1e70bb5 0xb6410b8921037a) (w 0x9143f7881e848b 0x1ea427b4107820e 0x1a6a122c7f10c46 0x1fc44a345db8ffa))) (q (q (w 0x188e3a186db108e 0x251e41f87a71609 0x2cb25c4c0a90561 0xc144de4b3b9676) (w 0x236a4dec2d91242 0x1a25c5c31710aa 0x28425c6cb690606 0x9ac2c18b730a6e)) (q (w 0x2e3e134889a9423 0xac25c8c747125d 0x8c1234b938392 0xb5c15a4b958396) (w 0x124c16e868e972f 0x25f6320897c9733 0x282a5cdc3e70015 0x11643e348a39146)))) (q (q (q (w 0x18ec05482b4973b 0x2e7e2c386728153 0x11de2c284770cf1 0x1f7a2c2c5850cf1) (w 0x9bc18f4ba1888e 0x2a617780a89747 0x264a5d2c2db0d21 0x237443b8a0f0896)) (q (w 0x13ac319835d085e 0x198c2d486908897 0x207c405881d0c72 0x1c1406148dd902a) (w 0x202424c881e8e0b 0x150440c4993902a 0xc722a0c81b1026 0x185c1fa87890eba))) (q (q (w 0x113c31a4ba782da 0xd742258877141e 0x205440f88130c72 0x2a52225c81b06de) (w 0x2c49d838d09d6 0x18e4539835d0682 0x1a3a227c5bd0056 0x238c4bd80b9024a)) (q (w 0x16f4540802b075a 0xd141e4837a92f7 0x283e32f87388793 0x1fec247847f071a) (w 0x2b0656082bc952b 0x1eda5d4c3e90f81 0xcb44664bab885e 0x13a43358598919b))))))))) (q (q (q (q (q (q (q (q (w 0x122c22784028b33 0x206c409842f0896 0x207c31c83ef06de 0x18644668402889f) (w 0x9bc57848cd8c2a 0x4407084c70272 0x5b455f814b174e 0x1d7414e80d50c32)) (q (w 0x1e0c3ce87890dca 0x46213861707ea 0x4e604080870401 0x2afe30b842907e9) (w 0x23d613588f50545 0x138c586886b03fd 0x101c4718a7e90d7 0x175420d48e38806))) (q (q (w 0x2c1a980cf070e 0x211420184070056 0x18d427184e909d6 0xafc50f45d58cc6) (w 0x100c015840694ff 0xebc4b0880a95e3 0xd4c0d481b3075a 0xba420188cd15e2)) (q (w 0x205433788091326 0x270c26248cd9032 0x25543cf896181ba 0x23340b182a30e8a) (w 0x35413688190a7a 0x34c14e86190bd2 0x10ac1b0836f1036 0x1a54322866f089e)))) (q (q (q (w 0x233640a8a7f1022 0x1f405c82e90655 0x20ac5a7804716a2 0x151c35e828d10d6) (w 0x29fc40888cd103a 0xd841b780d3053a 0x25bc34a866f089e 0x191440d81ed102a)) (q (w 0xdbc40d85d5101e 0x19bc40a844f06c2 0x175640b86950c8a 0xc62466c2dd1709) (w 0x15cc40581b3053e 0xafc0b688190016 0x18d440884e309d6 0x186433182fb171a))) (q (q (w 0x191440d81ed12de 0x7b456c80dc853f 0xa7406a842b1036 0x2c05980549387) (w 0xaf420889cf0ace 0x264c17481ed12de 0x25544e181631012 0x17a406a82a30e8a)) (q (w 0x2054227829d0c32 0x191440d85d50d2a 0xa7c4078a7f1022 0x156337881706de) (w 0x2d3c0ee84eb1581 0xa3443581fb1702 0x2ce0f6896f0a8e 0x204405980551039))))) (q (q (q (q (w 0x175414f880f14fe 0x206c069829d102e 0x2054227836106de 0x15634a86450cde) (w 0x14d415f81a91195 0x1afc396881104b6 0xe341a5881912f6 0x18d432f86610cc6)) (q (w 0x2bc44b7800b09d6 0x154216848b0806 0x20541b7844f06c2 0x1a54069829d0c2a) (w 0x19bc322881b03da 0x203c16d87fa80ab 0x29fc36384591016 0xc4c0b6801111ea))) (q (q (w 0x17a402a86950c32 0x4640b829d01aa 0xc43a3895d03f1 0xccc5918a750f12) (w 0xf0c06088bf1026 0x185c30c82bd16d2 0x2ce322881b03da 0x44408826d1032)) (q (w 0x34c14e85e901aa 0x15440b84270d2a 0x14ba008c6451036 0xa7c15e8633082a) (w 0x20742a3881703da 0x9b6322881b0022 0x206214fc86f1645 0x204c43581a9145a)))) (q (q (q (w 0x20441468b4103f6 0x151c136880f14fe 0x109c4b78011103a 0x34c30b8619102e) (w 0x154322881b03da 0xe341e4800a8023 0x24ec29784e909d6 0x15242198a7306ba)) (q (w 0x150c435426d83da 0x186415f82a28787 0x206459187890e8e 0x34c0f6896f0786) (w 0x4413688130852 0x185c02a86451036 0x202c1738a948793 0x204435f82a70366))) (q (q (w 0x2c8c3c487470792 0x10a44b783c31032 0x154008826d1026 0x7b406986170c32) (w 0x18d2008c6451036 0x156271834b0eca 0x186417d89c71021 0x2eac1e1434b902e)) (q (w 0xa345c0880a8793 0x20645c388db0a8e 0x1f1c49684590792 0x206c0f6896f103e) (w 0xf261b788150c8a 0x20742a3828d03f5 0x90c4da80d50352 0x151c361444f853a)))))) (q (q (q (q (q (w 0xb9413f8b81169a 0x113a2b3c1ed12de 0xf24227c7f70e8e 0x191440d81ed01a6) (w 0xd2c4078a7f1022 0x27a21a5c011102e 0x205c1a58469084e 0x4440f86170c26)) (q (w 0x106c24f869e8697 0x182c06785bf0bab 0x202c0f382830016 0x2e1c46d83a50a8e) (w 0x2bc402a881906a6 0x24b422c85710806 0x1b6c43f87f10f8e 0x207c322881b0e7a))) (q (q (w 0xe7c5b1847883cf 0x21d43e3892d0c9a 0x1d243ab87f1101e 0xa8c39e86db03ce) (w 0x12e43098619057e 0x9b44b783c31032 0x7b4008881f01a6 0xdbc21686451036)) (q (w 0x100a0f3c34b102a 0x7419680b9091a 0x151c5c38b5309ea 0x9fc5c081f90a6a) (w 0xa9c5af81a91016 0x1fdc3f887470f52 0x10b40f388110792 0x185430c881506de)))) (q (q (q (w 0x25bc1e18819053a 0x207c069834b04da 0x191440d81ed0022 0x151c5c384f483cf) (w 0x204413f8b810a6a 0xa8c5af82bf1016 0x1e243c28747108e 0x79c2148b230666)) (q (w 0x204c4b783c31032 0x1864008834b04da 0x7b406986170c2a 0x24d2008c6451036) (w 0x10120f3c54906ba 0x72c0fe8021003a 0x2c06785d48043 0x26ec29685bf0042))) (q (q (w 0x116440585470506 0x24b43e388db170e 0x1cf436d887f0fe2 0x18ac322881b03da) (w 0x18f440c881f0c5a 0x7f615f814a8043 0x20742a382711625 0x204405989cf01aa)) (q (w 0x1e243a386e503fa 0x18dc40a88191646 0xa7430b86190c72 0x10ac0f682bd0182) (w 0x206c00881e71026 0x18644e340b38c8a 0x20242b3880a84e3 0x207c34a899f11b6))))) (q (q (q (q (w 0x203c059844f102e 0x205c138881105f6 0x2ce322881b03da 0x20641a5cb0d1299) (w 0x9c440888bf0166 0x7b45b4896f102e 0x2a059c6451036 0xa7c15142718ae6)) (q (w 0x18dc40a88190852 0x204c30b86190c72 0x206c00882bf03ce 0x7ac188429f8c8a) (w 0x10b431e8021170e 0xc4c322881b0d2a 0x207c36d87f1125a 0x841a586428043))) (q (q (w 0x1b6c3ab831704c2 0x7b44b78b69053a 0xa7c15186451036 0x2cc0088619057e) (w 0x1e240d989108043 0x28ac2148b231016 0x18dc35f88151032 0x204c30b86190c72)) (q (w 0x206c17e886103ce 0x204405980110c8a 0x243c00540b38042 0x236c40c41eb8ae6) (w 0x7ac405429f8c7a 0xb0414f82050793 0x1cf436d87490fe2 0x25bc31586130c32)))) (q (q (q (w 0xa7e322881b03da 0x8145c388711249 0x18645c081eb0a8e 0x7b44b7834b103e) (w 0x202a0f5c6451036 0x190c14f81eb16be 0x2cc40f834b1032 0xbec4e788bf101e)) (q (w 0x25bc5b480211022 0x206c0f680110c56 0x4614e86190c8a 0x2eaa010c14f0835) (w 0x7ae24680b387c6 0x69a14fc5751135 0x2b0c18c44058ada 0x10a4591444f82da))) (q (q (w 0x159e30c8aaa88f3 0x225a2eac26b15d1 0x5dc259460b92d6 0x1d96309870e8967) (w 0x125424187bd0719 0x21863598a4c892b 0xdbc5d584590e81 0x1d061f786130c32)) (q (w 0xe32435c6690c69 0x10b420c486f88fe 0xd7c438c36f095e 0x49405c4897902a) (w 0x2bc434684d1011e 0x10b424585bd0836 0x18e432e84af07c6 0x188e31182a09197))))))) (q (q (q (q (q (q (w 0x232a47ac43313b1 0x176457b48cb8d6a 0x2dd4241838c921f 0xe32488c6390d1a) (w 0x139c31a49358bae 0x16b62d688de92bb 0x18d24bdc475134d 0x123c2d649a787c6)) (q (w 0x10cc26a45ad8c6e 0x185c30c897a9377 0x10b449f8abc92f7 0x27661f586349387) (w 0x28b61f1842f1705 0x18d253ac0111041 0x159c40b4a7f89c6 0x1d5c18c45679022))) (q (q (w 0x13164c584c49557 0x1fdc4c5c7470545 0xe32561c7651583 0x102a56cc6650cce) (w 0x1ef2574c40706e2 0xc0453a4b418cca 0x2d9a2b3c56716a7 0x207c30c8b871582)) (q (w 0x2d7e2cd85109583 0x14ca5b1c2e91699 0x11ea5c1c5df09d2 0xe64223820f01f6) (w 0x1d2442e82c10586 0x10a439e87451206 0x1e2c151880f00d6 0x205418389cb1026)))) (q (q (q (w 0x1864465826d0c8e 0x34c14e86170c26 0x19bc28a84b90022 0x2c321ccc56714ea) (w 0x150c271850f13b2 0x11ee24489c2888f 0x2062244c5df0719 0x199c23d478b8eca)) (q (w 0x11ee1f18a7f0cca 0x20742ec886915ed 0x7b423d88190eca 0x150c3c5881c88f7) (w 0x1b6c3f8847b0a8e 0x11ee2b386190546 0x20723c5c6191585 0x18f440c878b121e))) (q (q (w 0x207c2b3847b0c52 0x111c355852c88f7 0x2064196854309c6 0x204c214847907ee) (w 0x7b42b3861704da 0x1864151874510ba 0x1184323876e888f 0x207453186750aea)) (q (w 0x190c2a1852d0bb2 0x1b6c3f884470c56 0x207c23d88150546 0x4414e86130c32) (w 0x29d41cc81ed0a2a 0x197435a86b08733 0xe3423f8a96888f 0xcb45bd447b8bc2))))) (q (q (q (q (w 0x116455f83f91026 0x11ec2cd84e511be 0xc34151874510ba 0x16b431b8447102a) (w 0x185c30c86b51196 0x208425780d3053a 0x11ee1cc85670022 0x1184296c7df062d)) (q (w 0x18645328b670cea 0x20d44e5459b8c26 0x166c40e891d0c87 0xc1c40784b90a9e) (w 0xfbc3a088968b37 0x29942968b668c8f 0x190a296c6130c32 0x14b440e891d0a9a))) (q (q (w 0x166c4098abf08c2 0x1d2442e87570fe2 0xa8c39e87450db6 0xc1c4078647102a) (w 0x4441084b90c32 0x207c1cc88110ace 0x2d1c48d459b88f6 0x202c29681cd101e)) (q (w 0x20242b8858708c2 0x184c4fd8b670cea 0x1fc43ab873d0e92 0x191c40a82a30db6) (w 0x2084408847b103e 0x18642b383990022 0x2a0c0fb86108a5b 0x19dc19685710a1a)))) (q (q (q (w 0xf4c266845907f2 0x153430b86130866 0x20240bb8a5a83ef 0x10a455f897b08b2) (w 0x24742ee81f71026 0x21743f8852d103a 0x205415187450db6 0x11ec40f859b0c8e)) (q (w 0x208425784b90c32 0x7de1cc85670022 0x3fc19c85551135 0xfe41c6824b02ae) (w 0x123c23f83151012 0x13340aa817708b2 0x204c21983d509aa 0x1d5c16182c108f2))) (q (q (w 0x1b6c3a486e110ba 0x203c035873d0e8a 0xc1c18689cb0546 0x186435a88cb102a) (w 0x34c14e86170c26 0x159c0088821095e 0x11ee0fb88191022 0x1adc13e855113b9)) (q (w 0x225c20d80d11582 0x12bc1f7842d07c6 0xe642b380111042 0x190a296c47b03ee) (w 0x204c40e891d0aa2 0x21743f884790eca 0x205415187450db6 0x12e430b86190a5a)))))) (q (q (q (q (q (w 0x20642b380111042 0x14b623d881f03ee 0x1a42c4847d0999 0x1adc2ee855107a6) (w 0x225c20d8ac101a2 0x12bc1f7842d07c6 0xe642b380111042 0xe66296847b03ee)) (q (w 0x163430882831015 0x133422c86770ae2 0x2474219855107a6 0x11e43b28813103a) (w 0x1d1436d885d0fe2 0x207c1cc88150546 0x18640fb881908f6 0x12bc25c86170c26))) (q (q (w 0x2d4c2b380111042 0xe66180882083ef 0xafc41083011021 0x2612008c01103ee) (w 0xa40fc41f78666 0xf458d80f3118a 0x14b621a881688f7 0x206c2b3c1ed129d)) (q (w 0x201c2cdc6450b13 0x1d0600888210c8f 0x63a3c5c88b0ce5 0x7dc3b2418f80ce) (w 0x21a60f288f683ef 0x24e20f7c1ef0a5d 0x16c42ce838d08fa 0x24fa23ec63d0a22)))) (q (q (q (w 0x21c304452f8cce 0x227c1c6459d8c0e 0xa04486800a8b63 0x212427c488b8ae6) (w 0x227e13e882a912f 0x23de1968b370ce5 0x3ec2e38a310df1 0x46c40e851d01fe)) (q (w 0x11ac29a855106ae 0x2054101837d1032 0x2b4014802b12e6 0x84444d4903808a) (w 0x5c10786d1041a 0xfe408e820d873a 0xb0423580ff01f6 0x22c04f88150586))) (q (q (w 0x217442389030016 0x1d0c3a487b10dc2 0x1864153873d0e8a 0x77c30b86150c26) (w 0x1ac0aa80f303ca 0x5fc4048083010a 0x201c065804501ea 0x23241fc42118022)) (q (w 0x232630b861509ea 0x3fc07d86d1041d 0x186416182c101fa 0x1bd438b87490c26) (w 0x11ac46483390e2f 0x1bd446a83f89193 0x11ac464858109e6 0x201c30b80ad102a))))) (q (q (q (q (w 0x6bc0d981b70022 0x23242c0871689e7 0x2c04f881508d6 0x6dc0d981af09e6) (w 0x153c2a88819103a 0x8440d482030a6a 0x1ac041817f1012 0x159c40d8307101e)) (q (w 0x3d40aa80f303ca 0x4440380cb008a 0x205424f8aa68423 0xd7c56d834d083e) (w 0x159c30b82111026 0x10407a817f1012 0x4440389cb0196 0x61e0c388168423))) (q (q (w 0x272c02080f50422 0x84600888070196 0x13ce053809b0015 0x1bd238bc17f01de) (w 0x25b40d981af0742 0x9f4101854d1032 0x25c40d48015103a 0x1c7c3ce82a7023a)) (q (w 0x1e243c187450f5a 0x59c23583f510ba 0x19402087171012 0x201c30b861900d6) (w 0x204c40b89cb0022 0x10c421b8435102a 0x32c183880f0846 0x4440385671036)))) (q (q (q (w 0x1ab420d461983ca 0x186410846ad8c62 0x201c40880cb057a 0x1a2a108c7410022) (w 0x734479461985b6 0x12d435847418c6e 0x5e403447ad8cce 0x10407a4179830a)) (q (w 0x442b388069193 0x235602089ce8023 0x1c9e1a781d90e4d 0x4440d86450731) (w 0x6144e740118422 0xb3e167880e8423 0x32c2188ab90015 0x23ce08280988733))) (q (q (w 0x7e00f802d06fd 0x2aea0f7c4eb03dd 0x50415949038cbe 0x96a0a0c8bd056a) (w 0x24360f684eb037e 0x24e63c183b91331 0xfac06780210131 0x25ee30988568043)) (q (w 0x190415b81cf16a1 0x2640a783c0930b 0x26661f580cf029f 0x1a424ecc17f1185) (w 0x192c58849dd9616 0x39e07389d893f7 0x227a458c8b1125d 0x7b415e8b6901d2)))))))) (q (q (q (q (q (q (q (w 0x2766055800a81d3 0x18ec5cb4a31813a 0xd4401688fc94b7 0x130a53ac53f0b42) (w 0x12dc210415f82be 0x1a442d486c69573 0x16e02d800a9577 0x29d255dcabb0d19)) (q (w 0xbc43054a758756 0x314138460b8c72 0x2c42138c2bd171a 0x1e1c0054abf82ce) (w 0x16842a5850a8f0f 0x1a342d086c69583 0x1a2561c6370d22 0x20fc4f749af935e))) (q (q (w 0x198c30c49ef9066 0xccc55084f88c33 0xf40054aa189b6 0x39c4cc81e501de) (w 0x39e1af80cb057a 0xaf4588c1e50015 0x39c04d8b37814e 0x187455340e78196)) (q (w 0x2d1e23581670f32 0x2d4e30d86970a35 0x2cf45b3c5cb09c1 0xd8c2914b858d36) (w 0x2e1430d869716a6 0x1e7408e84c7072e 0x1e0c3d8887f0e3e 0xf741fa877f0f12)))) (q (q (q (w 0x1ac5a3849f0842 0x59c23580ef1186 0x204c0058809007a 0x26640ef81e51036) (w 0x32c1af8423057a 0x10821b1c56701ce 0x1a5e1ee861d14a2 0x2e14101853516a5)) (q (w 0x131c0b78261072e 0x1c7c3ce831b023a 0x1e0c3d8887f0eba 0xfd4014877f0f12) (w 0x10841e083dd0016 0x59c2358b47093e 0x79440d88131012 0xd7c21182bd03be))) (q (q (w 0x39c1b180ed0196 0x3ba073c4370ace 0x2052076c04102fe 0x1a2073c0e70862) (w 0x29c07680ef02e6 0x39c40840a7807a 0xad445e8a3081cf 0x1b3439581e282df)) (q (w 0x39e073881682e7 0x63e0a3818f0621 0xd8e0de87d503f1 0xc62073c0e71041) (w 0x183c40e43979162 0x116e250845a917b 0x2d4e33186390c69 0x3cc078807d1185))))) (q (q (q (q (w 0xb5c1594b978196 0x65410a4ba78c76 0x2c0d18b52842b 0x68e06583e3057a) (w 0x2b1e06583e3158d 0x26a25d5c5bf0d3d 0x242c3fe49a98196 0x20cc49182a0975b)) (q (w 0xc643a9875510fe 0x86c272856e8543 0x2ec61af89a8975f 0x13cc5cb4bb381ce) (w 0x31404d80f2976b 0x153c4348bb4976f 0x2cdc5cb4869808a 0x21a440c4b378196))) (q (q (w 0x18d2434c0e71766 0xe0c05f85030126 0x231404289730406 0x32c07a86631186) (w 0x68a05fc54f008a 0x231405f8973087a 0x11406580f5031e 0xf8c21e8398817f)) (q (w 0x2fc40c41a38196 0x230a05fc0e7172e 0x2fc5d94399810a 0x2edc59b40bf90d2) (w 0x21a65d9804501ce 0x80c3d885350a3d 0x2c1fa80290efe 0x127c20d83dd07d6)))) (q (q (q (w 0x245a5dac46b168e 0x99c1fc84e10736 0xc6c30e8653097a 0x1f343ff869b0d3e) (w 0x1ed42e2875d107e 0x20743dc87b30f62 0x12f629a85510a3e 0x2cd40ee83ab1749)) (q (w 0x80c1c1802906aa 0x1ac0428bb5097a 0x55433188c3118a 0x68c40a846b01ea) (w 0x63c02280cb119e 0x2e5c40d880909b6 0x2fc27889a906ae 0x11407a82bd03be))) (q (q (w 0x21a406580e71766 0x2b6056800a817f 0x63e46780f3087a 0xb6c30c859f1221) (w 0x171450841a39016 0x2e5c04d8b36887b 0xe0c014835489e3 0x21404184bd0406)) (q (w 0x1a41c380f500d6 0x2d1c0ef81e9008a 0xd7c24f8153096e 0x26a420d82bd06ae) (w 0x206426d80cb172e 0x205423581671036 0x18e431b84f11012 0x2fe07380bf0c5a)))))) (q (q (q (q (q (w 0x25bc467847b0015 0x2fc1aac1ed0196 0x183a05fc81101ce 0x16fc13085510732) (w 0x281c34d831b103a 0x1fac3fb887f0eba 0x1140b3899d01ea 0x26a4278835f1012)) (q (w 0x207c40d864b0196 0x2fc36280e706aa 0x3ca05fc8171022 0x69a079c09d018a) (w 0x794273825b058e 0x2e5c46789d8858f 0x39c05f80f30196 0xadc3d28a9886ab))) (q (q (w 0x2ec21ccc0af0c82 0x39e0738355008a 0x6fc0e88b9b16a1 0xf40578641056e) (w 0x243400540af808a 0x7b415e8b8d018a 0xd5401e804101ce 0x3cc1cc40bf817e)) (q (w 0x2fc41040af815e 0x39e1f588f2817f 0x2a0a7c3eb029d 0x9c1a94355937a) (w 0xe6642d87c6804f 0x9ca039c073098d 0x1dc031884b0e76 0x26c453687fc88f7)))) (q (q (q (w 0x1d9c1c644bd8c96 0x10944b844f1820a 0x1a7432a8aca884b 0xda434d473b8d3e) (w 0xd2428643699596 0x59c23783988693 0x1f362758b528ecf 0x25c4425c8910635)) (q (w 0x93c23d485b84d6 0x128c0af447b898e 0x80c2a8881c82bf 0x1f9a434c26104d6) (w 0x1f9e29e8583077e 0x202440681c91711 0x1e0c55a83f291e7 0x245e3f883f38f52))) (q (q (w 0x26a636f8ad30551 0x261615b81d11309 0x2ada4ecc64116b1 0x2d7a508c63907ca) (w 0x262c4024a6d89ca 0x5644d4498b9416 0xe3431687c09353 0x1f6c41485b31576)) (q (w 0x198c02c828112a2 0x27bc3aa8a4e92a3 0x205c40a8427057e 0xe254cc0bf100e) (w 0xa5c59186cd0dd6 0x263a55ac625052a 0x287640b82bf143a 0x127c3a9887f1245))))) (q (q (q (q (w 0x246c4a88319138e 0xb7440b816d057e 0x28740d481b31016 0x202416e8ac31032) (w 0x198c54c845908d6 0x20540b68a8d101e 0x248e05f8807102e 0x207a4a8c1ed10f5)) (q (w 0x205c40382bf0bfa 0x248e40a8923017e 0x287624d85b30d21 0x2b2a54cc9ef0f35) (w 0x12ec5484ab78946 0x2b2c1b4873b04ce 0x119c1de84c686d3 0x12ee19c83fa877b))) (q (q (w 0x8fa139c83104e5 0xaa239dc59f0436 0x208a418c2a31592 0xafc44a86db0eae) (w 0x293453a853e9523 0xa8c2308a428a7f 0x1f6a521c8331216 0xe62144c91b0512)) (q (w 0x6dc521439988ea 0x118423885cb070a 0x214c485869b125a 0x192c3a9875510fe) (w 0x214c5758a428fb7 0x271e3d089c694eb 0x2bac5c74ac9836e 0x1a6c55b869c95a7)))) (q (q (q (w 0x241e3318906956f 0x1cb2591c9231021 0x2fc403472d89c6 0xf5c0a18190966b) (w 0x9400f81310266 0x106c1b8835e803f 0xac05d808f0782 0x1534475850d0c66)) (q (w 0x2ea2098c5a111fa 0x2c8c4064143890e 0x1b8c32985cc8323 0xf1c3bd87790e3a) (w 0xe441ca83f286e3 0xfce51e8272872b 0x1736331814313b9 0x18ec3bcc92b0281))) (q (q (w 0x283c414477b8322 0x93c13947fb8ff6 0x13c1ca88b49257 0xf041af836106e2) (w 0x220c0af84c7093e 0x9a4135846b08b6 0xe745c28798916b 0x20fc08e83fb1322)) (q (w 0x22d43d1879b0e3e 0x2e1245ac46b04d2 0x2644441839d0096 0x20fc3cf811d07f6) (w 0xc6c3aa875b0e32 0x1b3245ac46b116a 0x89431286f90dee 0x57c1318269009a))))))) (q (q (q (q (q (q (w 0x1e7c18d811d07ea 0x20043ae871f107e 0x22d440287fd1006 0x77c0f6881b09b6) (w 0x22c0e8881912de 0x23840a082b31016 0x18ec3bd880908d6 0x2cd40b684270322)) (q (w 0x1dee470880a8def 0x200e18f88ab0235 0x1e643cd883f1321 0x3820afc4a302be) (w 0x1d6c385879f00e6 0x12c55b40738eae 0x1c643cf811d077a 0x1d4c3aa875b10fe))) (q (q (w 0x5b4235826b0636 0x2db21dec657084e 0xfac4b7809904ba 0x97615b882d019e) (w 0x22ae5b4827d03f1 0x2cf4426804b0239 0x1d5443f819d0e32 0x2a8245ac6570ea6)) (q (w 0xd7c29a841907ba 0x21a410184411026 0x206c45a831b04c2 0x21a645581df03da) (w 0xf041bc81ed06bd 0x2ec047809312de 0x4c440c8869003a 0xef440e825d0556)))) (q (q (q (w 0x195c3cc849f0942 0x2024235880f1016 0x5b4213863b017e 0xb5c17682ef166a) (w 0x26420c8c1910dee 0x1e5c25246f7947e 0x6460c888168f2f 0xe562c583951365)) (q (w 0x15e419989170ce1 0x131c1ca889b078e 0x1df4234864b08b6 0x23fc33843958db2) (w 0x116e4de80b0878f 0x20623bec7190e11 0x11ec18d48698a9a 0x21fc3ae879f0d36))) (q (q (w 0x1f1c3f587f70fea 0x22d60f2825a88f7 0x1e6425084a308f5 0x5b440f864b08d2) (w 0x183a23dcb35084e 0x9a41dc839510d2 0x131c2df826104c6 0x1d743cf869b0636)) (q (w 0x1fac3fb87f510fe 0x2a3c3e384a3103a 0x207c32584690f32 0x11ec59a842702da) (w 0x23b20c8c1910d8a 0x214c34d86710b7e 0x192c3a9875510fe 0xfac067841a872b))))) (q (q (q (q (w 0x15c41e3869a88f7 0x192c30786110b7e 0xb4c0eb82b2878f 0xc4c1f7819083af) (w 0x1a5459a41918d2a 0x151c40d48ed8626 0x20741e38b8511ff 0xc6c2f7826100ee)) (q (w 0x131c1dc83930d36 0x1d543cd87fd0f06 0x192c3e388d70fe2 0x11a421384bd02da) (w 0x19bc18986c511da 0x116c40443c78d2a 0x2c4404445b9016 0x207c5d3880e897b))) (q (q (w 0x1c2248bc1a90d8b 0x1e0c4d649b39426 0x1be442686cd0e36 0xdc2426c26304d2) (w 0x258c263804f00e2 0x1c6441f879f023a 0x1d4c3aa875b10fe 0x6d40d6884d0636)) (q (w 0xef440e81311032 0x57c3cc849f0942 0x202c177880908d6 0x195c47082b70566) (w 0xfbc40f86c50c76 0xf1c213816d0352 0xc4c34a80bf0322 0xfbc591880d11da)))) (q (q (q (w 0x244a038c6950626 0x5a437c4131838e 0x1c6038881682bf 0x214c49282270ce5) (w 0x2a0a0c8c64b0e96 0x2cea1b8c01d0056 0x118433a43bd8b06 0x147c4e684f4878f)) (q (w 0x1fac3f887b10f52 0x245a426c4db125a 0x160c4448b3b0cae 0x97c307488984d6) (w 0x23b65b4827d00d2 0x244e2d0895311d5 0x206248bc57f1631 0x19cc3f887a912da))) (q (q (w 0x23ce17588f2939b 0x32c5cb88cf1461 0x201c4eec071086a 0x284e134831a941f) (w 0x64c345847f1615 0x192432b880f05ae 0x284a51ec6bb0c76 0x2e9c12d416582ca)) (q (w 0x7540e1800a9427 0x1c421a88068387 0x7a40bd8b1a83ab 0xaf446783eb0016) (w 0x75451fc0cb12d2 0x1c4403836106be 0x16844a9850883ab 0x2a0e31b86bb0a9a)))))) (q (q (q (q (q (w 0xd441c483cd1565 0x16845418953137e 0x14ec40c881d0d76 0x206c1b085350a72) (w 0x3d40f4817a937f 0x10fc550c0cb057a 0x754409804500e2 0x7564038567100e)) (q (w 0x25b221fc26b1551 0x236c2c687f10f52 0x25b411584f88acf 0x244e35d89128457) (w 0x2a8a554cb0307f1 0x123c23f838d1616 0x38c44f4aa38326 0x2ace0f682bd16d2))) (q (q (w 0x2c2c1c6848f0d11 0x1e9c11582c0956f 0x8ae19984db0e96 0x21b2581c1d11225) (w 0x2d743f84b1b96de 0x2cd62bf83330ce6 0x20620ffca2503fd 0x2022512c81f122e)) (q (w 0xbac58dc80f1636 0x2c642c3880b03ae 0x289431f81d10566 0x207c32582bf101a) (w 0x14f459a4a2583aa 0x207c32588191633 0xada59ac1d50852 0x18fc1e181d1011e)))) (q (q (q (w 0x206c0f682bd166a 0x20340698361144a 0x206a512c1d5057e 0x206448b8b3584da) (w 0x2894409881f00e2 0x2c40eb8b1a966f 0x15c42c381311016 0x192c577863f0c96)) (q (w 0x203431f81d1056e 0x2cdc2a78b35057e 0x207c0388a251026 0x29a440441d783aa) (w 0x2a24512c2eb101e 0x1a5a577c1c90566 0x21b459c87eb10fe 0x2c40058809011e))) (q (q (w 0x192c0ea82bf101a 0x79410b825a9637 0x15c411f8b951636 0x72434a8313139a) (w 0x2bbc32582ad0c56 0x10a419985671016 0x75415f880d1032 0xac41698a24842f)) (q (w 0x202c0e48283042e 0x10a4199856706be 0x207c15f880d06c2 0x206c40c81d7103a) (w 0x10cc426421783aa 0xce438e872b03c6 0x136c27b84f5035a 0x4fc0cd41e38b1a))))) (q (q (w 0x59408e811b009e 0x1c7c3ae816108ea 0x1fac43f8b3d0fee 0x7ea0b2c64b11b6) (w 0x7940df8b6904fa 0x145c0b288090162 0x1a742e5844503c6 0x154415f880d0d36)) (q (w 0x75c40e881307a6 0x1fc43d4878300e2 0x236c3f5887f167a 0x202c0ea881f0c96) (w 0x2cb 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,7971249444725963217195511197171739),(1,32038231518424479794610180),(8,974901),(9,11363649243757330972677),(13,15975186632399147565061),(15,22016455603669313366026982010715969402957324255365),(16,1144037465151144083),(19,1026932878649893005),(23,462831209933008321182565088547112686452765),(40,22971287808256118655918084),(42,73752998423695860220600507),(45,779211806514233485),(49,222654191878160),(56,1008876143438897217),(57,794786825066937048360963743761),(63,9445602263832204599433),(74,119859250946199),(83,783712657094131845),(84,139100368904345),(86,959355791340642450),(87,118761551470745),(88,99516675235989),(89,125908847075529),(95,1144037463540572278),(106,6641399885817031630873),(115,842259452048605331),(116,132506655072409),(118,707149264204234897),(121,972877035583201416),(123,8892371093799451132040),(128,52174024439606996133911289381980880912),(131,842268249014116476),(132,1013430326977323167),(133,1013430877135790227),(152,9003074085041038860451),(156,127557375934609),(160,134153036538002),(161,1139532766213791901),(162,1044931881580167207),(165,84628386424216048095141910),(167,9371954904622701904019),(171,10478164997470417035289),(174,117107988783132),(175,14462540113055049826329),(178,2810128034042747701195068036904342372974338105),(183,134153036538009),(184,29015916919841163728584720),(185,207187025617633284),(186,106114550341789),(187,123706736386205),(188,106114550341785),(189,123706736386201),(195,88520954880096),(198,1008911880453062808),(199,7969952817074343690376),(200,126035202730802206059405357),(201,9445872510601608790204),(206,124825391170226766032961571),(207,584378427639960483573290868876),(208,1126034061355425955),(209,77380587633871625771245612),(221,2535571103424877847793002120101892),(225,99517413499026),(234,572022029566877720),(235,76167012640203244374073401),(237,125906229436562),(243,16443564233),(245,1031448024021803165),(247,127558852591779),(251,2535595864341948092761921012015177),(254,84628386424216047893815318),(255,8560190061397178253461),(262,222850063218666273810692571149),(263,119686976898087566174306320),(264,12953329817),(266,10994993612947357794347),(267,5111736741451749944261236278960185),(270,1058448727910678691),(277,69288483991783047116741987455826542637),(289,169328750559285),(290,14056905430107817402404),(294,108203214755541699262816303),(297,500914421643819637894367853433639535886352),(298,15790908349445820465190),(302,9372044973319130620052),(306,8707732494287625289885),(310,15503990985),(312,842268249215484057),(313,4132291374184401190928),(314,97318390186128),(315,1153027620096811168),(316,132503030833310),(317,869285998554652805),(318,16174686366),(322,8707732492637753811089),(323,72845197092188885391384712),(324,8892393595856011690141),(328,72544109330914749225156772),(335,940872212958121492494395097104),(336,38386863053415099354349600),(354,11585118260681632931866),(355,9371977419324921249955),(359,106115556941882),(388,17114292368),(389,134155788001428),(420,8707908163812029923461),(421,1040457419816485010),(422,108858161438793),(426,842268248611373188),(428,3991994022591623291395634673798357874729304068),(429,13134568225872584187940),(433,779214005940240520),(436,285857938220871422685563332718403445474109370466025488),(438,76473007546184552854880396),(439,1728596),(440,72846340934460285912260741),(443,127556839284902),(444,999914579487277193),(450,33853944816854227697106988),(457,1531272257522507853),(458,6511250239996493935266086142263388),(459,2398342472750139211808),(460,38388006841624609897578525),(465,129661279064764051601522700),(478,314470925970277396720327696420),(480,14899789971),(481,73752998423688710441861266),(483,1711436586065551445),(484,8338694024522634502188),(485,72846488485888830138253452),(488,9445818464105129156753),(502,9224371956933029175443),(505,7748194942241508022815358904942608),(514,9261323995170582331555),(518,869294244891959444),(530,106389641527147772827476000),(542,38387564200851425974460461),(543,111225344864159682825560109),(546,1531276106215915605),(547,1148557009174143198),(549,76775054659719670551707720),(551,29319919509901366918578201),(557,842272646120177692),(558,14611532742964030513249),(559,106390158035981287140098077),(562,208915598630941),(571,1711436585461456925),(572,12544240880419607224345),(573,14899937427),(574,567044850603520120252123160740),(580,1148549312122929356),(586,9335178527112789926098),(598,7674638256168252833925),(601,633902377437140877206304964765),(605,12544240884268300673101),(606,99516675170332),(607,2576168112700718175857000131002448),(610,7139928175147885320927239857242135),(622,1724948480231096362),(624,38387305919409498479771664),(632,619035913626977496358974627987),(633,89070979195029),(646,1062977070777794724),(649,4612172455571360464925),(652,842262201297494148),(656,314473646569925401349070569510),(659,1044945627421900945),(661,132506923622601),(662,14563876960),(663,9408970009756571443397),(671,5192923331761572853466408125366472),(672,91266311028808),(683,13134581738870691110980),(685,102265051635858),(687,129359564199774646644260906),(689,125907571843236),(691,38388006922709196346040365),(697,95118897062021),(698,208915598811243),(706,1711436585461579853),(708,1253478),(713,125907034874029),(716,1085496718316232877),(717,10268696695),(718,9445818464107210014865),(726,9445881522747860590797),(728,9224471035024716169379),(731,1135039063399366828),(734,139103322153108),(736,140204108955867),(742,626471413245729475082791116957),(746,96718234970215894076465177),(749,1873567272162738286),(762,1035949970958721161),(763,13490462822),(766,4612122914324245553177),(773,9445872493554614640766),(780,9445872510601272975533),(785,309517654655852325396332036132),(787,20771662180295334282184937491929669682),(801,9445881516151394861281),(803,8523800600),(806,208915598762085),(839,1153060608667254972),(841,128657961754837),(843,14094204267512212668499),(844,14093884496544566927454),(847,210015244632158),(848,13208620927740181020773),(851,1157556508760162462),(854,140204578635926),(866,99516809183290),(869,3689546993468761587716),(870,216056316706820),(871,27202085455049552476389380),(872,218255339962372),(873,220459195646028),(874,15827612679809471152133),(875,224852409729028),(876,224853215133712),(877,3449141),(878,15680038727219794739205),(879,217706389553168),(880,3514653),(881,213858098855952),(882,3547417),(883,1860071866442932274),(884,2656538328690782707716),(886,3252489),(887,3350793),(889,3219725),(890,47189460020232768692447889819967815684),(891,56494705144215067146147939322302185500),(892,215507366297616),(893,15680227885003563155494),(894,220455168622608),(895,126035018195834416413818922),(896,1228902),(898,218255071567890),(899,207182077077110800),(901,3449113),(902,14056815318527750881288),(903,1711436586065731685),(904,33854018603831622046941233),(905,8670987623278172209315),(906,1044945626281050257),(907,5977452229146098933896),(908,3416349),(910,216061149134924),(911,3547421),(912,314474553264218049226805280793),(913,128452869835063674763231274),(914,124826092376219787239112746),(915,8707894651364685750405),(916,3252517),(918,9482671416009221996730),(919,68010268698602296885641361),(921,3481901),(922,15385134061506068627506),(923,15532708014095745040434),(924,77380587633871627247648941),(925,76473228907119484884852900),(927,26598434305576367502336008),(928,1139538264443338925),(931,3547445),(932,3383611),(933,3416379),(935,3547451),(936,1139532766214004890),(942,3547457),(943,3219781),(944,1049460773062516886),(945,563009331009069092),(946,1711436585864405093),(947,4686035998006323904541),(948,3514697),(949,15200585546629831491620),(950,13134969048988400787554),(951,217710416576588),(952,11806208971939439124497),(953,3481959),(954,224307486343244),(955,3481969),(956,134153036538013),(957,16980025388),(958,2335001),(960,2793753),(961,3449173),(963,1098977825753563282),(965,37783433377478385121165360),(966,37480611550193828399513628),(970,9003078578194030895252),(971,3542202753597944610832),(972,314473646569853338256736452640),(975,3514721),(976,218256615301124),(978,134152566546565),(979,3416421),(980,3449189),(981,37782916823603376439337033),(982,140754603065563),(984,3383655),(986,3449191),(987,8449599696438547857609),(989,1126034063033671890),(990,1126029114828562642),(991,9224385467731911786650),(992,8191345281055680061597),(993,130857454854307),(994,9445881516150522347721),(995,208915733127260),(996,14905473675745592918062),(998,9335092949923038453923),(999,2535519103596072255525511036608534),(1000,1581114),(1001,102815948365977),(1002,11879686302),(1003,1139543211641413805),(1004,37783433399989785114329138),(1005,436943663156511460785908857943314206654501),(1006,77077913394053208400593041),(1007,37783101318059661837344798),(1008,1130524467246309524),(1009,56523776100114064710279313),(1010,10478313637151122890778),(1011,111225344823623436009480237),(1012,146090526637718666236546646020),(1014,37782916796574630708518941),(1015,139104127500461),(1020,3137845),(1021,9445872510598051635357),(1025,27807692180094022819487770),(1041,1441214007528063021),(1042,1053964373092565142),(1043,106389641527145573267013661),(1044,139103926198429),(1045,132506654736520),(1046,12148056210),(1047,77380661380311126587867312),(1048,1788098380615295021),(1049,3416373),(1050,9445818464106941522065),(1051,208915598770235),(1052,9445872513899808170197),(1053,3911115109376611991556),(1054,139103926231261),(1055,3416405),(1056,1445706063827083346),(1057,1148521820909306012),(1058,139103926198485),(1059,3481957),(1060,196266382737444),(1061,194068164771872),(1063,1053968771944571045),(1064,77380144799411771899379857),(1065,3416445),(1066,3121473),(1067,37783433305407044301815833),(1068,196267188027424),(1069,279803768724218863350991659040),(1070,3514709),(1071,4612140932571247058989),(1072,9408979025752724644060),(1073,13577880060690558484528),(1074,106390084249006641569308697),(1075,1148550411231920288),(1076,16175145060),(1077,1148552060566388923),(1078,1711436586065502237),(1079,1139539363686490316),(1080,1148541614333411412),(1081,208923115102330),(1082,1441187618644795417),(1083,122060287942854),(1084,38387564200831634362531888),(1085,130857387729062),(1086,3137895),(1087,3383679),(1088,1414215503333253170),(1089,106389051217824416216391709),(1090,4685968426419123281968),(1091,117110606307475),(1092,3671430612511800673969432508768301),(1093,779214004799283336),(1094,118761551610006),(1095,37783433305411993916342304),(1096,2892097),(1097,309521886043776919737614073881),(1098,1387144423317872665),(1099,31435797993673398306619428),(1100,73752777004220180549836948),(1101,3911115109377417396240),(1102,34156250045217882448838672),(1103,132506654589064),(1104,562999987106652228),(1105,38387564200831634362466336),(1106,959351393092796563),(1107,77380144799410671918325920),(1108,119310501748832),(1109,132502292562056),(1110,3219755),(1111,1031421083302281352),(1112,1445687919737479204),(1113,19647110842792250821607456),(1114,9371963908525837811875),(1115,959366236768223379),(1116,10478313637148908298252),(1117,139105067049173),(1118,9445804950007913513072),(1119,12953460894),(1120,9003096601389707141321),(1121,10805756048),(1122,1450145),(1123,59155351866309772061865675979248910372),(1124,972865490711134353),(1125,9408979012006949847192),(1126,1153060607123480733),(1127,1335446),(1128,8560320698775009566884),(1129,106389051208817216625811481),(1130,12953264265),(1131,1878069770600488985),(1132,208915598639163),(1133,1711437685778587693),(1134,66497856896817626956333100),(1135,9445881522748867313884),(1136,16980025517),(1137,42540427933790804335931922703894331592),(1138,1085495065693233288),(1139,5192853998051396058752934149816464),(1140,9445872508951737270445),(1141,1139543212245663908),(1142,9445818460806795542672),(1143,176475374788644),(1144,2398328960301654114336),(1145,6678500563740323643420),(1146,1040455223880597705),(1147,59544208851537449188081700),(1148,11476934800),(1149,176475576139829),(1150,9003096605238333579428),(1151,16175145062),(1152,4686036011753776447582),(1153,1139544861915799762),(1154,16980598988),(1155,9445872510600199233693),(1156,16443154556),(1157,1878069770264707125),(1158,9371986426523974803619),(1159,1148555360108077281),(1160,9445872513899673854140),(1161,1139543212245655716),(1162,76473265985273360310304932),(1163,572025879736934501),(1164,1531292598890307652),(1165,1532048),(1166,141295700803680),(1167,3121493),(1168,102815948316813),(1169,628941247625155847090751414325),(1170,1414200105942532138),(1171,841892317138444206068432543769),(1172,169882936098924),(1173,4132570599010565603344),(1174,208915733127276),(1175,1387141124581662756),(1176,633902378359572664730294550702),(1177,73752592536779443454714057),(1178,1148550412171428044),(1179,1062978720045375689),(1180,12581620763924523319328),(1181,123709756735686),(1182,1044961021926809733),(1183,1053968221517553861),(1184,76473819455154515420578005),(1185,1139531116543770772),(1186,66498890031626628634001540),(1187,126034501659974905216278596),(1188,209461327626288),(1189,4612235516959917539376),(1190,1040457419816485028),(1191,1360025),(1192,15973802213),(1193,9445872506202757030113),(1194,3514649),(1195,73752924623208766164541603),(1196,9445818463005819084976),(1197,9003074084491283415204),(1198,1126034062630863011),(1199,1130533264211648676),(1200,479164099986054271972977220619580343582745),(1201,12544240887016878317597),(1202,881516070503235678486194061348),(1203,107598567396306945705582628),(1204,118761350283417),(1205,16980598910),(1206,13134568225872584286281),(1207,1360019),(1208,106389641527147773028802592),(1209,125907571703941),(1210,9003042556543501631629),(1211,15369470133),(1212,185270796533776),(1213,37783322624942602044506137),(1214,117110606307485),(1215,1711506405389639781),(1216,11400484185108184768520),(1217,1153061708514549982),(1218,73752444949314404957462676),(1219,4612082381929344098333),(1220,37783433354950490037330002),(1221,38387564200828335626297394),(1222,1531274456747122739),(1223,1387144422915080217),(1224,1531291499445813333),(1225,121504357056540),(1226,3800475185030400983044),(1227,314474552895314696800511041572),(1228,1144037463943184531),(1229,107598567364772951415431204),(1230,1711437685778554909),(1231,1711436584387567645),(1232,1098999269653250196),(1233,127555161399462),(1234,4612100397977322324021),(1235,137455329886421),(1236,6247232241459760980181333810847760),(1237,1126034062765080739),(1238,1531274456747122707),(1239,544750443219335355785240846484),(1240,1720444885033467998),(1241,1265562078732263492),(1242,169328750534692),(1243,1044945626281066641),(1244,132504641388689),(1245,9445746397715199762592),(1246,102815948365981),(1247,76776124633981873208238153),(1248,1144045712361414830),(1249,73753109104166900218937557),(1250,7674638256168789745804),(1251,14647151679426923798532),(1252,118757994471560),(1253,2089104),(1255,1581200),(1256,11678179472),(1257,131407546106060),(1258,77380144830936419401334960),(1259,122060287451283),(1260,117112149811348),(1261,77380661380310575825158317),(1262,6678410475252753276993),(1263,5192928284428276736202445264945333),(1264,1860080662535954482),(1265,8892375604548789969060),(1266,9445818464106203160752),(1267,122060287819929),(1268,4612235508165368258642),(1269,940872212958121492495670321182),(1270,4612235508163220512804),(1271,15384998937023700467765),(1272,1031417784297619619),(1273,8117414157133615882380),(1274,1715938532197285914),(1275,3137851),(1276,720660063086346385),(1277,38388006895683750492110877),(1278,14021056788618216669269),(1279,77380144799408472895103136),(1280,9445872506202085826686),(1281,16980549732),(1282,108203214751036998446268454),(1283,1720444884832100455),(1284,38387305919409498815537198),(1285,1720444884228038715),(1286,12544222866021097381913),(1287,6678293376712424562712),(1288,1139531116745236628),(1289,628950012853856916906171465891),(1290,1080995318115123374),(1291,139104127590618),(1292,15938455309578213556260),(1293,292766415130632224),(1294,76473782561653171714105501),(1295,3578961116714783645721),(1296,2398342472750139310112),(1297,141304359002208),(1299,8892393618948306313412),(1300,604178818918165180290887204996),(1301,1153060605781188768),(1302,1098995420825723037),(1303,9445872513900345000045),(1304,99516675203221),(1305,14093884494345543311407),(1306,14093884494344469569567),(1307,84628312650750552139096089),(1308,9335178527112722612397),(1309,1441187618644811801),(1310,9335137992514435276923),(1311,123709555261593),(1312,1441205211435040797),(1313,1032479775606962697807530991620),(1314,77380144799411771899715744),(1315,108205022599515166275854434),(1316,1139541013557977306),(1317,77380144799411771899748512),(1318,9445872513900143747292),(1319,1441205211435040793),(1320,1720497661725851766),(1321,1531272257522401299),(1322,56494482003045594499138172182635757572),(1323,10994759392781251469346),(1324,15054074455646171471931),(1325,139100771754132),(1326,2535603290470878943056946906439748),(1327,14610114065644726239257),(1328,77380587633871627650687164),(1329,14020088513050473832525),(1330,792376530320781444725915140127),(1331,1711436583582261277),(1332,4612082381928404574237),(1333,73753367385609378811625636),(1334,9335151508814097318052),(1335,7464206541237527728241128952430622),(1336,37783433354953238614933529),(1337,127008090169491),(1338,1032479774832158903319765819396),(1339,262470492295717240674705457168),(1340,2535603289261842402443279603408941),(1341,4612235519711247114276),(1342,70126147119328882098208916),(1343,1126034062765236434),(1344,9335079445721427574984),(1345,1139543212245655748),(1346,12544321951810170626073),(1347,126033652970117782038814745),(1348,134152969429165),(1349,210471872083772570854572105750),(1350,292766414929133593),(1351,4612235519708696518688),(1352,4169256927073287905305),(1353,279807093712985193746897698841),(1354,9445872510600534786221),(1355,9445872508951536042110),(1356,13023815695588877860917),(1357,139103590424757),(1358,117110136389781),(1359,1387164214527172653),(1360,123709554892936),(1361,9445872510601608831164),(1362,1153027620096680081),(1363,29319919509904116838572061),(1364,881516070650823149022048067652),(1365,230901804367904),(1366,348491517940598320471259966793280332890144),(1367,4949492321115697447297210518143141),(1368,633901773896676357769161908389),(1369,132506654548117),(1370,6896269355729007807690786398609412),(1371,633901773896676373714362441946),(1372,76775054668774155249500310),(1373,5152358512554269436051270160318637),(1374,1098999269854716100),(1375,37783433305411993647718429),(1376,76473561187226685007274148),(1377,628950013739467289273566757052),(1378,1878036782298464281),(1379,9371918884074839031961),(1380,119989614275939736458928153),(1381,38387564236874176417480720),(1382,8707908163812835532964),(1383,12953329821),(1384,1031445275242692756),(1385,7707625161601091245357957453815838),(1386,93089354384378772953628676),(1387,26598766346961997491544072),(1388,17114816716),(1389,14295810201),(1390,73752777004220180550033565),(1391,106390084249006641368006681),(1392,106390084249006641368277017),(1393,900816142943199364),(1394,4686036006804967432228),(1395,1711437685778686053),(1396,73752592523266994701131924),(1397,208915598762029),(1398,130868286247335934663196676),(1399,73751153497038523432869956),(1400,9003002018649834406021),(1401,9445818464106941120593),(1402,9445881521099398504607),(1403,1148555360108134625),(1404,9335115478367811158212),(1405,14647169687227289714692),(1406,14020912673431214293045),(1407,1581233),(1408,56498437082824245146621482977064296498),(1409,1139543212245655733),(1410,881516070650823149021779632196),(1411,9445818464106941358256),(1412,130857387499686),(1413,139104396091610),(1414,15369281682),(1415,1441187618443493401),(1416,11208376452),(1417,127554490237073),(1418,37782510914145868839157785),(1419,1026937276964839561),(1420,37783433377473435976507465),(1422,84628054328774576381829125),(1423,3568546646689797839792066805434070379427635204),(1424,1044945626281050265),(1425,76775054641742657115570229),(1426,14056991003448674394150),(1427,1144045712898310318),(1428,38388006967746293205270566),(1429,9445818460806795624557),(1430,13134590746619634556964),(1431,37783101313559911037378585),(1432,77380587606839580968591486),(1433,37783433282890696774557732),(1434,15101141094),(1436,4612235505966143651869),(1438,1720444884832018479),(1439,1860056469052211242),(1440,1148547112965415122),(1441,1711437685778685997),(1442,1892502),(1444,9003002016999425630355),(1445,122059885166759),(1446,140750441906333),(1447,127555161342085),(1449,1139534964834582715),(1450,1053963823135424669),(1451,134152566505618),(1453,75566165760667020611002522),(1456,262473817026202119246169915396),(1457,140754468479133),(1458,4169428086948872208429),(1459,314470321470447076363901190160),(1460,1360031),(1461,12544200349672429690953),(1463,1715941284600668219),(1464,1044941227429077125),(1465,13134590743870720876589),(1466,9445872513900344877244),(1467,959355791609077892),(1468,117108861280405),(1469,9003074083391570256068),(1470,19647110842791150504615961),(1471,95118829961348),(1472,1044931882184392850),(1473,1148547113099509926),(1474,7748194942241507982309353960603664),(1475,138554573095021),(1477,38388006913682203935637549),(1478,12550717584),(1480,1950091078002974756),(1481,103366241132692),(1483,14496768148),(1484,9445872506202488266909),(1486,208922041376893),(1487,1711436586065731629),(1488,309519165997558260570410696731),(1489,11806425149669892161553),(1490,76473782561670216291934381),(1491,139100771754148),(1493,210022760964190),(1494,1724947382934110261),(1495,75566645439072129210867885)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1453877,get4 s1453877 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1453877 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20b400581e503f5 0xc6c24f826108f6 0x108c06b83710d3a 0x1fdc43f875d02ca) (w 0x1c440588db0fd6 0x207c32582bf101a 0x75c40e88130aa2 0x1bc139416583aa)) (q (w 0x1c7c18d8b3d023a 0x1fac3fb839510fe 0x5844368475026a 0xbac0f4880900d2) (w 0x239415981fb0086 0x59411181c90506 0x207c32582bf101a 0x207440983d30aa2))) (q (q (w 0x4d603881d503ae 0x1a4047815306f1 0x10c0f281e90016 0xa0c47281fb007e) (w 0x4d431682af02ca 0x204c2a882bf101a 0x4d60ea81d7103a 0x1a7424f843308f5)) (q (w 0x20b443f88130c96 0x203403882b702cb 0x75446d87eb057e 0x9f438a80688337) (w 0x40c04c41e38aa2 0x7a40fd4103819a 0x96e2a8827d03c6 0x96c21980d10835)))) (q (q (q (w 0x18b434e849f02ca 0x236c3f5887f0336 0x192c15f880d1016 0x75c40e8813103e) (w 0x75440d813500e2 0x3340a6809882cb 0xfc31681e50016 0x239415b825b03f6)) (q (w 0x4d40b281c90506 0x206c10b88130aa2 0x75c40e82bf101a 0x20b201fc1d51032) (w 0x9f40fd80cd92de 0x151c0f6813596d2 0xafc406803f02cb 0xfe0ea81d7103a))) (q (q (w 0x16541c684a91695 0xfec196850d0b46 0x2ce43f883dd0f06 0xd7c404886d08ea) (w 0x7fc0f281ed0162 0x153406983610852 0x66e31f81d1056e 0x12c41b8847b0015)) (q (w 0x153418982c70866 0x96c31f82b70566 0x66c409821783a2 0x192c0eb881d007e) (w 0x20340388695103e 0x7e201fc1d5057e 0xc4405d8257003a 0x20b40a08ba705de))))) (q (q (q (q (w 0x18ec15e8b69011e 0x7441de88188337 0x228c4df86c50352 0x2c440d880902c2) (w 0x19bc34a81e503da 0x2034470880b04d6 0x58445141d7857e 0x1b1415982ef1012)) (q (w 0x75c0cd42ad83a2 0x34c34a83ef0626 0x266a0ebc2bf101a 0x202440c816110b2) (w 0xadc17781a903a2 0x18ec13581d7056a 0xafc40688e11016 0x6b40ce876a83af))) (q (q (w 0x172c350437989b6 0x8ac36b87b30eea 0x11cc231862507c2 0x77c1bc83fb07ee) (w 0x3f441d422b8666 0x8bc08e811908c6 0x25b427c85cb0b1e 0x1ec438f88470d42)) (q (w 0x8ac3bf87890f0a 0xccc0ef837909b6 0xd400d8a188233 0x66a00dc04d036a) (w 0x26fc26d801b0232 0x34c34a83ef1036 0xccc21488e11016 0x6d40f6819a836b)))) (q (q (q (w 0x6d6069869507de 0x136c00d811912dd 0x1a541f7881b137e 0xc4208cc3330852) (w 0x7b45b4889f15c6 0xadc41681cf0232 0x20244078161036a 0x2a8c40c82ef05ae)) (q (w 0x207435d8a3d1606 0x1a54189836103ae 0x202c31d80d300e2 0xafc406803f11c2) (w 0x14dc444411983aa 0x18ec33782ad1032 0x2034470880b04d6 0x1c440e8b35057e))) (q (q (w 0x75408c8813007e 0x15442198370836b 0x18d42b2860683af 0x11fc33e8687071a) (w 0x230c0a98a45091e 0xf4c35d808f0126 0x165c2f3422b80ca 0x2ea117c60f0c22)) (q (w 0xaac12d81d70456 0xbbc1f7855101a6 0x75e31d86bb1546 0x8ae0f481f1045d) (w 0x8ac156c9b911d9 0x154434a81d7056e 0x75e31d86bb07a6 0x75e0eb81ed0559)))))) (q (q (q (q (q (w 0x6d435d855107a6 0x203401f81191026 0xfe03881d5057e 0x21b208cc2931315) (w 0x5841cc41b590aa 0x214c2ba8a4283ab 0x11c45438335055b 0xe321b8c429134a)) (q (w 0x120424884f10cd6 0xfd4310851a86f3 0xe6600c87a0872b 0x1d1c3c182a31232) (w 0x118433a87f70fe2 0xa8a1dec46113da 0x1c943a38213052a 0x1c743f587f709be))) (q (q (w 0x1be4456826b13d6 0x99c0ad87df04de 0x4b2109ca6308c2 0x5c2096c10506f2) (w 0xc642e4813b04de 0x1d7434d89b1062e 0x192c3f587f710fe 0xde60ad8a5e852b)) (q (w 0x241a231c13b02e1 0x16cc34744b18926 0x99c4d444df891e 0x1d1c18b831904de) (w 0x11cc1fc44f18eba 0x99c0ac889b0672 0x1d5c18b831904de 0x194c32a82a30db6)))) (q (q (q (w 0x2014503861f0c3a 0x2e8a1fcc4f10f12 0x145e3d08ad506f2 0xc620afc15b02bd) (w 0x214c48583170426 0x281c40287fd0eba 0x2c12109c64b0b8a 0x165621483330a7a)) (q (w 0x281c33ec7f90485 0x263a109c64b0426 0x236c0d987f70e8e 0x11c42c586708d43) (w 0x1b1630e86f68ce3 0x2032329c6530caa 0x23cc4064655941e 0x25245a146d79012))) (q (q (w 0x17b418b46f784d6 0x1fdc43f875d0d36 0x116c5c945ed8fd6 0x75440482d51016) (w 0x1bdc406865508b7 0x22d40584715807e 0x1c5415982b10c56 0x202c40481c905d6)) (q (w 0x1bdc34a8313101a 0x1c5601f865503aa 0x111651b84451135 0x6dc00c89270a81) (w 0x1e0c15182a90a2e 0x1fdc3f8875d0e8e 0x206c2df89508a2f 0x281c34d88190e4b))))) (q (q (q (q (w 0x1fdc14a887f09e2 0x26ba14ac64b0fd6 0x13c62798303060a 0x21b440487d305b2) (w 0x1cae3e384590c96 0x2da44a68b1304e9 0x46440d81ed0a86 0x2e1c0e6872b101e)) (q (w 0x1c425c8295125a 0xfc37b880b0e2a 0x172428b4275900e 0x26c434d83190276) (w 0x1fac3fb887f0eba 0x4ee01f82130c96 0x1a6c3fe83710a81 0x15fc5c3887b0b7e))) (q (q (w 0x192c0f6813b125a 0x1c5413a82131036 0x37209dc81d007e 0x4ec40f421382c2) (w 0xaa41cc82a284eb 0xe6600b8052852b 0x1c922a0c2970545 0x187c4428819140e)) (q (w 0x20cc15482a30366 0x9ac3a9875510fe 0x1c5640585c99046 0x1c9616b82db101a) (w 0x9c20b7c63b02dd 0xe32138c7d303da 0x16bc247847f175e 0x17941fc88191472)))) (q (q (q (w 0x202c18182711036 0x1c940b7880d0b92 0xfc03886630d2a 0x1d020b7c275100e) (w 0x41c278427189c6 0x9e1d78026820f 0x16b21fcc2df1725 0x18dc53644f18d6a)) (q (w 0x4c631f81308b5b 0x27e22f2c4e712ad 0xafc2fe4725830a 0x1d0631b8ac08e57) (w 0x287239dc2db0e75 0x18f44e1476b85e2 0x1f4e17887fa8f43 0x4b23efc6bb1545))) (q (q (w 0x18e4471412d85b2 0x1fee31c89a68ff3 0x1cb234bc6170d2d 0x19044c2472d8a86) (w 0x1ce0b58072909b 0x17320b5c6450a41 0xcdc00d452185ba 0x8ae0f6822a8037)) (q (w 0x194a2e6c0110c4d 0x185c1ac46278c96 0x179631e85e486b3 0x29fa329c2bf16f9) (w 0x70416348598c7a 0x8ae0fa822a858f 0x118a436c26315a5 0x118e18c831700ea))))))) (q (q (q (q (q (q (w 0x21ec1d183391031 0x16fc2f585ef1596 0x1a6c08b80ff022a 0x7b43a4887f0586) (w 0xa8c40d873d0e8a 0x238440682930232 0x1d4407880b0cae 0xc5c135831902b2)) (q (w 0x17a413a816f007e 0x2774121880c80eb 0x1d43aa8833101e 0x201c2f4803f02de) (w 0x1a744fb8a6480eb 0x5c423186570526 0x20340838714822b 0x2024054849305ba))) (q (q (w 0x9d4038803f0cde 0x41e40380750bd2 0xc5c13586d71015 0x45e03a8807007e) (w 0x99c18c8115101d 0x1c425c831704de 0xfc08b810700ea 0x45e2a18270822b)) (q (w 0x9d440480a91019 0x90c40740a98bd2 0x1d5441980a9007e 0x201c03a8107022a) (w 0xce42c08aa880eb 0xc6c44884248153 0x1d2083c46b02ce 0x39a03ac8070b36)))) (q (q (q (w 0x10a458c40e7819e 0x20640acc813022b 0x2e3458985430a92 0x14d40fb416f83da) (w 0x2d3c40c8b871026 0x97c12b887b1612 0x5bc48683110016 0x7b44b78b69105a)) (q (w 0x1a54189881f1036 0x191430a861300ea 0x16520b7c5e904ea 0x5bc40641718afe) (w 0x5be2f482750022 0x1de20fbc4a90285 0x9be31d825785de 0x11ec138c43306bd))) (q (q (w 0x127c16b81410782 0x1714505869f101e 0x97213ac63b1036 0xe8e0f6819b14b6) (w 0xc743a9887f04ea 0xfbc189803f00e2 0x9ac31d80d30d2a 0x20240b088e11016)) (q (w 0x9d603a816f04de 0x9d432283a31035 0x34c34a83ef0626 0x9d60b7863b00ea) (w 0xc763c886ed0071 0xe8e2b581a509dd 0x1d4212c2bf1019 0x44406446384ea))))) (q (q (q (q (w 0x118c43a80748ad7 0x11e413688128b03 0x202c40d81171032 0x187c31285c9140e) (w 0x21fc419883f0546 0x248c2c087530eaa 0xc4c231880d0022 0x9d40b7869507de)) (q (w 0x234383411780ea 0xa43f14581827a 0x4cc08282cb017a 0x60c02c8281025e) (w 0x1c5424982dd1236 0xfbc038880d1012 0x9d40b7807501a6 0x9d42b58463022e))) (q (q (w 0x45e13a880c817b 0x11240af85c30001 0xb0c519869b0d3a 0x56c3a4887f124a) (w 0x2a44149873d02c2 0x203c44a8a8d0cae 0x45c00880bd00ea 0x1d6240838c8003)) (q (w 0x2ba05ec6470ca9 0x2f440388150862 0x1f8441c40af853a 0x284424586bb1616) (w 0x19b449f8402817b 0x2fa08bc6310cd6 0x4434a8313086a 0x5be40380af101a)))) (q (q (q (w 0x2fc165c35f147d 0x145400886950626 0x118e40380af101a 0x5bc23180451541) (w 0x1a541898807017e 0x118e057880d0022 0xb6c26f886f0d1d 0x3c226fc6bb0b32)) (q (w 0x206c55980e90196 0x3dc07282bc81e3 0x206c55981ed01e2 0x118c403881b01d2) (w 0x39640a8001103a 0x2fc2c485150595 0x4434a8313100e 0x3a60b780af101a))) (q (q (w 0xd7a078c02d0015 0x2d141af405580aa 0xc0c0bd89c881ef 0xc4c05f80e50876) (w 0x2bc40680110d2a 0x10ec5638807008a 0x1a5418980bf01ca 0x3a4057880d0022)) (q (w 0xf9458540af900e 0x122c35d87f91072 0x39635d8a4c817f 0x2b2074c6631749) (w 0x1394535409f813e 0x5be2c68996815b 0x5ee05a89d915b9 0x2dda165c2d512f9)))))) (q (q (q (q (q (w 0x10ee246889915e2 0xc62231caf11289 0x15ae15f816111de 0x14f449682450c45) (w 0xa5c0dd42458afe 0xa8c496864d08ca 0xc643aa883310a6 0x6dc0d982bf02c2)) (q (w 0x1ef43d04297835e 0x23ea2ccc3e31276 0x58450d459b857e 0x45c2cc45c3857e) (w 0x27444168b12822f 0x2d140f68547019e 0x159c01f845a8b33 0x20742cc881b0c8a))) (q (q (w 0x116e18180af0002 0x1ea455e84db0ed9 0x1a4c29a85471036 0x8740ff87f1103a) (w 0x163446d8a8f03ca 0x202c0b0800b105a 0x2a2440480b7014a 0x10b43208add109a)) (q (w 0x34c22d881506de 0x207c3258813015e 0x5be0d9816e843b 0x4ba14bc2970ad5) (w 0xf6402c84ad0a32 0xa0c182830300d2 0x2c3a28cc9bd05b2 0x11643aa851902aa)))) (q (q (q (w 0x10a419989a5150e 0x1a8440545c9857e 0x2024008813b0b92 0x1726057881f052e) (w 0xc0c0bb8b790265 0x17ae16c89bd1242 0x205424686a11016 0x203414b88090b92)) (q (w 0x207c40980af043a 0x59440d421d9032 0xfc40681658c8a 0x440e80af057e) (w 0x1e4c51b84a48b93 0x26c4338864d0da6 0x1d5c43f88530e16 0x192c05787530eaa))) (q (q (w 0x2cf443e824c8c27 0x136c29c856704e6 0x2b8a126c0010c96 0x151c2cc882b169e) (w 0x984126881b03da 0x28ec18c831702d2 0x440e80d30c26 0x2bc21483331142)) (q (w 0x5942e4881f1026 0xfca0b2c001103a 0x28ec18b81690ffa 0x166c3508a8d150e) (w 0x17240b2880d0022 0x440f864b015e 0x5020b2c8130666 0xd8a126c641110e))))) (q (q (q (q (w 0x7945b4831115c6 0x2941f9c2f70016 0x10b412e8add016e 0x159e126864107c6) (w 0x1a5418982bf101a 0x59440a80af01a6 0x206425c821d101e 0x92c26e869a8c27)) (q (w 0x1fda127c273049e 0x99c49681b715da 0x5a4127857f048a 0x1a8418c8a3b062e) (w 0x192c008859b0526 0x1a541898566848b 0x12e40b2881501a6 0x203c3098245101a))) (q (q (w 0x204c40f8819043a 0x190415b4165815e 0x206c3228b84843b 0x207443f83bb0b32) (w 0x163454787eb0fda 0x2024405899d157e 0x1a416a82d300d6 0x203440a8305049a)) (q (w 0x192c15f85c90606 0xeee057842b02da 0x2bc395845b1019 0x2b14564845c88b7) (w 0x2034587875510a6 0x202422d88150596 0x192c40983bb0ece 0x205c0b6881f1032)))) (q (q (q (w 0x215a1ddc0af02ca 0x116e32580af0b92 0x2dc05280b507e5 0x2034126864104ba) (w 0x34c34a8313057e 0x2d412e43f3815e 0x1d9c40688090c82 0x116c40a83f3048a)) (q (w 0x1a5418983bb101e 0x207c40c8813015e 0x27a20b2c165102e 0x45a122c46107be) (w 0xf8c31e8abd00aa 0x19ac3de4055885a 0xf8c02a8693022f 0x16442be877480ab))) (q (q (w 0x4cc096805a8777 0x29d202dc9bd05b2 0x9ca096ca87066a 0x205216cca07167a) (w 0x11762e483f3953a 0x2bc22e81d507e5 0xacc16380b11012 0x74415b86950626)) (q (w 0xfce40f81650c7e 0x56c0b482630f2d 0x1ff458783171362 0x1184238812d0eaa) (w 0x44214845b134a 0x205a096c0af057e 0x170c3b3880f00aa 0x203405782bf02ca)))))))) (q (q (q (q (q (q (q (w 0x1dba22ec81f07e6 0x2bac58e839f138e 0x214c385892d0f8e 0x1c843aa87570942) (w 0x15440b816d149e 0x205405782bf0022 0x207c1f9880d025a 0x1e821cfc1651026)) (q (w 0x70425280ad0886 0x1ff421d87931362 0x644216848d0dfa 0xc5c40b816904c6) (w 0xa4c51d8a4f161e 0x20742a680110b36 0x18f405782bf0dee 0xe7c21588168323))) (q (q (w 0x20240c8880f00aa 0x4b440a836f08ba 0x203405781651026 0x24aa096c81f07e6) (w 0xc5c34d815b02d2 0x2a1c3aa87fd161e 0x4ec2a689e3065a 0xafc008864b0002)) (q (w 0x2e744d0413b839a 0x2c3aa834f10a6 0x2de440b80e7149e 0x18f415f89bd00aa) (w 0x4ec40a845d1012 0xfcc406812d1016 0x2bc409881f02ca 0x81459f873c8323)))) (q (q (q (w 0x79427381a70546 0x293c40b842d0876 0x644407859b0526 0xdbc31e845d1012) (w 0x202c0e6813b102a 0xfcc40682bf025a 0x207c0b28813015e 0xeec2528900825b)) (q (w 0x98c37e86d90f26 0xc6418b815b02d2 0xaa209dc64b10ae 0x6cc32941659302) (w 0x294420d419184d6 0x93440a439f90fe 0x9d63ef881d04ea 0x208a02dcb7900b5))) (q (q (w 0x202c1f9c1b31162 0x4b42e1880905e2 0x1f2222ec0af057e 0x81c113806306b6) (w 0xb0434d83170416 0x1d2443f88470eae 0x5a439e87430db6 0x6cc1cb892f02b6)) (q (w 0x170c40482f11016 0x2bc15f8813025a 0x89e22e82930cae 0x205c15f83bf089d) (w 0xa860d982a0889f 0x154a22ecb031039 0x284c0ff862f017e 0xaac23181e5121a))))) (q (q (q (q (w 0xdbc12e848b085a 0x1a5418985c9102a 0xb5c31d80af01a6 0x81c2c044dd825a) (w 0xdc31282c10586 0xccc10980e107ee 0x195c40988150852 0x1d4c3a4881902c2)) (q (w 0x1d5c3858755107e 0x206a2b3c0af10ea 0x1a541898a0b121a 0x2bc43a875310fe) (w 0xbbc40482d7101e 0x2eac306457d825a 0x239c2668083093e 0x15f440e86bb13fe))) (q (q (w 0x118c20183a5075a 0x122c1f1842d1502 0x21d43a9887f0ace 0x2bc069831309ba) (w 0x202c16b880f0c76 0x4b4177880905da 0x4b4000845c89bb 0x139c3fd445d89ba)) (q (w 0x122c21684631282 0x137422e881506de 0x97222ec12d0c76 0x191440d81ed0336) (w 0x9d20cdc63b0d2a 0x9d6096863b08ba 0x20542b3819b007d 0x203c05780d30626)))) (q (q (q (w 0x2024176880b05ae 0x22aa22ec12d05de 0xc442a98067008e 0x79448680d103fe) (w 0x294155800b119e 0x1a54189825d016e 0xb5c31d80af01a6 0x1c20ffc45d025a)) (q (w 0x34c18988150336 0x4b416b8275015e 0x9741638a9c8337 0xa6436642c78626) (w 0x30c10387030582 0xb1c0cd43118e0e 0x18ec34a82d703fe 0x1484363419b825a))) (q (q (w 0x7b44b7814083ff 0x205403886451036 0x66c13a812d0c76 0x1a8a0cdc19b049a) (w 0x22cc1318711088a 0x11cc29c84fb0af6 0x259430e862107be 0x211c23c83fb156a)) (q (w 0x1d0c38487fd10ba 0x2a1c01a80370e8a 0x6cc1998ad70552 0x10a400082bf0022) (w 0x2ac4489427582c2 0x9d440c86371506 0xb6c16e880b1012 0x1aec40980af0cc6)))))) (q (q (q (q (q (w 0x2c8c40a8001103a 0x203400886950626 0x1e32163c12d0336 0x18841ef84fb0b1e) (w 0x6cc199847907f6 0xe3c3c644458852 0xfdc1fd835107be 0x2a0c489832d005a)) (q (w 0xbcc08984451032 0x10a433782230416 0x12e440688151026 0x92c1394351901e) (w 0x3ec39f8315006e 0x202c178880902c2 0x1d5c16182c106a2 0x1b6c3a4885d108e))) (q (q (w 0x225439e87450e86 0xb1c40786570526 0x2c8c0008429103a 0x4b434a8313102a) (w 0x203415f80111026 0x2fa163c0af0336 0x293c40b40bf885a 0x207436d8757017e)) (q (w 0x20640d981910552 0x202c33182c7057e 0x4b416e880905b6 0x2fe0cd880d015e) (w 0xd4605f8055058d 0x128c22c8a2f06d1 0x113c42d88270d8e 0x4434a83130bd2)))) (q (q (q (w 0x202c33182c70c72 0x117c3a9887f05b6 0x38401b875b0f3e 0x10ac52787570e16) (w 0x203415f8351102e 0xb7440481610336 0xde40980af025a 0x2c44683ff029d)) (q (w 0x23f4273834f06be 0x15342d088eb0a1a 0x3740608037103a 0x15ac3ab81a90e16) (w 0xd4440b842b149e 0xb744048161017e 0x203415f88130d2a 0xb1c31c80af0336))) (q (q (w 0x89c40c4037825a 0x203401b880f0022 0x216440d40bf8336 0xafc1358879029f) (w 0xf8c057819b101a 0x39440e8037101e 0x122c31c842d1282 0x2fe09680bf058e)) (q (w 0x21d4047839f0ea5 0x202c17888090172 0x10b42de8af1017e 0xafc00880d30916) (w 0x18e4057819b101a 0x195c16383e3025a 0x37205fc037101e 0x44c3674227811a))))) (q (q (q (q (w 0xb1e111820905e6 0xbc40cb856b1011 0x89c163880b0006 0x2c742ae82510942) (w 0x249451a869b0d3a 0x1d2443f870b0586 0x10ac52787530eae 0xa4c05f881702da)) (q (w 0xc4c01b880f0cae 0xafc0088813025a 0xe057819b101a 0x1aec5cc81f71615) (w 0x10742648420806f 0x16a434784df06be 0x84c13a80c11016 0x1aec21480371012))) (q (q (w 0xccc54387090c5a 0xc3ef86371032 0x207405782bf1026 0x2c8c09688150002) (w 0x203400886950626 0x1efc58540378336 0xfec07c84590d1e 0x1d143a4885d0586)) (q (w 0x195c14988950e7a 0x20641998037101e 0x1aec314862d0c6e 0x4214881d0fbe) (w 0x1a5418988151646 0x44409812d015e 0xde001819b101a 0x12a408581430171)))) (q (q (q (w 0x2bc41d68a81142e 0x10b42de86910806 0x198c1f186390916 0x264c0ff88cc817f) (w 0xa842b5849f1012 0x1a5418988190366 0x18e41f782bf0cde 0xdc05f881702da)) (q (w 0x2bc069812d0006 0x82085c19b101a 0x142400583fd0802 0x23ac2a681d30382) (w 0x285c272868b0d8e 0x42c5618483108a 0x198c31c86950626 0x66c0018037017e))) (q (q (w 0x42e05780d3025a 0xa0c11f81a90ad5 0x19bc1f789930436 0x167c30c86c7101a) (w 0x18e43318abb108a 0xdc05f810b1016 0x34c096819b0006 0x2fe34a8313015e)) (q (w 0x206443c8941029d 0x2bc15f83f304d6 0x203405f880f07c6 0x2074216848b0336) (w 0xdc31c80030fbe 0x1b9c097410b825a 0x286c404873d02aa 0xafc01385c30546))))))) (q (q (q (q (q (q (w 0x203c1498657015e 0x100c0cd880d017e 0xc1f1848b085a 0x50e09680370c72) (w 0x202c0a189411471 0xc245842d0216 0xe09680370c72 0x1b3c368846d0edd)) (q (w 0xdc0cb892e806f 0x9442508a09098e 0x1a7458e82270aba 0xb0c4928a350d36) (w 0x21fc419870b0f3e 0x1d543ab875b0e92 0x5b42158a4f0ea6 0x195c1498003102e))) (q (q (w 0x4415f80bf101e 0x2bc409819b101a 0x1a6c0d78a568007 0x1d2443f8623124a) (w 0x15fc38787eb0bda 0xde149864b0022 0x2fe31984eb08c5 0xe32085c6f30731)) (q (w 0x50e201812d8682 0x26e408282bb0131 0xc141588069105a 0x2c5a082c30305aa) (w 0xdec1c0800b068a 0xd74539854503de 0x414157825a8337 0xb543bc862d060a)))) (q (q (q (w 0x1b3419e8918820b 0x11243ec82c50536 0x4ec0af846107be 0x1d743c189b10632) (w 0x1fdc3f8874910fe 0x236c5c582630fd6 0x7de01f864b015e 0x7ec15881e50161)) (q (w 0x202c0e4828305d6 0x1544082880f03ee 0x136c01f81d51012 0x2bc0cd881b0c8a) (w 0x440e83d31032 0x207c0018433102a 0x1d241258924807f 0x5a418b873d04e6))) (q (q (w 0x166c121829302b6 0x11645d64105951a 0x56c0b4851905b2 0x192c587831702aa) (w 0x7de40580af057e 0x43aa87db1589 0x7fe05782bf0022 0x5a4407867d05b1)) (q (w 0x2c3c18b81f702b6 0x206c0ea880903fe 0x2074001864b04da 0x2bc35082bf0002) (w 0x205440f803f101a 0x116c40b403f9032 0xfe40a881f007e 0x440e8695042d))))) (q (q (q (q (w 0x1d1c41841f78006 0x98c43686df0fee 0x2c3c18b815b02d2 0x98c1de86de83ff) (w 0xc5c09d815b02d2 0x2bc3258011161e 0x1184238876e8277 0x214c485883115d6)) (q (w 0x4ee09d87551066 0x202c0e685a50511 0x20740fb880d0276 0x17240ea88090002) (w 0xd2400541d5815e 0x412098c13103b6 0x203c0fb880d0276 0x405785c903aa))) (q (q (w 0xfe40f803f102a 0x205c03885c912f5 0x207c0578815007e 0x2dc0528b10807f) (w 0x41632082b703f6 0x13ec53984db1035 0xaac1f38409065a 0x154408281a9105a)) (q (w 0x2a3c18d881d04c2 0x192c165880902c2 0x163432080030872 0x1fc43d487f70eba) (w 0x2bc01f824d11b6 0x19040bd413b903e 0x88c09d82f682f7 0x10e40bd824d0626)))) (q (q (q (w 0x41209dc03f0006 0x245c40e85510506 0x294005890d1036 0x2a240e482b7016e) (w 0x1a54189813b1016 0xfc320881f0006 0x5ee169824c8277 0x17aa09dc13b1031)) (q (w 0x22b401b41d5891a 0x2c3c350826702be 0x2bc15f859b062e 0xc5c51d8169049e) (w 0x203c2cd8293161e 0x192c14b880903aa 0x202c15f8011007e 0x207c09d880d0d42))) (q (q (w 0x2a7201bc0af1032 0x7442878a7d09ce 0x4ee1a3863d0a9e 0x20742b88a270f6d) (w 0x1f1c5a1892d08b2 0xdc1a3881f0872 0x1eda0afc03f0006 0x10e431984e50d26)) (q (w 0xfc21c813a83b7 0x263a0fbc0370006 0x152c3a3850f0352 0x1bdc0af881d0fee) (w 0x76c1a3863d103e 0xafc001803f006e 0x10ec404415f815e 0x6a4005856b07ce)))))) (q (q (q (q (q (w 0x202c23e81d9038a 0x18f421c80af02be 0xfc01b81db068e 0x7dc40640378006) (w 0x10bc0014037806e 0x820e2c03f02bf 0x1544082882d0556 0x2a3c18d881d04c2)) (q (w 0x236c3fb875d049a 0xfc32580030d2a 0x2bc01b881702da 0x206a010c1c5103e) (w 0x55c037890d05b2 0x1c7c08e800b0636 0x2dc052887f0eba 0xadc23787eb0fee))) (q (q (w 0x203c0e48809133e 0xc4c126817b05d6 0x5b440f864b0d2a 0x19040578037102e) (w 0x86010880b007e 0x2c15d857313a1 0x26f423d841b0606 0x166c404849f101e)) (q (w 0x2c3c3b3872106de 0x44350880b038a 0x2064010880d084a 0x5b401f83ef103e) (w 0x860578037102e 0xc01081c50275 0x45c5aa406f807e 0xfbc1b780b3145a)))) (q (q (q (w 0x166c404880f0c7a 0x20342128b0f0ece 0x5b401f800300de 0x840578037102e) (w 0x2a140384021903e 0x1d5441f8433102e 0xc05781610632 0x7c00540378b92)) (q (w 0x2c44cc801f8572 0xd7429581ef1052 0x1c4322881b0a8a 0xdc40482ef0fbe) (w 0x34c34a83130c76 0x20740108003015e 0x23a201bc8150002 0x20640d9880b0aa2))) (q (q (w 0x127c522403f901a 0x189c587869d02aa 0x124c43f885d0eae 0x202439e87450db6) (w 0xf4c01f856b0552 0x4449184b90d76 0x1a541898037101a 0x20740108003015e)) (q (w 0x108c40a85c90002 0x2bc2a881d6806f 0x207400183d30042 0x66c40d406f8002) (w 0x9844ac41058c8a 0x207435d806e822f 0x1be01088150002 0x185c082893907e9))))) (q (q (q (q (w 0x205c038842708d6 0xc057816100de 0xdc40a8001103a 0x20a4058801e820b) (w 0x29cc1ae852b03de 0x1c4322881b0a8a 0x41440482ef0fbe 0x2bc06983130c76)) (q (w 0x440e80210006 0x231a00fc037102a 0xc408b85710aa2 0x12a4412410589b6) (w 0x45c58585a70b2e 0x36406083d30d76 0xc540cd881b020a 0x255401b881902c2))) (q (q (w 0x1d5c3a188470e8a 0xf4c01f82a90db6 0x440e80030d76 0xc4c34a80211246) (w 0x7c40685c90022 0x2c2a082c0af102a 0x55418a81170952 0x202424984d7099a)) (q (w 0xaa436d8757020a 0x248c35d83d3007e 0xdc00f880d0022 0xc34a83130b92) (w 0x2054000881d0042 0x1bc478880c803f 0x18443a082610352 0x168435d83d312a6)))) (q (q (q (w 0x207400f854b0042 0x5842e480030002 0xf0201bc815015e 0x206c24f813106ba) (w 0x443228aa7101a 0x205c03884270c2e 0x842d080af006e 0x440e801f0a96)) (q (w 0x39201bc003102a 0x254c24988c1120a 0x1be2d086370d76 0x4c41ae80a11331) (w 0x44322880d1036 0xdc404806f00e2 0x152c01085a10d2a 0x2054000881d003e))) (q (q (w 0x24cc48240018006 0x10e424586390c62 0xde135877a803f 0xb5c40788a31669) (w 0x2bc0b08037049a 0x1be00180010042 0x8d4038c0430111 0xf5426582cd0472)) (q (w 0x2e403483ed0122 0xf94508810915e2 0x2a542cf85b3071a 0x203c16d80e90606) (w 0xafc0c88a1b1016 0x18e4069806f101a 0x2bc0b081131032 0x400f84390916))))))))) (q (q (q (q (q (q (q (q (w 0x96a037c0030042 0x2d4a050c0030556 0x1d0c42384fb09b2 0x203401f82f3131e) (w 0xf94201832d0142 0x15c458585a90292 0x1f7c41c88a7099a 0x207405e86bb07a6)) (q (w 0x122c21c801f00de 0x431c80030626 0x2bc08988190042 0x2860af800080df) (w 0xb5c40788a30895 0xfbc337800306c2 0xdc05781610002 0x207434a80a10042))) (q (q (w 0x1c8a050c001049a 0x2da205cc20b0b96 0xaac005825b03ca 0xb5c12e80b7014a) (w 0xc34a8313049a 0x39601080010c72 0x118c1a089050b61 0x282074c639157a)) (q (w 0x6440d140a181ca 0x1a54189881d0d8e 0x198c0008639015e 0x6cc2b540e58042) (w 0x8416d880b020b 0x5842128a1b101e 0x1bc050880d015e 0x41405741099032)))) (q (q (q (w 0x206403780a1101a 0x9e40d4873a820b 0x237442283050ad6 0x17a408481051016) (w 0x109450d880f01ca 0x58403780a1101a 0xfbc010866f015e 0x932037c8190002)) (q (w 0x1bc40480a185de 0x229a072c0210002 0x207405e86bb024a 0xbc4407880b07e6) (w 0x421c802105ba 0x2f605782bf0006 0xf8c31c87cd0875 0x10f41f9881b101e))) (q (q (w 0x207405782bf0872 0x39440680bd0fbe 0x1bc4c988191012 0x431c866f07de) (w 0x1d42082c0210006 0xb0c34e80f9093e 0x90c39e874910fe 0x203c1c686570526)) (q (w 0x202c0ea876b0b3e 0xafc05e8691020a 0x7c072880d0022 0x206431c8003015e) (w 0xfbc03789931012 0x7e010866f0002 0x109440781b3072d 0x8417782dd101a))))) (q (q (q (q (w 0x2f640b80af02da 0xf943e0849f0541 0x233434886c71616 0x6cc1cb880f0cc6) (w 0x2f4072880d084a 0x206431c86950626 0xfbc03789931012 0x5b4010866f0002)) (q (w 0x2be00f8817015e 0x24141a0805d0795 0x1f4c55d86c70cf6 0x7c057880b05e2) (w 0xc4c03788091326 0xfbc33780030d2a 0x7e01080010c72 0x17600180010166))) (q (q (w 0x120c4228a17126d 0x84000801f00ba 0x16b442240018006 0x7e557850a8007) (w 0x8614c82091249 0x161202ec64f078d 0x1e6c56f406f88e2 0x98403840af91ae)) (q (w 0x1c613e8070817b 0x1bc44d89eb0ee1 0x29ec40c40e58aea 0x52a082c1a903a2) (w 0x124442841098e12 0xe3c44d412582ee 0x1cac40b4131871a 0x56c14f4149901a)))) (q (q (q (w 0x30436d80dd0fe2 0xf7431284210546 0xafc4d2847108c2 0x1d5c3f880e48297) (w 0x3963f8805d057e 0x206a0afc90b0ea9 0x11ac08d417b83da 0x68e35a8b308337)) (q (w 0x5b4109877d0335 0x2dd44e9868a838b 0x169c24d88de83ab 0x1a2c2438b0a83af) (w 0x29ba0ecc6b30326 0x16cc46f41f78a6e 0x1b42c04209891e 0x1c7c109811b023a))) (q (q (w 0x2082036c1610dca 0x1b407042178002 0x58408d406d8dca 0x86e1ee88408237) (w 0x1be2111c70b0425 0x235c40b410b8216 0x9ac48e4227903e 0x1744f542359016)) (q (w 0x1244525405d80de 0x8e635885d7071a 0x134a127c427102d 0xfa45ad425d8762) (w 0xc5c51d805c84eb 0xe34332823884f3 0x5dc42881250902 0xa5e3bc88088513)))))) (q (q (q (q (q (w 0x8e611c848110a1 0x252a144c6b70511 0xa2440e826b0b0e 0xc3440484af1396) (w 0x215c40b82eb1016 0x202416a880f0ca2 0x8e214bc297103e 0x1ac42ee830902ee)) (q (w 0x24d457b42398cd2 0x2744210863107d2 0x7fc1e682730492 0x1184238885109a6) (w 0xd7c21489a508b2 0xc5c25786b70bd2 0x7fe18c816902aa 0x202444a8239101d))) (q (q (w 0x8e635b87551066 0x8e418c815b03fd 0x7fe40684af1026 0x1d1c3c1829507ed) (w 0x1fc4384814b06f2 0x12bc1b882670fee 0x56c18b881d00ba 0x204c214831902d2)) (q (w 0xab440e414b86be 0x20cc1548a870032 0x663aa890b08e2 0x20340a582399026) (w 0x12bc4dd414b83fe 0xc640aa86b707a6 0x92635b87c483ff 0x225414ac307101d)))) (q (q (q (w 0x7fe0ff87551066 0xd5214dc14b101a 0x664368880f001a 0x263c2a082a3112a) (w 0x202c07283790db6 0xc5c411815b04ce 0xd5440540e58632 0x203c156800d0362)) (q (w 0x214c154889500de 0x11ec07287551066 0x202440e84af0866 0x52c14d880d00df) (w 0x219c0c189ca8297 0x204c21489a508b2 0x66640681ff1012 0x99c4f581ed0a2d))) (q (q (w 0xc5c230847102b6 0x10a400c89a50632 0x145440e806f1026 0x52c0cc880d0033) (w 0x207c14b8149052e 0x203440482570297 0x7fe23384ba8333 0x2c3a12bc1b312cd)) (q (w 0x60c428429782da 0x75c1c689cb0956 0x75e24988df0b2e 0xa6e32c865b0d89) (w 0x75e0a581d71039 0xe3414d888104e9 0x134c2b08423079e 0x12bc4e5844709a2))))) (q (q (q (q (w 0x55424984b90cde 0x25ac405826b062a 0x1d2442e87570002 0xa4c39e87450db6) (w 0x237c0eb880f112a 0x68c24984b105e2 0x20240cc80010296 0x1d5c14b88168347)) (q (w 0xc1c40788950db6 0x68e0d1819903af 0x75a13ac6b31039 0x52c0cc81a30d6a) (w 0x12bc14489ca8297 0x204a0ccc809061a 0x116421983fb06ce 0x17ec1dc84d309aa))) (q (q (w 0x1ddc3f887830f16 0x134a0d1c6730fe6 0x19941c68491079e 0x68c2df87ad0d62) (w 0x35c0bb84af1396 0x2074547858704d6 0x203c40586510332 0x1de416a82eb061a)) (q (w 0x52c15f880d1012 0xb0c09f81008333 0x9144f483930c4a 0x1fc43c187eb0e92) (w 0x98c080c6510cea 0xc6c4d684c704d2 0x1fd43ae87830f3e 0x223c33a87f70fe2)))) (q (q (q (w 0x203c40586510347 0x5b423482d505d6 0x93c40488170ef2 0x20220ccc1990292) (w 0x207c134c80d04de 0x6660a582bf0332 0x206c29d889d0f15 0x1e0c2ca88190e5a)) (q (w 0x194433987f10f52 0x10cc397426f901e 0x9bc2388b6a8513 0x19cc3f88783048a) (w 0x2d5a137c80f0ca2 0x10cc144847b024e 0x5dc3bc84af1396 0x35c1378813061a))) (q (q (w 0x2a3c2c3815b02d2 0xc4c25c891d046a 0x4175880b0332 0x1de416a880f0ca2) (w 0x9a440f880d1012 0x68a06bc14b057e 0x93c40b816d08d2 0x203c405865101ae)) (q (w 0x1de440f82d505d6 0xafc406880904d2 0x6d418c40d78296 0x163443487dc824f) (w 0x231412e414b8ae2 0x17642a38b070c0e 0x9c420d4199879a 0x1b413183148347))))))) (q (q (q (q (q (q (w 0x202c1fd87890eba 0x5841db819f065a 0xccc29c8a5c836b 0x9762b885a31032) (w 0x70c3bf89e10481 0xbdc17a83fb04df 0x9741db81b5065a 0xd7c462807b0782)) (q (w 0xc4c12488511026 0x12bc4c184750226 0xf64487881b061a 0xc1c40786511396) (w 0xf040a041b5903e 0x83a08bc11706be 0xfd44d683df0e0a 0xb040ab8213107e))) (q (q (w 0x1d5c3a487190e16 0x194423a87530eaa 0x202c42f8868841f 0x203c08b819f101a) (w 0xd7a08bc2610c22 0x8820cfc4210ec2 0x33c0e18241034a 0xfd20d2c635033e)) (q (w 0x6941ee83eb04de 0x184408b82f705ea 0xecc107831504c2 0x44c18981b50762) (w 0x260c06b847502c2 0x1ac186890f095e 0x203c32889cb07b2 0x6d61c7881f060e)))) (q (q (q (w 0x474131800f0de9 0x1c7c036831501c2 0xfd43c4875d0dca 0xe3c0da86250532) (w 0x35c40f847502c2 0xc1c40789cb00d6 0xd7c1e0810c836b 0x243c257824908ae)) (q (w 0x88c38d41c387d2 0x1240cf811d0182 0x58413081170c22 0xe8433b411788ea) (w 0x83c38c8853023a 0x194423a81610eaa 0x8ec02b8a28841f 0xbd40cf81a5019e))) (q (q (w 0x34c08b861105ee 0x207c08983ef0626 0x92c160405784c2 0x1fdc3a4806d034b) (w 0x15c2b886770fd6 0x11d40b0820f062a 0x207c407865100d6 0x68e0d1842080af)) (q (w 0x15c31287cf0182 0x35c0da838d07d2 0x243c2578983103e 0x272c1ec8307061a) (w 0xe1c2a889d480af 0x88615d89b8836b 0xe341f482238836 0x133440988c5036a))))) (q (q (q (q (w 0x15c211842909aa 0x12bc4c189cb07b2 0x974124881280af 0x11d4130811713ca) (w 0xf3433486490c62 0x12bc4c18667071a 0x35c355830d1036 0x83c41f898c822f)) (q (w 0xbdc08b83150eaa 0x272c355806b07a2 0x11d40b081130626 0x19a440780d7103e) (w 0x12bc4c18667071a 0x260c333838d0332 0x20c0da4117895e 0x106c40980d10316))) (q (q (w 0x108c21484d5099a 0x199c1c683cd022e 0xc4c06980570c62 0x12bc4c180d70226) (w 0x11fc0e14057903a 0x12bc4c1830f156e 0x408bc96b060e 0x207402b80d70226)) (q (w 0xf0429485c080af 0x6661f48457021a 0x49c0dac6510529 0x18d2093c161103e) (w 0x202c13583150436 0x46c13385808387 0x1c2437083150426 0x22544f787450eaa)))) (q (q (q (w 0xbb40e1420f82c2 0x1a2422c820f101a 0xe2c2b0856503aa 0x272c2f0880f00d6) (w 0x12bc358830d060e 0x49c4b585e902c2 0x70e00080d700ae 0xbcc12081cb16fd)) (q (w 0x1bea0e5c313006e 0x20ec0eac20703c2 0x202c027804d1136 0x3f407f880d05da) (w 0x55c08d811d112a 0x1d543ac87191066 0x155434581cb062a 0x15a4462807b08b2))) (q (q (w 0x13342df85e10ac2 0x203c03586b109aa 0x272c1ea84af08f6 0x10a4409830d060e) (w 0x44c40d81c30846 0x49c4b585e902c2 0x70e00080d700ae 0x1d5429e8333128d)) (q (w 0x9ac21983151026 0xf3c40c880b099a 0x15c425784f10412 0x6641c641cb91be) (w 0x272c183830f0396 0x20f425786b10bbe 0x44c25786b10bbe 0x15c093896b02c2)))))) (q (q (q (q (q (w 0x15e0e1800101ae 0x1334358848f0911 0xd741ea84af1276 0x108c21488131396) (w 0x49c4b581c300ae 0x290202bc00101ae 0x66640b82270eaa 0x156c00484ef0b81)) (q (w 0xfa425a84570592 0x237c54b85971616 0x1abc4f241c38d1a 0xfbc0e5c4b5093a) (w 0x35c02b881d0226 0x157c44d420f84c2 0x202c131822d044a 0x5c17689950437))) (q (q (w 0xfec40680ff01fa 0x66c08e81571322 0x255438c883f13de 0x22401880e10e12) (w 0x5841c783a70766 0x8b6130806b08d6 0x67c22083750c21 0x86a11dc41b0842)) (q (w 0xfec406839d05da 0x20fc4f7811d1322 0x255407d84d90e32 0x84c0e285c10e12) (w 0x110c1f4823b0182 0xfbc345822d071a 0x34c0c6824f02c2 0x206c40b846b0626)))) (q (q (q (w 0x44c0e189cb00d6 0x1ac42df898304c2 0x6644b58307101e 0x71600080d700ae) (w 0xd5c01281450a45 0x10c05e837f00be 0x258c19686171026 0x1e243dc83fb141a)) (q (w 0x206413184db00da 0x168430186011016 0x16fc0e285a90b4e 0x584130820f0d62) (w 0xc4c069818d049e 0x272c40d881708d6 0x6644b5881d0386 0x406b811300ae))) (q (q (w 0x14c188829480db 0x5c06187030de6 0x84c09e808d073a 0x66c08e899107f6) (w 0x1d2438c883f0e16 0xc543a987550eae 0x5844e5806b00da 0x15c40b846b049e)) (q (w 0x2bcc260406d81ae 0x258c3c1879d0a8e 0x24c4409853f1032 0x9f42ec846b07de) (w 0x2bd418686b1093e 0x58440e806d0bb2 0x6644b58817049e 0x1b600080d700ae))))) (q (q (q (q (w 0x30424f8b4513bd 0x1e7c40682131106 0x1d5c3ad89ef0e16 0x1b42f483190eaa) (w 0xfbc40b846b0332 0x35c02b824f02c2 0x1b63c0821280af 0x153440983331031)) (q (w 0x203c3ee8a690aa2 0x207c13083071396 0x65c0f082548187 0x3fc44d80150376) (w 0x4740ab84f901fa 0x15e438f88470236 0x1e1442e814b0b16 0xccc1fd8a5d0f12))) (q (q (w 0x16fc409881909b6 0x183429a85510a9a 0x1ac1ec87dd0ca2 0xc1c4e5827d101e) (w 0x11d40b080c3061e 0xfea061c0d7103e 0xb0408e8157041a 0xf843a4871f0f06)) (q (w 0x1fdc3f8862507be 0x194433b89890fd6 0xc1c4e5880f00d6 0x207c23a80c30ae2) (w 0x206c08b80d702c2 0x30e06b81130002 0x45e2ec85470c85 0xe7408540c38186)))) (q (q (q (w 0xc6c08e815704ce 0x2a3c3fb875d0e3e 0x1ac3288a6714d2 0x11d418389cb101e) (w 0x111a085c81d02c2 0xf7425786350aca 0x123c1c6845907ea 0x171c0ea413d88fe)) (q (w 0x134027889b1076 0x4740ab80fd01fe 0x1e243c2871f0236 0xe342aa813d02c2) (w 0x1a2422c848f08fe 0x202c40e80371036 0x1ac183880f11c2 0x207c000896b1396))) (q (q (w 0x35c40680c30216 0x1ac2027c057057e 0x25ac0278a15095e 0x35c000810b103e) (w 0x28a2027c0c3061a 0x202c0e4857312de 0xfbc0698651151e 0xafc40681610226)) (q (w 0x104c358410b903a 0x4f62ef89031706 0xf3c31a840f0999 0xf0c14885b90a4a) (w 0x9b44b78447105a 0x272c5a2830d095e 0x4f441e88df11c2 0x207c4b5813d83da)))))))) (q (w 0xc1c4e5880f0216 0x34c061804f03da 0x203406b80010626 0x202a027c057057e) (w 0xccc3d58aef0b1a 0x15442a688131032 0x187 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1040449),(1,9335083947122031624356),(8,974901),(9,11363649243757330972677),(12,347127895785024509452111605062189633994777),(13,257522057164194992526507319301),(15,604186074354943536047022768328),(16,1414200105942491171),(19,125357748953229),(23,462831209933008321182565088547112686452765),(27,1139510219110883377),(31,633901773564562904649395765285),(39,633902378138139599628875079705),(40,22971287808256118655918084),(42,1031448024021795003),(43,77380661393738901737635865),(45,557139516457655171958430761117),(46,114852565058361690484514846),(49,222654191878160),(54,103064173041868874075807766),(55,347127895663270630708315884265310968315929),(56,72845455382627567585599628),(57,97019876106803838911193105),(58,1053966022695551133),(63,9445602263832204599433),(74,119859250946199),(79,117108861247637),(80,139102516584605),(83,783712657094131845),(84,881516070835290589759143583821),(86,9003096604688644874404),(87,4612122919273993863193),(88,99516675235989),(89,125908847075529),(92,8620338555198160893675308820422701),(94,7674750846158937096241),(95,73752998414692509659340981),(97,4949504700816550413649047756406869),(102,12148064421),(106,6641399885817031630873),(107,9408938402634556211225),(114,53172304531220682800949841926491119641),(115,102814874501267),(116,626464158842234534472525095093),(118,707149264204234897),(120,108312969625746),(121,972877035583201416),(123,13423403158),(128,170156969909118764283208247444733870358544),(129,945843343459516563),(130,6678464517349038760039),(131,34155733455309678701838365),(132,125731864291113440035151894),(133,332155470321948522416078883936286175109145),(138,37783433377473435775082521),(139,1153061708514517217),(140,4685981958108927688757),(141,10478165000768817676313),(146,633898146196781227154322202769),(147,77078318542287465714262041),(150,1053962173867958469),(152,70730203705302985696591888),(154,132506721886374),(156,127557375934609),(157,1031443076219478197),(158,348491518001475304276790188359263330934936),(160,134153036538002),(161,604185469449262325870014120137),(164,8264952061679987335193),(167,1126025815219912806),(171,10478164997470417035289),(172,60450903216251169848074265),(174,117107988783132),(175,1445724206037139509),(178,26598434305568670920941576),(181,38387896287282400837812262),(183,38388006927212796845662253),(184,881516071278052979924349296665),(185,207187025617633284),(186,106114550341789),(187,123706736386205),(188,106114550341785),(189,1368166),(195,88520954880096),(198,1008911880453062808),(199,7969952817074343690376),(200,34155880939179279372230681),(201,9445872510601608790204),(204,76170591159908366098341913),(205,10478187529762272157722),(206,124825391170226766032961571),(207,1049465171914408086),(208,1126034061355425955),(209,1035951624253227158),(210,11585104749883086479407),(218,17113784443),(225,42540468506039465854104867839484854398),(229,5192928280800908950021351704756380),(235,1148541054644297753),(236,77078356178967970356625565),(237,1031449124338835657),(241,1085478022793167006),(243,16443564233),(245,1031448024021803165),(247,127558852591779),(251,7464206541237490825745782278586398),(254,84628386424216047893815318),(255,12544240887017079742541),(260,77380661434358720297017517),(264,12953329817),(265,84628054292745779161538582),(266,10994993612947357794347),(267,2080833),(270,117110136406164),(272,132504641265809),(273,8892330561406630437009),(275,1878139598111678489),(277,77380624540868922469310629),(279,5192925808548235067940539735605422),(282,9482401142298292789297),(284,794830048149651640405964791833),(285,348489191507632193765069527842368854884502),(289,169328750559285),(290,563017029738233941),(292,1148550411231920329),(294,14295728309),(295,123151275696153),(297,500914421643819637894367853433639535886352),(299,881447464110546499220133027885),(301,132504641372318),(306,8707732494287625289885),(308,16978968604),(310,15503990985),(313,4132291374184401190928),(314,141304359002224),(315,1153027620096811168),(316,940931148534653151176198389785),(317,869285998554652805),(318,16174686366),(322,8707732492637753811089),(323,72845197092188885391384712),(328,72544109330914749225156772),(330,2089018),(357,117110539198621),(359,106115556941882),(389,134155788001428),(392,6368978690749526327309560889606148),(398,1580803052699459588),(421,1040457419816485010),(422,108858161438793),(428,487303126885849985665942617435662641807364),(429,13134568225872584187940),(433,779214005940240520),(438,76473007546184552854880396),(439,1728596),(443,127556839284902),(444,1783461189653897241),(450,33853944816854227697106988),(457,1531272257522507853),(458,59489849122827325449165343868127453222),(465,126459139874987),(477,1837537374759501869),(480,14899789971),(484,8338694024522634502188),(488,9445818464105129156753),(508,106115020202132),(514,9261323995170582331555),(518,869294244891959444),(530,98960409042969),(543,111225344864159682825560109),(547,1148557009174143198),(561,73752592536779443454517410),(562,208915598630941),(571,1711436585461456925),(572,12544240880419607224345),(573,14899937427),(586,9335178527112789926098),(598,7674638256168252833925),(601,633902377437140877206304964765),(606,99516675170332),(607,2576168112700718175857000131002448),(610,7139928175147885320927239857242135),(624,38387305919409498479771664),(633,89070979195029),(649,4612172455571360464925),(659,1044945627421900945),(662,14563876960),(663,9408970009756571443397),(683,13134581738870691110980),(685,102265051635858),(689,125907571843236),(697,95118897062021),(698,208915598811243),(708,1253478),(713,125907034874029),(716,132506654777518),(718,9445818464107210014865),(731,1135039063399366828),(736,140204108955867),(742,2535603288355037357266215996137522),(746,96718234970215894076465177),(749,1873567272162738286),(754,1031441426414936227),(762,1035949970958721161),(763,13490462822),(766,4612122914324245553177),(773,9445872493554614640766),(809,2398315446753187569689),(830,210560436600885),(839,1153060608667254972),(841,128657961754837),(843,1720483919374049363),(844,14093884496544566927454),(851,1157556508760162462),(854,140204578635926),(869,3689546993468761587716),(870,216056316706820),(872,218255339962372),(874,15827612679809471152133),(876,224853215133712),(877,3449141),(878,15680038727219794739205),(879,217706389553168),(880,3514653),(881,213858098855952),(882,3547417),(884,2656538328690782707716),(887,3350793),(890,47189460020232768692447889819967815684),(895,126035018195834416413818922),(896,1228902),(901,3449113),(902,14056815318527750881288),(903,1711436586065731685),(905,8670987623278172209315),(907,5977452229146098933896),(908,3416349),(910,216061149134924),(911,3547421),(914,869278850789572753),(915,8707894651364685750405),(916,3252517),(921,3481901),(922,15385134061506068627506),(923,15532708014095745040434),(924,77380587633871627247648941),(931,3547445),(932,3383611),(933,3416379),(935,3547451),(936,1139532766214004890),(942,3547457),(943,3219781),(945,563009331009069092),(946,1711436585864405093),(948,3514697),(951,217710416576588),(953,3481959),(955,3481969),(961,3449173),(963,1098977825753563282),(970,9003078578194030895252),(972,314473646569853338256736452640),(975,3514721),(978,134152566546565),(979,3416421),(980,3449189),(981,37782916823603376439337033),(982,140754603065563),(984,3383655),(986,3449191),(987,8449599696438547857609),(989,1126034063033671890),(990,1126029114828562642),(993,130857454854307),(995,208915733127260),(1000,1581114),(1002,11879686302),(1003,1139543211641413805),(1004,37783433399989785114329138),(1010,10478313637151122890778),(1011,111225344823623436009480237),(1012,146090526637718666236546646020),(1015,139104127500461),(1025,27807692180094022819487770),(1043,106389641527145573267013661),(1046,12148056210),(1047,77380661380311126587867312),(1049,3416373),(1050,9445818464106941522065),(1051,208915598770235),(1052,9445872513899808170197),(1053,3911115109376611991556),(1054,139103926231261),(1055,3416405),(1057,1148521820909306012),(1058,139103926198485),(1059,3481957),(1060,196266382737444),(1061,194068164771872),(1063,1053968771944571045),(1064,77380144799411771899379857),(1065,3416445),(1066,3121473),(1067,37783433305407044301815833),(1068,1126026915805307090),(1069,279803768724218863350991659040),(1070,3514709),(1071,4612140932571247058989),(1072,9408979025752724644060),(1073,13577880060690558484528),(1074,106390084249006641569308697),(1077,1148552060566388923),(1080,1148541614333411412),(1081,208923115102330),(1083,122060287942854),(1085,130857387729062),(1087,3383679),(1089,106389051217824416216391709),(1093,779214004799283336),(1094,118761551610006),(1095,37783433305411993916342304),(1097,309521886043776919737614073881),(1098,1387144423317872665),(1099,31435797993673398306619428),(1101,3911115109377417396240),(1106,959351393092796563),(1108,119310501748832),(1109,132502292562056),(1111,1031421083302281352),(1115,959366236768223379),(1116,10478313637148908298252),(1117,139105067049173),(1118,9445804950007913513072),(1119,12953460894),(1121,10805756048),(1122,1450145),(1124,972865490711134353),(1125,9408979012006949847192),(1127,1335446),(1128,8560320698775009566884),(1129,106389051208817216625811481),(1130,12953264265),(1132,208915598639163),(1133,1711437685778587693),(1135,9445881522748867313884),(1136,16980025517),(1141,1139543212245663908),(1146,1040455223880597705),(1147,59544208851537449188081700),(1148,11476934800),(1151,16175145062),(1153,1139544861915799762),(1154,16980598988),(1156,16443154556),(1159,1148555360108077281),(1160,9445872513899673854140),(1162,76473265985273360310304932),(1166,141295700803680),(1167,3121493),(1170,1414200105942532138),(1172,169882936098924),(1175,1387141124581662756),(1182,1044961021926809733),(1183,1053968221517553861),(1185,1139531116543770772),(1190,1040457419816485028),(1191,1360025),(1194,3514649),(1196,9445818463005819084976),(1197,9003074084491283415204),(1198,1126034062630863011),(1199,1130533264211648676),(1200,479164099986054271972977220619580343582745),(1201,12544240887016878317597),(1202,881516070503235678486194061348),(1204,118761350283417),(1205,16980598910),(1206,13134568225872584286281),(1207,1360019),(1208,106389641527147773028802592),(1209,125907571703941),(1210,9003042556543501631629),(1211,15369470133),(1212,185270796533776),(1214,117110606307485),(1215,1711506405389639781),(1217,1153061708514549982),(1219,4612082381929344098333),(1224,1531291499445813333),(1229,107598567364772951415431204),(1230,1711437685778554909),(1233,127555161399462),(1235,137455329886421),(1237,1126034062765080739),(1238,1531274456747122707),(1240,1720444885033467998),(1241,1265562078732263492),(1242,169328750534692),(1243,1044945626281066641),(1244,132504641388689),(1246,102815948365981),(1248,1144045712361414830),(1250,7674638256168789745804),(1252,118757994471560),(1253,2089104),(1255,1581200),(1259,122060287451283),(1260,117112149811348),(1261,77380661380310575825158317),(1263,5192928284428276736202445264945333),(1267,122060287819929),(1268,4612235508165368258642),(1271,15384998937023700467765),(1272,1031417784297619619),(1273,8117414157133615882380),(1274,1715938532197285914),(1277,38388006895683750492110877),(1278,14021056788618216669269),(1280,9445872506202085826686),(1281,16980549732),(1282,108203214751036998446268454),(1284,38387305919409498815537198),(1285,1720444884228038715),(1290,1080995318115123374),(1291,139104127590618),(1293,292766415130632224),(1295,3578961116714783645721),(1296,2398342472750139310112),(1297,141304359002208),(1301,1153060605781188768),(1304,99516675203221),(1306,14093884494344469569567),(1315,108205022599515166275854434),(1316,1139541013557977306),(1318,9445872513900143747292),(1321,1531272257522401299),(1322,56494482003045594499138172182635757572),(1324,15054074455646171471931),(1325,139100771754132),(1326,2535603290470878943056946906439748),(1328,77380587633871627650687164),(1331,1711436583582261277),(1332,4612082381928404574237),(1336,37783433354953238614933529),(1339,262470492295717240674705457168),(1340,2535603289261842402443279603408941),(1347,126033652970117782038814745),(1348,134152969429165),(1349,210471872083772570854572105750),(1351,4612235519708696518688),(1353,279807093712985193746897698841),(1356,13023815695588877860917),(1357,139103590424757),(1358,117110136389781),(1359,1387164214527172653),(1362,1153027620096680081),(1363,29319919509904116838572061),(1365,230901804367904),(1366,348491517940598320471259966793280332890144),(1372,76775054668774155249500310),(1374,1098999269854716100),(1375,37783433305411993647718429),(1382,8707908163812835532964),(1383,12953329821),(1384,1031445275242692756),(1388,17114816716),(1389,14295810201),(1392,106390084249006641368277017),(1394,4686036006804967432228),(1395,1711437685778686053),(1396,73752592523266994701131924),(1403,1148555360108134625),(1404,9335115478367811158212),(1405,14647169687227289714692),(1406,14020912673431214293045),(1407,1581233),(1408,56498437082824245146621482977064296498),(1410,881516070650823149021779632196),(1413,139104396091610),(1414,15369281682),(1415,1441187618443493401),(1417,127554490237073),(1418,37782510914145868839157785),(1420,37783433377473435976507465),(1423,3568546646689797839792066805434070379427635204),(1424,1044945626281050265),(1426,14056991003448674394150),(1427,1144045712898310318),(1428,38388006967746293205270566),(1429,9445818460806795624557),(1430,13134590746619634556964),(1431,37783101313559911037378585),(1433,37783433282890696774557732),(1436,4612235505966143651869),(1440,1148547112965415122),(1442,1892502),(1444,9003002016999425630355),(1446,140750441906333),(1447,127555161342085),(1456,262473817026202119246169915396),(1457,140754468479133),(1458,4169428086948872208429),(1459,314470321470447076363901190160),(1460,1360031),(1463,1715941284600668219),(1464,1044941227429077125),(1465,13134590743870720876589),(1468,117108861280405),(1469,9003074083391570256068),(1472,1044931882184392850),(1475,138554573095021),(1480,1950091078002974756),(1483,14496768148),(1487,1711436586065731629),(1488,309519165997558260570410696731)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1453877 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22458f81950be9 0x4fc0248017101e 0x272c3f2811d060e 0x1fdc53887490e3e) (w 0x189430e83e10fd6 0x18442b885130cf2 0x63415f880d0186 0x127c40d83130226)) (q (w 0x1d5418d8261015e 0x89c3cd84c70772 0x11ac069881f02c2 0x35c02b804f102e) (w 0x1884523810a815f 0x272c289880f0c2e 0x17cc2f785f1060e 0xc6c26380af103a))) (q (q (w 0x89c3aa87b30f36 0x205c2358161103e 0x15c40d80d7009e 0x22ac0d385f4815f) (w 0x106441682bb0c66 0x11041af847b083e 0x5161eb89588187 0x72c4c1821f0186)) (q (w 0xb5c18789cb04fa 0xfbc069868b0d12 0x52e470830d0226 0x30c2e0884f04b5) (w 0x87c25a89cb061e 0x16842cb8b0b060e 0xc341f780d30296 0x212c26140c391c2)))) (q (q (q (w 0x20744ef826b093e 0x25ac470880b0186 0x58400083ef015e 0x205c23582bf101a) (w 0x2be06b8057009e 0x151c13e81390c1d 0x33c41640c38bb2 0x41c40985490522)) (q (w 0x42c40f88e1006e 0x272c40780c3103a 0x7b45a28b69060e 0xc4c0278817015e) (w 0xafc406830d01ae 0x3fc5b0404f80ae 0x46c0548b2d01fa 0x1c7c41f87a70b06))) (q (q (w 0x9043dc87b31016 0x15a450a851d0aaa 0xd5c35885bf0bc2 0x20641be86ad09b6) (w 0x77c15d8535101e 0xc1c00689730056 0x207405d81f90406 0xadc041807b08b2)) (q (w 0x20b426a84cd03c6 0x1941ea80431036 0x12bc4e5826d08f6 0x108c214824f1026) (w 0xafc406830d009e 0x44c1f780d300ae 0x1adc113404f81ae 0x299c14a40578d66))))) (q (q (q (q (w 0x1d5442986b5103e 0x672041c1610632 0x203c0ef833f035a 0xaf4405875f0d9a) (w 0xe447086eb060e 0x47400787531036 0x2d1418c87550e32 0x27bc4b883fb101a)) (q (w 0x1cc0cd80c1011a 0x84c070882708d6 0x20c12788170332 0x15c385879f103a) (w 0x1d5c3ad8719107e 0x3e0b083190eaa 0xa042fa819f0405 0x41454783dd1016))) (q (q (w 0x19444c381e50576 0x1aa44e5880f0216 0x20340b0881b060e 0x12e448e86b7057e) (w 0x3c35a881f0002 0x203a02bc0d7009e 0x7b418389cb0216 0x1ad440f86b700ae)) (q (w 0x15e06b804f001e 0x1bc440781570dc5 0x9ac13380531512 0xc6c08e80a9046a) (w 0x1d7438f87830f52 0x2e1c33c87f70fe2 0xe0c29a854f1032 0xadc05d800d0056)))) (q (q (q (w 0x1ac02183d5105a 0x204c25789cb08f6 0x11d402b84230852 0x1ad435b891d103e) (w 0x41f780d30972 0xafc40681610226 0x14e06b804f001e 0x55c125822504e5)) (q (w 0x1d2438f82c1023a 0x261c3f587f70c4a 0xa5402bca670ca2 0x1e6c18d84c700ee) (w 0x1b2411385e90eaa 0x93c0b08313103e 0x36a039c81708d6 0x3f418884a7063a))) (q (q (w 0x12c00b8307101e 0x2644441813f0892 0x1e7c08d811d07f6 0x1d2438c883f0e16) (w 0x1d4c3aa87570eb6 0x202c01b885b0636 0x1cc35988e1103a 0x14c127881708d6)) (q (w 0x400782bf101a 0x3e02780d702c2 0x23d200bc15f0631 0x1d4428404f8c5a) (w 0xfea029c177024a 0x108419980c100da 0x1b6316835f1026 0x18b403684330445)))))) (q (q (q (q (q (w 0x14c4048475121e 0x18a457b85dd1396 0x1b635b84af1306 0x10a420d82211025) (w 0x20644e5806d0846 0x3c257863f0c5a 0x205c0da885680db 0x1fc413c406d80da)) (q (w 0x1ce3d787a90eba 0xc643ab870b01b9 0x1fdc37280de80eb 0xc5c133805d0dd2) (w 0x174129851e80ef 0x1ec442987770eca 0x1dc3a987550eb2 0x25b403a815b02d2))) (q (q (w 0x1cc27a833d0672 0x2c202ec53709b6 0x1ca415881b9032a 0x2024405837905d6) (w 0xc5c0b0826b04ce 0x19e43fb875d0632 0xd5c060805d07e2 0xcf421984190836)) (q (w 0x2cb427a88130352 0x18b426d853712da 0x206425784b9053a 0x1cc31f863b170e) (w 0x176007806d103a 0x186c387891f02e1 0x204c199853d09ea 0x1cc02e881b009e)))) (q (q (q (w 0x18ec40c8b87103a 0x12bc007806d0c7e 0xc6442a867880bb 0x2e1c40b816d08d2) (w 0x18fc31d806d00ba 0x3c31d881f001e 0x202402989ca80bb 0x68a036c6b71306)) (q (w 0xe8444d40738c5a 0x19dc07f824b0ab2 0xb0408e8157062a 0x1b843ab87f10586) (w 0x1cf43a286db0e92 0x203c32888950526 0x11d4034806b060e 0x544406806d02c2))) (q (q (w 0x243c57b85dd00e6 0x1740078629095e 0x392036c05d0292 0x2074404806f0472) (w 0x1bc067807280df 0x3c40681270032 0x12bc036866f00ba 0x2a2a00cc05d0292)) (q (w 0x206412488130666 0x14c31b883d1012 0x3044c1880d103e 0x54457b85dd00d2) (w 0x18a448780730d6e 0x2a1c084406d895e 0x204c20e83330182 0xfbc069844106be))))) (q (q (q (q (w 0x20ba037c8170c5a 0x296203ac4b51616 0x3e401c82c30dde 0xa4c27d8457067a) (w 0x203c2b886851616 0xc1c13080750476 0x1d5c0fe83150182 0x1d244aa885d108e)) (q (w 0x1cf43a287430db6 0xf5c01f81650552 0x206c26d806f06c2 0x5b431683ef01a6) (w 0x272c03586371032 0x93c2f48275102e 0x207c02e880d00da 0xe600786290032))) (q (q (w 0xc5413085470c11 0x203c44a86db0eae 0x17643d683071616 0x205c13a816d0072) (w 0x1b42f4880d103e 0xe6007805d0032 0xf2201fca03103d 0x22543a1884716e6)) (q (w 0x206c2f0880f0ad2 0xc3418382bb103a 0x33c40f84471396 0xfc406862b00e6) (w 0x6dc52a406d895e 0x259458283df035e 0x1d0c42e884708f2 0xccc29e88950e8a)))) (q (q (q (w 0x2074409880f0852 0x12bc036804f060e 0xfc02e880d0072 0x20340eb8019001e) (w 0x2424406401980ba 0x17631f88188073 0x10a419989b301b5 0x11d40fc88130062)) (q (w 0x202441689b902c2 0x14c06080cf0576 0x12bc48780731306 0x1adc186805d0072) (w 0xafc31489cb051e 0x18940d2406d884a 0x1fac3a483f50202 0x194433a87f10f06))) (q (q (w 0xc6c4d684c700ae 0x1fd43ae87830f3e 0x223c33a87f70fe2 0x17a4183880f0ca2) (w 0x205c234816d049e 0x1ac15f803900da 0x15e00780191396 0xf22036c58d0f55)) (q (w 0x10fc2b480cf0576 0x145429b85e100e6 0x1be2df881d0c56 0x1bc40d804f02b1) (w 0x194438787f30eee 0x18a43588307101e 0x207415f803900ba 0x109418689cb00ae))))))) (q (q (q (q (q (q (w 0x13e257800f0032 0xf140ad85c712f1 0xce4547843f0bfe 0x222c27a880b046a) (w 0x206c15d84db0a6e 0x79c021841b08f6 0x204c3d487770866 0x1c3c08a87f10fe6)) (q (w 0x13c183880f0ca2 0x44e584af00d6 0x19bc5c3805d0c5a 0x207431f82bf0072) (w 0x64007842500ae 0xaec0cf404f8972 0x10c0fc820303da 0x204c40581c91396))) (q (q (w 0x25c4130826b093e 0x1d743cf831b15c2 0x11a433c87f70fea 0x13c127881702da) (w 0x18fc02b8b87103a 0xafc01c866f084a 0x2084007862d0032 0x6dc57d400f8002)) (q (w 0x13e0d9835a8033 0x224c419861f0545 0x197443040578eaa 0x6a447b840a80df) (w 0x1d7418c40739032 0x19dc40b87f702da 0x13640398459091a 0x1d600788150c6a)))) (q (q (q (w 0x1de40d81ed12dd 0xe3424b807309b6 0x163403a86670cca 0x194441681d11032) (w 0x2d440782b713b2 0x3c40a82cb0c82 0x21641af887680e7 0xf8c21684af03d6)) (q (w 0x20d4357885080eb 0x20e4e5854d0306 0x2363fb87470485 0x20742c380af8ce6) (w 0xc1c40786510106 0x202c40f8073101a 0x19440574083902e 0x24742c38307101e))) (q (q (w 0x1cc40686950106 0x1752041c80b103e 0x15e2c3826b00ae 0x139c0058b7901cd) (w 0x24f431e83e310d6 0x203402b881d0a9a 0x3c40a881f00e6 0x2b4425a893e815f)) (q (w 0x139c0058b790782 0x216431a87bd06be 0x24f431e83e30166 0x20c02b881d0a9a) (w 0x1cc406800f102a 0x1fda041c80b103e 0x2b446c81a91722 0x2bc40e880f0a9a))))) (q (q (q (q (w 0x121440b838d00ae 0x203422c848d092e 0x205431e881f00e6 0x1fc44394057801e) (w 0x90c0e086db0a22 0x203c49f840b16f2 0x192433486670cca 0x15c041862f0c62)) (q (w 0x203400788150c7a 0x15e405881f00e6 0x203c3288929125d 0x20340d9858d060e) (w 0x2064405881f00e6 0x197403a405780ae 0x5b41358a2080e7 0x3c40a80a1101a))) (q (q (w 0x1cc183880f102e 0x205424c806f103a 0x12ac029406f801e 0x272c585859700ce) (w 0xcdc02840538d6a 0x14f427e85f90722 0x10e418684b280a3 0x1f2c2e980511026)) (q (w 0xc540ad81690db2 0x8cc118820b040e 0x14c40e826b165a 0x1ccc42387770eae) (w 0x203c49787430db6 0x1ad441c83070ae2 0x126432e81130d2a 0x1460d9800f102a)))) (q (q (q (w 0x47c1ad80bd1025 0x180c3a8881b0242 0x7643d684b50bb2 0x18e435986891616) (w 0x272c18a865d0932 0x211c3ab85d5103a 0x203c49787430db6 0x205c0b681b3060e)) (q (w 0x2034037881900a2 0x14600788150142 0x15c42c1827511bd 0x1264037881900a2) (w 0x205440580570c72 0x21c440a4051801e 0x9244c1869280a7 0x10ac4b04057895e))) (q (q (w 0x18e4530891080df 0xe1a3800280e7 0xefc21588631559 0x20e18382f680eb) (w 0x45c1af40a1849a 0x14e40a805300ae 0x5e05080171019 0x11bc40a81610626)) (q (w 0x3c40e8053102e 0x62a029c809103e 0x106c26880d1010a 0x205c21684af099a) (w 0x214c33c845908de 0x9ac2c3831f0eaa 0x202c18980d300a6 0x20541f1880902c2)))))) (q (q (q (q (q (w 0xada029c81f001e 0x23446c4057953a 0x24742378016811b 0x3c40a86950626) (w 0x14c40f880902c2 0x28457e880c802f 0xc7c3aa883310a6 0x207c00b826b0b0e)) (q (w 0x20240b0880b0626 0x25ba00bc00f102a 0xadc416805383ea 0x175c2768609153a) (w 0x16640e188450d0e 0x18e41f186950c6a 0x272c147806700e6 0x197403988430cba))) (q (q (w 0x4f450a84468143 0x18e432e84af1072 0x28543d640ad861a 0x18d446f80bf01d2) (w 0x2be31c83e30cba 0x240c07f81f71035 0x1164422880302ae 0x4ec40c8583015e)) (q (w 0xf8c0b0806f1026 0x9ac00788150c72 0x1d5c38587550e32 0x1d6c3cf87590eee) (w 0x203c404881d0baa 0x3c40a824d05ae 0x14ec0a740af861a 0x204c3f380751032)))) (q (q (q (w 0x1d643bb80af085e 0x34c05688170baa 0xf8c40481610626 0x28440e826b0cba) (w 0x1440078815002e 0xc3db40ad9016 0xe1f1806f1026 0x10bc409853b00e9)) (q (w 0x1e7c42c881b0006 0x20640d4870b0eee 0x194c3ab87590eb6 0x232c40b85d50322) (w 0x207413580ad101a 0x58440580d30142 0x3c40a83e31012 0x1d602880170cba))) (q (q (w 0xa44409837310ed 0xaac0f2806f0d52 0xf8c55e840708c6 0x1be186824d103a) (w 0x20640e884e700ad 0x1bc21788130fce 0xc4c12686830c6a 0x18e432e83e31016)) (q (w 0x1ad440b800f102a 0x131202bc6b3103a 0x10bc06e881306be 0x6a442c80030846) (w 0x20340c886531032 0x1c2c3bb879f00ae 0x9ac3ab87590eb6 0x1acc40b881d0baa))))) (q (q (q (q (w 0x5c32e80750d6a 0x202c007881507c6 0xe028880902c2 0x2cba00bc43906a5) (w 0x76c46840518afe 0x26f402d40578a9e 0x1ce4488405b891a 0x1c2c555406f8c72)) (q (w 0x3041b1803101b2 0x2c0f288cf16d2 0x202405b80a502c2 0x19040e482eb056e) (w 0x1d60078815049a 0xe32050ca1f102d 0x276c35784ab07a2 0x272c0c183d910a2))) (q (q (w 0x203c050848d0506 0x3c40a8809060e 0x2b60018075101a 0x584057ca1b0529) (w 0xc03a880d015a 0x1d4057880c815b 0x2e8433940b38006 0x1d5c3f882c3062e)) (q (w 0x23439e86db0e92 0x203c14986510486 0x202440b805b80b6 0x5540b0815b02da) (w 0x2034056881d0166 0x2054001881f00ea 0x5c4a1408d801e 0x156c0028091080e)))) (q (q (q (w 0xe341f284ab0ea2 0x82441c85af0b3e 0x1a5430586390916 0x28432e806f05b6) (w 0x1bc40682db101e 0xc046865d11c2 0x15200bc00f102a 0x6a43398b8700ae)) (q (w 0x207c15182a90c3e 0x203c3aa883310a6 0x3c40a8a1b161e 0x1adc0018075101a) (w 0x16c4044055802e 0x1540aa816102b6 0x205434a84b9123a 0x5c03a880d001e))) (q (q (w 0x2ba02ac81f0006 0x15440b805782da 0x1560018075101a 0xa02dc4b50ea1) (w 0x1b2a001c05511c2 0x15c406406f832e 0x15435a88170006 0x140c31a4003802e)) (q (w 0x7c40f98088802f 0x4ac04a82bd1396 0x2c06788a480ab 0x47c0e781bf00af) (w 0x2d432082b5056e 0x229409182b480eb 0x19041f3840b019e 0x2b640d0408d816a)))))))) (q (q (q (q (q (q (q (w 0x24401680568123 0x10244be8123092e 0x1e1a02bc641016a 0xe34332863509da) (w 0xff402b40918c82 0x190404882b7011a 0x276424b8485016a 0x14bc31a4057816a)) (q (w 0x152046c40b1682 0xd4c1c383a500ea 0xad416a8057004e 0x2d432082b7005a) (w 0x27642178406804f 0x2d43208057004e 0x3c41f3808c804f 0x15c01381c70a06))) (q (q (w 0x9e05a8641056e 0x15c01389d90815 0x1a6a013c0b50c82 0x1a72016c2c104a2) (w 0x27f202ac2c3027e 0x27ea02bc83f10a6 0x13b40a1407582c6 0x3f43f4408d8c66)) (q (w 0x195c161892501f6 0x64c45d80728123 0x31c20e40738c72 0x74c5b8409587d6) (w 0x10c4065818e8143 0x138c4ad40ad808a 0x2ce57f832a815f 0x1b7205ac46b11a5)))) (q (q (q (w 0x1acc46f40338066 0x183c5938144817b 0x30e1eb80670aa2 0x2722063c64f0489) (w 0x643b740d1886e 0x11410880d08033 0x34e12f85e681a3 0xd7a06bc651173d)) (q (w 0x14542a940d98a2a 0x37e274881a81bb 0x206a070c515109d 0x14cc40d40e58a62) (w 0x3a62a4881a81cf 0x206a078c5431035 0x253440d410189d6 0x41e4d5881a820b))) (q (q (w 0x206a084c7c31035 0x7bc40d410b8696 0x45643d881a8227 0x8ba08bc9031035) (w 0x2fc40d411b8a2a 0x47e28a819e817f 0xe8a057c0af1035 0x145406141218a2a)) (q (w 0x34e28a80d28187 0x25a406584351571 0x49614589c48247 0x2b605680d915b5) (w 0x42a093c0210121 0x42e0bd814f07ce 0x273a095c47514f1 0x2ea09dc17b1372))))) (q (q (q (q (w 0x2415882b30c82 0x1544590413d800e 0x3e44fa88d8827f 0x1944099812908b2) (w 0x73411f41298526 0x51630282648287 0x204200cc0190709 0x205a0a4c6b3042e)) (q (w 0x1afc40b414b8872 0x56635c881682a3 0x205a0adc48b102d 0x123c40b415f8d82) (w 0x596257881682c3 0x205a0b4c3d5102d 0x10b440b416d87b2 0x5de0be881682e3))) (q (q (w 0x205a0bec189102d 0x134c40b418389ae 0x62e26788168313 0x12da0c6c4d5102d) (w 0x12e41ed418f8972 0x64e25c84408323 0x20820cac4b90d85 0x1af40a441978c8a)) (q (w 0x4960c281248293 0x95a038c06500e1 0x195c02a41858b06 0xb632b802c80ab) (w 0x7e20b0c1610d1d 0x2da44e788bf0086 0x18d20ccc1bf03ca 0x4ba0cfc45308aa)))) (q (q (q (w 0x2b3c13b41118222 0xe1c1d88110825f 0x16411e82190b6a 0x26f413282ff139e) (w 0x6863308a168223 0x2be20d1ca170a21 0x23c15e41a5942e 0x24fc318840b0016)) (q (w 0x211431b865f0cc2 0x74c0e081f50cbe 0x23c5248510811f 0x198449f862f0c6e) (w 0x24fc31781a50cbe 0x273a047c65f0cc2 0xb8c1594125824a 0x203454d8810834b))) (q (q (w 0x20420d6c96b0002 0x63a0dac96b0002 0x4940c9841905fe 0x1974330863102a2) (w 0x2a6405a41b981b2 0xa741df846b01aa 0x15dc37f41bb8852 0x18841ef883b0416)) (q (w 0x294c1fb81b10356 0xa4c419883f054e 0x49440384290bb6 0x171440980110c92) (w 0x1a3c173880b102a 0xcb41d283ab0372 0x257c057838f12ea 0x285c482881d0a22)))))) (q (q (q (q (q (w 0x18bc31b88eb036a 0x203c047896b0cc2 0x582057c1ad0cc6 0x744057416182a2) (w 0x20240c089f2835b 0x49440381bb139e 0x1a3c0a4881d1026 0xebc1d58343074a)) (q (w 0x5844b5862f15f2 0x74c0e0800b0342 0x2034057808f102a 0x7040058053035a) (w 0x452029c0af03a6 0xd0c5bd411582f6 0x12c19a8032824b 0x81c10581311076))) (q (q (w 0xb0401080fb01fe 0x1cf43a187490586 0x20244098293054e 0x203c40a880b101a) (w 0x704005808b024a 0x1924317863703a6 0x25ac330865f0cc6 0x23c0d080af0352)) (q (w 0x14c17382e9071e 0x860da81ad120a 0x7e2019c0bf134d 0x19943dd404b80f2) (w 0x23e228818e80a7 0x1a2057c0211499 0x23e205fc17702fa 0x1ee123823f00f6)))) (q (q (q (w 0x49607e80ff1075 0x2ca0b0c749024d 0x30a0bbc9cf02fa 0x56c34440c3851e) (w 0x40c03441a18c72 0x26e062809b01da 0xd4a062c63b0349 0x294231840b0296)) (q (w 0x1632080050012 0x9f43ea8b0d0521 0x42c5b483e704b2 0x5ec0a7811501e2) (w 0x18441da805e81db 0x3241b141038112 0x4f40f288cf01c6 0x32616f83f90392))) (q (q (w 0x5da071c15f02ed 0x23540fc410b82a2 0x207c5c38762822b 0x15a0a5c80d101e) (w 0x27c40a414f88ea 0xea41d38914813f 0xac01184ad0322 0x2c24f83c08047)) (q (w 0xefc2e28023097e 0x36435e881d01ba 0x1ff434b40239026 0x207c0a789e90323) (w 0x27c32b846b0046 0x1c940cb88211012 0x80c0f282bb0e2e 0xc94020880f03f2))))) (q (q (q (q (w 0x273c18082fb064e 0x108c2c480d90a5a 0x452011c4370422 0x23244e741a5864e) (w 0x6940f481790196 0xc8408a40238046 0x45601182110166 0x22a407a41a58576)) (q (w 0xb9c40f41ad808a 0x6cc3f8880b133a 0xa4c4b188970f06 0x203429684db0666) (w 0x1c5c40788091032 0x208404f88131462 0x273c17d85350a9a 0x1624146813f0406))) (q (q (w 0x79401180b30602 0x235407780f5022a 0x204a011c211034a 0x1dcc1ca413f886e) (w 0x1ff4400846b107e 0x282c2e2853b1012 0x208404f881d0e2e 0x273c296880f032e)) (q (w 0x77c180858905f6 0x3bc211811503ca 0x235407a813f0046 0x29da011c1a50422) (w 0xfec07d85cb0b9e 0x21fc42e82c30d46 0x110c39e87450e92 0x48c24f82a70cae)))) (q (q (q (w 0xa4c235882100d6 0x24c1e082ff0022 0x20344048301139e 0x205451884f30016) (w 0x3bc211852d0052 0x233c407817901ea 0x32c17d82fd11aa 0x16241b080d9015a)) (q (w 0x204a011c0230352 0x2d92011c02301a2 0x192c59940938526 0x9601284ac813f) (w 0x26a068c16d01b9 0x3be4a783eb03d2 0x43a011c0231021 0x534228808f060e))) (q (q (w 0xfac04d80990782 0x26e5cb852d0196 0x80c1c18507002d 0x6bc37a40178a9e) (w 0x20fc3d382a70152 0x3d208ac7470e3e 0x279a091c041030e 0x6b409fc15301b2)) (q (w 0x5ec09188c300d2 0x32c296894f03d2 0x5ec09f80688247 0x114020894f03d2) (w 0x452020c0cb01ea 0x1ee43d982930126 0xc1c235851f101e 0x2074022c4db0022))))))) (q (q (q (q (q (q (w 0x203440a88211012 0x96c4b980011032 0x48c011835701b2 0x1ac0ef814702aa) (w 0x2b406588c302fe 0x2ac006894f02f6 0x3ac01482030a6a 0x3d602088c5172e)) (q (w 0x2024409834d154d 0x25a41be83dd06de 0x48c011849f01ea 0x32c461808502fe) (w 0x1045cb80eb0056 0x207402288188057 0xdbc40688211012 0x36412d89730002))) (q (q (w 0xac4f3811f06ae 0x2ac01482030a6a 0x5540918023001a 0x3ac0ef8147118a) (w 0x230c0bf806b172e 0x253c0bd80410196 0x1bd4054881c8057 0x6cc0d781b704b6)) (q (w 0x20fc3d382a70352 0x1ee43d987470e3e 0x4406c83570a3e 0x22f2022c4db0526) (w 0x206402285350a6e 0x1abc235880f002e 0x202418386ad0d52 0x36440688151042)))) (q (q (q (w 0x55409180230002 0x1ac0ef8147118a 0x2b4461808502fe 0x3cc1f5894f02f6) (w 0x275c0208b9701d6 0xac06588cf0016 0x5c04a800a802f 0x5e06588cf0056)) (q (w 0x146c2ab83a10031 0x136c199896d0366 0x80c29a854d1032 0x3fc07e881d04fa) (w 0x4740cd89710352 0x1c7c423879d136a 0x1e143c187b10e8e 0x203c1fa877f0f12))) (q (q (w 0xc1c187816708d6 0x203441088090022 0x29c000836f1026 0x7a40bd803d0f4a) (w 0xfac4a7800b03be 0x32c467862d07ba 0x10dc21181230046 0x8a4037402b802e)) (q (w 0x4740cd80fd0582 0x1d1c3a7871f136a 0x258c4c8829308d6 0x10640a846b101a) (w 0x1e9401c8651157d 0x20fc3d18041053a 0x20240b388830f36 0xc1c4e5880f0e2e))))) (q (q (q (q (w 0x440988151042 0x48c01180cb119e 0x5c21884370846 0x108401e800d093e) (w 0x233c00580cb0056 0x54020400d8196 0x1c7c41f89b5023a 0x220c3d1879b0e8e)) (q (w 0xc1c0b3846b101e 0x20544108809101a 0x26c04e80011026 0x344b780ef03d2) (w 0x8c0658421093e 0x10c421b84230246 0x10dc07b802b002e 0x342006c0cb002e))) (q (q (w 0x1d1c54f401582d2 0x1f2c2e8869a802f 0x4dc103820b0db2 0x255416182c101b6) (w 0x1d1432b874910fe 0xa9c03588210e7a 0x6a402383010182 0xa4c21482bd0062)) (q (w 0x204c10081fb169e 0xbec09d828d101e 0x201c40a800f1022 0x4440e88ff02f6) (w 0x105c0c64023901a 0xaf44e781130272 0x25bc5a783230016 0x5ec146815f01c6)))) (q (q (q (w 0xc410402b91fe 0xaa001c001057e 0xcc41b5402b82e2 0x81c10584e11412) (w 0x21fc3b489250d46 0x195c39e87450e92 0x4241ab85bf054e 0x2c21588190226)) (q (w 0x6a44b7802b161a 0x11c180806b1042 0x7ec5a782930062 0xa3440788130402) (w 0xc40882fb0276 0x201c40680110046 0x207447f817b001a 0x23fc0bd81351016))) (q (q (w 0xa0c4d14023903a 0x5ec40e88ff0046 0x9fc0bd89a28047 0x2e1c597818c8057) (w 0x20241738325103e 0xf62f48285048e 0x16d40ca83b10315 0x19fc0cf84568083)) (q (w 0x1043f7867b0d02 0x104401e823700fe 0x178c0738415082e 0x1f403c8081034e) (w 0x222c0de81010e26 0xaf4180896f0016 0x5ec40380670ae6 0x3a440980f104fe)))))) (q (q (q (q (q (w 0xae4e785e90056 0xa4c0d988490309 0x1fc44bf403d902a 0x2c140d48783018a) (w 0xccc29e85831336 0x25bc17181408083 0x1fc4573881f0072 0x208440680410f52)) (q (w 0x203c0bd803d0602 0x8c015880b05f6 0x3440388150852 0x273c5868b128073) (w 0xf60bd80f100ee 0x15ba020c5e90295 0x1d44098865f01be 0x3e42df849f0892))) (q (q (w 0x1a6c34e82050416 0xb04161802d00aa 0x11632b874910fe 0x1cf2033c9b51019) (w 0xa4c0208067008a 0x273c035880d0022 0xbec40783011042 0x202c0bd80cd008b)) (q (w 0x206401c80230056 0x19e0d4800d007a 0x206440681b30089 0x116015880b007a) (w 0x69c083856d043d 0x29400583e30202 0x87432082fd016e 0x206401c8067008a)))) (q (q (q (w 0xac17d817b007a 0x45a022c00d0046 0xa413d40678c72 0x178c07381010016) (w 0x273c208830105fa 0xeb43ca8403057a 0xf8c03388450b72 0x16dc01c863912de)) (q (w 0x204c01e80451032 0x5ec006802b0bee 0xca014c0230bd2 0x14f4549815b02e2) (w 0x202c07688190b06 0x208447080370cba 0x3c40a86410002 0x632015c8071022))) (q (q (w 0x5940b881070d4a 0x294028800b07c6 0x87440c807d0102 0x7242b9810503f2) (w 0x1904015881f05ee 0x5ec18380271012 0x93400088211396 0x201c408800f102a)) (q (w 0x204c07489b68057 0x20844e5817b0056 0x2802015c8110002 0xd0409686a70b72) (w 0x21145748b4901ca 0x20b41558097022e 0x204400080e90522 0x5940c440338c82))))) (q (q (q (q (w 0x14f45498a2302b6 0x20642c180331026 0x202c17b865d01da 0x9843ea88c5010e) (w 0xc3418389cb0056 0x9c380824d16d2 0xc4108815101a 0xa44088001001e)) (q (w 0x201c0bd80230bd2 0x1e540024023801a 0x288c0ad80970342 0xa44549882d0556) (w 0xd8440c80dd0b06 0x14ec2f4830d0c82 0x197440582bd0046 0x2054013824d05ee))) (q (q (w 0xc4068307001e 0x4410800d100e 0xf8c4ae40059022 0x1974002830b153a) (w 0x2da418387d505ee 0x4410802704c2 0xc4068641049a 0x201c408800f102a)) (q (w 0x2a7410e4005801a 0xae0f281f10053 0x2da4002827d1039 0xc40a880d0056) (w 0x344038811001e 0x20b4062400595fe 0x13b4422808c8067 0x10bc1f1805b0c6a)))) (q (q (q (w 0x19040528a9d021a 0x19741838b69004e 0xdc06682b6806f 0x2da418387d505ee) (w 0x19040158027049a 0xc4108815101a 0x2bfc4088001001e 0x3440380051026)) (q (w 0x10c06681f8800b 0xc340028b6900d2 0xc40680011042 0xae00688071022) (w 0xe2c08782bb116d 0x197452d863501c2 0x20c1f380270c82 0x8c0e8882d0556))) (q (q (w 0x9340008821004e 0x3c40a8003101a 0x72400688071022 0x79454e82b7061e) (w 0x205432080011042 0x2044001880d001e 0x203201bc00d100e 0x344038003019a)) (q (w 0x2f201cc0371022 0x13b406e88451616 0x197402d863509ce 0x1eb41c6403d87c6) (w 0x9042d586050c02 0xf42022c12109da 0x1c4c1c686ab0d4a 0x37402286350b82))))))))) (q (q (q (q (q (q (q (w 0x1160fc807903f6 0x139c2f285c10719 0xf417b804500a6 0x29454e810d07c6) (w 0x1a401c81fb043a 0xdc1838b690056 0x1904013824d061a 0xc4108815101a)) (q (w 0x201c4088001001e 0x60028023001a 0x2a9412386050221 0x31416f80c90b26) (w 0x1b440a40038012 0x93440c80dd02be 0x207c4bb813d154a 0x4aa007c813018a))) (q (q (w 0x1c344ce40278852 0x101431a402b82c6 0xac0b8403789da 0xec41d684030846) (w 0xdc069860d0b76 0x9c40a836f0c82 0x192c29a881901ba 0x202c409881f1042)) (q (w 0xdc1f180ba8057 0x27c431f821f056e 0xc9417088090056 0x204001880b001e) (w 0xbf4060807d00f2 0x66417d82bd008e 0x3140fd8301100e 0x1c00481f90062)))) (q (q (q (w 0x40028023001a 0x744b780ba8007 0x204a003c0290162 0x202401389cf0086) (w 0xadc206880b00ba 0xa440a800707f2 0x14d440f864b0006 0x201c0fd80c503f2)) (q (w 0xc044108005001a 0xb8c08540038002 0x14d41bb4007903e 0xa004c4f71026) (w 0x2b9440e4003819a 0x3e0ac815f1042 0x6cc26d804f0011 0x5c3d74009901a))) (q (q (w 0x163417d880f0012 0x282c4104009901a 0x7643f80178602 0x20742c388370fd6) (w 0x2c3440781fb0a9a 0x34a013c96f05f6 0x5b430786110ac2 0x2dbc06b402b8a9a)) (q (w 0xae0af802a8063 0x2600480271031 0x25bc39882150015 0xb434d855d00c6) (w 0x1d2443f80550582 0x192c00888d90fd6 0x9e40782931042 0x273c2b9806b08b2))))) (q (q (q (q (w 0xde17d83011016 0x202c2b9806b004d 0x2e040de8144804f 0x65409980a316f2) (w 0xb94097818100b2 0x19bc013846f1012 0x50c5c340279016 0xb0433982050ae2)) (q (w 0x20143fe874f10a6 0xc940af881d002e 0x192c17d880f0cde 0x5201cc3011042) (w 0x5609c8081115e 0x5401ec1710305 0xdc013817d0072 0xc0417d880f0526))) (q (q (w 0x8c004880b139e 0xc4068001000a 0x56c040803c8013 0x9e0b6803c802b) (w 0x206401085050341 0x804013881d0126 0xb9c405801503f2 0x42c0be815102b6)) (q (w 0x9e17d880f139e 0x207406a867d002d 0xbec40783011042 0x58439e4037901a) (w 0x6cc29c82a70036 0x184201ec29309b6 0x1162a685a10272 0xb9c405803d1032)))) (q (q (q (w 0x2d8c03988131012 0x9c01b81491372 0xbec0358821101e 0x207c40689cf0602) (w 0x1160a48044804f 0x344038009004d 0xc00080050046 0x15e42c580188013)) (q (w 0x297444b83df07c2 0x217c19985e90b9a 0x14d440c80dd09b6 0x225a00cc6511026) (w 0xb9440440278366 0x11a423a80e3008f 0x202c3eb881f0032 0x37426d8333004e))) (q (q (w 0x14640985351032 0x102029c53902dd 0x153c40e81f90352 0x273c1bb89b90086) (w 0x15c4142404185f6 0x53c0e686731012 0x202c3fe881910a6 0x20740188a0b1632)) (q (w 0x16e40f88210cae 0xac0fd81a91629 0x116400c405d8a9a 0x225c0d481fb00a2) (w 0x206426d85390666 0x204c214805b00ba 0xc044e7881f0082 0x203417d880f0526)))))) (q (q (q (q (q (w 0x16a40d4807a8083 0x202c44b8a2b05ce 0x136c29c8333004e 0x5244dc88191026) (w 0x203c14989cf008a 0x25b41ac404585f6 0xa940ff8b01035e 0x1e9c39a87730026)) (q (w 0x1ff44008747107e 0x109c06a8a0b100a 0x24c40582e70216 0xa4c00884db0a6e) (w 0x20744108657101a 0x146173836c8027 0x129202dc0d50231 0x1b440b9879100c2))) (q (q (w 0x1cdc28d83df07c2 0x18841fa405d8f6a 0x127c0c4805d08b2 0x1d2c3c187fd0d46) (w 0xba440481270e9a 0x6ac02d810b02a2 0x204028880b0362 0x6a40fc807d00f2)) (q (w 0xa4c4e7806b0022 0x206441085c50cae 0xc0417d880f0026 0x11440e853b0852) (w 0x205400688070082 0x4001880d0012 0x1b5202ec023000a 0x49c0268335006a)))) (q (q (q (w 0x1d1417487491012 0x16c153810b0e7a 0x207440682931042 0x7340258050806b) (w 0x1ac02e80348097 0x4c40c804b1016 0xc0417d880f008a 0x20344e788070082)) (q (w 0x8c0018009102a 0x12e0028001001a 0x12c409854f06ed 0x10402280131032) (w 0x205418082fb101e 0x201c001880d0012 0x40028023001a 0x81c10581308007))) (q (q (w 0xe1c1c480ff01f6 0x202402f82c3124a 0x1cf417480890e92 0xa9c085817d02d2) (w 0x6a40e6880b00b6 0x207403580430a4e 0x25cc41086570526 0x203400988190a9e)) (q (w 0x11340c74009939e 0x3640c9841d083e 0xfa419681a28083 0x1364310863507ee) (w 0x1d343c187b50a36 0x6a40d881ab0122 0xb9c404880b006a 0x1ac020810b05d2))))) (q (q (q (q (w 0x14ec17f82bb139e 0x8400488130852 0x77c0098819007e 0x19bc40383ef0022) (w 0x20842e2880d0526 0x263e88301103a 0x273c03d80850455 0xb9c2d48a2b0602)) (q (w 0xe9c4e0801e8027 0x2bc2d0811b0b3a 0xf440c803f0a9a 0x273c03580c31026) (w 0x203c5b188090cde 0xc04410814905f6 0x240a480131016 0xfbc40681e9100e))) (q (q (w 0x645958a5c8013 0x204c19985390526 0x11c40540139032 0x4c01384750033) (w 0x136c21485390666 0x203c40c88130526 0xbec01580c302da 0x208432580e3139e)) (q (w 0x27a402b81908027 0xaec4e780c301b2 0x109c41084690c96 0x207c403880d0026) (w 0x36434b40138012 0x15c0d487fd04b6 0xbec4078b1513d2 0x109c23482ff0576)))) (q (q (q (w 0x2084325801302be 0x2440f8807101a 0x3542fe40138602 0x2074410881f101a) (w 0xc401c880a803f 0x5dc17d880f0526 0x14ec2b18812806b 0x188440c81a90a36)) (q (w 0x2ce4594809f0f66 0x17140088475029e 0xc416740398c96 0xe440482e51016) (w 0x20640e685628063 0x202417c84751652 0x6a42b14039903e 0x161c04987631032))) (q (q (w 0x203c01c82e51016 0xc4214881305f6 0xc04410801f006a 0x2440f8013103a) (w 0x2640681df100e 0x2072009cb2515cd 0x734132401d803a 0x19cc06b85711016)) (q (w 0x2064325801d0fd6 0x7e410881d0026 0x33c018c1711119 0x146c26c87270016) (w 0x1a6201ac36101b2 0x1d3c3ff8055094a 0x14ec01a87b90f6a 0x206432585c5102a))))))) (q (q (q (q (q (q (w 0x1e3c410881d0026 0x153c56640358e3a 0x202c0e680351026 0x15d423b84650ae2) (w 0x205433980d7133a 0x207400988190c96 0x743f540359042 0xa4c00f8809006a)) (q (w 0xbec4068011101e 0x13fc2808202803b 0x1a2450b83e50c6a 0x24c00a88190042) (w 0x2fc16889cf101e 0x7a4085815102b6 0x201c40580370c72 0x207c40e8815101a))) (q (q (w 0x77c0f28009003a 0xb9c01b810a802b 0x201c00e881f002a 0xc00481e503be) (w 0x3401180050002 0x760a48072802b 0x1fac3ec887f0d2d 0xa4c4ce846f01b2)) (q (w 0x273c40788090186 0x4417d8b4d0576 0x2084071864b09b6 0x36c1b284c6803f) (w 0x1b943cf80c1140a 0x1fdc3fa84210f62 0x26741b7849f0fd6 0x44237816313f6)))) (q (q (q (w 0x46409842b01b2 0xbec02c8129101d 0x20240ba8b79139e 0x204c029880b0022) (w 0x77201ac4db102a 0x10c1eb8025050e 0x5d417f89cf04b6 0xca41eb8070804b)) (q (w 0x1c7c45c8049139e 0x20240b1899d0fee 0x207c00f8035004a 0x7a40ef80e3003a) (w 0x2064410881503ca 0xc94061401d901a 0xaec018401f939e 0x440298018804b))) (q (q (w 0x7c40980d9004a 0x136c410881503be 0xe6c09282c28023 0x13c00d80270af6) (w 0x1d2414984db0a72 0x26d43a188470e7a 0x7c40940198366 0x26d439e819d0032)) (q (w 0x202c40781b30cae 0xba417382d11012 0x206400e8011103e 0x46410880d03be) (w 0x10c1eb842f0705 0x2440a8347139e 0x125405740198a9a 0x26200dc1490042))))) (q (q (q (q (w 0x127c047807502ba 0xf9c00d881f0842 0xac050842b0016 0x79417f82bb139e) (w 0x364409854d102a 0x201c00480110032 0x400180151042 0xc040068023000a)) (q (w 0x58c01740098002 0x1c7c213840d1012 0x463f887830fee 0x200ac3010001) (w 0x2d9c28d401985f6 0x18943108393005a 0x12f44f48865016a 0xec5b880110a6a))) (q (q (w 0x1d24213865700d6 0x1e0c3f5887f0f62 0x1f1c3fa879f0fe2 0x3641e0401188d2) (w 0x26c440e849f04b6 0x21fc008800b002e 0x205423487c70fd6 0x2e4e780650052)) (q (w 0x1b7c44d833b0da1 0x13ec25085cf0b96 0x1ea451a89b10d36 0x1fac3f8887f033a) (w 0x22c46d84db0b1a 0x744416880b1032 0x201c00581a90392 0xc0f281df001a)))) (q (q (q (w 0x273c0358023032e 0x203c32b80090002 0x2e00a88210032 0x5aa008c6bd0235) (w 0xd5c008881d0a6e 0x106c1e0819306ea 0x65c4108799093e 0x205421380cf07d6)) (q (w 0x93440a846b100e 0xcc0b1881903ea 0x9a454d80c505c6 0x203c32b800b103e) (w 0x8c00688070032 0x7a40ef8001000a 0x2084004829d0006 0x96c409400b802a))) (q (q (w 0x4c2c6881d12da 0x226c1dd80b88023 0x1884197802d0db2 0x2ce453480c70c4a) (w 0x20642b188130852 0x1c7c3d481570022 0x1fc43f9874910fe 0x11d453387eb0fee)) (q (w 0xb7c170880b1012 0x192c0148815032e 0x273c032806b1042 0x2072008c0c5103e) (w 0x25dc07188190026 0x207c00c880f0022 0x8c0068807018a 0x208400481e503be)))))) (q (q (w 0x4001800b002a 0xb840b68102801b 0x2b94059881d139e 0x73c40c8007001e) (w 0x7240f981f503a2 0x2c05f800d0352 0x7a400480151042 0x8c00280010006)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h20 h30 h58 h60 h64 h89 h91 h92 h95 h107 h123 h124
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u84 := (R (R (R Z3996 u20 20) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s1453877 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3884,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R u84 Z1021 84) u92 92),Z2161,Z2886⟩,⟨(R u71 Z367 71),(R u84 Z1220 84),Z2359,Z3198⟩,⟨(R Z621 u5 5),(R u95 (R u91 Z1586 91) 95),Z2574,Z3390⟩,⟨Z798,Z1869,Z2765,Z3708⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4166 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1075 u69 69),(R (R u107 Z2222 107) u123 123),(R u57 Z2926 57)⟩,⟨Z472,(R (R Z1310 u30 30) u58 58),Z2385,(R (R Z3236 u31 31) u64 64)⟩,⟨Z686,(R u95 Z1634 95),Z2619,Z3469⟩,⟨(R u65 Z847 65),(R u37 Z1915 37),Z2790,Z3763⟩⟩,⟨⟨(R u84 Z184 84),Z1125,(R Z2275 u124 124),(R u121 Z2982 121)⟩,⟨Z493,(R (R Z1469 u30 30) u31 31),Z2457,Z3310⟩,⟨(R u7 Z723 7),Z1749,Z2676,Z3566⟩,⟨(R u84 Z894 84),Z2029,Z2807,Z3808⟩⟩,⟨⟨(R u7 Z314 7),Z1182,Z2335,(R u121 Z3137 121)⟩,⟨(R Z572 u10 10),Z1538,(R u57 Z2503 57),Z3337⟩,⟨Z770,Z1818,(R u101 Z2729 101),Z3633⟩,⟨Z930,(R u57 Z2074 57),(R Z2855 u103 103),Z3853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3977 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1028,Z2167,Z2907⟩,⟨Z386,Z1224,Z2366,Z3205⟩,⟨Z641,(R u95 Z1594 95),Z2588,Z3433⟩,⟨Z804,(R u101 Z1892 101),Z2769,Z3715⟩⟩,⟨⟨(R u65 Z69 65),Z1082,Z2238,(R u121 Z2931 121)⟩,⟨Z478,(R (R (R Z1314 u10 10) u30 30) u58 58),(R u107 Z2409 107),(R u95 Z3247 95)⟩,⟨Z699,(R u95 Z1642 95),Z2632,Z3491⟩,⟨Z864,(R u101 Z1934 101),Z2794,Z3778⟩⟩,⟨⟨Z247,Z1129,(R u37 Z2291 37),Z3105⟩,⟨(R u91 Z525 91),(R u95 Z1476 95),Z2462,(R Z3316 u124 124)⟩,⟨(R u71 Z740 71),Z1754,(R u84 Z2683 84),Z3589⟩,⟨(R u84 Z901 84),Z2048,Z2815,Z3824⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1196,Z2341,(R u121 Z3144 121)⟩,⟨Z581,Z1542,(R u121 Z2525 121),Z3351⟩,⟨Z775,Z1839,(R u101 Z2742 101),Z3658⟩,⟨(R u91 (R u84 Z948 84) 91),(R u121 (R u107 Z2102 107) 121),Z2859,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4076 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1041,(R u107 Z2205 107),Z2911⟩,⟨(R u65 Z418 65),Z1232,Z2370,Z3209⟩,⟨(R Z651 u69 69),(R u95 Z1603 95),Z2592,Z3443⟩,⟨Z809,(R u37 Z1906 37),Z2773,Z3753⟩⟩,⟨⟨Z141,(R Z1098 u30 30),(R u107 Z2253 107),(R u121 Z2940 121)⟩,⟨Z483,(R (R Z1335 u89 89) u92 92),(R u107 Z2415 107),(R Z3258 u123 123)⟩,⟨Z703,Z1724,(R Z2645 u123 123),Z3524⟩,⟨Z881,(R u101 Z1939 101),Z2798,Z3784⟩⟩,⟨⟨(R Z269 u5 5),(R u7 Z1145 7),(R u101 Z2317 101),(R u57 Z3112 57)⟩,⟨(R u107 (R u91 Z538 91) 107),Z1530,Z2484,Z3322⟩,⟨(R u95 (R u71 Z748 71) 95),(R Z1760 u97 97),(R u84 Z2692 84),Z3613⟩,⟨(R u84 Z905 84),Z2053,(R Z2829 u39 39),Z3828⟩⟩,⟨⟨(R u7 Z338 7),(R Z1203 u20 20),Z2346,(R (R Z3179 u58 58) u64 64)⟩,⟨(R Z595 u92 92),Z1546,Z2541,Z3372⟩,⟨Z780,Z1846,Z2753,Z3666⟩,⟨(R u84 Z997 84),Z2128,Z2875,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4155 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1056,(R (R u107 Z2217 107) u123 123),(R u57 Z2922 57)⟩,⟨(R Z436 u89 89),(R u57 Z1253 57),Z2374,(R Z3232 u64 64)⟩,⟨(R (R Z673 u10 10) u30 30),(R (R (R Z1629 u30 30) u31 31) u64 64),Z2615,Z3452⟩,⟨(R u1 Z819 1),(R u37 Z1910 37),Z2783,Z3758⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),Z1112,Z2260,(R u121 Z2978 121)⟩,⟨Z487,(R Z1339 u89 89),Z2435,Z3300⟩,⟨(R u7 Z710 7),Z1729,Z2650,Z3545⟩,⟨(R Z885 u20 20),Z2011,Z2802,Z3792⟩⟩,⟨⟨Z287,(R u71 Z1165 71),Z2329,(R u57 Z3123 57)⟩,⟨(R Z567 u10 10),Z1534,Z2488,Z3328⟩,⟨Z761,(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),(R u37 Z2710 37),Z3617⟩,⟨Z909,Z2057,Z2837,Z3833⟩⟩,⟨⟨(R u71 Z361 71),Z1212,Z2351,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z599,Z1551,(R Z2565 u58 58),Z3384⟩,⟨Z790,Z1853,Z2758,Z3689⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z2142 u10 10) u58 58),Z2882,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3885,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R (R u84 Z1022 84) u92 92),Z2164,Z2888⟩,⟨(R u71 Z368 71),(R u84 Z1221 84),Z2361,Z3200⟩,⟨Z626,(R u95 (R u91 Z1590 91) 95),Z2577,Z3424⟩,⟨Z799,Z1870,Z2766,Z3710⟩⟩,⟨⟨(R u65 Z66 65),Z1076,Z2223,(R u57 Z2927 57)⟩,⟨Z473,(R (R (R Z1311 u10 10) u30 30) u58 58),Z2392,(R Z3237 u31 31)⟩,⟨Z688,(R u95 Z1635 95),Z2620,Z3477⟩,⟨(R u65 Z853 65),Z1931,Z2791,Z3764⟩⟩,⟨⟨(R u84 Z186 84),Z1126,Z2276,(R Z2998 u124 124)⟩,⟨(R (R (R Z519 u3 3) u27 27) u43 43),(R (R Z1470 u30 30) u31 31),(R Z2458 u64 64),(R Z3311 u124 124)⟩,⟨(R u71 Z733 71),Z1750,(R u84 Z2677 84),Z3568⟩,⟨Z895,Z2031,Z2808,Z3816⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1184,Z2336,(R u121 Z3138 121)⟩,⟨Z574,Z1539,(R u121 Z2516 121),Z3338⟩,⟨Z771,Z1824,(R u101 Z2734 101),Z3645⟩,⟨(R (R (R Z938 u3 3) u20 20) u27 27),(R u121 (R u107 Z2093 107) 121),(R Z2856 u103 103),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z4014 u60 60) u124 124),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1032,Z2168,Z2908⟩,⟨Z387,(R u84 Z1225 84),Z2367,Z3206⟩,⟨Z644,(R u95 Z1595 95),Z2589,Z3434⟩,⟨Z805,(R u101 Z1901 101),Z2770,Z3745⟩⟩,⟨⟨(R u65 Z70 65),Z1083,Z2241,(R u121 Z2932 121)⟩,⟨Z480,Z1331,Z2411,(R u95 Z3252 95)⟩,⟨Z700,(R Z1658 u92 92),(R Z2641 u123 123),Z3500⟩,⟨Z869,(R u101 Z1936 101),Z2795,Z3780⟩⟩,⟨⟨Z261,(R u7 Z1132 7),(R u101 Z2304 101),(R u57 Z3106 57)⟩,⟨(R u107 (R u91 Z529 91) 107),(R u95 Z1487 95),Z2471,Z3317⟩,⟨(R u71 Z742 71),Z1755,Z2685,Z3591⟩,⟨(R u84 Z902 84),Z2049,Z2817,Z3825⟩⟩,⟨⟨Z334,Z1197,Z2342,(R u121 Z3149 121)⟩,⟨Z583,Z1543,(R u121 Z2529 121),Z3352⟩,⟨Z776,Z1840,(R u101 Z2745 101),Z3660⟩,⟨(R u84 Z950 84),(R u121 (R u107 Z2106 107) 121),Z2863,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4111 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1044 u5 5),(R u107 Z2207 107),(R u57 Z2919 57)⟩,⟨(R u65 Z422 65),(R u57 Z1242 57),Z2371,Z3210⟩,⟨Z652,Z1606,Z2593,Z3445⟩,⟨Z810,(R u37 Z1907 37),Z2776,Z3754⟩⟩,⟨⟨Z154,(R Z1102 u30 30),(R u107 Z2254 107),(R u121 Z2942 121)⟩,⟨Z484,(R (R Z1336 u89 89) u92 92),Z2418,Z3292⟩,⟨Z704,Z1726,(R Z2646 u123 123),Z3531⟩,⟨Z882,(R u101 Z1940 101),Z2799,Z3786⟩⟩,⟨⟨(R Z270 u5 5),(R u7 Z1148 7),(R u101 Z2320 101),(R u57 Z3116 57)⟩,⟨Z546,Z1531,Z2485,Z3324⟩,⟨(R u95 (R u71 Z751 71) 95),(R Z1761 u97 97),(R Z2694 u124 124),Z3614⟩,⟨(R u84 Z906 84),Z2054,(R Z2832 u39 39),Z3829⟩⟩,⟨⟨(R u7 Z341 7),(R Z1205 u20 20),Z2347,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R Z596 u92 92),Z1547,Z2560,Z3373⟩,⟨Z785,Z1847,Z2754,Z3668⟩,⟨(R u84 Z999 84),(R Z2138 u58 58),Z2878,Z3877⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),(R (R Z4159 u60 60) u124 124),(R Z61 u10 10),(R Z61 u10 10)⟩,Z1058,(R (R u107 Z2219 107) u123 123),(R u57 Z2923 57)⟩,⟨Z467,(R u57 Z1254 57),Z2375,(R (R Z3233 u31 31) u64 64)⟩,⟨(R (R Z675 u10 10) u30 30),(R (R (R Z1630 u30 30) u31 31) u64 64),Z2616,Z3454⟩,⟨(R u1 Z823 1),(R u37 Z1911 37),Z2784,Z3759⟩⟩,⟨⟨(R u84 Z179 84),Z1119,Z2262,(R u121 Z2979 121)⟩,⟨Z488,(R u95 (R u91 Z1384 91) 95),Z2437,Z3304⟩,⟨(R u7 Z714 7),Z1731,Z2653,Z3550⟩,⟨(R Z887 u20 20),Z2022,Z2804,Z3801⟩⟩,⟨⟨Z290,(R u95 (R u71 Z1169 71) 95),Z2330,(R u57 Z3124 57)⟩,⟨(R Z568 u10 10),Z1535,(R u57 Z2490 57),Z3333⟩,⟨Z764,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),(R u37 Z2712 37),Z3618⟩,⟨Z910,(R Z2058 u103 103),Z2839,Z3835⟩⟩,⟨⟨(R u71 Z362 71),(R u84 Z1213 84),Z2353,Z3186⟩,⟨Z602,(R u95 (R u91 Z1580 91) 95),(R Z2566 u58 58),Z3385⟩,⟨Z791,Z1865,Z2760,Z3690⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z2143 u10 10) u58 58),(R Z2883 u64 64),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1023,Z2165,Z2896⟩,⟨(R u71 Z369 71),Z1222,Z2362,Z3201⟩,⟨Z631,(R u95 (R u91 Z1591 91) 95),Z2580,Z3425⟩,⟨Z801,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2767,Z3712⟩⟩,⟨⟨(R u65 Z67 65),Z1079,Z2234,(R u57 Z2928 57)⟩,⟨Z476,(R (R Z1312 u10 10) u58 58),(R (R Z2404 u39 39) u43 43),(R u95 Z3241 95)⟩,⟨Z690,(R u95 Z1636 95),Z2621,Z3483⟩,⟨(R u65 Z856 65),(R u101 Z1932 101),Z2792,Z3775⟩⟩,⟨⟨(R u84 Z187 84),Z1127,(R u37 Z2278 37),(R u57 Z3010 57)⟩,⟨(R u91 Z522 91),(R Z1473 u31 31),(R Z2460 u64 64),(R Z3313 u124 124)⟩,⟨(R u71 Z736 71),Z1751,Z2679,Z3569⟩,⟨Z897,(R Z2033 u39 39),Z2811,Z3820⟩⟩,⟨⟨(R u71 Z320 71),Z1186,Z2339,(R u121 Z3142 121)⟩,⟨Z577,Z1540,(R u121 Z2519 121),Z3339⟩,⟨Z772,Z1825,(R u101 Z2738 101),Z3651⟩,⟨(R u91 (R u84 Z945 84) 91),(R u121 Z2096 121),(R Z2857 u103 103),Z3861⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4031 u60 60) u124 124),Z35,Z35⟩,Z1034,Z2169,Z2909⟩,⟨(R u1 Z398 1),(R u84 Z1226 84),Z2368,Z3207⟩,⟨(R Z646 u69 69),(R u95 (R u91 Z1597 91) 95),Z2590,Z3437⟩,⟨Z807,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2771,Z3746⟩⟩,⟨⟨(R u65 Z71 65),Z1092,(R u107 Z2250 107),(R u121 Z2933 121)⟩,⟨Z481,Z1333,Z2412,(R u95 Z3253 95)⟩,⟨Z701,Z1712,(R Z2642 u123 123),Z3501⟩,⟨Z871,(R u101 Z1937 101),Z2796,Z3782⟩⟩,⟨⟨Z264,(R u7 Z1135 7),(R u101 Z2313 101),(R u57 Z3110 57)⟩,⟨(R u91 Z531 91),(R Z1498 u89 89),Z2482,Z3319⟩,⟨(R u95 (R u71 Z745 71) 95),Z1757,(R u84 Z2686 84),Z3593⟩,⟨(R u84 Z903 84),Z2051,Z2821,Z3826⟩⟩,⟨⟨(R u7 Z335 7),Z1198,Z2344,(R u121 Z3150 121)⟩,⟨Z587,Z1544,(R u121 Z2532 121),Z3353⟩,⟨Z777,Z1843,(R u101 Z2746 101),Z3663⟩,⟨(R u91 (R u84 Z952 84) 91),(R u121 Z2109 121),Z2866,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4137 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1046 u5 5),(R u107 Z2211 107),(R u57 Z2920 57)⟩,⟨(R u65 Z424 65),(R u57 Z1244 57),Z2372,Z3211⟩,⟨Z654,(R (R Z1627 u30 30) u31 31),Z2594,Z3446⟩,⟨Z811,(R u37 Z1908 37),Z2780,Z3756⟩⟩,⟨⟨Z156,Z1106,(R u107 Z2256 107),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨Z485,(R (R Z1337 u89 89) u92 92),(R u107 Z2420 107),Z3293⟩,⟨Z705,Z1727,Z2647,Z3540⟩,⟨Z883,(R u101 Z1941 101),Z2800,Z3787⟩⟩,⟨⟨Z284,(R Z1151 u31 31),(R u101 Z2322 101),(R u57 Z3117 57)⟩,⟨Z563,Z1532,Z2486,Z3325⟩,⟨Z758,(R Z1763 u97 97),Z2700,Z3615⟩,⟨Z907,Z2055,Z2833,Z3830⟩⟩,⟨⟨(R u7 Z342 7),(R u84 Z1209 84),Z2348,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨(R Z597 u92 92),Z1549,(R Z2562 u58 58),Z3375⟩,⟨Z787,Z1849,Z2755,Z3670⟩,⟨(R u84 Z1000 84),(R (R Z2140 u10 10) u58 58),(R Z2880 u64 64),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z4162 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1067,(R (R u107 Z2220 107) u123 123),(R u57 Z2924 57)⟩,⟨Z469,Z1288,Z2377,(R (R Z3234 u31 31) u64 64)⟩,⟨(R (R Z678 u10 10) u30 30),(R (R Z1631 u31 31) u64 64),Z2617,Z3456⟩,⟨Z833,(R u37 Z1912 37),Z2786,Z3760⟩⟩,⟨⟨(R u84 Z181 84),Z1123,Z2264,(R u121 Z2980 121)⟩,⟨Z490,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),Z2440,Z3305⟩,⟨(R u7 Z716 7),Z1732,Z2659,Z3563⟩,⟨(R u84 Z891 84),Z2025,Z2805,Z3803⟩⟩,⟨⟨Z293,(R u95 (R u71 Z1172 71) 95),Z2332,(R u121 Z3132 121)⟩,⟨(R Z569 u10 10),Z1536,(R u57 Z2493 57),Z3334⟩,⟨Z765,(R u107 Z1799 107),(R u37 Z2716 37),Z3619⟩,⟨Z915,Z2064,Z2841,Z3837⟩⟩,⟨⟨(R u71 Z365 71),(R u84 Z1215 84),Z2356,Z3194⟩,⟨Z605,(R u95 (R u91 Z1584 91) 95),(R Z2567 u58 58),Z3386⟩,⟨Z794,Z1866,Z2762,Z3696⟩,⟨(R u84 Z1019 84),Z2154,(R Z2884 u64 64),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3957 u60 60) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1025,Z2166,Z2906⟩,⟨(R u71 Z370 71),Z1223,Z2365,Z3204⟩,⟨Z635,(R u95 (R u91 Z1592 91) 95),Z2587,Z3427⟩,⟨Z802,(R u101 Z1891 101),Z2768,Z3713⟩⟩,⟨⟨(R u65 Z68 65),Z1080,Z2236,(R (R u57 Z2929 57) u58 58)⟩,⟨Z477,(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R Z2408 u39 39) u43 43),(R u95 Z3246 95)⟩,⟨Z697,(R u95 Z1641 95),Z2630,Z3488⟩,⟨(R Z859 u89 89),(R u101 Z1933 101),Z2793,Z3776⟩⟩,⟨⟨(R Z189 u67 67),Z1128,(R u37 Z2285 37),(R (R (R Z3024 u27 27) u43 43) u60 60)⟩,⟨(R u107 Z523 107),(R u95 Z1475 95),(R Z2461 u64 64),(R Z3315 u124 124)⟩,⟨(R u95 (R u71 Z739 71) 95),Z1752,(R u84 Z2680 84),Z3570⟩,⟨Z899,(R Z2034 u39 39),Z2813,Z3823⟩⟩,⟨⟨(R u71 Z321 71),Z1191,Z2340,(R u121 Z3143 121)⟩,⟨Z579,Z1541,(R u121 Z2523 121),Z3341⟩,⟨Z774,Z1830,(R u101 Z2740 101),Z3652⟩,⟨(R u84 Z947 84),(R u121 Z2100 121),(R Z2858 u103 103),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4062 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1038,(R u107 Z2200 107),Z2910⟩,⟨(R u65 Z415 65),(R u84 Z1227 84),Z2369,Z3208⟩,⟨(R Z649 u69 69),(R u95 (R u91 Z1598 91) 95),Z2591,Z3439⟩,⟨Z808,Z1905,Z2772,Z3752⟩⟩,⟨⟨Z87,Z1095,(R u107 Z2251 107),(R u121 Z2939 121)⟩,⟨Z482,Z1334,(R u107 Z2414 107),(R u95 Z3257 95)⟩,⟨Z702,Z1723,(R Z2644 u123 123),Z3519⟩,⟨Z873,(R u101 Z1938 101),Z2797,Z3783⟩⟩,⟨⟨Z267,(R u7 Z1139 7),(R u101 Z2316 101),(R u57 Z3111 57)⟩,⟨(R u107 (R u91 Z535 91) 107),Z1529,Z2483,Z3321⟩,⟨(R u71 Z746 71),Z1758,(R u84 Z2689 84),Z3596⟩,⟨(R u84 Z904 84),Z2052,Z2824,Z3827⟩⟩,⟨⟨(R u7 Z337 7),Z1202,Z2345,Z3158⟩,⟨(R Z593 u92 92),Z1545,(R Z2537 u97 97),Z3359⟩,⟨Z778,Z1844,Z2748,Z3665⟩,⟨(R u91 Z958 91),Z2117,Z2869,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4150 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1054,(R u107 Z2214 107),(R u57 Z2921 57)⟩,⟨(R u65 Z428 65),(R u57 Z1245 57),Z2373,Z3225⟩,⟨Z656,(R (R (R Z1628 u30 30) u31 31) u64 64),Z2600,Z3451⟩,⟨(R u1 Z817 1),(R u37 Z1909 37),Z2781,Z3757⟩⟩,⟨⟨Z159,Z1111,(R u107 Z2258 107),(R u121 Z2977 121)⟩,⟨Z486,(R (R Z1338 u89 89) u92 92),(R Z2432 u103 103),Z3298⟩,⟨(R u7 Z707 7),Z1728,Z2648,Z3542⟩,⟨Z884,Z1957,Z2801,Z3789⟩⟩,⟨⟨Z285,(R u95 (R u71 Z1163 71) 95),Z2325,(R u57 Z3118 57)⟩,⟨Z565,Z1533,Z2487,Z3327⟩,⟨Z759,Z1765,(R u37 Z2703 37),Z3616⟩,⟨Z908,Z2056,Z2834,Z3832⟩⟩,⟨⟨(R u7 Z344 7),Z1210,Z2349,(R (R Z3183 u30 30) u58 58)⟩,⟨(R Z598 u92 92),Z1550,(R Z2563 u58 58),Z3382⟩,⟨Z788,Z1852,Z2757,Z3677⟩,⟨(R u84 Z1008 84),(R (R Z2141 u10 10) u58 58),(R Z2881 u64 64),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z4165 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1073 u69 69),(R (R u107 Z2221 107) u123 123),(R u57 Z2925 57)⟩,⟨Z470,(R (R Z1309 u10 10) u30 30),Z2382,(R (R Z3235 u31 31) u64 64)⟩,⟨Z681,(R (R Z1632 u30 30) u64 64),Z2618,Z3458⟩,⟨(R u65 Z843 65),(R u37 Z1913 37),Z2788,Z3762⟩⟩,⟨⟨(R u84 Z183 84),Z1124,Z2267,(R u121 Z2981 121)⟩,⟨Z491,Z1406,(R Z2456 u64 64),Z3306⟩,⟨(R u7 Z720 7),(R Z1735 u33 33),Z2674,Z3564⟩,⟨(R u84 Z892 84),Z2028,Z2806,Z3806⟩⟩,⟨⟨(R Z298 u69 69),(R u95 (R u71 Z1175 71) 95),Z2333,(R u121 Z3136 121)⟩,⟨(R Z570 u10 10),Z1537,(R u57 Z2499 57),Z3336⟩,⟨Z768,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2722,Z3620⟩,⟨Z917,(R u57 Z2070 57),Z2843,Z3841⟩⟩,⟨⟨(R u71 Z366 71),(R u84 Z1219 84),Z2358,Z3195⟩,⟨Z609,(R u95 (R u91 Z1585 91) 95),Z2568,Z3388⟩,⟨Z795,Z1867,Z2764,Z3707⟩,⟨(R (R u84 Z1020 84) u92 92),Z2158,(R Z2885 u64 64),Z3883⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
