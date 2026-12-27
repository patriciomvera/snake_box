import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s2470950 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15033172054) (lf 155653) (lf 155653)) (lf 8412490009117514285188) (lf 1486246157188972620) (lf 8389615675)) (node (lf 1695889) (lf 1062946280693858444) (lf 53332287234073) (lf 3211543)) (node (lf 396334361072549908) (lf 105015777091735) (lf 6913040483) (lf 12886007872)) (node (lf 53328528793625) (lf 140200551866551) (lf 16040960235) (lf 15436447846))) (node (node (lf 10000343173) (lf 127005875314855) (lf 13758931085) (lf 140754468831452)) (node (lf 10805715085) (lf 12819226791) (lf 68725987057741) (lf 3178801)) (node (lf 10404368998033204142098) (lf 101716973658265) (lf 127558718357668) (lf 105563317338136)) (node (lf 106113677910173) (lf 106115691389105) (lf 15906676941) (lf 105565330604086))) (node (node (lf 40134925950981) (lf 468400752277372936) (lf 53331750395921) (lf 141304359002337)) (node (lf 15944596496389) (lf 97318390276241) (lf 1826911) (lf 3244363)) (node (lf 121506572230805) (lf 104466155389082) (lf 127558852591782) (lf 10469629980)) (node (lf 8265006124671624773776) (lf 1459221259950268420) (lf 16040943791) (lf 126456320278586))) (node (node (lf 7379382255801213173892) (lf 129205167038635) (lf 1613973) (lf 3285391)) (node (lf 30238650343447) (lf 101167217803412) (lf 53332689952801) (lf 3342701)) (node (lf 6375858207) (lf 69823216705567) (lf 15638257865) (lf 11274993704)) (node (lf 95119098552483) (lf 1646665) (lf 17248886993) (lf 125357748158536)))) (node (node (node (node (lf 1106053) (lf 17046683734) (lf 1106053) (lf 1106053)) (lf 56627600613411) (lf 15705161932) (lf 8255266875)) (node (lf 1695903) (lf 4228259887) (lf 15101272217) (lf 3244315)) (node (lf 84122774184073) (lf 104465954168982) (lf 6913024035) (lf 1106006)) (node (lf 53328528777241) (lf 140200551833759) (lf 1941613) (lf 12483723322))) (node (node (lf 11074117765) (lf 6715398561535624495238) (lf 8707854109071898083468) (lf 69826438225983)) (node (lf 14026940553) (lf 1450033) (lf 12839366271999406604316) (lf 3277119)) (node (lf 12483543195) (lf 833265998702641304) (lf 61029942616135) (lf 123155503644696)) (node (lf 123708011454623) (lf 106115288670369) (lf 15906480301) (lf 123157516910646))) (node (node (lf 40134926082057) (lf 8560118009301034123428) (lf 14027432137) (lf 141304358772929)) (node (lf 10537345173) (lf 11879686289) (lf 53332690001951) (lf 3178833)) (node (lf 990879889489084556) (lf 35738356244527) (lf 57731273498697) (lf 125354795368476)) (node (lf 6644080675) (lf 13490495621) (lf 140203773485287) (lf 12885549120))) (node (node (lf 95117487743109) (lf 1053937981860438178) (lf 51682952798278) (lf 3178761)) (node (lf 47832447049751) (lf 12148048020) (lf 436900846807679008) (lf 3309935)) (node (lf 12819112095) (lf 96114251522628260181950494) (lf 15638241449) (lf 138549740404776)) (node (lf 125905692565667) (lf 3837319124235667931144) (lf 1153052362330144944) (lf 704591)))) (node (node (node (node (lf 1089541) (lf 139653010145376) (lf 1089541) (lf 1089541)) (lf 56628540137507) (lf 6241755205) (lf 8389607532)) (node (lf 3288473613) (lf 7449468967) (lf 6376104027) (lf 3178789)) (node (lf 119309428072601) (lf 106115288719541) (lf 486445941139456068) (lf 16912539772)) (node (lf 35736342700049) (lf 9371806279240076607646) (lf 1639378441399517260) (lf 1695924))) (node (node (lf 7231862348606289805445) (lf 1384489) (lf 778319) (lf 69826371108926)) (node (lf 7674638256168252833928) (lf 1369129474381430800) (lf 15101304989) (lf 3342661)) (node (lf 51129505521685) (lf 549473243359494186) (lf 495453140528414790) (lf 139648178307096)) (node (lf 106113677893777) (lf 1153027620231119008) (lf 139104127393965) (lf 139650191573046))) (node (node (lf 92918464454789) (lf 8560118009301034107016) (lf 123709085524113) (lf 17248821441)) (node (lf 99516339626117) (lf 12953460881) (lf 105784551419033653416149022) (lf 3277149)) (node (lf 2214846487) (lf 35738356211743) (lf 57731273269289) (lf 11544100904)) (node (lf 11476967587) (lf 1026932878649892996) (lf 16040960177) (lf 125357211287616))) (node (node (lf 112711552966797) (lf 97318390292621) (lf 1777753) (lf 3162383)) (node (lf 100615985504407) (lf 34638307680279) (lf 123710025113761) (lf 3219847)) (node (lf 14966579355) (lf 140200686117051) (lf 1925227) (lf 12483657786)) (node (lf 125905692598437) (lf 8560262142083443769540) (lf 1153051262549885104) (lf 15301640271)))) (node (node (node (node (lf 1409392645) (lf 138553901154406) (lf 1409392645) (lf 1409392645)) (lf 100616656707747) (lf 14832771277) (lf 140754468831452)) (node (lf 3288604689) (lf 16040468655) (lf 1810525) (lf 3309863)) (node (lf 7969822186296669536392) (lf 106115288719513) (lf 130307766132933) (lf 11543969816)) (node (lf 87045020344130017658339344) (lf 4362584096) (lf 139104127639781) (lf 15436513382))) (node (node (lf 1630343) (lf 216195324652584968) (lf 1827023) (lf 140754602934462)) (node (lf 1812127763) (lf 106114751783081) (lf 14832738461) (lf 3293511)) (node (lf 414348759850450956) (lf 4501284809600976371738) (lf 131407143297191) (lf 100066027552796)) (node (lf 123705863905425) (lf 1613893) (lf 13503516619794991923246) (lf 13893058618))) (node (node (lf 110511187435657) (lf 102816082665643) (lf 1810649) (lf 3195139)) (node (lf 1237015) (lf 3691405331) (lf 123160269275294) (lf 3318163)) (node (lf 4228112411) (lf 34638576148527) (lf 7047028777) (lf 105564391079976)) (node (lf 55528088969251) (lf 1468229558850879559) (lf 17248936145) (lf 13422420040))) (node (node (lf 1216014783430770704) (lf 792728653582860428) (lf 5973401673) (lf 3293455)) (node (lf 18143619768341) (lf 34088551858198) (lf 9445746397716005191840) (lf 1409159)) (node (lf 1318945) (lf 140200686117039) (lf 7315742763) (lf 1695916)) (node (lf 99517413499013) (lf 8560262142083443769480) (lf 8188084274) (lf 16912449615))))) (node (node (node (node (node (lf 286725) (lf 15301640278) (lf 286725) (lf 286725)) (lf 8412526040113556504708) (lf 1695949) (lf 8523833451)) (node (lf 1302663) (lf 1433647) (lf 6510288921) (lf 3227927)) (node (lf 396330512580509704) (lf 105015642742935) (lf 7181475939) (lf 13422878792)) (node (lf 53330676293663) (lf 140200551866543) (lf 15906726059) (lf 16912842876))) (node (node (lf 11074084997) (lf 100617059360931) (lf 15906611405) (lf 2089087)) (node (lf 14026940557) (lf 16040452263) (lf 53332555702301) (lf 3211569)) (node (lf 10404369013426501148690) (lf 106115288604825) (lf 129757741613220) (lf 109961363914776)) (node (lf 123705863954589) (lf 106115691389089) (lf 15906676909) (lf 109963377180726))) (node (node (lf 22541666230281) (lf 468400752277356552) (lf 53331750363153) (lf 141304359002305)) (node (lf 1243008891726479364) (lf 11879686313) (lf 53332690034775) (lf 3260747)) (node (lf 121506840682637) (lf 12550750362) (lf 130857387475110) (lf 13892812828)) (node (lf 8265006124671624741008) (lf 13758963909) (lf 17114718439) (lf 138550948364346))) (node (node (lf 7379454313395251101828) (lf 102816082649251) (lf 14832672917) (lf 3293443)) (node (lf 47830836387863) (lf 12349513892) (lf 436900847076180048) (lf 3211631)) (node (lf 3468267126628559306774) (lf 69823216672815) (lf 15638257833) (lf 123156577386536)) (node (lf 99517145063587) (lf 40136939708425) (lf 17248886961) (lf 126457259802696)))) (node (node (node (node (lf 1335429) (lf 125359358771296) (lf 1335429) (lf 1335429)) (lf 30239724216359) (lf 5436448837) (lf 2072701)) (node (lf 1695919) (lf 7449485359) (lf 14564270233) (lf 3326235)) (node (lf 101715094462613) (lf 101167352037526) (lf 13060772241828668530722) (lf 15033491552)) (node (lf 35736342732817) (lf 7084410014100092207262) (lf 68726792478821) (lf 12886376512))) (node (node (lf 13221601413) (lf 8486285992611741450374) (lf 1695823) (lf 69827176546398)) (node (lf 11879587985) (lf 35737416622121) (lf 12839492372788972978204) (lf 3326271)) (node (lf 1286173) (lf 864792845495894168) (lf 61029808365639) (lf 125354526933016)) (node (lf 88521223381137) (lf 141300197695649) (lf 139104127590605) (lf 125356540198966))) (node (node (lf 9740061028098951421956) (lf 8560081976655523119240) (lf 15101206733) (lf 17249050849)) (node (lf 99516071190661) (lf 106114751733905) (lf 69825498701855) (lf 3211601)) (node (lf 990878240020267148) (lf 35738356244511) (lf 57731273498665) (lf 126454307012636)) (node (lf 2886000675) (lf 15369609413) (lf 9372022478413690945710) (lf 13893107776))) (node (node (lf 95118293082253) (lf 1053944579064430763) (lf 51682952798230) (lf 3178765)) (node (lf 10256632915856673923090) (lf 101167217803412) (lf 436899747296051232) (lf 3342703)) (node (lf 14966595743) (lf 106115691405495) (lf 128108474212521) (lf 139649252048936)) (node (lf 125906229436579) (lf 3837319128084159971336) (lf 1071986469257216176) (lf 1695830)))) (node (node (node (node (lf 1409359877) (lf 126459138850916) (lf 1409359877) (lf 1409359877)) (lf 56628540203047) (lf 7315497029) (lf 8389607516)) (node (lf 2214731785) (lf 7449600047) (lf 6241869851) (lf 3195173)) (node (lf 6789122479188201341064) (lf 101717107974313) (lf 486445941139456036) (lf 17046757502)) (node (lf 53328528744465) (lf 1581121) (lf 15906726117) (lf 1474646))) (node (node (lf 1122439) (lf 26940786663461) (lf 909391) (lf 140203773386943)) (node (lf 1543675923) (lf 97318524526761) (lf 123709890863261) (lf 3211591)) (node (lf 3394345040695296950284) (lf 549473243359494170) (lf 495453140528414758) (lf 92369446043676)) (node (lf 123705863938193) (lf 1153027620231053472) (lf 1957999) (lf 105565599039546))) (node (node (lf 92919001325701) (lf 1400875) (lf 14027399313) (lf 1157564759124213952)) (node (lf 10537312389) (lf 7084346957107568115856) (lf 105785658228184424664121374) (lf 3342685)) (node (lf 4228128799) (lf 69823350956087) (lf 7047258185) (lf 12080971816)) (node (lf 11476983971) (lf 1630279) (lf 17248936169) (lf 126456722931776))) (node (node (lf 918820095555379332) (lf 95119232770189) (lf 53332287348809) (lf 3211535)) (node (lf 86871620378758) (lf 30239992635415) (lf 123709622460577) (lf 10201653272)) (node (lf 12819095703) (lf 106115691372719) (lf 7449976939) (lf 12886310976)) (node (lf 99517145063557) (lf 7969930299079227113608) (lf 1007715) (lf 15302516836)))) (node (node (node (node (lf 2483200005) (lf 139653412798566) (lf 2483200005) (lf 2483200005)) (lf 127004935774371) (lf 15906513101) (lf 17181941996)) (node (lf 5436088337) (lf 11745452199) (lf 68725987057755) (lf 3326247)) (node (lf 7969822190145161576584) (lf 101717107875993) (lf 128108474179749) (lf 12080840728)) (node (lf 87046200935750735069642768) (lf 35738289045536) (lf 130307900350637) (lf 16912908412))) (node (node (lf 1122313) (lf 468400752277372964) (lf 1958095) (lf 1153061708313116862)) (node (lf 3422740499) (lf 11879702697) (lf 16980353181) (lf 3342663)) (node (lf 88521223397525) (lf 105015911211163) (lf 130857454854342) (lf 102265050841116)) (node (lf 123708011454617) (lf 55530505183301) (lf 13503584176538449985582) (lf 12482953274))) (node (node (lf 110512261177481) (lf 129204361732267) (lf 1777861) (lf 3227907)) (node (lf 17044108140563) (lf 3959840803) (lf 139652943691934) (lf 3342687)) (node (lf 6375596059) (lf 34638576148511) (lf 15638257893) (lf 109962437656616)) (node (lf 55528088969221) (lf 1468229559387799623) (lf 16040730801) (lf 13893173320))) (node (node (lf 1187975) (lf 1062946280693907620) (lf 48934106505241) (lf 3326223)) (node (lf 13745439023113) (lf 30239925518358) (lf 9445746397716005126304) (lf 1474695)) (node (lf 18144022470681) (lf 140200686117023) (lf 7449960547) (lf 1409110)) (node (lf 125906229502117) (lf 8560262142083443753096) (lf 8523849851) (lf 16913129596))))) (node (node (node (node (node (lf 286739) (lf 15435874390) (lf 286739) (lf 286739)) (lf 1368103) (lf 1925325) (lf 8523833435)) (node (lf 1433735) (lf 3288719403) (lf 5973286937) (lf 3277079)) (node (lf 396334361072549896) (lf 855785096552431766) (lf 6778806307) (lf 1105999)) (node (lf 18143888220177) (lf 140200551866527) (lf 16040943787) (lf 17047060606))) (node (node (lf 13221568645) (lf 127005875298467) (lf 14832738445) (lf 69827243663455)) (node (lf 10805715081) (lf 16040583343) (lf 68725987057693) (lf 3309873)) (node (lf 102815008792731) (lf 864792845495992488) (lf 1062977070777794724) (lf 13892780056)) (node (lf 106113677910169) (lf 141300197744825) (lf 16980484301) (lf 13893025846))) (node (node (lf 40133852274697) (lf 128104984289445) (lf 12396576851988690042896) (lf 17249067233)) (node (lf 86321931657349) (lf 106114751766673) (lf 69825498701915) (lf 3293515)) (node (lf 720662262378037388) (lf 1564735) (lf 1908841) (lf 10469687324)) (node (lf 1335331) (lf 125907840344261) (lf 16040911023) (lf 139650460008506))) (node (node (lf 1207006482650996740) (lf 129205167055019) (lf 120960776175764) (lf 3326211)) (node (lf 47832447000599) (lf 12349513876) (lf 436900847076180000) (lf 3244399)) (node (lf 10805829787) (lf 69823216672799) (lf 128108608430249) (lf 125355600674856)) (node (lf 125905424130211) (lf 44535120453641) (lf 15638077617) (lf 138551887888456)))) (node (node (node (node (lf 1335431) (lf 126458870415456) (lf 1335431) (lf 1335431)) (lf 56628003282983) (lf 6241787981) (lf 68727732019293)) (node (lf 927837191354318982) (lf 7449468971) (lf 123709622395033) (lf 3178785)) (node (lf 88520954929289) (lf 855785096552431766) (lf 1876069) (lf 15301927012)) (node (lf 53328528777233) (lf 9371810785588751483038) (lf 68726792429645) (lf 13423247432))) (node (node (lf 11074183301) (lf 8486322024707362447494) (lf 663631) (lf 69827176546366)) (node (lf 14027071633) (lf 35737416572945) (lf 15101305037) (lf 3350935)) (node (lf 51129505521691) (lf 864792845361676440) (lf 56631493189671) (lf 126454038577176)) (node (lf 106113677893785) (lf 869299194036617376) (lf 139104127590573) (lf 126456051843126))) (node (node (lf 9740205152083120300036) (lf 8560118005452542083208) (lf 14027432081) (lf 17249050817)) (node (lf 10268876933) (lf 12953460905) (lf 69825364451415) (lf 3342673)) (node (lf 990879889489035404) (lf 69823350956091) (lf 7047274569) (lf 138548935098396)) (node (lf 3615787041520735256611) (lf 13758931077) (lf 16040960233) (lf 12885606464))) (node (node (lf 112710479126669) (lf 1053944579064422562) (lf 48384350666774) (lf 3195149)) (node (lf 10256777031044749778962) (lf 1499191) (lf 123710025212113) (lf 3252619)) (node (lf 10671579287) (lf 106115691405487) (lf 15638012073) (lf 1474732)) (node (lf 99517413531813) (lf 3837319128084159954952) (lf 1153052362329948336) (lf 15033172047)))) (node (node (node (node (lf 2483101701) (lf 138553766936676) (lf 2483101701) (lf 2483101701)) (lf 10846928735012546469922) (lf 7315628109) (lf 68727664902236)) (node (lf 3288473609) (lf 11879702695) (lf 8255168603) (lf 3309861)) (node (lf 7969714099905612644488) (lf 101717107974297) (lf 468429893160960036) (lf 85772107743256)) (node (lf 53330676293657) (lf 35738356162593) (lf 16980484331) (lf 15033860192))) (node (node (lf 1237127) (lf 26940786663433) (lf 1712335) (lf 140754603065566)) (node (lf 1812111379) (lf 106114751783085) (lf 139103322218653) (lf 3227975)) (node (lf 414348759850500116) (lf 549473243359428634) (lf 468430992672604198) (lf 11544002588)) (node (lf 123708011454621) (lf 9445602264933327044768) (lf 69826438324327) (lf 109963645616186))) (node (node (lf 110511187370117) (lf 1342130966160039970) (lf 15101206673) (lf 3162371)) (node (lf 12147990677) (lf 3959873587) (lf 105785658223678075989245982) (lf 3211615)) (node (lf 6375612447) (lf 69823350956079) (lf 7047258153) (lf 100066832859176)) (node (lf 93469629776035) (lf 56630687899719) (lf 16040927441) (lf 138551351017536))) (node (node (lf 918828891648401540) (lf 130303739125925) (lf 6510288983) (lf 3244303)) (node (lf 100066162565254) (lf 34638307581975) (lf 9445746397716005191888) (lf 10470088732)) (node (lf 14966579351) (lf 106115691372703) (lf 7315742819) (lf 13423181896)) (node (lf 125906229469349) (lf 8560226109437932765320) (lf 1007667) (lf 15435874383)))) (node (node (node (node (lf 4630683653) (lf 139654889193596) (lf 4630683653) (lf 4630683653)) (lf 100617059377319) (lf 14027432077) (lf 17181941980)) (node (lf 5436219409) (lf 12819226795) (lf 53332555816989) (lf 3195179)) (node (lf 7969822190145161560200) (lf 106115288703145) (lf 129757943210180) (lf 100065759117336)) (node (lf 87046201075363972919820304) (lf 35738289045536) (lf 139104127639725) (lf 17047126142))) (node (node (lf 22541666164741) (lf 3837138962656239321096) (lf 1712209) (lf 140203706269886)) (node (lf 1220629) (lf 12953460911) (lf 139103053652125) (lf 3162443)) (node (lf 88521223397517) (lf 12752216234) (lf 130857454854310) (lf 105563585773596)) (node (lf 123708011454609) (lf 55530236715013) (lf 16040943847) (lf 123157785346106))) (node (node (lf 110512261243017) (lf 102815948431523) (lf 1810629) (lf 3252619)) (node (lf 30238247673875) (lf 3959840787) (lf 1843297) (lf 3195235)) (node (lf 4228112407) (lf 69823216705591) (lf 128108608659657) (lf 11274936360)) (node (lf 1315073083908046852) (lf 113263121064070) (lf 17248919785) (lf 13422477384))) (node (node (lf 1302673) (lf 8707655931444491223180) (lf 5973401625) (lf 3227925)) (node (lf 18143619768329) (lf 34088551759894) (lf 9445746397715736690848) (lf 12214919222)) (node (lf 35736342749213) (lf 105015911309487) (lf 8255299691) (lf 15033794656)) (node (lf 125905692565637) (lf 745549) (lf 8389615723) (lf 17046683727))))) (node (node (node (node (node (lf 141839281831940) (lf 16912449622) (lf 141839281831940) (lf 141839281831940)) (lf 30239321546787) (lf 1925327) (lf 8523833403)) (node (lf 1433759) (lf 3288719399) (lf 15101272265) (lf 3195163)) (node (lf 396334361072533512) (lf 104465954168998) (lf 7181492323) (lf 1695879)) (node (lf 35736342732825) (lf 140200551833775) (lf 130857723322538) (lf 12215287862))) (node (node (lf 10000375941) (lf 127005875364007) (lf 15906480269) (lf 69827243663423)) (node (lf 11879456905) (lf 8781505959783715651750) (lf 68725718491165) (lf 3244351)) (node (lf 10604478619) (lf 864792845495992472) (lf 1892455) (lf 10201251864)) (node (lf 123705863954585) (lf 141300197744817) (lf 16980484269) (lf 12214517814))) (node (node (lf 40134926016521) (lf 6789194545579406164104) (lf 12396644407632502292496) (lf 17249067201)) (node (lf 99516339658901) (lf 12953460909) (lf 69825498701911) (lf 3342667)) (node (lf 990879889489084564) (lf 35738356244535) (lf 7047274597) (lf 123155772080156)) (node (lf 2617548835) (lf 15369576645) (lf 17114718383) (lf 109964048269376))) (node (node (lf 1207006483456303108) (lf 129205167022243) (lf 52232641372183) (lf 3350935)) (node (lf 47832446984211) (lf 101167217803412) (lf 436900847076114464) (lf 3285391)) (node (lf 10805829783) (lf 96114251527134608856825886) (lf 15638241481) (lf 126455112319016)) (node (lf 99517413499043) (lf 3837319128084159971396) (lf 1153052362330144976) (lf 139651399532616)))) (node (node (node (node (lf 10872733828) (lf 138553498501216) (lf 10872733828) (lf 10872733828)) (lf 56628540153895) (lf 7315529805) (lf 68727664902236)) (node (lf 1187857) (lf 4228243495) (lf 123159866572952) (lf 3277089)) (node (lf 119307817394327) (lf 104465886920854) (lf 59930162274341) (lf 15436144742)) (node (lf 53330676293661) (lf 9371810785588483047582) (lf 1639370194860933196) (lf 1474639))) (node (node (lf 13221798021) (lf 8486322024707295297670) (lf 647239) (lf 69827176415294)) (node (lf 14027202705) (lf 1369121227842846736) (lf 16980386013) (lf 3227973)) (node (lf 51129237069845) (lf 1531963) (lf 61029808136231) (lf 138548666662936)) (node (lf 123705863938201) (lf 1153027620231119024) (lf 130307497500845) (lf 138550679928886))) (node (node (lf 84122371432581) (lf 8560118009301034123400) (lf 15101206729) (lf 141304224555201)) (node (lf 12147957909) (lf 11879653521) (lf 69825364418591) (lf 3178845)) (node (lf 2214846491) (lf 35738356211759) (lf 7047274537) (lf 139648446742556)) (node (lf 11208532131) (lf 15369543813) (lf 17248936173) (lf 123158187999296))) (node (node (lf 95118293049477) (lf 97318390292645) (lf 423386749323493398) (lf 3326221)) (node (lf 10256777044239291965458) (lf 34638307680295) (lf 123710025179345) (lf 3187075)) (node (lf 12819095707) (lf 106115691405471) (lf 1049465172316979368) (lf 12215222326)) (node (lf 95119098552453) (lf 114912455598217) (lf 1153052362061512880) (lf 15034081376)))) (node (node (node (node (lf 4630585349) (lf 139653278580836) (lf 4630585349) (lf 4630585349)) (lf 10847144907794660253730) (lf 14027432133) (lf 8389492828)) (node (lf 5435957257) (lf 12819243183) (lf 6376087579) (lf 3227943)) (node (lf 7969822190145161576596) (lf 106115288719529) (lf 486445941139210276) (lf 92369177608216)) (node (lf 53330676293649) (lf 4362584112) (lf 15906726061) (lf 15302295652))) (node (node (lf 1368199) (lf 26940786647049) (lf 1695943) (lf 140754603065534)) (node (lf 3422724115) (lf 11879702701) (lf 16980353229) (lf 3260743)) (node (lf 414348759850500108) (lf 549471593488007194) (lf 495453140528185382) (lf 12080873500)) (node (lf 106113677861009) (lf 1153027619828400288) (lf 69826438291503) (lf 12482895930))) (node (node (lf 92919001391241) (lf 96218878664867) (lf 8265082710607389065360) (lf 3187075)) (node (lf 12147925125) (lf 3691405347) (lf 140202833862815) (lf 3277151)) (node (lf 2080595991) (lf 69823350956063) (lf 57731139051561) (lf 102265856147496)) (node (lf 1351717) (lf 1468220762757857351) (lf 16040927409) (lf 139650862661696))) (node (node (lf 918828892453732493) (lf 130303739076749) (lf 53332287348761) (lf 3260687)) (node (lf 1253401) (lf 34088551858214) (lf 8302034753247350751392) (lf 11275395112)) (node (lf 14966841503) (lf 140200686117047) (lf 8255283307) (lf 1409103)) (node (lf 125905424130181) (lf 8560262138234951729288) (lf 811059) (lf 15436734566)))) (node (node (node (lf 4630814725) (lf 127005338443943) (lf 15906480325) (lf 16980476124)) (node (lf 2951695242168969035784) (lf 16040452267) (lf 68725718605853) (lf 3309867)) (node (lf 32437539397651) (lf 106115288703129) (lf 129757943210148) (lf 102264782405656)) (node (lf 88521357631641) (lf 4362469408) (lf 16980484325) (lf 102266795671606))) (node (node (lf 40133852209157) (lf 468396903785332744) (lf 53331750395977) (lf 17249067261)) (node (lf 15944596496403) (lf 106114751766697) (lf 1135030266232406172) (lf 3195211)) (node (lf 121506840682651) (lf 12752216218) (lf 1071984270166769830) (lf 109961632350236)) (node (lf 7084274890716363292816) (lf 1459208065542299652) (lf 17114718443) (lf 125356808634426))) (node (node (lf 6198790635083801870468) (lf 129204227498147) (lf 1810581) (lf 3260675)) (node (lf 47830433718291) (lf 101716973625493) (lf 53332690051105) (lf 3309933)) (node (lf 6375596055) (lf 69823216705583) (lf 128108608659625) (lf 13892911144)) (node (lf 1315106069256880132) (lf 126457663250566) (lf 17248919729) (lf 123158724870216))) (node (node (lf 1433745) (lf 1062946280693907596) (lf 6510288969) (lf 3277077)) (node (lf 144128933447761928) (lf 105015777091751) (lf 9445746396616225063072) (lf 12483354682)) (node (lf 35736342749209) (lf 105015911309471) (lf 7449960491) (lf 15302230116)) (node (lf 125906229436549) (lf 876635) (lf 8389615707) (lf 17047347326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x207e3d384750f51 0x208623a84830e4d 0x208e40084790fbd 0x209623a847f0fb9) (w 0x130c27248239046 0x13242354827893a 0x11dc236482981d2 0x7cc007482b81ca)) (q (w 0x20be2fb82f6905b 0x232418c20f0a66 0x53427d84350146 0x158c110824e9067) (w 0x20b60f1882c906b 0x20de0d981a30119 0x15ba19dc33b04fd 0x1a8241cc1ed03f6))) (q (q (w 0x1e415786710dde 0x83c1098099055f 0x20ee17b83970732 0x199600386670cc9) (w 0x186241ec6010c21 0x1bb4360483f895e 0x210600384010cb6 0x1022421c0bd05d1)) (q (w 0x21163ed8619096e 0x2114423c5a50811 0x211631a87db0b7e 0x1c32dc65d0cb5) (w 0x196437886728cbb 0x17c2424c00700f2 0x15a416782510152 0x7e40f3800e9097)))) (q (q (q (w 0x213618a80cf05ce 0x1cfc3ef80d51065 0xe640bc8187032a 0x12643ba884d0e46) (w 0xe241a2878d0c26 0xe043da86010e06 0x13ea419c3770f8e 0x5e40ca87df08aa)) (q (w 0x7d4425484d8732 0x213e25684089097 0x18e2428c1950731 0x1f9431a85c71066) (w 0x3943ee4833908a 0x168c0fd851e90a7 0x215e10782f690ab 0x21660d481bd0119))) (q (q (w 0x8ba42dc1b10119 0x1ac058485d83a6 0x218625284e490bf 0xbe41cc81511075) (w 0x19ea41dc3450fb2 0x1aec333c0790cce 0x33c19082ea8cf7 0x1dd442681ed0e46)) (q (w 0xa02175c6130932 0xbac046484d80d6 0x17d416a87b5070a 0x1d6c38187db1076) (w 0x1f8c1a285c71062 0x1dd2175c5b30b86 0x20ee12782471072 0x20ec02b88530e45))))) (q (q (q (q (w 0x814107875b063a 0xb4416a82f905ee 0xdec1b8808d0f6a 0x171c1a282eb0f8e) (w 0x170c3f187030fb6 0x20ee16a82fa85d7 0x214e29985f705f5 0xcfa431c0d505d1)) (q (w 0x1bbc3344865824a 0x13603c804d0ce2 0x174411d81d70a3d 0x18e22e8c2a90bae) (w 0x18d441987a305d6 0xbae3c688450fca 0xbac2ebc54f0fc5 0xb9a419c6350b86))) (q (q (w 0x107c2044845819e 0x151c3f085210a3e 0x170c17585450fc6 0x219e31a85bf0fb6) (w 0x219c0fb81e5001d 0x1f84419875b0e06 0x18d42e187e30a8e 0x11f43ee42eb85d6)) (q (w 0x219e0bc83989067 0x21a60f581ff001d 0x14ca435c1950739 0x12ec30f486d841e) (w 0x21c60c3839e90df 0x11aa439c4c709c9 0x11742914875898e 0x21de06782e488bb)))) (q (q (q (w 0x148a43cc1fb05c5 0xd4c1cb487b88c2 0x21fe25d861c90fb 0xc1c185817301e5) (w 0x19cc37886be9103 0x18ba441c0790802 0x5c4093488586ba 0x222643482e8910f)) (q (w 0x1d62445c2cd0bdd 0x462446c31f0642 0x1f82447c0cf0916 0x1f3a448c75b0ad2) (w 0x1bfc00748938c82 0x225e380800e912b 0x147244cc44f09fd 0x7b43bf489b878e))) (q (q (w 0x227e1e38520913b 0x15ac450c1f10a41 0x1bc434e48a3878e 0x229637c800e8d3b) (w 0x91a453c6fb001d 0x22a615f81ed063a 0x1022343c6f10d0d 0x74410048ab8b02)) (q (w 0x22be2d3861a915b 0x1022458c567113d 0xdc419f48b38b2e 0x22de0f182e2916b) (w 0x94412781cf0405 0x22e615c808c8407 0x22ee21a843707f1 0x22f615c821d049d)))))) (q (q (q (q (q (w 0xc2a45fc3730609 0x5a404648c18432 0x22fa462c2971187 0xdbc04648bf843a) (w 0x9ec2138072918f 0xddc31b48c984f2 0x14042a385149197 0x233e0f682e2919b)) (q (w 0x944468c1cf001d 0x14e431e48d3849e 0x235630086128a73 0xb9a46bc2bb0119) (w 0xc8406788d9905a 0x1ade37386b691b7 0x94246ec2210499 0xb8a46fc1ed0586))) (q (q (w 0x79c17448e183ce 0x239614e808c91c7 0x239e16181f104a1 0x232474c25d04f5) (w 0x73c12848eb843a 0xdec04648ed849e 0x94c0ea48ef86f2 0x23c617b8331040a)) (q (w 0x452479c3c708c9 0xc1247ac48b0192 0xc2247bc21d06fa 0x5a447248f98702) (w 0x5a60b2833f0686 0x231a472c4c70c5d 0xdfc18448c786da 0x23f6263879291f7)))) (q (q (q (w 0x23247fc35d0fad 0xb9a480c383070a 0xdf419e490383ea 0x241e04a839e920b) (w 0xc22484c6bf0801 0x190c30d490b868a 0x243e16683ac921b 0xcfa482c2591209)) (q (w 0x234488c12506fe 0x17d43094913920a 0x245e2da862a922b 0x17ba48cc35d05f1) (w 0x18ba48dc5c70576 0x181c198491d8bea 0xfa404b83e6923f 0x254049839c9243))) (q (q (w 0x24962fd86109247 0x249e1ef856507b9 0x1002494c5010a25 0x23232bc6570d7a) (w 0x23214cc0ab0532 0xaf404646bd88a6 0xf241fb492b85a2 0x164c28e405580aa)) (q (w 0x24be2de853a925b 0x227a498c59f0c31 0xf1c39f49338aba 0x24de055808c926b) (w 0x24e633b86e70d51 0xed21b4c07906d2 0x24ee0db82cb0646 0x24f61078551047d))))) (q (q (q (q (w 0x144c49fc5f30c21 0xedc1bd885a9283 0x394404485b875e 0x25162f985129287) (w 0x251e02484850205 0xa024a4c16d0251 0x1984361494b80e2 0x1b0e36886618802)) (q (w 0xc1a368c3cb0a45 0x434123494d8432 0x253e0948146821b 0x6244a8c049020d) (w 0x25561a2830692a7 0x10024abc1870731 0x156c28f46c18d82 0x256e0fd82e892b3))) (q (q (w 0x25760fa831d05c5 0xc1a4afc18f073d 0x1bbc33849618442 0x258e22280790d92) (w 0xb924b2c1710251 0x1404298496781aa 0x19ce339807892d3 0x17b24a9c48112a5)) (q (w 0x624275496b8b66 0xb1415a808c92db 0x25c61ea853492df 0x22024b9c0e505f1) (w 0x37442448818432 0x1424420497581c2 0x2f408349778a0e 0x25ee10e830692f3)))) (q (q (q (w 0xc2c18482a11185 0x25f622183ea9187 0x25fe258848708c9 0x25ca4c0c47d1011) (w 0x168c2924983868e 0x261e2c085ee930b 0xb82363c6c70801 0x12943094989863a)) (q (w 0x11924c6c6011317 0x209c404498f891e 0x22fe18b88be9323 0x11b24c9c5c30a75) (w 0x394081499581b2 0x1abe37686ae932f 0x19563778655000d 0x266603581ab0299))) (q (q (w 0x11a24cdc5fb0c5d 0x16c127499d8986 0x9740ea499f859e 0x268e2c282689343) (w 0xed237fc6ff0119 0x17ec30949a5859a 0x26a62b3851c934f 0x26ae21d84350bdd)) (q (w 0x2324d6c0570161 0x22e24d7c3870712 0x156438148b98596 0x175c3ad49b18dee) (w 0x15642a687668baf 0xd1442b45d78bae 0xdd41b9808c9367 0x26de06c846a936b))))))) (q (q (q (q (q (q (w 0xd144dcc5b30c59 0x17c421188aa9377 0x3c447548ab8bde 0xeda475c309060e) (w 0x5e41d949bd8646 0x15842e185ee937f 0x270e1b883b29383 0x217a4e2c5a90bd9)) (q (w 0x119c29a485f88a6 0x272617a846c938f 0x1e233bc6e70ced 0x1a4a49cc3671272) (w 0x1bbc34646938de2 0x1e40cc868d8ce2 0x272e2d985428333 0x17a2346c68d00f1))) (q (q (w 0x24aa4e6c6470b86 0x17b24e7c37110ca 0x133444149d18b12 0xdc431d49d3899e) (w 0x275e093833e93ab 0x18da4e1c9cf1385 0x17ec30a45818b02 0x27662df8636939f)) (q (w 0x1bfa4edc2610679 0xdc18246ff8f72 0xdc18749dd806a 0x109413f49df806a) (w 0x101413444258846 0x1afc37886e293c3 0x1a2235fc4010b72 0x196e09080070cb6)))) (q (q (q (w 0x217a344c25f03a9 0x97419e485f80b2 0x2796090833693c7 0xade16482b70119) (w 0x135c27d85db0c75 0x14e629c830e8bb7 0x23124f3c5f70a25 0x97c13d48c58156)) (q (w 0x27ae107823e93d3 0x1a4f6c051048d 0x3943dd46598cb2 0x87e10f82a693df) (w 0xbea153c253123d 0x16cc31e49f181ca 0x19de33b807893e7 0x14ca4fac0e508d5))) (q (q (w 0x50409349f78a02 0x268e14f89a28283 0x13622e5c43b0b95 0x10e426d44d98872) (w 0x8be01b822e89b7 0x8aa114c0370451 0xdc116422b806e 0x217614d885c845b)) (q (w 0x3ca07ac03501e9 0x10d422b40f3806a 0x186019806088af 0x18a02fc03300bd) (w 0x10ec14c40638066 0x27e61c0863c8533 0x134a223c42d088d 0x10c426844d38862))))) (q (q (q (q (w 0x135621884d489a3 0x11122dcc4330b71 0x10cc2dd4445885a 0x22f618b88bc8b77) (w 0x2462473c56911cd 0x151c494491985aa 0x15624580549253 0x5a24cfc56d133d)) (q (w 0x10cc35f41698112 0x22ae4d588aa8d7f 0x1a475c31b11d5 0x198c003465f8cbe) (w 0x198e33a8078800f 0x1e2338c67100f1 0x1b1420040798cf2 0x142e36e850a8803))) (q (q (w 0x19b2338c6ef0ce1 0x1bc432c466d8de2 0x19d637889088cb3 0x1ad2285c6f10a15) (w 0x1bb433e46798dda 0x1a0e37686828cfb 0x197a34bc6ed0d2d 0x1b6435c465f8dce)) (q (w 0x1e36c80068d6b 0x100203cc6d900f1 0x1ab433744018db2 0x1a2e356868a8cdf) (w 0x1aaa34dc6ad0d35 0x10bc1eb46ab8d5a 0xf6621783d887af 0x3a1edc42f07b5)))) (q (q (q (w 0x10dc1ee46ad8e0e 0xf7e21b83de87bb 0x3a35cc03710b9 0x1c1400746c58072) (w 0x1b7638384088db3 0x3a373c437124d 0x1bdc00746ed8e06 0x1bc6389800e8ddf)) (q (w 0x3a42ec70d001d 0x1c3c00746f58dea 0x249e384800e9213 0x3a4d5c6fd001d) (w 0x1c4400749fb8de6 0x27fe385800e93fb 0x270a0b4c08302d1 0x22cc13f49c38c8e))) (q (q (w 0x974356808c9167 0x3d40894a0184b2 0x23409283409407 0x14142fc4a05918e) (w 0xad41628a04940f 0x28261c0833c940b 0x282e241847f0e45 0x282c39484850fbd)) (q (w 0x11e42428726941b 0x283c4198722941f 0x1cc424287e69067 0x1e8c242871c941f) (w 0x284e23a87ea9423 0x2084400847d0e51 0x27ec23e8926942b 0x1f6c23f87ee942f)))))) (q (q (q (q (q (w 0x284e50987ee9433 0x286e3f784830e49 0xeb44b780f10611 0x212250ec36b0632) (w 0x199c36d46d98db2 0x55424884d10132 0x266c1cc83970c26 0x5b407a4a1f8bf6)) (q (w 0x12940c781349443 0xb5410582f6826b 0x10bc33d83da9447 0x19ee103897487b7) (w 0x288a512c0e50f99 0x82c33d4a2386b2 0xb5448c82f70cf7 0x1ba42dc4a2786ba))) (q (q (w 0x1a2c36d4a2980f2 0x211e3bc88469457 0x25d2516c03d047d 0x28be08381010086) (w 0x28c60218193020d 0x28ce26284cb1105 0x14d251ac205047d 0x83c2a58a378a02)) (q (w 0x198c33c83d89473 0x28f647287a69477 0x102251fc60711c9 0x61c3a34a418f4a) (w 0x5cc0794a43832a 0x40a522c3070616 0xb9c18580bd01b2 0x90c12081d7040a)))) (q (q (q (w 0x29263c88408948f 0x292e303834d11c9 0x293622286570d91 0xc3a527c7cb0811) (w 0x294e1028a5181b2 0x187a52ac34d12ad 0x157428e4a578b32 0xf144d44a59878a)) (q (w 0xd861b0862e878b 0x27f252dc20513ed 0x29763c181f903ce 0x18ba52fc3751255) (w 0x7e41704a61869a 0x272e10289ca94c7 0x1022532c5b30a79 0x132c1b04a678ebe))) (q (q (w 0x10c43154a698c0e 0x1a340ce4a6b8866 0x54c0aa862e94db 0x181c0af836094df) (w 0xab40c8839c86c3 0x29bc1b0810094e3 0x1b5426843618c0e 0x193431f87d694e7)) (q (w 0xaac1a4839694eb 0x29e632587ec94ef 0x29ee0bf834b0731 0x90a53ec2a90475) (w 0x13a253fc03d003e 0x2042540c42d0862 0x1f5a541c63f0c96 0x193c40848939126))))) (q (q (q (q (w 0xc441724a858c86 0x2a262848534950f 0x202a545c049047d 0x902546c77d03f6) (w 0xe62547c23b002a 0x6440834a91831e 0xc441714a938086 0x2a5e0ec8512952b)) (q (w 0x2a661b283630ce5 0x1db42d8859d1491 0x2a762cf877e9537 0x1e5a54fc44f09f5) (w 0x6140834aa18b3e 0x16945274aa38086 0x2a9e3fd8408954b 0x902554c35b05f1))) (q (q (w 0xe62555c243038e 0x76c1214aad82fe 0xb6c2fc4aaf807a 0x2ace0c886629563) (w 0xbe2348c69103bd 0x24aa55ac2f70cf6 0xec22edc3b30bb6 0x297e18883b714be)) (q (w 0x2a5a55bc7771105 0x10c42714a978a0a 0x7ac4524ab9885a 0x2af60ff81fb1577) (w 0x1b0c2544abf85c6 0x60407081048d87 0xab40c8839e9583 0x2b1604c81069587)))) (q (q (q (w 0x163c563c4010dbd 0x1a9635282b08b1f 0x266a564c35d0c59 0xb5442b4acb869a) (w 0x2b3e2e4863c959b 0x1584568c2250a79 0x2b5634e867295a7 0x2b5e1558355072d)) (q (w 0x197256cc2f50481 0x18d2282c6c10a0a 0x19543484adb8b7e 0xb540708aa88cab) (w 0x2aa614586be8d23 0x8fa0a7c14f0665 0xa2c11d4add83be 0xb6c5034adf8522))) (q (q (w 0x1a7437185b8940f 0xd2c0a783988d3b 0x5440af84e4829f 0x2136162884c82a3) (w 0x28fa570c7ed1105 0x15ec2fc4ae386ba 0x1d2c068890895cb 0x2aee0ff8aba95cf)) (q (w 0x15e4090868b0d8d 0x2612090c3310666 0xb1c1db457983f6 0x2ba6263862a930b) (w 0x902575c2c70765 0xd3c3394aed841e 0xba2577c67506a2 0x11344e24af1819e)))))))) (q (q (q (q (q (q (q (w 0x83c29a444d8592 0x27142fb8856938b 0x39417e49c58aa2 0xb5c16c865895e7) (w 0x38c06f884895eb 0x2be613381d495ef 0x18b257dc3150615 0x3040834afd8bea)) (q (w 0x19e43604aff807a 0xb3c46b4b0187ae 0xa6c0e9826891af 0x196435983d69607) (w 0xa841518636960b 0x2c260c18398960f 0x1241f64b0b86a2 0x2c3e0fa8988961b))) (q (q (w 0x2c46326859f0c35 0x2c4e0f481fd001d 0x4024e2c3d51389 0xc4c4404b158312) (w 0x2c661ea846c962f 0x27c258dc0e508f6 0x6541cf4b1d841e 0x2c860eb82e6963f)) (q (w 0x1872591c16b09b1 0x5dc26c4b258932 0x14c2593c6350c6e 0xf4c2374b2987aa) (w 0x39423b846a9657 0x2cbe06382e4965b 0xe7a598c6051105 0x180c5984b33832e)))) (q (q (q (w 0x2cd62e185429663 0xc3a59bc1d705d1 0x17cc30a4b39844a 0x2cf61ea83ea9677) (w 0x9b259fc18910c1 0x932136c2790b06 0x220a5a0c021005a 0x14425a1c35506ae)) (q (w 0x130c4414b459676 0x5d407a4b478992 0x2cce1568b329693 0x2c2c1a781971105) (w 0xeb25a5c397073e 0x266a5a6c34502f2 0x126c3604b4f89be 0x2d463098611082a))) (q (q (w 0x126c5a9c5ff0c25 0x2d5e24c846496ab 0x11925acc49b0c2d 0x2bd417d4b5b8192) (w 0xab44ba867316bb 0x8fc12081db03b2 0x4125afc351069e 0x3940824ad995b2)) (q (w 0x2d8e57a867296c3 0x21225b2c20705f5 0x11ba424c20b040e 0x5542354b6787aa) (w 0x27be4f7810496d3 0x2dae1a78351055d 0x11a25b6c2c30bd1 0x24c2744b6f87aa))))) (q (q (q (q (w 0x5dc31b4b71812e 0x264a5b9c5c30c6a 0x165430d4b758ab6 0x27045b986bc96ef) (w 0x168c0f8851e8d7b 0x2dee0d0808c96f3 0x9225bec2c31295 0x2dea5bfc2cd063a)) (q (w 0x156c42a4b7b8362 0x2e0e2ad851c9703 0x1eea5c2c63f0c39 0x158c4c94b8788d6) (w 0xa2c14385329713 0x2e362d3883e9717 0x4625c7c63f0c31 0x13625c8c11d02ce))) (q (q (w 0x170c29e4b9382ea 0xc6c078811a972b 0x237618d88dc972f 0x232a5ccc589107d) (w 0x131427148cb8b7e 0x127c5a94b9b893a 0xc36078830c96a7 0xb2c15c89b5011a)) (q (w 0x193430e42cb8646 0x14162818504973b 0x13925cfc1d3048d 0x264a24ec49d098a) (w 0x162c3084ba187ba 0x165c4f44ba38bfa 0x2266243889893d3 0x7525d2c1eb05c5)))) (q (q (q (w 0x41a14ec29d0542 0x24da5d3c0490902 0xd4c317493782ca 0x2eae017800e9753) (w 0x15023a1c7430811 0x2eb60fb81e50d8a 0x9325d7c5fb1315 0xc2a5d8c249014e)) (q (w 0x16f42a14bb3844a 0x3242458464976b 0x5b60b680f2976f 0x18d25dcc195174d) (w 0x18ba5ddc43b0872 0x2ef654c86730996 0xde45dfc5c70c6d 0x125e24b81229783))) (q (q (w 0x2f0e0198037049d 0x18f25e2c6c90889 0x7cc3784bc79346 0x16dc3164bc983c6) (w 0x7bc1284bcb86aa 0x93a5e6c2c100a2 0x3a5e7c2490046 0xdc1854bd181ae)) (q (w 0x35c4fd4bd3806a 0x2f5e1ea872697ab 0x2f660f181f313f9 0xedc1d7837916f5) (w 0x2f761c0863697b7 0xc1a5efc5fb0c55 0x11a20b9c30b02e6 0xef44204be1898e)))))) (q (q (q (q (q (w 0x110c1f64be38776 0x2d465d18b5097cb 0x25c62a4850112e1 0x13aa5f3c44309d1) (w 0x1c9a5f4c443032e 0x152451b4beb898e 0x8741be8306946f 0x2ec4030824c97db)) (q (w 0x1fc03088bc849b 0xf7601c83dc97df 0xae45f780230491 0x15025f7c8bd043a) (w 0x126430f4bf18abe 0x131c2628b0097e7 0x27b60f789ec9603 0x49a5f8c22117e1))) (q (q (w 0xcfc0588429027e 0xbc011826f04ea 0x1ffc204426f80d2 0x2b361a38acc97eb) (w 0x2c525fbc3470731 0xd0a58ac0e508ee 0x2940314bf984c2 0x2ff65c880f497f7)) (q (w 0x32c5ffc1f305cd 0x300e12c833c9803 0x2d8e021803d16c5 0x30160a6806f0de1) (w 0x1b9a1efc03907bd 0x1ee420446e78072 0x30263bc8408980f 0x224a54ec5a71539)))) (q (q (q (w 0x167c5c14893950a 0x5a603e8168950b 0xf12423c5a7108d 0x191c5e043c58b42) (w 0x27b616089ec9707 0x2fba5bec5a916f9 0x344404bc1862e 0x2eb62af8bac9103)) (q (w 0x220a461cbd31185 0x1ff444147418e82 0x2c062188b0097df 0x274a519c4311465) (w 0x10c45a349d38862 0x302e18e88ce968f 0x2c5a2edc6510bb5 0x16f42c34b17801a))) (q (q (w 0x2a9a606c2610b2e 0x2992607c5a90b2e 0xaac4ba4a65840a 0x90416b81db055a) (w 0x12442b82fd127a 0x83c0248b5f041e 0x26860f089a096bf 0x66a608c91d10ad)) (q (w 0xc64184419b8d1a 0x16842c98aa68d1b 0x305602481049827 0x184c2c6849b1105) (w 0x305e2fd8ba3124a 0x30662c684a10c2d 0x306e40b83530f55 0x307633b868501dd))))) (q (q (q (q (w 0x41408380b301dd 0x30860fc89aa983f 0x16545204c2383ce 0x165c5204c258b4a) (w 0x30a62c1833c984f 0x26aa615c25904f1 0x3241944c2d83ce 0x30c625d87ae985f)) (q (w 0x148a619c5930a3d 0x15b422b4c358b26 0x1e7a61bc5ed0bd2 0x269c3d84c3991aa) (w 0x30f6132833c9877 0x1ec461fc499134d 0x270c61c4c419862 0x126437e87a51882))) (q (q (w 0x7fc1744c399862 0xec416888ee9883 0x2e0c61d4c43876e 0x1bf43d28c3916f6) (w 0x30f2618cc310932 0x1e43744c3986da 0x30ee02181048dd3 0xa4c3154c3d8326)) (q (w 0x16fc31d4c458c5e 0x3543c34c478c8e 0x30be06a8c2e9893 0x218a625c1fb10c5) (w 0x31240a6806f185a 0x30b63c38c310ede 0x17a24d4c9a9131d 0xb92618c5ef0836)))) (q (q (q (w 0x1dba624c7871892 0xa7c61b4c4d9846 0xca45be8c2704f6 0x68449581b116f6) (w 0x6d40d687a50dfa 0x218c6168c490756 0x2df62c4883c8757 0x1e1a1d5c3ab0edd)) (q (w 0xeae3b783ab1846 0xd0220bc41708c9 0xdc419e4c2386da 0x30b61ae82f6984f) (w 0x51c0a580a100e9 0x25f6023897c986f 0x312630d84230c39 0x102251eca3d0f51))) (q (q (w 0x79c4314c4f8b5e 0x9fc2d488b298a3 0xa9413b85869167 0x5bc489838f053a) (w 0x102446389010686 0x974006807100d6 0x9dc12e88b284ef 0xa762cd8c4e84ef)) (q (w 0x2392459c25d0685 0x5bc15b4c4f8bf6 0x9de00682771166 0x16be0f485af0da1) (w 0x288213bc27713c5 0x29c08a811d0602 0x5bc4628297011a 0xa5e25c8428814f))))))) (q (q (q (q (q (q (w 0x1afa180c21b1341 0xa2c11e46d18822 0x42c183423d8522 0x278a085c2251672) (w 0xc7445b48b3868a 0x2ce65be87b89343 0x1fea5bec2d51859 0x12943a14b399672)) (q (w 0x100c0dd81ad0fde 0x3943f54c2d880e 0x3156431874298a7 0x17744928bbb0ffd) (w 0x316623e87ea98af 0xbea62dc5891249 0x275262ec2d901ba 0x1ab24eac4390876))) (q (q (w 0x315a62fc2e901ae 0x1e4262bc7fb0b12 0x9d459c825d18be 0x2ce6252861684eb) (w 0x1de262fc345072d 0x39458c427584ea 0x101c423827498c3 0x318e0f986ac84eb)) (q (w 0x22dc171802d0d59 0x319e31f8bba98cb 0x31a62b481f516fd 0x31ae3f788510e49) (w 0x313a636c3450c79 0xd341cb4c6f868a 0xc4c4674c718f72 0x31ce0f68862919f)))) (q (q (q (w 0x22463981270685 0x31d441e87b898eb 0x303c13a87910b12 0x31d63af87790b4e) (w 0x1ffa63bc3770c75 0x18042fd8c0713f2 0x101c21c84030876 0x275632389d498f3)) (q (w 0xfc445d83c900bd 0x31ee115830e9177 0x1de42d38c5b181d 0x1e944d9833c98b7) (w 0x17d43008c79180e 0x26ce20384030c22 0x1ffc4d989930fed 0x1de42d38c0f18b6))) (q (q (w 0x31d413a8589086e 0x26ce163877884eb 0x9d262dc2050a85 0x9d6203884718ae) (w 0x315e0f381f90d59 0x131c4728b4d09c9 0x2d3461683ac969b 0x30b62fd88e5068a)) (q (w 0x19343ff87fb0fd6 0x1fbc18c85e30c8e 0x26cc2f64c759426 0x10d413a843b18fb) (w 0x10ec63a8c7c98ff 0x31fa63ac275086a 0x31d663a8c7f8ca2 0x2a1a640c65118f9))))) (q (q (q (q (w 0x32163a18c8381aa 0x1fec24c864d0c41 0x62413a8b3f09ca 0x10ec3238c768c43) (w 0x18846424c778872 0x131c62c84070806 0x1fac3c88c770ffe 0x31d43928c7f0fde)) (q (w 0x28fc3f546218f96 0x191c5dd4c5986ba 0x31663d28c590ffe 0x131c63ac2f508d5) (w 0x28643f588e518ef 0x17ec10787f70ac2 0x316460389d50ffe 0x1e9426e84070806))) (q (q (w 0x30b263fc7cb0c42 0x14042fc4c2d863e 0x11d46168790990b 0x1f2c4d989d50ffe) (w 0x100c62c8c070fd6 0x26ce3e58621080e 0x2bd411f801b0205 0xd8c1b28bbd16c6)) (q (w 0x10ac17d82fd187a 0x26cc3928a1b18a6 0x27543ff85fb18fe 0x101c2018c59180e) (w 0x18843d287cb0a8a 0x193463e462189ba 0x10d421d86210ff6 0x1fba310c7cb04ea)))) (q (q (q (w 0x10d421d86211902 0x318a310c7cb04ea 0x319418e8989116e 0x1d7c3e58791063a) (w 0x60c60b46218c42 0x10ac1cf8ad7032e 0x26ce62b88629313 0x1de416189890ebd)) (q (w 0x257c62a49898552 0x159c2ad82d31072 0x100c4c487f30ad2 0xe4c0458081080e) (w 0x83c17e48398552 0x194c41c85ec9313 0x9d421a843b0c46 0x1374310860b0726))) (q (q (w 0x178e2f18bba9073 0x26343a18c730ef1 0x100c21d89f90f72 0x2d2a3dcc4070872) (w 0x16342ff88831716 0x10ac30b861317d2 0x27565858ba30a02 0x14c427483d509a9)) (q (w 0x199c2dd8197013a 0x19d45c586d50dc6 0x126c2508b4b0d8e 0x10ac5d18b0b13aa) (w 0x28643dc87a50a02 0x15b43f987f70fb6 0x13742a285690ac6 0x1bc50047b98ffe)))))) (q (q (q (q (q (w 0x224040828104f6 0xe2c3bc8c570e0e 0x22421c843b0c7a 0x1fda1c5c3930116) (w 0xd1442b82f718b6 0x10dc21c843b0c7a 0x1ffc2f1838a93ab 0xe2e31082751072)) (q (w 0x1d0c252891513a9 0x1d7c20384030716 0x1e9441c87ff0f72 0x10ec636438b8c42) (w 0xc5417245e38872 0x31ac4eac0cf0f73 0x1ffc1c5863d068a 0x10e421d84dd1072))) (q (q (w 0xaa462f438b8c42 0x10ec32285ed0c76 0x20e613a84350872 0x90c3a181d710c5) (w 0x1c943ed804910e2 0x5e427b8489090e 0x10d421c8403073e 0x15cc4e949f9880e)) (q (w 0x10ac317862d143e 0x1fda50cc613082a 0x159c2ad87db1652 0x15d42b9858b0fe6) (w 0x134431547f38a8a 0x2d4c44185730fe6 0x199c36d89b30e86 0xab43bc8a1906ae)))) (q (q (q (w 0x10ac203840313f2 0x184c20a84990fde 0x151456b8c790c22 0x1fce3f788390ffe) (w 0x9ea3fbc2c30ef1 0x34403086ad173e 0x26ce0f68081018e 0x1ab412381d304f9)) (q (w 0x33c06b806100e6 0x1de40f682e71366 0x1d7c2b683130fee 0x9d404084030fe6) (w 0x220a356c38b0c42 0x10542488a6f0132 0x269c1cc85730516 0x21f4317862d124a))) (q (q (w 0x20e43ff85fb06a6 0x1fbc35687a50856 0xe2e3c886210716 0x1ab627284c70fd5) (w 0x63c3a1827510dd 0x284c203840309ca 0x1e463f787eb098e 0x1ffc3c8827517e5)) (q (w 0x2a423c8c7fb18ce 0xe2c3c847f386a6 0xd1c54846218c42 0x9d4325883e8f23) (w 0xe2e1c587fb0c42 0xb4c134831b1299 0x1e940458081080e 0x31425d814c8117))))) (q (q (q (q (w 0x2240408a0104e2 0xcf4045833d0e0e 0x1d0c1cb834506a6 0x100c1cf8179031e) (w 0x17ac3f782a9080e 0x1ffc32687cb0c96 0x10d413a85e70c7e 0x83412040898876)) (q (w 0x187c24c86ac8117 0x65450d863f0ffe 0x1fbc32687cb0e4a 0x10d413a85e70c96) (w 0x31c41c580890876 0x18fc3ff87cb0552 0x10ec2f585e70c9a 0x2261c58275086a))) (q (q (w 0xb1c3e582a9072d 0x22416386530bc6 0x10d421d85eb0bce 0xb4e3bc838b04ea) (w 0x13da201c31505cd 0x269c1cf849902f2 0xaa4203c4350872 0x12243fd87ff0f96)) (q (w 0x17ac16986510c8a 0x10d413a838b0bce 0x16e2169c0890876 0x1f6c315846907aa) (w 0x121c1ff84910fd6 0x1b4c37584dd0952 0x10540c38a6f0cce 0xe7c56b89251586)))) (q (q (q (w 0xaa42158407134e 0x19443e582d30e4a 0x179c32287ff0bf6 0xb0c3af80890ff6) (w 0x10d421d838b0bd6 0x22ec3ed440784ea 0xb0c2038471090a 0xe2c2f584370102)) (q (w 0x1c9413a84350876 0x21aa040c77905a6 0xb1c3e5865318da 0x1c9415484390876) (w 0x17ac04087790fde 0x10d413a838b0bce 0x20616980890876 0xb82044c1d30451))) (q (q (w 0x73c5224275818e 0xe2e06582e085a7 0xeb2203c2d505ed 0xc7c43b442b835a) (w 0x10de42482fa886b 0x52a21cc32f0251 0x77221dc0d100de 0x3a003c0070d2a)) (q (w 0xe5a0eec2e703c6 0x39423644a9868e 0x179e1a683988bc7 0x1d0a310c5a70c3d) (w 0x2a9a356c4bb096e 0x1ab6356874d0972 0x1b4e272840d09d1 0x1c1e3d784bb0e71))))))))) (q (q (q (q (q (q (q (q (w 0x93a392c1b30299 0x1192057c0a9015e 0x7bc12580250042 0x2044ed84088ebf) (w 0x102604084088ef3 0x34c3d2c3cd08c9 0x1094016814c8f97 0x512212c07104f2)) (q (w 0x16745fa47db8252 0x20da3f5cc490c36 0x20404647ef8102 0x1fde04088c6811b) (w 0x216a3fdc0811225 0x20442c47ff8102 0x20e6040892a906f 0xada42cc0811185))) (q (q (w 0x20447542b78102 0x21ae04089c290b7 0x240245dc08111dd 0x2044d748c38102) (w 0x231604088c4918f 0x2872475c0811369 0x20450248ef8102 0x244e040896e9203)) (q (w 0x176a495c08114bd 0x20446b45db8102 0x25be0408b7a91af 0xb2a35ec0810d79) (w 0x20449b42cb8102 0x9de0408276926f 0x310a427c081109d 0x2045ed49af8102)))) (q (q (q (w 0x29e04080a69367 0x22e214ec0810539 0xf2c20440818102 0x13ac24884d49173) (w 0x16742d88a66936b 0x12dc20449c38ea2 0x8a60e7822893f3 0x412500c16d067d)) (q (w 0x16544234a0582ba 0x2a92509c61b108f 0x75c2914a198b2a 0x1f2e25c87ca9437) (w 0x21fa50ec0bd0205 0x16fc2044a1f8c86 0x2a9624c88d494bf 0x10225bdc44509c5))) (q (q (w 0x105c27f4b9f8b92 0x2eee25b8bf4882f 0x14825dec5631729 0x8740464bdb9172) (w 0x310e2ce8408985b 0xf9a629c381061d 0x16c41344c558822 0x315e2e4854284d3)) (q (w 0x14fa62cc5630a81 0x14f262dc5630b86 0x1fea373c5430dce 0x15cc5544c5f97a6) (w 0x319626c863c98c7 0x232633c1ab0239 0x1646334c6b80b2 0x2f4c463885a98cf))))) (q (q (q (q (w 0x31c6112854098db 0x217a639c2ff0c79 0x12ec5ad485f8356 0x31e62d986e696b7) (w 0xc2a636c31b18d9 0x235c41a4c7d8636 0x3206244811c98ff 0xe62643cc430ef9)) (q (w 0x158c5b64c89868a 0x6dc0d2808c96db 0xf3c0fe85229917 0xb2e11082ca991b) (w 0xf9a647c59b0a45 0xee42f58c91887a 0x1b6036814c9927 0x3a49dc93b18d9))) (q (q (w 0xbc1fa4c9583f2 0x12e45244c978046 0x4440d588589933 0x89c1be830e9937) (w 0x89c488808c844f 0x311435f862a844f 0x31661108c5886fb 0x187a64ec9b70615)) (q (w 0x328625d8c9f908e 0x270e25d89c30c3d 0x12ec651ca9b0c3d 0x1e245258792994b) (w 0x1dec5258770994f 0x12842b9837c9953 0x24942638ae90936 0x1e0c3bd85fb134e)))) (q (q (q (w 0x249c637830e9957 0xd400480370e22 0x32413b89990ff6 0x149c22c8cab0ff7) (w 0x30140888c5e98df 0x1e1406482771332 0x26666508c6f08b2 0x317e4038a4b0f85)) (q (w 0x2d3e1a68b4f0bcd 0xdf2637cca70f39 0x31ba655c49b0942 0x126431049999332) (w 0x17742e7853a98df 0xf7422c861d0c3e 0x1d14525873a8a77 0x1e6c5d78736995b))) (q (q (w 0x14ee4cc853b0f3a 0x2c224ccc42f1475 0xab44b14a3b86ae 0x14ea4b1c6d309d2) (w 0x1ad434c453b8916 0x14ee29d87948d6b 0x32be25d8a190c3d 0x2f9a64dc10f1935)) (q (w 0x5742354be7831a 0x14ee29d878a9963 0x140c1a48ad504a9 0xd262fc8333066e) (w 0xe6256ac0c5114d 0x88464e495592aa 0x32ce3e684c7193b 0x14ea65aca911959)))))) (q (q (q (q (q (w 0x7e44ff453b93aa 0x225a65cc1e7196f 0x7fc44b4cbb8196 0xa943734cbd83d6) (w 0xcf414d822a854b 0x5bc0a246e7861e 0x74c19e4cbf8fb6 0xcc6354cc1861e)) (q (w 0x13a41568a4c98d7 0x1afa661c39d0da6 0x1b4c66182ab07aa 0x1022661c42f073a) (w 0x12ec3104cc58b2a 0x33261ea873e998f 0x330c0c78ccb8e96 0x2f8431886030c0a))) (q (q (w 0x1b9a666c4c711ca 0x331c3c24cc19982 0x334612b81d4999f 0x3aa669c59f0c3d) (w 0x131c5b740eb8d0a 0x335e5b8824299ab 0x131c2458b6f0f19 0x11c43ce87990f26)) (q (w 0xab40cd453b8a76 0x1e5266cc3970732 0x26c0cc453b8a76 0x311427284e314de) (w 0x337615b828099b7 0x137c1cc4cdf8b46 0x14ee4ea853a99c3 0x32c4ff88e10ef9)))) (q (q (q (w 0x2982671c3150f72 0x33963e08a618c0e 0x18962f986250a65 0xc164ee8c2d0609) (w 0x277602b81ab0225 0x2342ef85dd1785 0x23dc43f88fb0c3e 0xf541f445df8976)) (q (w 0x30b666a87929787 0x127431585b50d8d 0x2a043a28b310cce 0x27742ef449d8da6) (w 0x220a2efc31b0192 0xd5404e8b31122e 0x2e1e3038b86922f 0xd343da8b670f75))) (q (q (w 0x23f46728b870c5e 0xe641aa849c970f 0x1d140c78be71476 0x201224ec46b0fba) (w 0xc2224ec49d08d6 0x67c0464ce58636 0x14c06289dd0226 0x114c2cf85ea818b)) (q (w 0x235c046885f0406 0x23dc2b680c511f6 0x266c3d985b30faa 0x1c0418d8a3f0c62) (w 0xc6c43b40c580ba 0x217e06589268407 0x23de0f181f3124d 0x23ee0f181f313fd))))) (q (q (q (q (w 0xc0c64b845310b5 0xc6c46b824f04a2 0x23264bc0f100ba 0x78412382b30582) (w 0x339e0e385348583 0x2652059c0b308d9 0x1b8c2dd499587aa 0x33c5e482e699d3)) (q (w 0x330c0bc811499d7 0x18c463586030c0a 0xdfc66688e517c2 0x33042638527068a) (w 0xc54293853b0f26 0x63c3a64ccd920a 0x11aa676c99b0732 0x299a677c4c708ea))) (q (q (w 0x12ec30f8595083e 0x2742744cf196b6 0x220c0cb839f19e7 0x2f2c5ef8a3b0b6a) (w 0x11d44d384a10936 0x245a67ac5fb098e 0xe6427486d3104e 0x131c23a839f1476)) (q (w 0x1ccc3b08827831e 0x3284666876c922f 0xc543a9879308ea 0x1e6c67a8792999b) (w 0x333618a878f199a 0x333406c8cef0f25 0x209c3c94ccd862a 0x333406487370f1e)))) (q (q (q (w 0x18846544ccd862a 0x209c3dd4ca98976 0x32b40c785e70f6e 0x209e66687b79952) (w 0x29ac5a78cf50f75 0x2d3e62f85fb134e 0x226a413cccd104e 0x11cc66a4c5f8ace)) (q (w 0xc54413878a995b 0x33365258788904f 0x32b40c7896312bd 0x2b5c51d878f0e6e) (w 0xb946508793098e 0x11d43c94963904e 0x258e41382e512c6 0x258c3ae8cf1122d))) (q (q (w 0x1e3c67a49178a76 0x1d124b1c7930f36 0x11d466ac807175e 0x245c172896299df) (w 0x159c1f84917904e 0x22cc1cc4963878e 0x229c459876c99e3 0x33439b818f0732)) (q (w 0x22ce48b80cf0192 0x1ede4598b4f0f6e 0x2ebc39e48b38f16 0x209c17288b2922f) (w 0x209c067878a904f 0x1ee43ca47b78f6e 0x209c0678794904f 0x32643fd47b78f6e))))))) (q (q (q (q (q (q (w 0x313c1a2876d13b6 0x1cdc3c98ca10f36 0xf142c984088ff7 0x2ebc3cd43c598be) (w 0x139424c8ca29167 0x2d3e3c984c708ea 0x1ee43fd818f1166 0x7ac00747fb994e)) (q (w 0x1fee3dc87fa9167 0x229c0c78c890215 0x32406687990e6e 0x1fec06787fb0f6e) (w 0x1ede5b882408217 0x1e2a3fdcbaf0fa9 0x1e54085c9d50216 0x11a2085c10b19c6))) (q (q (w 0x332a239c3d508e6 0xc241a28be11522 0x131c411849d01b2 0x1dc224ec7930636) (w 0x11ac52580d90bbe 0x42c411877b098e 0x1276085849d198e 0x46c18481791911)) (q (w 0x235c64b88d28bbf 0xc6c2ef80f10ada 0x12745e983df00ba 0x127629d810b0636) (w 0xfda2efc0330231 0x325e02e83c70ad6 0x15b446b805511a5 0xc6c64e48d380ba)))) (q (q (q (w 0x255264cc4c70216 0x88418d8745031e 0x326623a8c98993b 0xa9602b82a50119) (w 0x237264ccc991939 0x157e110855f175a 0x3c418d82a518fd 0xc6c183822118fa)) (q (w 0x127418d8bd30442 0xd1406242a58216 0x46c0d5819f060a 0x11d45b787c700ba) (w 0x225a062c31b098e 0xc6c4608119019a 0x2dbc3e389b700ba 0x1f4c3e684c708ea))) (q (q (w 0x32ca24ec10b0a76 0x1274460c7cd08ea 0xa96085831b054a 0xc6c08b89dd10b1) (w 0x234c5c3449d8192 0x4740d5808d17da 0x36406483df0636 0x2e1a46ec49d01e2)) (q (w 0x15c02e808d17da 0x127406c80f111ba 0x42c18d853b17a6 0x2e4401a88d291bb) (w 0x208c064805d0232 0x42c18d853b11ba 0x242c67648dd87be 0x335426389b70636))))) (q (q (q (q (w 0xa9408588dd19de 0x137c63c8bde91bb 0x88440389a712aa 0x179c3dd490b90ea) (w 0x474046817917da 0x11d4411805d18ce 0x127406c80f11216 0x2f4c64c831b0192)) (q (w 0x42c18d853b11ba 0x234c3e3449d854a 0x11d40628b6f01e2 0x14ec1ef87cd098e) (w 0x1f4c380810b0636 0x127446087d5122e 0x1e54085831b054a 0xb9c01a882c818b))) (q (q (w 0x772152c0cf0232 0xa940298033019e 0x42c062831b03bb 0x3164ea879d0a76) (w 0x42e33b82ad151d 0x3b4340868515ea 0x247421985b70996 0x215c4c4883105b2)) (q (w 0x32f417442a5841e 0xd4c1a6879e893b 0x153c1a982a48a77 0x17e43138532905b) (w 0x234e10586be9183 0x18bc2f98b370a29 0x242e2198a2891bb 0x245e5d486310c06)))) (q (q (q (w 0x25562d982050a7d 0x1962514c09919e5 0x3b434086850216 0xb5c16c815f0b6e) (w 0x215c60889891062 0x271a085c353041e 0x153c6088989105e 0x65c48b4681841e)) (q (w 0x2e1e2fd8ba8938f 0xf425d6cc250c3d 0x109c66243d18056 0x324088861f029a) (w 0x259c6524c258976 0x65c6614c67984a 0x1e6a63cc20b122e 0x1e1c3c984c7170e))) (q (q (w 0x1dbc13b8c209933 0x1e9c525879f10c6 0x9dc0fc89269843 0x2ccc60b4c9d85d2) (w 0x17ec5d484cb1446 0x328c64e87ba9947 0x20143bd8b811006 0x1f744038559054a)) (q (w 0x32424580f70fd2 0x31e417b42a586a6 0x247431886030c0a 0x31e641488e517c2) (w 0x131c1a984710d02 0xa9664c8c21054a 0x1d843b484c7170d 0x319c1528b878eaa)))))) (q (q (q (q (q (w 0x308665782a5818a 0xa444b8c510ee5 0x259c4318111029a 0x17ec66d84990f16) (w 0x1f342638c210faa 0x11c407b82a50f92 0x1e52088c0c90256 0xa960888c2512ce)) (q (w 0x30865788277196d 0x1ef4612ca2319b1 0x133c3be87951842 0xd4c152880f1336) (w 0x1ea43b187cf1002 0x3dc09581110fda 0x10fc4694111818a 0x138c301860505ee))) (q (q (w 0x18bc608891d0c62 0xab40c5839c854b 0x131c4e28c7891a7 0x1ccc3a2873f06a6) (w 0x1eba4e2c4710e72 0x13944308499175a 0x1fcc0c787a7098e 0x11c42458111138a)) (q (w 0x128c59849c5818a 0xa9407482f70522 0x11ac472891d0c62 0x334a5d6c4c717ce) (w 0x83c4b84c2188b2 0x2cc42dc8ae898cf 0x138c527843f0ae2 0x1bac2638499096e)))) (q (q (q (w 0x14fa527c7c90cce 0x17742ca85cf1606 0x293c30e861f0c42 0x30843e88c670fa6) (w 0x11c43e687a1067a 0xd941b187b30ff6 0x2f9c5d6834506ba 0x1cf43e687c7098e)) (q (w 0x27143e487a10eb2 0xf740888471018a 0xa4448b45cf8916 0x247431880e905ee) (w 0x1ea41a9868108d6 0x161c16a82a68ff7 0x167460685bd0f7a 0x1882153c7cf06a6))) (q (q (w 0x1df440682a713f2 0xe5c20a8c62854f 0x17ec492862d134e 0x1fec26682a7101e) (w 0x20041a9868111a6 0x1ea43b187cf0e8e 0x31423881110b9e 0x173e56385908223)) (q (w 0xbda310c9cb05ed 0x7fc48447fb8522 0x7e417449c583d6 0x293e0fc89089397) (w 0x1afa563c07d00e9 0x144c28a8adf0826 0x23a60f388e89607 0xa1c1458afd05ed))))) (q (q (q (q (w 0x2f9e1078b7c975b 0x29224fbc20f13ed 0x298a610c61b0b2a 0x5bc0934a638196) (w 0x269c6708ba8993b 0x20b2651c5fb06a6 0x1452416c3530d02 0x103c2e74ca78be6)) (q (w 0x32ce4ad876e8b9f 0x330c232818f0e0d 0x237430186050772 0x207c3188a3d17c2) (w 0x1c1e2aa87a7098e 0x1bf439c8bab16b5 0x1dba46ec33d03a2 0x23740c784e518de))) (q (q (w 0x32cc3d58707068a 0x182c525879f05d2 0x3143d384c7103e 0x3143aa8787019e) (w 0x11d463c47078222 0x207e1a98793098e 0x11d454282a51269 0x12643a2874b098e)) (q (w 0x245a152ccd30976 0xaac26384751052 0x63c469839d0ef6 0xa961a9895b054a) (w 0x2c0a46ec4bb19a5 0x18c42f986030c0a 0x1d2426388e50aaa 0x303420449178e8a)))) (q (q (q (w 0x139249ac8050ef6 0x12dc49a84c708ea 0x245c0c78c9f0932 0x33c17481d71942) (w 0x245c6548cb4922f 0x20b440f80cf054a 0xa96383835301ee 0x1afc37584410ccd)) (q (w 0xa44297881f8b72 0x20a4234863109d2 0x17d4301860505ee 0x11d426383531752) (w 0x270c399818f122f 0x1c1c152875d0ec2 0x33c62682e8854b 0x328c40347078f0e))) (q (q (w 0x82c4e38916926b 0x17ec17b87f91052 0x131c23a8ba90bea 0x3dc416893506a6) (w 0x3141528b870e0e 0xcf464e8342854b 0x1f2c1308408905b 0x24d613b800f067a)) (q (w 0x16240178b570c1d 0xd0c053833b04f2 0x1f2c037840904c2 0x9dc0648935001e) (w 0x127401788ac814f 0x1e2c174833d014e 0xd7424c87b308ca 0x11d46278cdb068a)))))))) (q (q (q (q (q (q (q (w 0x1f542fd87cd098e 0x3dc09580c9195e 0x1c043d087c90222 0x20b21a1c0c5054a) (w 0xf4c31047c984ba 0x11a448e86310fa6 0x188623a84c70d02 0x49c01181650229)) (q (w 0xcf451081d1001e 0xd743d9833f05d2 0x1e2c0678621068a 0x1c043d081110f9a) (w 0xd0c06282a50eb2 0x153c340810a854b 0x32dc174410b86a6 0x1fb407b810a8687))) (q (q (w 0x1f3c3b180c50f52 0x3143d482a7054a 0x29c3de42a7854a 0x1d1c40084cf184a) (w 0x3dc3f685fb0e16 0x29e1a9899b0efa 0x269c5d184151551 0x29c5a98611072e)) (q (w 0x1df45c0880b0c5a 0x42c40685fb06a6 0x203c07b87ed0ec6 0x1ea43e78795054e) (w 0x29e0628111054a 0xc8445b8c011355 0x4461598c2a8217 0xb82152c321165d)))) (q (q (q (w 0x300444b42a791ee 0x2742754621916e 0x25a2340c197073a 0xa8419e48ad8a8e) (w 0x23de08587868543 0xa9605382a51949 0x24d6067832105c9 0x1fcc05382a50e6e)) (q (w 0xa9605380c511ee 0x32620eec32103b9 0x1d323f9c2a5018a 0x201c48b818f165e) (w 0x42c65183210ff2 0x29c06282a50fe6 0x1c0446d878b0217 0xf7a085c0a70216))) (q (q (w 0x236c3ca42a58a4e 0x29c08587f38e16 0x42e0238848814f 0xcf430f82611775) (w 0xd141a387c50b4e 0x236e0c783990f0a 0x1d3a47bc8691265 0x3143d88ccf11b6)) (q (w 0x236e05387d71022 0xb8248bc32119d5 0x32e065896983fe 0x1e124e1c2ab17dd) (w 0x2ccc4e149c792b6 0x245e5a589170ed6 0x184c30b85ff0b1a 0x205c3fe8b0b1746))))) (q (q (q (q (w 0x3143d88811138e 0x236c40e879d019e 0x271a4e1c0a70fae 0x2e8c48b49c7819e) (w 0x126c4e388171616 0x1ff43ce89c30942 0x236c40e80c50f62 0x29e05388110fae)) (q (w 0x31630284c50c5d 0x187a46dcb710209 0x16cc2f549178b56 0x271e14785329387) (w 0x199c51986cd16f5 0x288614f85ca8d9b 0x1bba51ec31305c9 0x1ccc3a8827701a2))) (q (q (w 0x2a161058b629497 0x13aa25ec4bd122d 0x15641214917881e 0x168c2f84b038092) (w 0x2d6e0fe8cde96af 0x2dee3d783130ed1 0x147a5c3c57b0d7d 0x29943164be183d6)) (q (w 0x165c2044a6596fa 0x30960c886729803 0x1d440fc81e70ddd 0x78c0f988a49857) (w 0x30ae6158c4d83da 0x31be39981f30de9 0x93263cc0570239 0xb742fc424d9682)))) (q (q (q (w 0x2d0661582e285bb 0x9dc5738a4f05d1 0x3266024824095cf 0x9dc0a6806f114d) (w 0x328e072877a993b 0x66a559c17f1565 0x1f407a419b82aa 0x1d2c5738780994b)) (q (w 0x32a658d879295cf 0x1872657c2a90bd1 0x310c3ba4cb3896a 0x16ae2d58c089887) (w 0x1b9a0bfc17f1849 0x2b9c3e046e79402 0x294e5298104984b 0xbe2159c2b30119))) (q (q (w 0x62c1cf4cb595ea 0x330e02b8246997b 0xf42044c29b0111 0x167c609429b8842) (w 0x167e2d38c0e87a3 0x2b5213ac31f04e9 0x156c5bc45a7818e 0x26be32389ae95ab)) (q (w 0xb0220bc4ad082d 0x152c4fb42c1801a 0x1886190862093ef 0x30125adc00916b5) (w 0x10b42e74b7984ee 0x173e219881e885b 0x2d7a137c07d04dd 0x2ae436645578aae)))))) (q (q (q (q (q (w 0xe5c04c819a8d9b 0x22dc637419b8732 0x55c48e82f8903f 0x30ac170415b82b6) (w 0x2bf657e89729573 0x8b2090c4150241 0x99c57c85870546 0x2be60b380f2845b)) (q (w 0x10225afc0d313f5 0x42a25eca57097a 0x16bc204410b8082 0x22e423280cd001e) (w 0x3ae32f80ea8b5f 0x32f252bc0cd08c9 0xf3c52b4c05855a 0x303e325893094af))) (q (q (w 0x2f6a609c4a70b1d 0x12bc6074bdb9866 0x2bf44aa82fc981f 0xef41f4495581ca) (w 0x32f6248846898df 0x2422662c58d1685 0x35c4fe4cc781ae 0x334e069814c9997)) (q (w 0x14c266ac0e5100d 0x27fa66cc5730a0e 0x168428e4cdb81ae 0x19c4364844699c3) (w 0x33ae20a86c299c7 0x269c20a849118c5 0x211c41f4c63924a 0x30866248c20907f)))) (q (q (q (w 0xfaa676c2d512e5 0x192c6594cef808a 0x33ce4b988029967 0x25ca570c58d15c1) (w 0x24440794cf5922a 0x8c44f4cc19982 0xfdc1f880a900be 0x2f1427443f7878e)) (q (w 0x131c596489f8da6 0x33de0f6832a978b 0x21ca592cb2509c9 0x8444ba447788ee) (w 0x84617b82f90426 0x29ac33a8a7306f9 0x237e02e88de90e7 0x237a539c00913f5))) (q (q (w 0x18aa46fc3210ada 0x7e466e49c39386 0x1fe266ec00900de 0x185a3fcca6b0bf6) (w 0x3446204a6b8b1a 0x33e606889ca9883 0x1fbc04684b300d9 0x1b613182670812)) (q (w 0x25e2131c1d11345 0x1e3c4414267812a 0x25e60b08cb08f1f 0x1eba658c1c30fb5) (w 0x33dc1724cfb868e 0xd1c3d44cf785d2 0x2f241714cfd8f7a 0x2f4c18986f699ff))))) (q (q (q (q (w 0x1dd42d88c429a03 0x2344618bbe8b63 0x1440f78030977f 0x22be31f88ae80a3) (w 0xe0c19e829f0c79 0x1e16c80069887 0x340e0a580a1028d 0x1b9a682c29d0a45)) (q (w 0x278c32286370b86 0x34437846e78702 0x31964d18c6481a3 0x316a0f2c1e50491) (w 0x22e46704c5b8442 0x2ec4159824899c3 0x2ec613b89fe8567 0x17c214ec29d10f5))) (q (q (w 0x2545b5487b8b42 0x341e082839f0732 0x260a684cc2b10c5 0x342439a498385aa) (w 0x39423e8d07030e 0x1db43bb876f0ef6 0x2ab61a88aac9a0f 0x1ba621986e90b75)) (q (w 0x2812685c4110a21 0xc44183415382a6 0xf542a68534940b 0x6e464580a69a1b) (w 0x32060678c809a1f 0x53c1cb8285055d 0x28f2142c6010662 0x59c63d4d1181aa)))) (q (q (q (w 0x1dca63dc0870712 0xc3c1a28d138732 0x17246394d158456 0x1f2c2048d1518ae) (w 0x3c26c80f303f2 0x320c03d807f00fa 0x123c1ee8d1102f2 0x1f2c5cf40f392ce)) (q (w 0x5ac63d800f0c7a 0x70a5cfc0830712 0x320c2478b9f01e6 0x2b3c11540f39a22) (w 0x320c689422b85fe 0x3ca567c34502f2 0x3ce5678c51062a 0x3cc3f783990e01))) (q (q (w 0xe1c1a281791906 0x314467c86c481e7 0x14e23f7cacf0d8b 0x25fc1ef87ef1646) (w 0x14e664d8af901aa 0x136431e85d30c71 0x70c05280ad07ea 0x326c06a897f1906)) (q (w 0x12e452f47ef8a72 0xfd4005805e94bf 0x170c2ec85d318f6 0x297c232853900fa) (w 0x67c0b5863d0c72 0x18f202fcd1101aa 0x119426c853994be 0x3544bf805f0fde))))))) (q (q (q (q (q (q (w 0xfcc2b083de80bf 0x29405683df87f6 0x11940a187b91962 0x50e06a897f1906) (w 0x11643f7c1291a05 0x320c0a18c9b0386 0x3544bf83890702 0x5c4115830e8287)) (q (w 0x24445cf81451292 0x344a115c0870712 0xd141c087db02f2 0x116411584d90a72) (w 0x320c0fc84090052 0x28f443184b90962 0x2252115c96701aa 0x126411589fd11aa))) (q (q (w 0x654397422b8976 0x1dcc6898617101e 0x7442df85870b12 0x12ec24c822b18a2) (w 0x12e420487b910c6 0x136429c8381068a 0x8ae64180d50962 0x514187802911a1)) (q (w 0x14e40b5817102ea 0x35411580830712 0x18043b8417590c6 0x120c396422b8c26) (w 0x24242a3885c88b3 0x1f6e1898bfe8a73 0x2ada468c22b0f05 0x2b0c250849b14ee)))) (q (q (q (w 0x1df43c1877114f6 0x2e8c3bf49498e32 0x23444a4878314bf 0xc5418987730ea2) (w 0x24440e88c6491a3 0x23464688381067a 0x20c62981c3129d 0x3c01a803700f6)) (q (w 0x218c4688c5119f2 0xc540ba8c8301aa 0x25260b2812891a3 0xee41de897f0ee9) (w 0x2bdc2fb81db0a2a 0x124c503846b0692 0x29dc53d8ac30922 0x18442c5858d0d86))) (q (q (w 0x11f42aa86010456 0x1ddc3bf87510ee2 0x1dec38c87730f06 0xc4c64180d50256) (w 0x253e46884dd062a 0x277c09480f3028d 0x5d406a800f0106 0x2174466890881e7)) (q (w 0x1024362803718ae 0x25fc1e183b9001e 0x218c0eb81f901e6 0x234406a894f18a2) (w 0x89c014872481e7 0x3304036816d001e 0xcf419f891113be 0x2344079838110c6))))) (q (q (q (q (w 0xc54189817501aa 0x31044ef88b280db 0x3a079c38110c6 0x24452416d9882) (w 0x5b60368c4b02da 0x1f94362c0491785 0x1c963b4872f100e 0x1c643a886c50ee9)) (q (w 0x315c41987810ef6 0x15141dc83c707ba 0x9ac2c18be10a46 0xc4c1c382ff03aa) (w 0x7ac62580f3062a 0x18da362c06d02da 0x17364c786450b9a 0x315c2a1829f04d5))) (q (q (w 0x24cc11283dd03aa 0x10242d0852284d7 0xf1c61a48b39172 0x148c2e6852091a3) (w 0x19145c9830e8a43 0x161c31e863703a6 0x1f020e9c5190b7e 0x18043dd87b51a1a)) (q (w 0x206228cc6110be6 0x75410285190e4a 0x74c28f85890b06 0x20cc2eb85210772) (w 0x1b1413588b311a2 0x312c079816d03d6 0xc4c0ba80d500da 0x50c02f406d862a)))) (q (q (q (w 0x109c4c7814d00bf 0x187c18a80d5083e 0x3ce0ba861d0c82 0x5340948029158d) (w 0x17c4c74143828e 0x28240a1861d0c82 0xc54204859d0b06 0x5d443180f30c3e)) (q (w 0x1fbc463405f81aa 0x340e7830f0712 0x2be402f802f0402 0x16742c18a090286) (w 0x187c25e80f30812 0xc4c0ba80d510c6 0xb94036802f862a 0xd42ef405f81aa))) (q (q (w 0x5b65fe811881e7 0x18420bac2311a0d 0x17ec6028b53198a 0x9ae6158a9483a7) (w 0x17f40b0809d1105 0x2cfc2758a81081e 0xa245a986170c26 0x65424184a5163e)) (q (w 0x103c2fe8882897b 0x2a0427586170c26 0x65424184e502c2 0x30c05b85f88a33) (w 0x2de08081050026 0xb02290c56916ad 0xa2459842c18432 0x26622e6c62b0c62)))))) (q (q (q (q (q (w 0x177e235846901d2 0x1f32362c4c713e9 0xa34316472588fa 0x532198c35f0662) (w 0x3374037843b02ca 0x1fbe1e184088877 0x308a459c3131205 0x9fa468c96f04b2)) (q (w 0x30a2481c2611202 0x218c38a49118fee 0x23c616a88f09267 0x5324a7c4d7188d) (w 0x33642c7497f81aa 0x263e3088613082a 0x277e2c985a10811 0x181c1a68beb0c5d))) (q (q (w 0x131c2374a818e3e 0x18b46318396956f 0x18aa563c5fb1336 0x9dc38c4acf8982) (w 0x2d5e1a68ac69647 0x2e4e2fe858b0c1d 0x225a5cfcca500c5 0x2d8a5e1cc5119f2)) (q (w 0x26244fb82fb0526 0x5c419f4beb841e 0x5c64618bbf0c72 0x10da5dfc5511931) (w 0x41221bc2d50d22 0x2d9a5fec0450326 0x170c5ee4b678982 0x2b263038ac897bb)))) (q (q (q (w 0x136a5ffc64b107d 0x213c232417782ee 0x200a427c4870fde 0x5740764c2381ca) (w 0x1fda076c2fb05ee 0x30d61db83af036e 0x7fe1e781ff0a45 0x10fc32c804107d5)) (q (w 0x39c4be88830ce6 0x141c41782fb0526 0x14dc26485f70a12 0xf542398d0d133a) (w 0x802020c559041e 0x2f0c3b94473839e 0x1c108482f8f16 0x14044948511003e))) (q (q (w 0x193430d40078a8e 0x2f0e23e88048423 0x10242b785bf0bd1 0xaa424c84171132) (w 0xe5c309864502f2 0x2b1c2c4881b0732 0x18043cc80cf0c22 0x2e3220bc2310912)) (q (w 0x10ec0074b8d8c96 0x309430086110b12 0x1c3c3a58c5101aa 0xd2c20b872c8877) (w 0x18442c6888314f6 0x2e8c3fa860114ee 0x238c64a44179026 0x206a612c70f05d2))))) (q (q (q (q (w 0xb8c0e9832b1412 0x61c0f3825d0732 0x33c06b872d1212 0x2d4c20b87c1184a) (w 0xe4c3fa8c051746 0x204c3cc843b0462 0x30145778398882f 0x206c3e086e70f5a)) (q (w 0x185c4d386010b1a 0x1fd45d18b530c26 0x1cb40c387810462 0x204c3c084170932) (w 0x2bc44718a4e8877 0x1e6421d86e7819e 0x1ee63dc87ac8877 0x220c3968b0b019e))) (q (q (w 0xe6414484bd0f32 0x185c2c68c05073e 0x1fd421d880d094a 0x10ee4098b531746) (w 0x1634441834f0f71 0x1ee65d187f50c2e 0xe5c3dc8499082d 0x20343cc80cf16a6)) (q (w 0x204c0c5817d031e 0x1ee621d81870e5a 0x105c441849914d5 0x204c5d187f50556) (w 0x62c0be880d0f72 0x1e045a9843b031e 0x10ee4cc846e882f 0x1e023dcc8d10291)))) (q (q (q (w 0x29c22c48cf919e 0x1bc6694459901a 0x1a7634e8254949f 0x81c19c862d0afe) (w 0xd7416a85fb16fa 0x7e40f389088673 0x1ac136884c95df 0x482136c913011a)) (q (w 0x184c05c8493025a 0xccc0a783990c22 0x18041a382d505f2 0x31b2096c7f50243) (w 0x53e18d82191986 0x2422625caef0f01 0x2a42631c1e303e6 0x33c39684bd897a))) (q (q (w 0x18fc40c8c6305ce 0x17c3a587d30626 0x18fc25e881898cb 0xb9c0678c738e5a) (w 0x31ca63dc05f0e96 0x17c3a58c7b062a 0x20644e2841698e7 0x31943b38c730c7e)) (q (w 0x31963e9805f0e96 0xc5420b89c51089 0xd14154839a98e7 0x24220a7c94d029e) (w 0x31cc3b3814f0716 0x1f4c40c8315031e 0x1f4c639876718c6 0x17c3a5414f9032)))))))))) (q (q (q (q (q (w 0xe2a0a7c14f0717 0x20640a7872d097a 0x206c6328a130fa6 0x35c3e48908829f) (w 0x1e043e08aef05d2 0x29c396812b14aa 0x53c3e984dd0c46 0xe2e6128780829f)) (q (w 0x53c1cdc74b01aa 0x20645c68780829f 0xbfc19e47c9882e 0x1e0443c825d03aa) (w 0x312c3e48a550f82 0x206c0a7880d0ece 0x3543a580d71212 0x1f4c1c580cf0e5a))) (q (q (w 0x1f2418988b68f93 0xe2e1c580d71212 0x1f264e2829d0f01 0x18dc29185bf1171) (w 0x1e041a286450b46 0xc5439681870732 0x1c3c3e4886905ce 0x17c3a5814f101a)) (q (w 0x18623e4c7d30716 0x20342578641108e 0x1d9a0a7c38b029e 0x53c40c8417119e) (w 0x1f4c02f874b0f92 0x53e6258a950716 0xedc1d883750101 0x1906327883e8717)))) (q (q (q (w 0x1e02327c0d705c1 0xb9406b890911c2 0x20fe15e83ae8f93 0x17ec3e083711035) (w 0xa1c1ed48698c02 0x6a45c184da919f 0x194444c84f5106e 0x1cb244cc44f090e)) (q (w 0x24263e4831f1786 0x2716070817b0201 0x2664359820b16b9 0xf42368b8d87b2) (w 0x2a8c4e289470206 0x61461d4bc381ca 0x3845b48100984b 0x30ee04c8a6c96d3))) (q (q (w 0x273a625c0e51009 0x3040ce4c638b12 0x2d8c4a3868f020a 0x133c4cc86771092) (w 0xdc43fb881b011e 0xb6416a820b0f82 0x178c4b982fd08d6 0x3941c987f50e1e)) (q (w 0x67626e8767068a 0x20e4259894f0811 0x1c3c0da83b30bb6 0x2424402819d0ca2) (w 0x1f2418e831f0e5a 0x11b2259c14f0f5a 0x12cc3a545db9332 0x20140728767184a))))) (q (q (q (w 0xc7418f872d1212 0x12ce0a787ad0f92 0x29b405f80c1086d 0x176c02481050206) (w 0x33b41ac835b0966 0xc743b383930fea 0x2014072890909ba 0x1eb43e4831f0e5a)) (q (w 0x5c21acc81b029e 0x1c3c41b83b305a2 0x2424402819d0ca2 0x1f2418e831f0e5a) (w 0x1f0440d814f0f5a 0x5c640d8b8306b2 0xecc1acc8651071 0x674328870f036a))) (q (q (w 0x242448c87c1063a 0xc7c396880501ca 0x1f240b8814f0f5a 0x269c24c8898886f) (w 0xecc1548b030fc6 0x213a259c6510e1e 0x41402487e31872 0x75c2598179106e)) (q (w 0x1d2c5e180bd05d2 0x5c448c87c1086e 0x242440280e5033a 0x1d9c18f872d0e1e) (w 0x53c3d687c9063a 0x2e3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,17946667281373004683028347791201214480),(23,9408978990014704033949),(32,255044967790932804413021413417),(38,193140408490553001469529890820),(40,59243748495756043683463301),(42,1044945627757355141),(47,140200014946461),(48,900803498022609028),(49,900812294115631236),(54,9408974486415076663453),(60,1824000733125787664),(64,869292046204256390),(68,100067035119783),(69,3837386664484639416328),(70,95668115996806),(83,139653010686105),(87,8560230603689764896913),(89,396364600662204435),(91,683379777538986330742491127830),(98,69825498669118),(101,1031425481885556869),(104,9371761230047985442942),(117,16321753078515690612342788),(118,84023517550922875531362322),(121,972878684850651271),(122,12215107735),(133,193140711054053807001964789769),(134,455615133428830169469295992983),(136,6899870508621260685452),(144,562992838737354807),(150,8486065279939270631479),(154,4612122903327317114900),(160,121506639339669),(161,544755279365331172319833596052),(167,126456119599206),(168,436899747295649815),(169,396351403905458184),(173,571991241227755547),(180,12550676639),(182,7969822202239789465736),(184,8486515689937571913830),(185,101167352037535),(186,819749701523349529),(187,17047478463),(191,14462598670296438546457),(204,193137990638882247014594314256),(205,237713202408993703785947955224),(233,2576175536713844302317097444515869),(238,118759403888793),(242,70126146975193350909771939),(255,129757741490309),(257,100617462030489),(264,16980476097),(271,71939609518613187676946601),(275,69822365989273455750676614),(276,819750800968704165),(277,102266125131868),(278,584378731420946396319946408099),(279,1035927981531652258),(286,4095645584566042001416),(294,574464631308560197744541761685),(305,131403183644837),(307,5497526077672837554193),(308,76473302901271258052518050),(309,106115154485288),(310,3914965619794043018649364512088198),(311,4219248810406530747288944932692101),(314,869294244891959449),(315,102815948365981),(322,309508586273183539191775297552),(331,8707800064226497896588),(332,1076457628526428294),(333,125357748953229),(334,125905692557461),(336,102816082641063),(338,1630311),(339,828761848581095510),(343,2877912777171883245584),(345,574459795199453369606232850566),(347,97318390186118),(352,55617339989819574940057736),(357,69822587350213336656715910),(361,828762947824410776),(366,67076786446355),(373,1153061707239194696),(384,1040434329870999715),(386,57430765657765662059315344),(390,7010591510957521100953),(408,572024226845179951),(412,314474552673751080640507617306),(413,71333670855769177309012108),(417,8264956591673061834848),(420,20272775652228229230524936322814263312),(428,7121298999197304070278),(432,4685869343927108313108),(436,311984466277949306299178270736),(446,38387896255756103330775116),(453,77378373727311667160940678),(461,126455984734236),(469,106115087179830),(482,1876169),(488,15906676860),(491,179226167279687),(492,179227241021511),(493,3763523139640452431888),(494,1638599),(495,972891882211803272),(507,70126147119322284827148440),(512,1824016129241759820),(513,824258248618221716),(515,34088820334630),(516,1917132),(523,69521646906144821977882653),(530,61963942288379895728021637),(533,7121298997547969519769),(534,558506284291932241),(538,12953493657),(540,10604470331),(541,2069038538899434124009431923605520),(546,1513254010118275088),(547,1513262256791060496),(550,1153052360249286801),(555,1008921229187940496),(556,9371981940516935483481),(558,129757741818020),(569,8412490009117648527492),(571,4685909894469454659609),(587,10404391531424638001170),(590,1031429879932026944),(596,35738087776304),(606,563003284097572889),(616,12913153249393756520478),(617,12913288357932669026334),(618,12913288357382577635358),(620,15034212510),(621,17047478430),(642,30529029805962833669799940),(645,14499618279578013556770),(652,2535541388632694724605089060954128),(656,9445764404414980137129),(668,1035953269493497961),(669,837769594772398143),(683,255046176347754480025188245529),(687,8523427186985137283208),(700,1044961020786155693),(704,1153061708246114494),(711,4021867644610805350476),(719,15906218108),(723,89070979195029),(725,1139541013557977260),(727,70730610047152242583347334),(728,139104127352904),(732,1648378493627318318),(733,1648386740300103726),(741,1144045712696983726),(742,314470018906865200539743010832),(743,274854729019146898384798203934),(744,8818575088861592231974),(747,126457260343401),(751,252568181017997329591599218704),(753,396364600662482969),(755,69823350923296),(784,864790645600100416),(786,4686026994657910317094),(800,16980385985),(807,101167217803397),(810,450380305984012292),(811,1751958535203831884),(812,216056316706820),(813,27202085455049552476389380),(814,218255339962372),(815,220454363217924),(816,1806001730732277836),(817,1783468336479453200),(818,224852409729028),(819,1842015131635269648),(822,3219725),(823,3350797),(824,1751943139087859728),(825,1765453937969971216),(826,1769972933713313868),(827,1805986334616305680),(828,3252551),(829,193135270371347692210505252868),(830,3252501),(832,3579082729848245305361),(833,3252503),(835,3219739),(836,1058441031329284259),(837,3350811),(838,869299193969320086),(840,32439284260889),(841,3219749),(843,3252519),(845,3350823),(846,4095654622002202107938),(850,1819489437118480400),(853,3350847),(854,128657692524572),(855,3252549),(858,2679079),(859,3285319),(860,126456052408487),(862,77380661335255885706281094),(863,4095654622005155168302),(864,1783483732595425356),(865,32040076413534073967443996),(866,4685909892270431592473),(867,1837526928123871308),(870,21103644608691702721597055422102224912),(872,33551602663467881345884206),(873,436900846807654432),(876,401132468977764085492573405188),(878,15705145479),(883,1035927431708614758),(884,4649079464410648657936),(886,109962035494984),(887,92369849450536),(888,139648849444990),(890,89070911914012),(895,837765198806908986),(899,12215066678),(914,105559089479705),(928,386269332112014665571836854288),(929,128656551936028),(943,574470677118281420653844545669),(956,112162938249389),(967,54405572997767690279174160),(968,436884901942714397),(978,990910679035838597),(987,257520848090868980952139612177),(988,544751954856225219438200324230),(996,126456186708070),(997,118761014403205),(1005,824258248953725061),(1013,1153061159563534462),(1015,15705120965),(1017,123156644962400),(1019,869299743993495686),(1020,16912474191),(1021,499933647189983279),(1023,633902376256387104910263689350),(1039,55617266184826682098384924),(1040,10201342041),(1041,15034024025),(1042,13422567513),(1043,1008906932113801312),(1044,436897548205482015),(1045,436896997308817433),(1046,12550750364),(1047,12886188096),(1048,4058752127206357917737),(1049,13423018073),(1050,8523224525002375504008),(1052,106114751643782),(1053,32439284318230),(1054,8389492795),(1055,1153027620231119023),(1056,32039854985043495507607556),(1057,12148047893),(1058,101167217803417),(1059,2072813),(1060,193135270371347694958948777988),(1061,77379960349964539975245969),(1062,8707732492637753811089),(1064,53330676531225),(1065,4058752127205888016406),(1066,127558718234797),(1067,463904850171019305),(1068,828762947555868816),(1069,7010586999660439797894),(1070,125355198283876),(1071,815240603264786518),(1072,4612122919274195189789),(1073,12148048029),(1075,10805059646),(1076,8486371573646226317414),(1077,9408708775135029731462),(1078,4058752127208773836841),(1079,16980476061),(1080,35737349365785),(1081,2576168109073645564602134200680478),(1082,572010484896292886),(1083,12349513881),(1084,125906430894253),(1085,9445777926760882086064),(1086,69823350890544),(1087,17181941917),(1088,828762948092846232),(1089,32039854985043496313012240),(1090,572024229194063927),(1091,14966554779),(1092,125906229297286),(1093,9445804950007913652393),(1094,833265447134036008),(1095,7416419879478747119752),(1096,1049448671051579432),(1097,1157564200911634496),(1098,102265454100538),(1099,105563988983872),(1101,129757943210185),(1102,1026920232185536612),(1103,117269383594356077916061712),(1104,1044961020786090153),(1105,125907571679401),(1106,11544051844),(1107,12080922756),(1108,7121258459103539544200),(1109,1153049062788432048),(1110,60480052568134),(1111,17114833069),(1112,15369576612),(1113,1031424932129874068),(1114,140200686084250),(1115,101167217844387),(1116,15705350341),(1117,1148524020670529670),(1118,8560158545546373832840),(1119,869295345141883030),(1120,38387232159456449800847398),(1121,1148522920890466438),(1122,105015240040582),(1123,1148522920622030982),(1124,53199119402195294268555396),(1125,1153061708111552695),(1126,56631627382820),(1127,30830781559936236193562640),(1128,58337570657900681810362502),(1129,292768063391244305),(1130,8389361723),(1131,97318121750662),(1132,828761848581095558),(1133,29319919509874975954878481),(1134,16980418717),(1135,905323042515001497),(1136,101167217877155),(1137,99517413482644),(1138,572024229395619902),(1139,1031425481348817032),(1140,8707705475438841536675),(1141,869299743725060230),(1142,8560118009301034098824),(1143,58337570702943275355152518),(1144,6051266209990364848183),(1145,1031445275444060308),(1146,7416311779893550694536),(1147,1040457421494329478),(1148,1148520721666203798),(1149,1008905833676054624),(1150,98964570120287),(1151,9371810715761507786807),(1152,58337570675921678262050950),(1153,584378730055887329916898869382),(1154,102816619552941),(1155,35736275525641),(1157,4095654622002202001424),(1158,140204713017537),(1159,869299194036560032),(1160,8744815142966182150278),(1161,869292046472691846),(1162,8389361715),(1163,4021827107815978278944),(1164,69822948237334),(1165,9445881511201578803369),(1166,69825297104947),(1167,571991241496346666),(1168,3837319124235667931153),(1169,35738288791561),(1170,8523849836),(1171,10872717398),(1172,59380540940324),(1173,9445602261084834889862),(1174,129208187396292),(1175,129208187412678),(1176,140754468774108),(1177,815241702708314136),(1178,12148088985),(1179,797232802361991302),(1180,311984466314865314643757482000),(1181,77380661164113053021970585),(1182,3800358072196287201288),(1183,8389492835),(1184,563009334029361188),(1185,1143983578275848215),(1186,554002134774620196),(1187,328785314464317460),(1188,12483567771),(1189,8707786537483153735837),(1190,855785096552456355),(1192,3246955742287815188500),(1193,3578997135614385790996),(1194,574474000999981850562608422937),(1195,35738288889881),(1196,129757876101284),(1197,125906229502100),(1198,125907034874025),(1199,53330676416541),(1200,1040435979876753577),(1201,1031443075883933894),(1202,14966800539),(1203,12349513885),(1204,1031425481885515909),(1205,1153051260939010159),(1206,3579082729849251667993),(1207,869290396399935622),(1208,463926292795432998),(1209,391847256133091353),(1210,193135270555792614949463916548),(1211,31133492715770148257153028),(1212,48384350609439),(1213,855785096552505513),(1214,31435650374687562276347921),(1215,990891434562527372),(1216,139646433173529),(1217,391848905669009433),(1218,1153027619828375712),(1219,9445800448059164459184),(1220,463904850170945558),(1221,68727664812061),(1222,68725986779165),(1223,309521885896230007989437317190),(1224,76771438561934724940693533),(1225,140203303690438),(1226,680100174488068169),(1227,3247018800378709966856),(1228,3763460089245669244944),(1229,69827377741886),(1230,436899197540294726),(1231,905324691513983121),(1232,106115020169379),(1233,131403183644834),(1234,9445602264933326987424),(1235,8523849820),(1236,71335072974976156246933652),(1237,100066430844982),(1238,62870636635070971071570060),(1239,1148524020200898694),(1240,109962438172777),(1241,77380661164109754017226886),(1242,7099155351487940967603626408411166),(1243,83019436851287),(1244,131400163344446),(1245,131404458352762),(1246,9445602257235738886297),(1247,1153027620231053345),(1248,9445881510651823202480),(1249,71335183583358810579746910),(1250,3246874671996763054100),(1251,4058752127208773902383),(1252,3247018808627597598759),(1253,99517413359749),(1254,9408902454662783312048),(1255,69827377856604),(1256,1153052360450637933),(1257,38387305910397901178519568),(1258,12282405017),(1259,104466155290780),(1260,140754603040958),(1261,129205368479917),(1262,55616823408919120069165201),(1263,1941733),(1264,923333592666693794),(1265,104466155413667),(1266,5719941592802364574673127533150226),(1267,486445941139071012),(1268,1058442681066487971),(1269,3837386668332527419400),(1270,6789181034780523896965),(1271,56218297500276246609862664),(1272,391843407506751513),(1273,140202632265839),(1274,423386749323370521),(1275,495452590638030889),(1276,16980459741),(1277,89070643478552),(1278,138549337817212),(1279,123156175028320),(1280,104466155241623),(1281,55617303037778584380014728),(1282,869299193969549478),(1283,67076987772963),(1284,140200283398314),(1285,109961364119641),(1286,123158725328985),(1287,1144024266716463193),(1288,900819991233503286),(1289,2097405),(1290,15033630809),(1291,89070643478617),(1292,139104127287360),(1293,129757741613093),(1294,671084724667727880),(1295,140204712665245),(1296,1144045712696983723),(1297,32439284391977),(1298,864726316518416407),(1299,314460346208932596312183013380),(1300,436900846807425041),(1301,2875675),(1302,3837107435809445978117),(1303,14623090117770467913338498048474644484),(1304,3579064689608527872017),(1305,38387305919409498479771664),(1306,752158315127275528),(1307,463926291855884326),(1308,463926291654434857),(1309,69825498456095),(1310,100617462030484),(1311,572010484828979259),(1312,128656552149046),(1313,1008892082800304153),(1314,101167352037528),(1315,3732416507834016463859367297622024),(1316,15705145524),(1317,6899897527468902645788),(1318,32039854998555396720361488),(1319,990887036516016261),(1320,104465886920727),(1321,57430728336364073327468552),(1322,571992890763616281),(1323,1031445275443667077),(1324,1062976521022054601),(1325,752161617890566245),(1326,138550613155964),(1327,125355869315179),(1328,69825297129531),(1329,828761848849571973),(1330,70126220505434772992385079),(1331,128656552034344),(1332,69825498406943),(1333,68726255485005),(1334,237708063957665923211175624720),(1335,69827175915551),(1336,292768063391211537),(1337,89070643503128),(1338,141304223744064),(1339,35738087710761),(1340,141304223498319),(1341,35738087579673),(1342,797194311400996900),(1343,3837233542096906035205),(1344,6862873412388811972632),(1345,141304223744096),(1346,193135270740291588581002256393),(1347,106115154485396),(1348,468430990793293859),(1349,3837251552646923583513),(1350,1008905833407086688),(1351,468400752277372933),(1352,53330676531229),(1353,3246919713490326421521),(1354,106115154485412),(1355,486445941138989091),(1356,14462819353826146312208),(1357,16980484276),(1358,16980484196),(1359,9445746397716005068960),(1360,139104127189092),(1361,3246811620502199762961),(1362,14832083003),(1363,138554170245244),(1364,4095654622005155168305),(1365,468400752277348360),(1366,35737819144217),(1367,3837377657284981891077),(1368,67076786446371),(1369,14610172622886114959385),(1370,193137386508090400267556749316),(1371,4685909892270431715350),(1372,101167217672232),(1373,125906229493925),(1374,15369412773),(1375,15369437365),(1376,3579064697305511960584),(1377,35736879570961),(1378,3246847647099859902472),(1379,572025878998425662),(1380,69826370822199),(1381,572025878461554747),(1382,463906499706937385),(1383,122604070322286),(1384,1071984270166646947),(1385,1071983718397567139),(1386,127008962355369),(1387,69823350825001),(1388,2109588495269298967992738181750792),(1389,140754603040990),(1390,722988418703505544119266115588),(1391,499956736397221924),(1392,37220919453081069725216976630066692112),(1393,572010484828954679),(1394,67077659254834),(1395,1035930730779951132),(1396,572024230268117079),(1397,1153027620231028896),(1398,3837386668332997222408),(1399,1035927431708713062),(1400,12148048025),(1401,391847256132993049),(1402,216057726263300),(1403,215425142586392244015402713092),(1404,10805772439),(1405,824258248752439446),(1406,4685968438514153873433),(1407,3246811622151735681029),(1408,38387305919409498479984711),(1409,328789163828871193),(1410,3173164278886158188548),(1411,140754602549415),(1412,53330676531231),(1413,53330676473887),(1414,31435318297265438351237145),(1415,1031430429688012948),(1416,16980418753),(1417,125905692565638),(1418,3579060193705750372372),(1419,824258248953847960),(1420,463919145969852438),(1421,463918595274367001),(1422,3800421122591674408985),(1423,53330676416537),(1424,101167217672229),(1425,842262751053283352),(1426,9445872429777638064160),(1427,140754603065568),(1428,4058752127208774099017),(1429,896268008799526934),(1430,436900846740365337),(1431,101167217746073),(1432,38387933023129164310626320),(1433,53330676359185),(1434,140203236311206),(1435,12147916837),(1436,68726725287965),(1437,68726725304412),(1438,31435871735624144043712520),(1439,4612122919274195165209),(1440,12349513768),(1441,314468809833471633321965903888),(1442,4612172464368527310916),(1443,32040113316027771239383056),(1444,14966767767),(1445,262472608100391528860559532080),(1446,3914960668636651497293875316981847),(1447,1139509670294855712),(1448,14610384323408374276174),(1449,8389353501),(1450,8389402715),(1451,572025878998425659),(1452,68726725288027),(1453,1031419433027993733),(1454,1769944892676685828),(1455,729669461498568728),(1456,3247018800379179769864),(1457,193135270740314107678650736649),(1458,247725470047821846),(1459,8227711776020429873174),(1460,3247018800379112661012),(1461,23576451842971867531247632),(1462,9445804952208480247977),(1463,463922444571959369),(1464,436900846807162889),(1465,140754603008159),(1466,140203236565190),(1467,17181941995),(1468,628940037776913478527738871934),(1469,9297992278594801811496),(1470,69822948237350),(1471,8560158544446459527332),(1472,127008962420909),(1473,17114341551),(1474,17114833116),(1475,4095636605957378244654),(1476,140203236311209),(1477,468430992672432175),(1478,2068984064398590102674059879907332),(1479,140204713017564),(1480,7969822189595405746312),(1481,68726658211932),(1482,140203303690406),(1483,65288746528717261757423752),(1484,140754468741229),(1485,4685909893919766347805),(1486,16980345025),(1487,7379517376985113370756),(1488,1148545463832084614),(1489,8389484645),(1490,125906430894243),(1491,3578997135614587117588),(1492,572024229194113079),(1493,108312969625734),(1494,571991241227903023),(1495,69827377766429),(1496,8264983613270490382432),(1497,1040432681274597526),(1498,129208120033446),(1499,990902432094724249),(1500,3578997148809330630676),(1501,1144053409278304382),(1502,140203236073638),(1503,3800358068347996520473),(1504,70125077104573321095487640),(1505,252566367592230287268166967316),(1506,572010484828921881),(1507,9408839381174296338594),(1508,1144013822497169534),(1509,572024229798092847),(1510,8560118007651766509701),(1511,8560118009301034123397),(1512,99516675170438),(1513,12349530247),(1514,815240603197677592),(1515,684603773108674584),(1516,1135006623242428540),(1517,15571132580),(1518,1153061707843068087),(1519,69827377872990),(1520,1062977070777671843),(1521,262473817026211141840735059986),(1522,31435650374687562141933576),(1523,572013781484757033),(1524,3579082729848782200849),(1525,2089338276640140509479552537509897),(1526,842274297670394025),(1527,628911625031406149845175746576),(1528,1040457421293019305),(1529,16980475997),(1530,139653681873022),(1531,35738087776288),(1532,129205167038618),(1533,900812295256481924),(1534,3579064707200713932817),(1535,2072801),(1536,15906472109),(1537,104466155430061),(1538,35736879603729),(1539,128656552181818),(1540,15705145516),(1541,106115020202153),(1542,129208119943341),(1543,16980418785),(1544,4685936917165052977193),(1545,309517956961089722092284919837),(1546,3246955742287815188502),(1547,314474552637028741923312222224),(1548,68726255525965),(1549,9371972910221762240575),(1550,212949262803023434589264822288),(1551,688321261383786147337877004296),(1552,17181941940),(1553,1026875694313054231),(1555,140200686084266),(1556,130307900031163),(1557,12148056104),(1558,6641399880319473745993),(1559,833265997897244821),(1560,1153052362061488304),(1561,129208187396260),(1562,77378373740823016268570758),(1563,66498447125092136012382340),(1564,129205569806511),(1565,237708063957679441157084659740),(1566,3579064689608527888401),(1567,14832099453),(1568,125906229371013),(1569,140202632241327),(1570,69827176415279),(1571,1148547112495489214),(1572,17181941965),(1573,1035883993079422999),(1574,12148088997),(1575,572025878663061566),(1576,99517413482653),(1577,1148520721598955670),(1578,31435502800738821360656454),(1579,1148547113099509926),(1580,127006882062505),(1581,1148544911861538985),(1582,30239120105491),(1583,15839568073),(1584,3800425643785031442457),(1585,130300651741276),(1587,3800484190580187258921),(1588,1031430429688012966),(1589,905319193217540233),(1590,1148518521636069520),(1591,31435797948640151952490501),(1592,1044962120432017571),(1594,3468384250457588424743),(1595,38386973837479376142655527),(1596,65288783422205408773832849),(1598,824251651682672790),(1599,69822255308815611099938950),(1600,8301863595017275383944),(1601,106115154485405),(1602,67077122334770),(1603,1139541012886683744),(1604,12818325536),(1605,869290396399902854),(1606,129757741424773),(1607,1058471819668201636),(1608,7711207445555250249796),(1609,4827797863492606607893446817030214),(1611,8449581673792694198425),(1614,66497819971831223402340500),(1615,2072796),(1616,2072733),(1617,94561691181079),(1619,553999935549767716),(1620,810704562674917401),(1621,314474553411832538613322334301),(1622,572013784035156041),(1623,1153052362330144817),(1625,16980385949),(1626,1769948742108233732),(1627,8264956591673263276128),(1628,1008905833944490080),(1629,7084364964907732607040),(1630,418884799030812742),(1631,7047493993659207155852),(1635,1035927430970384486),(1636,7379400247656378327068),(1637,1135006622772535420),(1638,6862999513178378526785),(1639,139654956556414),(1640,788225053687054499),(1642,1134975279509479447),(1643,257520848090868980952139595793),(1645,1008905833206161504),(1647,8449387998665067561094),(1648,128658431582413),(1649,29017208394613596604317712),(1650,855784545856987286),(1651,3837386691973973581859),(1652,1765480330611736622),(1653,32947139726638968994381852),(1654,391847256401567769),(1655,31435318297265438485323793),(1656,842268249013362720),(1657,8412165691662844444697),(1658,4612100397426022998041),(1659,7084369478954062643348),(1661,9297978736455878959163),(1662,8264979114614571147327),(1663,1144015472569950334),(1664,100617461751848),(1666,125907236135076),(1667,819749694543822873),(1668,12147990568),(1669,3984965149814424313933),(1670,463924643527991334),(1671,9371729704300569567366)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2470950,get4 s2470950 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2470950 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c60b886411031 0x273c43485811035 0x30f20cec5890c1e 0x1a4451188831896) (w 0x1d9c3fa8c270f82 0x5c44068483063a 0x1eb43e4831f0e5a 0x249440d4437829e)) (q (w 0x674250849b086e 0x203420485710b06 0x284c40c858902e2 0x120c3628804833b) (w 0xc7c3968171101a 0x10de0a787ad0f92 0x25bc09484d91885 0x3544bf814b0342))) (q (q (w 0x203438784a50e96 0x206c213842302e2 0x16240ce8617086e 0x18e20a5ca131032) (w 0x206a0cec4c106e2 0x1f040ce8437975e 0x20643a5898d167e 0x5c440684831426)) (q (w 0x6763e4831f0e5a 0x52c1638aef1295 0x10220cec781033a 0xfaa259c19d13b2) (w 0xf6c4ba87e3007a 0x81c2a2843d08a6 0xbdc2f485ed011e 0xe8445d897305f2)))) (q (q (q (w 0x10242df84b3068a 0x6740a587f50e1e 0x1f04511869105aa 0x1cb40b8880d0906) (w 0x1eb418e8767063e 0x2012259c7c9029e 0x206c2c0c35d147e 0x1eb40b8880d0966)) (q (w 0x2012259c7c1029e 0xe841ac458392e6 0xd6625987c90e1e 0xf6c29181d70479) (w 0x1241f683eb0772 0x10f422987e30ade 0x16cc2f485ed0a8a 0x266c3168c4f0996))) (q (q (w 0xdc43fb881b011e 0x25bc1d9834510d2 0xc743b3870f1872 0x20342418a131032) (w 0x1f2418f872d02e2 0x10241ac84b30296 0x161431d414b833a 0x102421b8c2706e2)) (q (w 0x263459f87c10982 0x20640ce814b0e96 0x5c440684831426 0x52e3e4831f0e5a) (w 0x128427581930ccd 0x131426585cf0d7e 0x22120cec5b90dd6 0x269c40d423d8c0e))))) (q (q (q (q (w 0x52c32688190c8e 0xd642528ae686b3 0x193440c8171101a 0x2b940ce43598296) (w 0x288c1ae823d0c5a 0x17ec1ac87c105aa 0x193432388191036 0x5c440684830296)) (q (w 0xc7c18e872d0ece 0x53c3d687f50f92 0x53c2c087ac8297 0x5c45c2881a82e3) (w 0x4b43a588190976 0x52c3e9814f0f5a 0x1f041a38a910f82 0x52c3e9814f0f5a))) (q (q (w 0x155459b851682e3 0x11941dc81dd0ece 0x1cb21acc4af0912 0xb54402835912e6) (w 0x1eb40968819068e 0xd660a587d3029e 0xd6406785830e59 0x53c3d6834705aa)) (q (w 0x204a1acc14b0fa6 0x4b440c8359181e 0x52c3e9814f0f5a 0x5c63e08171101a) (w 0x4b440c864b1732 0x1f4c0a787ad0f82 0x2a443a543598296 0x4b440c83470976)))) (q (q (q (w 0x1f4c406814f0f5a 0x105427543db8296 0xa442b986bf0b9e 0x132c0ca82f70c5a) (w 0x181c5d4872d098a 0x2e3c40d80a708b2 0x20641a382d507b6 0x16240a787ad025a)) (q (w 0xd640a587d3101a 0x1d2a096c7c102e2 0x1cb467b84bd01aa 0x52c3e9814f0dce) (w 0x12240ee41718f02 0x33dc4f18cc686b3 0x61c1cc83451a0e 0x53c09683590e5a))) (q (q (w 0x52c3e98171101a 0x256c3c0412d8462 0x1f4c0968767082e 0x1e020b8c0cf0296) (w 0x105c0b8832b10f2 0x1f4c0a7812d0ece 0x206a096c39b0296 0x1eb431f839906a6)) (q (w 0x12ec3a5818f029e 0x12bc406814b0fa6 0x20620a5c12d1032 0x186a0a7c12d0b2a) (w 0x12dc204814f0296 0x10220a5c12d1032 0x20640a5861f029e 0x52c30f85a5025a)))))) (q (q (q (q (q (w 0x3002096c12d1032 0x4b43cc414b8b52 0x53e10c81e4825b 0x30d20b8c6471275) (w 0xb443fb41e58646 0x20fa1acc3b1076e 0xd640d8896f0fee 0xec416287f68737)) (q (w 0x4ec46843db876e 0x105e2458c968277 0x43e645810f117d 0xeca049c09307d5) (w 0x3343d24437859a 0x18e4443833e88b3 0x1316078868c8967 0xcf461482690db9))) (q (q (w 0x9a6042800d10de 0x29ca2c0c651153d 0x24922c1c00d12ae 0x1c1409589a719d6) (w 0x16d431784cd11ca 0xc3c1a285fb0c5a 0xd401b8c530e26 0x16942a1870e8b4b)) (q (w 0x18b42d985830dea 0x17ec38483450072 0x24187836b112e 0xdc6298713001a) (w 0x2bec37d4583806a 0xd401b85830b4b 0xd401b85a48b07 0x160c65987108bb7)))) (q (q (q (w 0x160c42889fe8b07 0x225c2ed8a73068a 0xd401b830f06d6 0x1bd22c1c00d0012) (w 0x29cc2c1868d92ae 0xdac44b83450bb6 0xdc0068009061e 0x20c03d86ff006a)) (q (w 0xc3a2c1c6fd010a 0xd42d245db871a 0x1a32347c0370dfa 0x2f4c1a2838d00da) (w 0x1a3c53986fb061e 0x3400480350726 0x1bf40428083006e 0x2f4a036c583065e))) (q (q (w 0xe3637d86fd0622 0x1b72036c06d0e02 0xd14548468d8b2a 0xcb4017830f0dea) (w 0x1b437e8037006a 0x3400486f1112e 0x1bf401b80350b4a 0x340437d402f8462)) (q (w 0x1b2017c6fd005e 0xc2c017870b17fe 0xbe37e8037006a 0xd401786230bb5) (w 0x1bf40428083006e 0xbe1c68583065e 0x1b6067832101e5 0xe364ff84750e11))))) (q (q (q (q (w 0xd141a389d70dfd 0x214041807b0732 0xc7c44b8179005e 0x33c08a81af01e6) (w 0xcc01a84710df6 0x2450b8009001a 0x34004838d001a 0x160e59a870e871b)) (q (w 0x75c4ad870d119a 0x169601c803710c6 0x176e23283b90df2 0x4b45668bf90dfd) (w 0x4fc37c86dd18ae 0x29c0e085db0972 0x45437b831f112e 0x1bec067806d01e6))) (q (q (w 0xcc0068009006a 0x20c03d8039006e 0x11aa036c02f010a 0xbc072810109be) (w 0x706323863881e7 0x11ac26385db8de2 0x27fc347c00d0012 0xd14384800d0012)) (q (w 0x1ec0e1808309b2 0xe34041870901ca 0xbc006806d14e6 0x24642ed87008387) (w 0x340048895068e 0x1b722edc345005e 0x18f42df814d0842 0x225c23283530de2)))) (q (q (q (w 0x1c44252868f0dea 0x20c26c81c3068a 0x1c2407280f3017a 0x1b4539838d0932) (w 0x3400489ff005e 0x1a3e04189d68843 0x109c36e859d00e9 0x1084347814d0c3e)) (q (w 0x1ec26c81c30bb6 0x2f407284990106 0xbc1c6870901e6 0x244ff806d14e6) (w 0x1c020e1c345001a 0x49c1cc833f06e2 0x197c33f80c30256 0x1bc437f81050026))) (q (q (w 0xb5c16c82d509be 0x1ec4b98b2d178a 0xbc07280850106 0x3400489ff0e12) (w 0x27fc38480f30386 0x340368a730012 0x190c30e40f3871a 0x70c25b868c8387)) (q (w 0xdc44eb4421921a 0x1ec095898d0dfe 0x4b2213c0850106 0x146c381854107aa) (w 0x169418e820111e6 0xee417282e91056 0xdc006800908ca 0x311a100c02f0072))))))) (q (q (q (q (q (q (w 0xc7437b8989068a 0x315c096802f05ca 0x1b7426c8039006e 0x109c37a82010972) (w 0x244ff84210e22 0x1b4539802f01ca 0x1c4a100c083001a 0x244ff820110ea)) (q (w 0x29cc01780e5071a 0x1972100c00d00da 0x1a9c08081050026 0x1c1449c83670326) (w 0x1c0410086fa8843 0x1c44134868e8403 0xd1c1a786ff0a32 0x214041807b068a))) (q (q (w 0xa1c3394269805e 0x9a417e8cb5073a 0x13ac00984c3012e 0x20a4080810509ca) (w 0x1c140728201032a 0x1b4539800913fe 0x3cc017838d001a 0x35437a40f38e12)) (q (w 0xbc0068009162a 0x27fc37d8709017a 0x340368a730012 0x14bc17d406d81e6) (w 0x806362802e81e7 0x7e494801f0a21 0x1c02134c19311b5 0x65437d870d161e)))) (q (q (q (w 0x5400b81010a2a 0x1c421cec38d0026 0xd9c37a8a1f11aa 0x6540c484df0e02) (w 0x1aa400680090de2 0x109e382828f0cee 0x1bec6348d07112d 0x14e437b83c71142)) (q (w 0x3400485450a9e 0x149c01782ed006e 0xbc4f988528a37 0xd1400680090de2) (w 0x164c22486dc8a73 0x25c27584991352 0x15ac02683f50326 0x14b410786f7073a))) (q (q (w 0x1c141e38539051e 0x13041f080390066 0x20ac28d846b0992 0x123c00489ff0402) (w 0xbc1c680e500da 0x18f2224c00d14e6 0xcc1fa86390bb2 0x2e3c38843f58072)) (q (w 0xee428885890c1a 0x13ac24c856d07ea 0x1342fc8193012e 0xbc382828f05de) (w 0x1bdc280834507c2 0x10840bf8906809b 0xb5457a82930db2 0xbec42982d705b2))))) (q (q (q (q (w 0x140437b839d009a 0x146c224870d17d6 0x130410086f10e0a 0x1b4247846b0992) (w 0xbc1c68a7301ca 0x136006800913fe 0xe401b85650a81 0x30f401e8b8c85df)) (q (w 0x13438782ef0dee 0x11ac264882b07c2 0x29cc072806d091e 0x244ff802f071a) (w 0x1c14542404d801a 0xbbc38743f5805e 0x85a177c02f0426 0x1c42210c3d90d6a))) (q (q (w 0x1c0424c84a50386 0x25c33f84eb016e 0x1b6432f81931246 0xbbc210851b073a) (w 0xb5c16c83f50dee 0x25cc17e85f50bee 0x80437883e1009a 0x123c23584c91056)) (q (w 0xe3453980e500da 0x3400489ff005e 0xbbe67a802e809b 0xbbc48a842705f5) (w 0x64c264802f01ca 0x1c0450f871109be 0x62437a86f1032a 0x2662177c009001a)))) (q (q (q (w 0x25cc17d828f041e 0xbbc082439d81ca 0x804072846b009a 0xbc1c689ff14e6) (w 0x1bea026c00d0012 0x2f458a86f501aa 0x29cc00489ff009a 0x323a026c02f001a)) (q (w 0x233c11f420183f6 0xbbe0248b03127a 0x1c22210c04913d5 0xc7c172404d809a) (w 0x112621a804c884f 0x1c1437b80410b05 0x122c3818039006e 0x134053806d0e12))) (q (q (w 0x3400489ff071a 0x2292036c02f0892 0x1b419082e103da 0x1340068009019e) (w 0x25411f404d8df6 0x16044d8406d8476 0x9cc4f080748893 0x12c40da886312fe)) (q (w 0x21403d800d0012 0x29cc58e86f680eb 0xbc006831f063a 0x6ec18f8c8084e7) (w 0xe401b8582891f 0x3941c6846a8a37 0xcc026848f14e6 0x14b6384802f001a)))))) (q (q (q (q (q (w 0x19d4454895d14bd 0x129c10786d50dee 0x2d4c309851b09a6 0x180434882fb0de2) (w 0x1c1400482d51232 0x1c24072852d006e 0x34019848f14e6 0x146e017804d09ba)) (q (w 0x251c02481310209 0x2d8c14985328263 0x83c2a789890bee 0x2f0c0818b6904e6) (w 0x1c1443c895b017a 0x123c53980e5071a 0x1c24017800d009a 0xcc01b88a90dee))) (q (q (w 0x40c5b48bea84e7 0xe343828bc30a73 0x2d922b2c02f01ca 0x2fc060884105ae) (w 0x9cc3868ba30aca 0x129c45288a90dee 0x1c140048b530c26 0x123c53980e5006e)) (q (w 0xbc0068033009a 0x2400686f50e12 0xd9c35586da84e7 0xbec0b0828f09a6) (w 0x17d42fd849512e6 0x2437a851b04e6 0x123c53980e509ba 0xbc0068033009a)))) (q (q (q (w 0x9ce380852d0e12 0xfd40828c3b0485 0x25cc57e82fd15be 0x11243898345099e) (w 0xc74613833d0dee 0x218c4b3807503ae 0x13041c687050dfe 0x1c24072852d0256)) (q (w 0x34019848f14e6 0x1c040da802f09ba 0x21404182730962 0x51c21c804d00f6) (w 0x9cc25881b501aa 0x1d602680830e02 0x1c0403a86410e21 0x33dc37c4075809a))) (q (q (w 0xbc17680d500f7 0x1ea139c0f70726 0x1bd40c38101017a 0xe4c176800d04e6) (w 0x1c24072800901ee 0x1ee1c68075005e 0xe3a139c083024d 0xee419f88cd0b06)) (q (w 0xbb401c803708ca 0xba40eb82730726 0x6bc452895b0e1a 0x1d40198035022a) (w 0x240268489005e 0x1ec37980cf001a 0x1b7201bc0850106 0x22945fc8037095a))))) (q (q (q (q (w 0x6bc139800d0012 0x33c0198035022a 0x13403d86f30912 0xdc5fb8894806f) (w 0x1224067811502f2 0xd403a807b0de6 0xbc019800d0012 0xafc1944009809a)) (q (w 0x1bea006c3b30762 0x15a42f840098012 0x156c096402f859a 0xd641a812c8067) (w 0x4b201bc5270b95 0x150409640398b86 0x1d629e812c809b 0x4b203dc53f0259))) (q (q (w 0x149c11740838a86 0x8be29386b8810b 0x4b2139c5610259 0x149c2b743678aba) (w 0xe3e2b1812c871b 0x4b2110c2210259 0x172409643f58b7a 0x11262e2812c8873)) (q (w 0x4b2112c2250259 0x264c096421b8436 0x12564e0812c891f 0x4b228dc5270bad) (w 0x2b44096421f843e 0x14f6569812c8a5b 0x4b229fc9cd0259 0x2dd4096454194b2)))) (q (q (q (w 0x156e5b9812c8a87 0x4b22aec9590259 0x2e0409645618d7a 0x15965d0812c8ac7) (w 0x4b22b5cbb50259 0x303409643018602 0x1606638812c8adf 0x4b22c1cc7f0259)) (q (w 0x2db4096459d95aa 0x16f64b0812c8b4b 0x4b2165c2cb0259 0x157c09645c39766) (w 0x89e113812c8abf 0x4b22e2cc590259 0x2fc409645c991ee 0x8b6293822c8b97))) (q (q (w 0x4b22ebc9550259 0x299409645d9925e 0x190662d812c8bb7 0x4b232fcb950259) (w 0x2cd4096468d977a 0x1a9e5c4812c8d1f 0x2882096cbdd0259 0xde431d45278a4e)) (q (w 0x2400746a98b8e 0x132c53784e4801f 0x1e841d587388d57 0xa5e1e682968757) (w 0xcec12c826f0119 0x4fc48984250502 0x1064211806f024a 0xf5c544413f8012)))))))) (q (q (q (q (q (q (q (w 0x236004808c84df 0x1ffa19dc0090fed 0x2441c44198012 0xa6600482988d6b) (w 0x216a15bc009056d 0x2443546b98012 0x1b6600488ba8d7b 0x231a36ec0091185)) (q (w 0x2446246e78012 0x1bce00488ea8dd7 0x240237bc00911dd 0x2448946f98012) (w 0x1bf6004892a8df7 0x2c4a37fc00911ad 0x244b747018012 0x158600485608e07))) (q (q (w 0x24da2b2c0090ac9 0x244d747058012 0x1c2e00489b28e13 0x2f42040c0090101) (w 0x242c1470d8012 0x1c3e0048c8a8b07 0x337a165c0090595 0x2411347118012)) (q (w 0x1c4e00488d8844f 0x1722396c0091111 0x242d745c98012 0xace00482b28b5f) (w 0x2eaa3a5c0091869 0x2448847678012 0x1e6600489028f03 0x1ee23d2c0091a1d)))) (q (q (q (w 0x2413647ad8012 0x79600481e484db 0xe6a1acc00906b1 0x241ed439b8012) (w 0x4ee004813a87b7 0xe2a087c009021d 0x9dc41640098012 0x69437d438b84ba)) (q (w 0x2323a5c3db0e96 0xec414a81670156 0x59e06f81028157 0x89429689bb060d) (w 0x1ee607289188a5b 0x2023e0c0f10119 0xe9e19183a7061a 0xec41db82d10de5))) (q (q (w 0x5c23e9c3190f93 0x15c379417186ee 0xdcc38747e38b7a 0xe623fac7d3075e) (w 0x1ffe1a587f782fa 0x20160f781e113fd 0x25d2406c039164d 0x204e0838103030a)) (q (w 0x206602b86f30d71 0x27e240dc0570235 0xd9c44d48299852 0x27fc47d864e906b) (w 0x20e61c7807a906f 0xd0a41fc0390c69 0x1e543be834391c6 0x213c1c58cda909f))))) (q (q (q (q (w 0x2a0a42dc7950efa 0x321c30d486594aa 0x1d1c432861d096e 0x213c3ca880f01aa) (w 0x213e42d87bd0e52 0xe4c42788af014d 0x203a427c80f0efa 0x213c3e7864d1426)) (q (w 0x69435a480f901e 0x238466d47f58fea 0x9c409287ac909f 0x18da138c6f90df6) (w 0x17ec31646f98072 0x216e019865e8f5b 0x16f22ddc2930b75 0x88418b899f0de6))) (q (q (w 0x219638186bc8b7b 0x19042c1805d07b9 0xa5411445838636 0x156c35a8560852b) (w 0x6dc36c45619706 0x31e2320c709075e 0x336c17341b7836e 0x21a618e89668e13)) (q (w 0x1a32435c31d0e25 0xe3c5bf468d8436 0x12ca10dc1e30436 0x12ce3238b8310ca) (w 0xb9a432c353158d 0x17c683486f8626 0x1d1c67e895690eb 0xba46788cda90f3)))) (q (q (q (w 0x22163be81ed1486 0x22264a6834512ad 0x221443c83130e12 0x1e543be81ed0e8e) (w 0x21e65d8877c8e13 0x201438488630f29 0x33f420347098efa 0x1ca2203c7bd0f52)) (q (w 0x1df2384c7090fe6 0x191c408414b8296 0x20dc18e88e08fe7 0x1df438487cf063a) (w 0x1f8c01a47098f2a 0x87408688be806b 0x191c320410d8e1e 0x1f8e163831f0c83))) (q (q (w 0x201640787ed0241 0x20de5278c030e05 0x27fa442c0d71395 0x14e20fec1fd03d2) (w 0x1fb44008a1501ca 0x14e639487090ec6 0x1304314863b1021 0x214c1a285b308d6)) (q (w 0x200450a80e51312 0x1c243b1820f0a96 0x202c3d4854b8e52 0x2c9c2d989f6912b) (w 0x29a44cc7090ec6 0x22543ca8899084e 0x1842213c80b0f52 0x301430087ff15c2)))))) (q (q (q (q (q (w 0x1c243b18ba316a6 0x278c4ff4895901e 0xd1444a87bd110a 0x290c1cf83990556) (w 0x1d8c3be805f0e8e 0x22143ca48998e12 0x2b2a43cc77d10f2 0x226433a8811099a)) (q (w 0x18443ca86730b1a 0x1fb43008a7714f6 0x1d8c4078ac31746 0x226440848a98e12) (w 0x290c1cc879503a6 0x22a43de88790e8e 0x1fb43e788011746 0x1ca43848763101e))) (q (q (w 0x21e4543879490f3 0x109e4058427104e 0x209e3be8311109d 0x152a427c4270f2a) (w 0x213c3d48795019e 0x1ef22a5c4271016 0xaac1a2889513c6 0x1ca40c3839f0732)) (q (w 0x3540678cdb0e8e 0x213e38487630efa 0x152c43cc7cf0f2a 0x28e2213c80b084e) (w 0x11b21f1c93d07c6 0xa1c04e8ce301c6 0xf542a78b03047e 0x102c1dc8a1b0092)))) (q (q (q (w 0x1ca402483eb07d2 0x208c3be85a30fda 0x153c1e287df07aa 0x38e21387090ec6) (w 0x101a143c3b90a45 0x29c31d83850dce 0xb1c16482b70f9e 0x13041f3843d0bda)) (q (w 0x16cc2918b6f0772 0x208c3be85a30a6e 0x153c1e287df07aa 0x38c21387090ec6) (w 0x1b6c4e784d2814f 0x199c1fe840f081a 0x11b45b7815f19c6 0x208c40787ed07aa))) (q (q (w 0x83421383c50fbe 0x1df2071c7090ec6 0x38a0afc4271a0a 0x57c1dc83e71242) (w 0x1f7c1ea8823014e 0x1c243b1854f078a 0x109c3be81fd084e 0x1fcc3e740a79002)) (q (w 0x57e1f188cc81c7 0x141c3098c130c21 0x38a0fecb530be6 0x14cc14985b7072e) (w 0x1d8c2a7820d1716 0x1ef2071c0a70e12 0x83c5be8cdb11d2 0x2a5440887a912b6))))) (q (q (q (q (w 0x1d8c05382c70c8e 0x1e543be85a30e12 0xf8e57887948593 0x2bdc2fe8ab106d1) (w 0x4140a986e901ca 0xe6411982370a66 0x2854521887115fe 0x301431183e30e52)) (q (w 0x38c16487cf0ca6 0x182c3f6880b03fa 0x1d8c09588010a9e 0x75c053880f0e12) (w 0x1f3c54a87a88467 0x2bc405e884f0a72 0x1e540eb823305d2 0x23a416387ce8467))) (q (q (w 0x1df41748cdb109e 0x2f9c3d444078f2a 0x1f3c3238a951022 0x1d8c20387bd112a) (w 0x32e43ca80a70e12 0x140449480e30b12 0x29e11987950efa 0x8ce3ca8a8d05d1)) (q (w 0x336c08081c515ed 0x290c57f8233017a 0x1ca450a87cf1586 0x7f41f182c901c6) (w 0x1fb4053880b151a 0x200440787090ec6 0x32da053c12b0f2a 0x1df4053874718a2)))) (q (q (q (w 0x1d1c06a82e90f2a 0x1d9a053c795014e 0xcc2ae851d03d2 0x38e053877d0b46) (w 0x23c20fec0a71019 0x209c3d4823386ba 0x29c3008b570f9e 0x1e543be8cdb03ce)) (q (w 0x28344a842c9901e 0x290c3d4853d0fbe 0x7f432387cf100a 0x1ca416488110072) (w 0x1e540678cdb01aa 0x2f405387090ec6 0x38c43c880a814f 0x336c0a588e881c7))) (q (q (w 0x1df407182c70f2a 0x1e52053c0a70f7a 0x174c02640e38686 0x1361f483d30106) (w 0x29e3be80a701c5 0x18b4315836313a5 0x52e1ae85da81c7 0x13aa0fec7eb0f09)) (q (w 0x2d1a164c43f0942 0xd0e27584e5013a 0x184c14485ff0a31 0x6544288b33073e) (w 0x10bc219853087c7 0x109e23487e8880f 0xfaa219c47916dd 0x10fe2ac84850092))))))) (q (q (q (q (q (q (w 0x109a28cc4790fd1 0x1464213c431085e 0x193416681e48a33 0x1af45c1870283cb) (w 0x121e24380a68a73 0x29a0dac1b5014d 0x192c053454b8c92 0x12be25780a68bb7)) (q (w 0x29a244c489014d 0x12d405346498ca2 0x6ce0d980a6896b 0x29a0d7c1af014d) (w 0x191405344b18962 0x12b625680a68c8b 0x29a225c44b014d 0x13b405344d789ae))) (q (q (w 0x113e22780a689db 0x29a228c451014d 0x115405344f189e2 0x13ce27980a688ab) (w 0x29a277c4ef014d 0x6ec053448d891a 0x6a60d480a68377 0x29a0d3c1a7014d)) (q (w 0x6f405341a38346 0x6e60dc80a6837b 0x29a27fc4ff014d 0x13e405344f589ea) (w 0x13ee27d80a689f3 0x29a27bc4f7014d 0x137426c40a789fa 0x115e26e845689b3)))) (q (q (q (w 0x194a25fc4dd097d 0x15a445044dd89ba 0x192e03f87a489fb 0x22328c6470d51) (w 0xc8c0db4009862e 0x12062408bfc836f 0x12ca329c3190fe9 0xc8c01a44b386e2)) (q (w 0x436191810c806b 0xcc2210c5510841 0x8c443a43318c0e 0x1ad422485ee8aa3) (w 0x12bc30e46a9811a 0x10243268b768d7b 0x11a2384c64d1892 0x1f62217c431085e))) (q (q (w 0x113c2f844318a32 0x1ca653c86bc8a33 0x10ba3a3c64d0d79 0x1ca43b1c7e908ea) (w 0x1df63fc87fc8e53 0x10ba213c471084d 0x12b427a442f88f2 0x18ec3be47958896)) (q (w 0x102445583f50dd6 0x9cc22784f5014e 0x1ca421387950862 0x101e28084068f4b) (w 0x1e963d287f10a8e 0xf1c2b3892d0811 0x10c43d284270f2a 0x1e9639487f8884f))))) (q (q (q (q (w 0x1dda218c3c50861 0x135c2038495056e 0x1fc422787a50ffa 0x45a203c4270862) (w 0x10bc3ec47778376 0x13fa203c7e9080e 0x5ac204842f895a 0x121c213805b011a)) (q (w 0x16c3f783fa80b7 0x113c243844900b7 0x17bc15d805a8f53 0x16e22784870f52) (w 0x17bc37f84d70ef9 0x1f64227805b07ea 0x15542a985470eba 0x1fc439484070a8a))) (q (q (w 0x1ff202dc4270862 0x1d8c02d87a50c8a 0x29c26b86b480b7 0x7d60fa889c8577) (w 0x14d2203c2cd075d 0x1f4a179c5f705e6 0x55c07544278ca6 0x55e0de86f281d7)) (q (w 0xda2218c44b09fd 0x16c4ba436980b6 0x1ca602d89768ca7 0x28ba3aec05b144d) (w 0x16c331476380b6 0x1b0602d86c08cc7 0x19c233dc05b0cf5 0x16c03c467180b6)))) (q (q (q (w 0x19ce02d867280f3 0x199a33bc05b0ced 0x16c363466780b6 0x19d602d86748d8f) (w 0x195a330c05b0cc1 0x16c200465780b6 0x1b0e02d86c28803 0x220a2c7c05b0b1d)) (q (w 0x16c54c477d80b6 0x1ea602d8ab48f4b 0x2bda3dec05b14d9 0x16c49c47cf80b6) (w 0x1f6602d8b6a8fa7 0x21223efc05b1695 0x16c5f147e980b6 0x1fc602d8b508fdb))) (q (q (w 0x155a3f9c05b182d 0x16c5b1455780b6 0x66602d81988feb 0x14121a4c05b0691) (w 0x16c598450580b6 0x1ff602d8c1c8ff3 0x66a157c05b055d 0x16c559419b80b6)) (q (w 0x5fe02d817e9003 0x2d0a085c05b0215 0x16c671480580b6 0x203602d88409017) (w 0xa120e9c05b03a5 0x16c526428580b6 0x173602d85cc901f 0x263a408c05b17d5)))))) (q (q (q (q (q (w 0x16c020482380b6 0x48602d81208083 0x672003c05b000d 0x16c409419d80b6) (w 0x204e2568a4080b7 0x12440aa82ad0ef9 0x5564cd83970732 0x1b02413c0cf11c5)) (q (w 0x21261df88418d5e 0x213e0de82d10765 0x2fd235bc6b70dad 0x6a43544875895a) (w 0x1bf2354c649037a 0xa944b14879836a 0x33c18f81169107 0x33c55e82e6912b))) (q (q (w 0x22760e887669133 0x30cc49685930b0e 0x2e8c0e948a187ea 0x10542b9858e9153) (w 0x16e637285b89177 0xf6c1d781bd0675 0x14662b6851887b7 0x12a41cc80990509)) (q (w 0x12a60da83b2850b 0x29a372c07f08ad 0x113c1fc48c388aa 0x12ac32b86ce918b) (w 0x6a40de808c8957 0x231e15b85ec8d9f 0x231a467c8a912ad 0xcec31684550b66)))) (q (q (q (w 0x17b2468c34506de 0x1b6442b84550072 0xd2c58448d7868a 0xe3c161824891b3) (w 0x7b60f683130442 0xebc1d881a90101 0x6f40044249863a 0x5a404048db8de6)) (q (w 0x5a618e83af0762 0x23ae2b682cd1155 0xeca477c56d1235 0x1362478c1a106de) (w 0x18ea479c83f0ab6 0x113c1f945d18ba2 0x23ee2a68b2891ef 0xbf417d83510fe9))) (q (q (w 0x240625786188feb 0x232481c67519d1 0x113c1fd464b8c96 0x19244c243fb8ada) (w 0x2426258874e920f 0x1e14157826719ed 0x255c1cf8aad069e 0x1cc43eb8231030e)) (q (w 0x218a133c7b1126a 0x2604133874f1792 0x33fa133c9350e62 0x1bc2133c267063a) (w 0x24d443780d71102 0x99e5e482670626 0x21bc06b8b17001d 0x184c2fe8342921b))))) (q (q (q (q (w 0x15d42b988fa8687 0x244e2fe86111223 0x87a48dc1730dfd 0x21d427f421f8892) (w 0x123427f4449890e 0x256a495c44f035e 0x187c5dd820108c6 0x76c51642018b5a)) (q (w 0x16b625c8bf488c7 0x1c0c1b688370de1 0xdb62d6827716f2 0x96420d80b10119) (w 0xb421280210502 0x1c40a481250de2 0xdb409d8bf504ee 0x1e62010c5ad04e2))) (q (q (w 0x84378806f0b2e 0x81c0e6402184ee 0x197428281d905ae 0x37410386588163) (w 0x4ee57a8cb505ee 0x2fc082817b0fd1 0x16e103805b0cf6 0x2e9406889690de1)) (q (w 0x194c33c826e81a3 0x52607280e10cc6 0x7363c389670e71 0x9be37a81f90c9d) (w 0xeba138c64911b5 0xc5c16682710c92 0xdb61568aec84e3 0x28a2137c8e104dd)))) (q (q (q (w 0x6ec1da441b898e 0x32ac30944258c92 0x7943a685f90af6 0x131c20d87b68a0b) (w 0xf9415882408b5b 0x66433884e90d42 0x141439985590b5a 0x11a423582f105ea)) (q (w 0x11e407b83930866 0x131c6228ae30e76 0x1fe4472836515d2 0x1c542d681990da6) (w 0x156426380e505ea 0x1cf41b1836508ea 0x11d4263846b06a6 0x138c36883ec8a0b))) (q (q (w 0xbdc148810b0b9e 0x181430180e901ce 0x23942358631123a 0x11d42ac80410a0a) (w 0x19e42dc4505898e 0x18c4301846907b2 0x16e6263847511ca 0x12aa327c09b09c5)) (q (w 0x2dc40c683ed0822 0x1ec2a28c4f0b72 0x13a410285b307a6 0x11a429785cf09c6) (w 0x3a448e82f70522 0x1814318860308d6 0x636263847511ca 0x42c0258003042d))))))))) (q (q (q (q (q (q (q (q (w 0x19a434c841107da 0x19c403c85df0ff2 0x173c2a284e3031a 0xa441e9852f00f6) (w 0x16cc17b8469040a 0x3a407386050c06 0x11ac4728631123a 0x12e5e284c708ea)) (q (w 0x3a63b48bd905c5 0x27ec39089a10e2d 0x1d62085c0cf01ae 0x4720c6c717086a) (w 0x1e5a10bc05d0916 0x1c6c3a9878d082e 0x16e60f2878a8957 0x1e243ab89350e3d))) (q (q (w 0x19a662682e88b9f 0x16e43a9410b8216 0x42c0c645b98e36 0xd4c1ae85cf0b72) (w 0x14ac574410b8096 0x131c234818d8be6 0xbc6178846a8a57 0x83c2a7852b1182)) (q (w 0x131c23a810b0b73 0x131c23a89f50096 0x11d420d8cd68217 0x11d463b45cf898e) (w 0x2b942e6467b8096 0x2e6c25187f90cea 0xf9427184e90332 0x177c2638469098e)))) (q (q (q (w 0x1e9433d823f0476 0xd8c1b283530b9e 0x12c1788bc50216 0x177a2e7c475098e) (w 0x1fe233dc363098e 0x13a42fc81990946 0x19641f281c909c6 0xbd41588a8f0482)) (q (w 0x19ec235846901ce 0xd4c3d286710d42 0x131c178836306ca 0x19ec63a85ac8cf7) (w 0x131c5e2810b0096 0x1f422e7c5cf08ea 0x2a7428f8555173a 0x1ea33dc5550a8a))) (q (q (w 0x1ee10282f51656 0x7242bd850b0d65 0x8e423485f907b2 0x42c2d9862700f6) (w 0x15542a2804b05e2 0x2dc420d85cf0ab2 0x19ea0e4c475098e 0x19d422084e30932)) (q (w 0xf6411c86b303ae 0x180c235846905ea 0x2dc40e48ae90c0a 0x12c1a984c70836) (w 0x173c2ac84750216 0x11d42e785590bbe 0x42c0258363098e 0x72632784e48217))))) (q (q (q (q (w 0x1d5c3d9864d080d 0x1c8418e87168473 0x5e45924407911a 0x1c5c32682cd0766) (w 0x79411c44418e42 0x2f1408584410646 0x12c1a2835306ba 0x1e2a0f2c475098e)) (q (w 0x42c22081e50c42 0x12c1a28353178a 0xd620f2c475098e 0xcfc597812702ca) (w 0x1d4c3ac864d111a 0x42c22081e50eae 0xd142638475178a 0x42e025835d06a6))) (q (q (w 0x1c6a093caa10421 0x129439b8bb70d8a 0xd9c44d8589139e 0xf1c085879b08ea) (w 0x131c23a85b882cb 0x3cc57441e58096 0x12ac07282f108de 0x131c23a82a503ca)) (q (w 0x42c3cd85fb0096 0x226c24c8c6281e7 0x1e6c079836702ca 0x3ce28683e10216) (w 0x273c0e4858d0d99 0x3940cc41659726 0x11141ec84e9156e 0x1df436486bb0b6a)))) (q (q (q (w 0x84626386710cce 0x39438d87ef176d 0x16d4139807b05f6 0x1ee2d982f10ae2) (w 0x230417a852f08dd 0x12c178852b0a8e 0x1afa11cc475098e 0x1cdc11c836300f6)) (q (w 0x1264252849b0942 0x131c23a8ae902ca 0x17ec025836306ca 0x1e6c1f080f30f2e) (w 0xae4387407b8216 0x7244fa819881e7 0xd4c263847509ca 0x666025836306ca))) (q (q (w 0x8e63be85730c21 0xae62fd836306ca 0x1c6c0648c9d0ed9 0x1e240bc82b90326) (w 0x126c24c873706ba 0x12c5d781990942 0x42c3cd85fb15d2 0x13a422182388573)) (q (w 0x128424d84c70572 0xd941b18baf0332 0x11d42fd8ae90096 0x42c3cd807b0f1a) (w 0x8e64fa872e80f7 0x8e415cc31f0855 0x1d3419f81250d6a 0x11d45ef87d50f86)))))) (q (q (q (q (q (w 0xd4c0858345098e 0x1cf21b3c04b06ba 0x12c1a9842b905e 0x10cc5c385f88883) (w 0xd8c0cc849b0942 0x131c02582f10c4e 0xd9c085823908ea 0x11d42638441063e)) (q (w 0x8e628287328333 0xb8a1b3c19912cd 0xd9c2828239103e 0x2ebc07441998332) (w 0x2ebc0cc40e98462 0x33c4a9872e8473 0x8e43b482e5017a 0x3a60cc810b01d2))) (q (q (w 0x1da407281891829 0x1f5418f831d0e5e 0x12c1a98475175e 0x3a607481990216) (w 0x14ac294852f1181 0xbc41b183651332 0x3a42348199898e 0x11d4263807b0392)) (q (w 0x10d439742398096 0x8e45ef87d506cf 0xd4c26384e50312 0x1ec23a810b0096) (w 0x33c58a872e8473 0x9a421d4441817a 0x1cbc3b480e503ca 0x1104172831f063a)))) (q (q (q (w 0x11d411c84a50faa 0xd8c1b28353098e 0x1ec074810b0096 0x11bc178839c83cb) (w 0x1da439780e504d2 0x1d344b38869063e 0x11ba11cc4750faa 0x131c07282690332)) (q (w 0xf6433c86c08877 0x126c2fc818d0af6 0x3a40cc81c90942 0x12c17885fb00f6) (w 0x636263847517be 0x66662081eb13f5 0x155425085ad0421 0x24cc0cc872b02ca))) (q (q (w 0x101c215831f0e2a 0x63455b899d05ea 0xd8c23a8bdf0876 0x1ec07481e50472) (w 0x12c1a983650216 0x259c38a4165898e 0x3940c68ab68333 0x8e40b288770332)) (q (w 0xd941a984c708ea 0x1ec074810b0096 0x2c8c5af404b83ca 0x243a074c71f0e2a) (w 0x113c4b1410b8646 0x9bc39a4165891a 0x238c0fc800e831b 0x66606782e90e6a))))) (q (q (q (q (w 0x176c30e41e58e6e 0x8e60258211895e 0x162c2f685b301c5 0x1cfc3a4844f0b1a) (w 0x2f4021804912b6 0x1ccc0bc8101020a 0x234416382490766 0x17ec39d85890c92)) (q (w 0x184407289190e7a 0x1d342fd847d0096 0x38e0f287150472 0x1cd2124c56707ed) (w 0x14bc56340e381c6 0xd4c2f18afd05fa 0x1c54072847d01c6 0x38e11c874d03ca))) (q (q (w 0x8e630884130781 0x1cda137c649086d 0x136c27d40e381c6 0x23c417ac33b08aa) (w 0x19240da82cd04de 0xbd41d9426f8962 0x192425881b511e2 0x494617814685eb)) (q (w 0x12c40da82f50d6a 0x9be13786490736 0x13ea17ac02910c5 0x218c4b281430896) (w 0x6d406a81470c92 0x3144007439b8962 0x25fc17a839b07b3 0x13ea17ac4b1036a)))) (q (q (q (w 0x13fa0bbc44b02ee 0x3a1cdc487089e 0x114404643f78792 0x105c152855e886f) (w 0x69c046441780ba 0x103c1f3443b8372 0x12bc30f43e78826 0x1d611080748827)) (q (w 0x1bc201ac2cb0069 0x9c49386ed195a 0xc0c2f08113135a 0x15c12382510432) (w 0xb3408586410de6 0x122c01a810f0636 0x206412340278912 0x45a085c31b074e))) (q (q (w 0x1c3c18d81b70f82 0x864066800e821f 0x42c10e8027021e 0x42e23c8b18804f) (w 0x9c00480f30219 0x9e2b487968013 0xc6c45f870f0225 0x240f1878c81e7)) (q (w 0x1bb40f9878c821b 0x472086c009021a 0x1dea087c1bb0912 0xd400481ef195a) (w 0x202458c8034836f 0x11fc06c8171036e 0xc6c01680f3021e 0xd2087c10d0012))))))) (q (q (q (q (q (q (w 0x230c37941b7995a 0x136c0dd84250c92 0x6dc0dd8489172e 0x188c00482450636) (w 0x249c0f0877a836f 0x43c0868009036e 0x78c0b8879c821b 0x5c437841b78012)) (q (w 0x15b4087810d036e 0x3c04088ec821b 0xc6c2458055172e 0xd415288bd0e1e) (w 0x2041ba830c821f 0x2418d81cf11da 0x1dec085877482e3 0xb40f780f301b2))) (q (q (w 0x2401a810f001e 0x13fa004c10d02e2 0x2064004403588aa 0x86448d814e8013) (w 0x33c15340f38636 0x2772086c31b0f26 0x46a087c7370b4e 0x1e720a7c0570372)) (q (w 0x44a0b8c10d199a 0x14c066837f0c96 0x87418d88a702e2 0xcca089cc7d0432) (w 0x5c668685f70be6 0x47c07585091a19 0x122c3c6810b02e2 0x229c00880cd0232)))) (q (q (q (w 0xd1408680f705da 0x23e43c48221040a 0x44c373810f00ae 0x4618d8c7d0432) (w 0xc61e781f70061 0x160a008c01119c9 0x3c406c878d1632 0x15b408684750022)) (q (w 0x229c10c80ae81d7 0xc6c245805507f2 0xb3c127405580ae 0x1543c68971040a) (w 0x1e5c086831b054a 0x44078858300ae 0x4202acc6d01d6 0x1e742638475136e))) (q (q (w 0x172a02ac10d00aa 0x105c1ee878d0216 0x43400880d900aa 0x17424688c48023) (w 0x9c07988a680ab 0x166c03b40278a1a 0x12b425881b90812 0x295c08e803108ba)) (q (w 0x14c0fb8489019a 0x9e008831b004e 0x87412386eb0d71 0x2e4408e81b9011a) (w 0xc618d80110912 0xc601881ef0ed9 0x229c03bc2c10ed9 0x122418d8b910062))))) (q (q (q (q (w 0x78466840318022 0x14c3b688a7043a 0x69c08b40538062 0x15c029808d01e2) (w 0x44244831b0062 0x14e34d86c68063 0x16dc2da83bb042a 0x133451b853107d2)) (q (w 0x15241ea847916de 0x31b42e1879d0a02 0x17402b81090f1a 0xc6c17682310076) (w 0x7140138797021a 0x9e01880cd114e 0xc6c0a788590235 0x4601380110912))) (q (q (w 0x229c00880f100ed 0x9c18d8031019a 0x9e1dc8c908023 0xc60fc81e7001d) (w 0x15e46683b911ed 0x1de23283b91199 0x20a057c58d0ef9 0xe413980eb87ba)) (q (w 0x15b402a40f18cbe 0x192436783b480ab 0x1b6431988c281e7 0x19242e386cf01e6) (w 0x42e24487768213 0x15542a785c90efd 0x43e2cc85aa821b 0x2292089c4770ef5)))) (q (q (q (w 0xb543b8411b81ae 0x53e2c98c08823b 0x1640d580f511e9 0x164626832a80b3) (w 0x259c1d283850dba 0x136425840f580be 0x1d9c4d184650c7a 0xcfc19e812503a2)) (q (w 0x2f1a0b8c0d501ea 0xcf409281d109b2 0x121c07a81b7867e 0x154419540f582e2) (w 0x1c641b8877302e3 0x259c243848b036e 0x5c438c41e180be 0xdc436e877300b2))) (q (q (w 0x5c602f8967070a 0x5c431b82630679 0x227419e40f581ea 0x313c3c141e388ca) (w 0x23920f7c4bb0962 0x26e42c341f3994e 0x145c28a85890be6 0x1fbc61581d1021a)) (q (w 0x1dfc23283b90ece 0x43606a81d70b92 0x1dbc18888510ee5 0x122c025871903ef) (w 0x259c0f7810d090e 0x3d607a87850ef6 0x1dfc03b81ef0ef5 0x1b7402c832a80ef)))))) (q (q (q (q (q (w 0x78c626838506e2 0x16602f80d512ce 0x1642588171036d 0x75c39680770f0a) (w 0x1e1202cc0f501aa 0x12c0fb40f583c2 0x122c38c877b01ea 0x1664b38059090e)) (q (w 0x6cc57c82270655 0x7cc0a681af036a 0x7bc23283b90536 0x1dd43bf855300ee) (w 0xa8411440778ef6 0x57c07ac68f0112 0x1dc3c2805f0ede 0x1dfc6268c2b07ba))) (q (q (w 0x1dd44b380d503ae 0x1e1203bcabb00b2 0x319c07a410d8966 0x1dfc3ba805f0ede) (w 0x30ac62683dd0ef6 0x11b405d87ec81eb 0x16d405dc2090bf2 0x20c28088cd07aa)) (q (w 0x16cc024823f040a 0x122431684cd0e32 0x11c462785fb1336 0x32843c1415f8aa6) (w 0x30ac07a878502be 0x1dfc03b877503ae 0x2aec02c83dd0ef6 0x1de32286f880b3)))) (q (q (q (w 0x269c4548ad702a9 0x5c64ea876c82bf 0x113c24388830b91 0x8dc152805683df) (w 0x19140a9812d0076 0x1dfc467878506d2 0xaac156895703de 0x1d44176847d10e2)) (q (w 0x1dec19784bd090e 0x10542da867480af 0x18b431786730922 0x29ec5618925134e) (w 0x1dc41a68b5714ee 0x1e0c3c285fb0ee6 0x1dec45d8ae8825b 0x78c24387f30936))) (q (q (w 0x2b0c49289a70932 0x121c0f141f38bf6 0xd5c0f941f78962 0x4b402c834506aa) (w 0x17c06a88630f0a 0x1e0c0b887190eda 0x297a0f9c7510ee6 0x127c253877d03de)) (q (w 0x184c15582ad0696 0x1dc4300887112ae 0x7cc39a84bd00ae 0x5c438c876d0ea2) (w 0x28f202bc7730f06 0x7ce18988b70236 0xb9202bc76d00ae 0xb8c16988a501ae))))) (q (q (q (q (w 0x2f2c3128630843b 0x89e2db820d06aa 0x1cd2122c18715fd 0x210c080424f90c6) (w 0x2b0c11382450f9e 0x1c643b981870eda 0x327a122c7510a9e 0x15c174825188be)) (q (w 0x18fc50942638eda 0xa9e38682e88543 0x12bc24383f708c9 0x187c24c81128583) (w 0x1e141608195108e 0x98c16f87190542 0x1dcc0b88057043a 0x29543b841138eda))) (q (q (w 0x1e146508735105a 0x74438c82a10ee6 0x5c402b82630226 0x44e25b8c0880af) (w 0x71431f82450f09 0x1864459800f13aa 0x148c22e8461079e 0x237455e810f0e6a)) (q (w 0x1dd43bd84790eda 0xd14538410f80ae 0x3641de830f0f9e 0x834104846d07d2) (w 0x1c644b88049040a 0x153423c875113aa 0x2204386421d87aa 0xc4c62682e7019e)))) (q (q (q (w 0x43c10e877e848b 0x1dec3b980570eea 0x2542087c76d048a 0x1dcc12781871086) (w 0x44a10ec7190ea2 0x211c102861f0ad6 0x43c10e81d7047e 0x27542ac87190092)) (q (w 0xf7423c82450ea2 0x15c3ba876d0ef6 0xc3c0eb8a34821f 0xd1405e80d905d2) (w 0x1244ab8951020a 0x12140f987510ab2 0x1cd40c380570eea 0x1c643b9876d00be))) (q (q (w 0x2534386411382e2 0x44e0898784843b 0x1cd4127c05910c5 0x2aec431426392ae) (w 0x10fa160c76d0e6a 0x202c2e687fd08ce 0x41425388bb017e 0x2494561839f12a2)) (q (w 0x61c25e8b53134e 0x1dfc1608049090a 0x1db4131835506ae 0xe5452881048597) (w 0x75c11f8b03040a 0xb2c454873510c6 0x98c024855905da 0x98c1a2876d090a)))))))) (q (q (q (q (q (q (w 0x44c311876d025a 0x1c6408787830ee6 0x15e02b877502e2 0x1db402b81f30ea1) (w 0x14d4148821480af 0xa2c1cb410f8a62 0x1dc3c241138526 0x24b46708c08825b)) (q (w 0xf9a0b8c567078e 0x191c46541f387aa 0x194436784fa8597 0x6ec1cd42cf8c8e) (w 0xc0e32486fc85a7 0x1dc41b9898d0d9e 0x15c641873506d6 0x2b42f6430d8eda))) (q (q (w 0x1ad432688470dfa 0xc343c186f306ea 0x181c1a2862d0b66 0xddc3c2836b0ee2) (w 0x46a056c76d00ae 0x15c5438a95039e 0x1db40568a050eda 0x6a435a405780ae)) (q (w 0x2ae05583ae815b 0x2b61d880ad075d 0x1564545411b8c92 0xc6e2a7886c861b) (w 0x8fa197c4c109ed 0x1b02009c0130036 0x1be2199c5fd0bfe 0x2c6c38c4373868a)))) (q (q (q (w 0x15c3b784890ef6 0xe9e58d877a86ff 0x1dea1f3c38f0ac9 0x12b460443f788f2) (w 0x2f9c1168770882f 0x7742c980330ea2 0x2aec1e58c0917b6 0x122452b8465114a)) (q (w 0x33c02b876f0096 0x30242c9822c884b 0x7744528abb0796 0x33c02b8a5708ca) (w 0x11060208750845b 0x114602b876f0642 0x114417381f50881 0x15c3b7822d0912))) (q (q (w 0x1e142a180cf0a1a 0xf741fb877b084a 0x267441141f587c2 0x8b61ea854d0a1a) (w 0x2b6c220c4c10865 0x191423283cb1812 0x1dc4300822d0912 0x10943c2854303ea)) (q (w 0x1dec1fb876d019e 0x7d63c183e107ba 0x2c1c21d80350119 0x1d44633855b01e2) (w 0x1dbc244864503ba 0xba201ac77b00ae 0x302422c88a5039e 0x22447985dd0b0e))))) (q (q (q (q (w 0x15c353848f01e2 0x8b601c876d019e 0x10a4174802908e5 0x177404485871812) (w 0x1a9c24780f10bc2 0x1db401c805708b6 0xf743b6822d019e 0x1c4c3a840f191e6)) (q (w 0xd40788c6708a2 0xfdc1f080570ede 0x33c0fa877f0ef6 0x13427f40358eda) (w 0x18c0e7843d0372 0xec012876707da 0x11941dc816d05ce 0x12241f080cf03ba))) (q (q (w 0xc7c4328772809b 0x7743a88c67009a 0xd43c2804b0912 0xfdc02b876f0eda) (w 0x1dfc2a987830ef6 0x2e143c2403583ea 0x15c3b782110096 0xd601a804d8ef6)) (q (w 0x251a078c1dd0ea1 0x1db44ae87511946 0x15c3b780350e32 0x2f4396876c8373) (w 0xd4c4ab41b98372 0xd438c81b90ee6 0x1dea0dcc0570ede 0x6e416041cf8096)))) (q (q (q (w 0x7d606a872c8373 0xf542a1422d8eda 0xf841ee878508da 0x15c3b7877b01ca) (w 0x6e401a871907ee 0x1e140e187728373 0x1dbc07289831232 0x1c640e1c77b00ae)) (q (w 0xd4c1314425806a 0x134a228c0570ede 0x3944b9846b02c2 0xeec33a877b0daa) (w 0x17d42f985ff0a22 0xfdc52f89250c22 0x1c640dc877f0aa6 0x1e0c02b876f006a))) (q (q (w 0x2c6410d43bb809a 0x1cd445281870ee6 0x2f406a80d70202 0x15c3b780e507ee) (w 0x1dca10dc0490ea2 0x86c0ba845990d6 0xd438c80490ea2 0x86e3bd876d00ae)) (q (w 0x114443180f50f09 0x4840c387710e6a 0x3d602b876f07c2 0xbec3de80c100b5) (w 0x40c16a86911446 0x5dc604405b820a 0x2c0c15483b306e2 0x16c3b882e903ae)))))) (q (q (q (q (q (w 0x19240bc84590ea2 0x40c05e80f50ee6 0x1dec072821b020a 0x1db41fb80570ede) (w 0x1e0c0dc80350e32 0x2c0c684404d809a 0x2641f687350a1e 0x414026809b030a)) (q (w 0xeec3bd80e50436 0x1dfc2a983f70eda 0x1dbc01a87190372 0x20ec3b8404d80ae) (w 0x2c6c34784b3040a 0x12c07283dd0f0a 0x1dbc01a871907c2 0x13402dc77b00ae))) (q (q (w 0x183c2c686c6809b 0xdc43b840f59726 0x86e23a877a82ef 0xeee06482e50ed9) (w 0xeee1dd831f0ed9 0x50c02c834503ed 0x12c423283c305d2 0x1db40da848701aa)) (q (w 0x30f41ce882a83ef 0xb54348876d1856 0xe7602b876f01ca 0x1c64238877b07c2) (w 0x1db443184870776 0x1dc40f0886288b3 0x1dec025878508b2 0x15c3b7876d090e)))) (q (q (q (w 0x8c22983de83c3 0x9944528767011a 0xcfc19e812503a2 0xd140f184b91812) (w 0x1db406a886300b2 0x1c64410839c8047 0x4843b983bb03ee 0x1dc41f080570ede)) (q (w 0x50a02cc77b0046 0x107c1e48c371292 0x1e0c25d861f08ca 0x8c3b680d500b2) (w 0x2e8c5a980ae80b3 0xba2057cc050c2e 0xd43ba848b00b2 0xe640bc839a8287))) (q (q (w 0x1dbc1a384250eea 0x78e25785db00ae 0x1db406a84bb0285 0x1c6425d81c28287) (w 0x78c3c887350286 0x1e0a0a1c0570ede 0x15c3b781430242 0x70e22780a68287)) (q (w 0x78e0678321042d 0x247c2bf81cb0d39 0x7de16a8ac90662 0xa843c281cf1201) (w 0x85e42380570ede 0xefc00e8017020d 0x56c2658162802f 0x73c3c2415b81c2))))) (q (q (q (q (w 0x85c2ed863f02c7 0x1fea0e7c0570ede 0x15f45724217869e 0x7ce2a681f284cb) (w 0x163c164818f0581 0x185c30985770bfe 0x1dd40e787830a1a 0x1dd40dc849902e2)) (q (w 0x53a0dcc21b02e2 0x53e62f81b9095a 0x1dec1ee81f30a85 0x17fc3c286170b1e) (w 0x126430989a70bfa 0x5c43ba83f7006a 0x5c628681cf0f06 0x2f423e80e50201))) (q (q (w 0x53c0c384650ef6 0x121c38c80570ede 0x53e0b883c70372 0x121c0a780230e69) (w 0x53e0dc81430ee2 0x19140f9c3a70df1 0x255c1a283530f0a 0x53c3ba822d0e6a)) (q (w 0x1dbc0dc81710e32 0x77438c414f80ae 0x319c1bf8b1b0ea2 0x15c3b786450df2) (w 0x1c6424c803482e3 0x50c3b88451134e 0x2ba0dcc1cf0f06 0x77424c87510556)))) (q (w 0x1c640be8489006a 0xd141cb82630732 0x1e140a1877102e2 0x53c3bf876d0372) (w 0xb8c1cf0f06 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,2190755283370137783377431024050192),(4,106115154387097),(6,633883637795493608715499864216),(7,1327236),(8,824257699197952065),(9,468396903785209861),(11,97926238358055094761816089),(15,3984965150914137309189),(16,9371815286988483043454),(17,972888032981385373),(19,7711626289117695385670),(23,9445795941159391469737),(24,12148121765),(25,15638241382),(26,120957823033417),(27,1144045712696524903),(28,17114718310),(32,31133418919791601765507113),(37,69825498636343),(38,1053963272037171273),(40,59243748495756043683463301),(41,162185079373900),(42,905332388095271008),(43,1499308),(44,972888031974695069),(45,990898032437108809),(47,140200014946461),(48,900803498022609028),(49,900812294115631236),(54,468396903785332753),(58,1071984266945306726),(59,140200484061280),(60,222654191878160),(61,810717758425325623),(64,106114751733918),(65,130855172620390),(66,819750800901554279),(68,100067035119783),(69,3837386664484639416328),(70,11678236816),(73,31435318297265438485389329),(83,9445732883617782431840),(85,9445602264933326971031),(86,1153027620231118944),(87,309515538592784006941298114589),(88,8052366703741283899272020667547652),(89,396364600662204435),(91,683379777538986330742491127830),(93,11145132064356775537102026716849021002300954845223),(98,69825498669118),(101,1031425481885556869),(104,9371977414926337810558),(113,702631366697082908),(116,684629060869128216),(117,130855306838118),(118,84023517550922875531362322),(120,972877036858318888),(121,7121298997547969658976),(122,15053106181177403474010),(132,77077839516983477786771552),(133,7121271958906030162016),(134,106115422847102),(135,727940178971584252433408524322),(136,6899870508621260685452),(137,7449616431),(141,106115624271968),(142,102266124558387),(144,68723839295543),(147,139101174399076),(150,855778495656935520),(152,28110772261782415925780502),(154,4612122903327317114900),(157,14499420095351925972996),(159,547231461933678811951114969221),(160,121506639339669),(161,11543257147),(164,17282053211673072554189224399710846980),(165,8559861274430962884663),(167,15369338945),(168,436899747295649815),(169,396351403905458184),(170,2576175536713549145404718769881129),(171,869299743725199456),(173,38386973720368191564406809),(175,314474552821514195960680751133),(177,139649520246839),(178,1031434828875243616),(179,3247018783885699997704),(180,9445602264933528412329),(182,7969822202239789465736),(184,6346112354753968611357),(185,101167352037535),(186,819749701523349529),(187,1148524020670758970),(191,1765446791144415257),(198,101167217737756),(204,99516272549916),(205,29017724844893168734535704),(206,21104030009140724960297831622408257561),(209,88521357631584),(211,88521357598816),(212,106113677910112),(215,88521223381088),(217,88521223315552),(218,106113677893728),(219,77076031605448318909653089),(221,106113677860960),(222,106113677795424),(224,140202632290494),(225,9445732883617312669792),(228,436900847076179985),(230,101167284011036),(231,2072748),(233,314474552821514189913232580637),(240,977391633011409053),(241,905323042246492313),(242,10470236188),(246,824258249222332518),(247,125907571744864),(249,77380661150592351152300057),(250,15369412765),(251,4685932395973038235687),(254,140754536079486),(255,129757741490309),(256,9372085526056406458494),(257,100617462030489),(264,2072672),(267,499935296457424943),(270,7010591510958527815829),(271,7010555477762724143206),(272,100616656707686),(274,100616522457190),(275,4685941425712683933737),(276,819750800968704165),(277,102266125131868),(279,100067035111527),(281,6051266212743170449463),(284,11954053176794131505156),(286,69825297080375),(290,12282405033),(292,8449581673792694190232),(294,574464631308560197744541761685),(295,842272647664607294),(296,2072725),(306,7449960498),(307,139650124816510),(308,3579091737044815364113),(309,106115154485288),(310,477901076635015016924971253917),(311,9371815286989087023200),(312,106115154387040),(313,15638012006),(314,869294244891959449),(315,102815948365981),(322,37781330218942360132665384),(323,129757741350981),(330,819752450236145829),(331,8707800064223880511621),(332,131403519107230),(333,125357748953229),(334,125905692557461),(336,2089213),(338,1630311),(339,12148048034),(343,220701673193193488),(345,70124486718683272657010846),(347,11879686302),(348,7121298995898702078105),(349,633902377105045428038010142816),(356,4612122915974922444832),(357,140203504705719),(359,9408839397669386854496),(361,9445723868171183792224),(366,67076786446355),(373,1153061707239194696),(375,17281708413190526589696146536373886992),(376,3468384250457588424755),(377,3837386676579804274711),(378,869296994811879520),(384,842268249416818790),(385,869295345544462432),(386,57430765657765662059315344),(390,328785315336847385),(397,495452590436704297),(407,8117540284311662231647),(409,217711691915340),(412,314474552673751080640507617306),(413,106115691405456),(417,2535541388632621036715133051977760),(420,2474704055180660948274191175729168),(428,1153027620029792416),(432,4685869343927108313108),(435,1135013221117165592),(436,38083487868852574695440400),(438,31435871632023757810442248),(441,140754601951295),(446,38387896255756103330775116),(447,977375684052385865),(453,12550774947),(454,1049464070926041191),(455,15637749862),(461,1153042464376094816),(469,100059853537308),(482,1876169),(488,15906676860),(491,179226167279687),(492,99517413433476),(493,77378373740823016268734560),(494,1638599),(497,4612122918173140131865),(499,140201155698790),(506,16040943718),(507,11543453769),(509,7969898771131109802080),(512,222658218901580),(513,824258248618221716),(515,833265441161150488),(516,1917132),(521,16980476000),(523,128657692917856),(524,77380661164109754017366173),(525,4685909892270431543313),(528,3800358072196287201305),(531,140750441865369),(533,12885426204),(534,558506284291932241),(535,9445705857621770371168),(536,9445723876418326364256),(537,56631157776457),(538,12953493657),(539,941362834717261920),(540,140203773485158),(541,95668317397088),(543,360328107062009881),(544,122602459422793),(546,1513254010118275088),(547,1513262256791060496),(548,633902075537673315431165706336),(549,14027432032),(550,1153052360249286801),(551,14027399264),(554,14026940512),(555,941364485729419361),(561,3837377653436489867269),(571,4685909894469454659609),(576,436889297707253777),(579,14564270176),(580,14563876960),(582,119310501748832),(586,9445881498006969516134),(587,10404391531424638001170),(590,1031429879932026944),(596,9445602264932790018144),(598,14832738400),(599,16980353120),(600,14832345184),(602,139103053258848),(606,563003284097572889),(607,1135028615823720545),(610,869299193969369241),(616,12913153249393756520478),(618,12913288357382577635358),(619,140202699120736),(620,14966571105),(621,17047478430),(622,1157564759123951713),(630,122610379268192),(631,122610110832736),(632,122609573568608),(633,119311038685280),(634,9445732885817342951520),(635,8191345279406278180960),(636,9445732885817342558304),(637,9445732885816805687392),(638,125907236135081),(639,9445723876418527690848),(652,9445795925764081000544),(653,109962437927015),(656,9445764404414980137129),(659,1144045712696500327),(662,70124486763715967778242662),(668,140200686084253),(669,837769594772398143),(670,1071967224515027046),(671,9408902454660233035878),(672,1062975419899781222),(677,141304358510688),(683,31133566426178101195382809),(686,129757741351014),(688,1153061705829851238),(689,125906229502054),(695,129205167038566),(700,1044961020786155693),(704,1044943977483362406),(711,490950640211279948),(718,125905692598374),(719,15906218108),(722,9445804952204587901030),(727,8634107671771513987225),(728,139104127352904),(733,1648386740300103743),(734,905329640255856742),(738,108863933456486),(744,5192928277174057555558185134530598),(747,574464024742419781414476505113),(748,129208187142246),(749,17249050720),(753,396364600662482969),(755,69823350923296),(802,17249067104),(804,17248559200),(808,140202632290479),(809,16624427273292065200537604),(810,450380305984012292),(811,213862125879372),(812,216056316706820),(813,27202085455049552476389380),(814,218255339962372),(816,220459195646028),(817,217706389553168),(818,224852409729028),(819,224853215133712),(820,12148088980),(822,3219725),(823,3350797),(824,213858098855952),(825,215507366297616),(826,216061149134924),(827,220455168622608),(828,3252551),(830,3252501),(832,3579082729848245305361),(833,3252503),(835,3219739),(836,1058441031329284259),(837,3350811),(838,140199075274854),(840,32439284260889),(841,3219749),(843,3252519),(850,1819489437118480400),(852,8560226105037402456160),(853,4686022487209253994527),(854,128657692524572),(855,3252549),(858,12953460894),(859,2875719),(862,17181941856),(863,4095654622005155168302),(864,217710416576588),(865,3911142140323983622172),(867,224307486343244),(870,21103644608691702721597055422102224912),(871,106114550341728),(876,140200686117008),(878,140200551866512),(882,941364485729673313),(883,140200551833744),(884,4649079464410648657936),(887,92369849450536),(888,139648849444990),(889,106115691372688),(890,89070911914012),(891,7121285486199130292377),(892,140754602672230),(893,106114751766686),(894,1153027619761332384),(895,11879653534),(896,15369347237),(897,106114550341789),(898,97318457319579),(899,12215066678),(900,2072769),(901,9445881489759491457181),(902,12148031637),(903,106114550341785),(904,1031419433430794380),(914,105559089479705),(916,3800475185030400983044),(918,15369412756),(928,386269332112014665571836854288),(929,128656551936028),(931,16980123744),(933,9445602263284059578521),(942,38385571736285695195611140),(943,574470677118281420653844545669),(945,1784988232429828100859857903714308),(956,112162938249389),(958,3911115109377417396240),(960,1067482317256614032),(967,54405572997767690279174160),(970,1153043564894724192),(978,1765480877145907216),(980,18740379571077383293370372),(982,69827377872958),(988,572004985391734809),(996,1153027619828457632),(997,118761014403205),(999,26295833830209098598187012),(1001,38083524784860919274651664),(1004,2398360486598624477200),(1005,824258248953725061),(1007,32040113293503725050454064),(1009,1148524019999678617),(1012,16624242828372074685399044),(1013,1153061159563534462),(1014,32040260867454665727688722),(1015,15705120965),(1016,1783494180103561313),(1017,38388006913699795450445840),(1018,160948829534404260146438127625),(1019,35738288906269),(1023,35738087579677),(1024,1783461189653897241),(1026,38387305887873854989656080),(1029,3542139695506580029456),(1030,3911115109376611991556),(1031,3911115112128210075664),(1032,255046175499060118203006107657),(1033,1053963821054165046),(1037,65288783422205408773849233),(1040,10201342041),(1041,37783433336942139647148102),(1042,13422567513),(1043,99517413482649),(1044,1139541012685242555),(1048,4058752127206357917737),(1049,13423018073),(1050,129757741654118),(1052,1071965574308085862),(1054,8389492795),(1055,140754602934374),(1056,178677753790540),(1057,12148047893),(1058,101167217803417),(1059,2072813),(1060,3911115109379162546180),(1061,77379960349964539975245969),(1062,8707732492637753811089),(1063,1153027620230799456),(1064,53330676531225),(1065,4058752127205888016406),(1066,127558718234797),(1067,463904850171019305),(1069,140203101831270),(1070,125355198283876),(1071,815240603264786518),(1072,4612122919274195189789),(1073,12148048029),(1074,572025878998425655),(1075,10805059646),(1077,106115020169364),(1079,824258248953856148),(1080,35737349365785),(1081,2576168109073645564602134200680478),(1082,1144042963044647008),(1083,12349513881),(1084,9445602261084834865248),(1085,9445777926760882086064),(1086,69823350890544),(1087,17181941917),(1090,12148121733),(1091,14966554779),(1092,55617339971801871317966873),(1093,9445804950007913652393),(1094,833265447134036008),(1095,7416419879478747119752),(1096,1049448671051579432),(1097,1157564200911634496),(1098,7969862734087149789334),(1099,105563988983872),(1100,125906430894233),(1103,117269383594356077916061712),(1104,129208187396198),(1105,125907571679401),(1107,12080922756),(1109,1153049062788432048),(1110,60480052568134),(1111,17114833069),(1112,15369576612),(1114,140200686084250),(1115,101167217844387),(1116,15705350341),(1117,499959488733487194),(1123,9445804952206936744094),(1124,53199119402195294268555396),(1126,56631627382820),(1127,38388006913682202928848921),(1129,292768063391244305),(1130,8389361723),(1131,42540468463932275369824750559830622249),(1132,53330676506655),(1135,905323042515001497),(1136,101167217877155),(1137,99517413482644),(1138,572024229395619902),(1139,1031425481348817032),(1140,8707705475438841536675),(1141,9445728375619639058601),(1143,9445881498006969508009),(1146,7416311779893550694536),(1149,495452590436966473),(1150,98964570120287),(1151,9371810715761507786807),(1152,140754468831328),(1153,4649079464413601824814),(1154,102816619552941),(1155,869295894763405408),(1156,1144035809843478556),(1157,4095654622002202001424),(1158,824258248953856152),(1160,490951190168395849),(1161,563008784206323785),(1162,8389361715),(1163,4021827107815978278944),(1164,69822948237334),(1165,828762948629766310),(1167,571991241496346666),(1168,3837319124235667931153),(1169,35738288791561),(1170,8523849836),(1172,59380540940324),(1173,9445723868168767873120),(1174,129208187396292),(1176,140754468774108),(1177,815241702708314136),(1178,12148088985),(1183,8389492835),(1184,563009334029361188),(1185,1143983578275848215),(1186,554002134774620196),(1187,328785314464317460),(1192,3246955742287815188500),(1193,3578997135614385790996),(1195,35738288889881),(1197,125906229502100),(1199,53330676416541),(1201,1031443075883933894),(1203,12349513885),(1205,1153051260939010159),(1206,3579082729849251667993),(1208,463926292795432998),(1209,391847256133091353),(1212,48384350609439),(1213,855785096552505513),(1214,31435650374687562276347921),(1216,139646433173529),(1217,391848905669009433),(1219,9445800448059164459184),(1220,463904850170945558),(1221,68727664812061),(1222,68725986779165),(1224,76771438561934724940693533),(1226,680100174488068169),(1227,3247018800378709966856),(1229,69827377741886),(1230,436899197540294726),(1234,9445602264933326987424),(1235,8523849820),(1237,100066430844982),(1242,7099155351487940967603626408411166),(1243,83019436851287),(1246,9445602257235738886297),(1247,1153027620231053345),(1249,71335183583358810579746910),(1250,3246874671996763054100),(1251,4058752127208773902383),(1252,3247018808627597598759),(1255,69827377856604),(1256,1153052360450637933),(1257,38387305910397901178519568),(1258,12282405017),(1261,129205368479917),(1263,1941733),(1265,104466155413667),(1266,5719941592802364574673127533150226),(1267,486445941139071012),(1268,1058442681066487971),(1270,6789181034780523896965),(1271,56218297500276246609862664),(1272,391843407506751513),(1274,423386749323370521),(1275,495452590638030889),(1277,89070643478552),(1278,138549337817212),(1280,104466155241623),(1281,55617303037778584380014728),(1282,869299193969549478),(1283,67076987772963),(1284,140200283398314),(1285,109961364119641),(1287,1144024266716463193),(1288,900819991233503286),(1289,2097405),(1292,139104127287360),(1294,671084724667727880),(1297,32439284391977),(1298,864726316518416407),(1300,436900846807425041),(1301,2875675),(1304,3579064689608527872017),(1305,38387305919409498479771664),(1308,463926291654434857),(1309,69825498456095),(1310,100617462030484),(1312,128656552149046),(1314,101167352037528),(1315,3732416507834016463859367297622024),(1316,15705145524),(1317,6899897527468902645788),(1319,990887036516016261),(1321,57430728336364073327468552),(1322,571992890763616281),(1323,1031445275443667077),(1325,752161617890566245),(1326,138550613155964),(1327,125355869315179),(1328,69825297129531),(1329,828761848849571973),(1331,128656552034344),(1332,69825498406943),(1333,68726255485005),(1336,292768063391211537),(1338,141304223744064),(1339,35738087710761),(1341,35738087579673),(1342,797194311400996900),(1343,3837233542096906035205),(1344,6862873412388811972632),(1345,141304223744096),(1347,106115154485396),(1351,468400752277372933),(1352,53330676531229),(1353,3246919713490326421521),(1354,106115154485412),(1355,486445941138989091),(1357,16980484276),(1361,3246811620502199762961),(1362,14832083003),(1363,138554170245244),(1364,4095654622005155168305),(1365,468400752277348360),(1366,35737819144217),(1367,3837377657284981891077),(1368,67076786446371),(1372,101167217672232),(1374,15369412773),(1375,15369437365),(1376,3579064697305511960584),(1377,35736879570961),(1378,3246847647099859902472),(1379,572025878998425662),(1380,69826370822199),(1382,463906499706937385),(1383,122604070322286),(1387,69823350825001),(1388,2109588495269298967992738181750792),(1390,722988418703505544119266115588),(1391,499956736397221924),(1396,572024230268117079),(1397,1153027620231028896),(1400,12148048025),(1401,391847256132993049),(1402,216057726263300),(1407,3246811622151735681029),(1408,38387305919409498479984711),(1409,328789163828871193),(1410,3173164278886158188548),(1413,53330676473887),(1414,31435318297265438351237145),(1416,16980418753),(1419,824258248953847960),(1421,463918595274367001),(1423,53330676416537),(1424,101167217672229),(1433,53330676359185),(1436,68726725287965),(1437,68726725304412),(1438,31435871735624144043712520),(1439,4612122919274195165209),(1440,12349513768),(1442,4612172464368527310916),(1444,14966767767),(1446,3914960668636651497293875316981847),(1447,1139509670294855712),(1449,8389353501),(1450,8389402715),(1451,572025878998425659),(1452,68726725288027),(1453,1031419433027993733),(1454,1769944892676685828),(1456,3247018800379179769864),(1459,8227711776020429873174),(1463,463922444571959369),(1464,436900846807162889),(1467,17181941995),(1469,9297992278594801811496),(1470,69822948237350),(1473,17114341551),(1477,468430992672432175),(1481,68726658211932),(1486,16980345025),(1487,7379517376985113370756),(1489,8389484645),(1490,125906430894243),(1491,3578997135614587117588),(1492,572024229194113079),(1494,571991241227903023),(1495,69827377766429),(1499,990902432094724249),(1500,3578997148809330630676),(1501,1144053409278304382),(1503,3800358068347996520473),(1504,70125077104573321095487640),(1509,572024229798092847),(1510,8560118007651766509701),(1511,8560118009301034123397),(1514,815240603197677592),(1515,684603773108674584),(1517,15571132580),(1520,1062977070777671843),(1522,31435650374687562141933576),(1523,572013781484757033),(1524,3579082729848782200849),(1526,842274297670394025),(1527,628911625031406149845175746576),(1529,16980475997),(1530,139653681873022),(1533,900812295256481924),(1538,35736879603729),(1539,128656552181818),(1540,15705145516),(1541,106115020202153),(1544,4685936917165052977193),(1548,68726255525965),(1549,9371972910221762240575),(1551,688321261383786147337877004296),(1552,17181941940),(1553,1026875694313054231),(1555,140200686084266),(1557,12148056104),(1558,6641399880319473745993),(1560,1153052362061488304),(1561,129208187396260),(1566,3579064689608527888401),(1567,14832099453),(1570,69827176415279),(1571,1148547112495489214),(1574,12148088997),(1575,572025878663061566),(1576,99517413482653),(1578,31435502800738821360656454),(1582,30239120105491),(1584,3800425643785031442457),(1587,3800484190580187258921),(1589,905319193217540233),(1591,31435797948640151952490501),(1601,106115154485405),(1602,67077122334770),(1604,12818325536),(1606,129757741424773),(1609,4827797863492606607893446817030214),(1615,2072796),(1616,2072733),(1620,810704562674917401),(1622,572013784035156041),(1623,1153052362330144817),(1629,7084364964907732607040),(1630,418884799030812742),(1631,7047493993659207155852),(1636,7379400247656378327068),(1637,1135006622772535420),(1639,139654956556414),(1642,1134975279509479447),(1648,128658431582413),(1651,3837386691973973581859),(1654,391847256401567769),(1655,31435318297265438485323793),(1657,8412165691662844444697),(1659,7084369478954062643348),(1661,9297978736455878959163),(1666,125907236135076),(1668,12147990568),(1669,3984965149814424313933),(1670,463924643527991334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2470950 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb240dcc34f0685 0x12940c7895f1522 0x15c3b783f702e2 0x6e20b8c1cf0f06) (w 0x2ce4548839f0b1a 0x1c620dcc18f08ea 0x1be40ba82a500aa 0x1e1405786450ea2)) (q (w 0xd141a98351069e 0x53c3bf81cf0f06 0xaba0eec0570ede 0x78c3b640af815e) (w 0x1c6405782ab0ea2 0x255c0bc809902fa 0x6e40ee83970732 0x15c3b7814f0efe))) (q (q (w 0x5c43ba81cf0f06 0x266c3c240af8ef6 0xe6c27b86450982 0x121c24c839902f2) (w 0x73c3c184a5089e 0xab407881be8373 0x297c3be876d011e 0x13d40bc816b073e)) (q (w 0xd3c3c286450736 0x113c0dc835306a2 0x1294253849f090e 0x1e0c1c980af0932) (w 0x15c3b7814f039e 0x1cd43bd81710eea 0xd141a9812c815f 0x1db2078c0570ede)))) (q (q (q (w 0x2bc0a18771049e 0x3c40db8862825b 0xabc37489f70eda 0xd441a280af0efe) (w 0x4b41a98785069e 0x53c52f81430ee2 0x15c3b781cf0f06 0x1dd4245802282e3)) (q (w 0x1c640a18771006a 0x5c4156875102ea 0x12c20bac0af00ae 0x2740ba849909d6) (w 0x4b4057839502e2 0x24ac01a877482e3 0x5fc32284b10e32 0x17fc2c686750fbe))) (q (q (w 0x2bc3bf86130c2e 0x4b41a98785069e 0x5c41cf814f14be 0x15c3b781cf0f06) (w 0x319c684876c82eb 0x3c41cd877b0eea 0x2bc0a7877f0c8a 0x5e409683530f0a)) (q (w 0x15c3b78171073e 0x1f7a078c1750932 0x5d407884a10936 0x1e0c0a78a5f02e2) (w 0x3c602b876f039e 0x1dc41fb80230ee9 0x3c423880af0286 0x18040bb86f88047))))) (q (q (q (q (w 0x2be01187730c8e 0x13e427f84d7086d 0x136431d40f18d9e 0x25ca096c08706f2) (w 0x1dcc1a28371023a 0x47602b876f0046 0xbec0b4820f0ea1 0x184c48a822b015e)) (q (w 0x1dcc32380570ede 0x78439a40af8046 0x1dcc08e80af094a 0x1c64072876d0046) (w 0x1dec02587850916 0x50e24380570ede 0x1e140a182a10f05 0x1dbc243877b0096))) (q (q (w 0x164431414380ae 0x129405740598eda 0x39408e80590e6a 0x1e1415087830286) (w 0x1db402b876f0096 0x2be21a871880b3 0x1db4011877300b2 0x53e57f876280b3)) (q (w 0x76417d806d0291 0x4ec32c8af50526 0x28e462e83d70d66 0x4ee2aa820f13ee) (w 0xbea02cc0590ef5 0x5d6579817185e2 0x23bc24a8751041e 0x113c01187730c92)))) (q (q (q (w 0x15c3b780e508fa 0x1b3c26086b509b6 0x19241cd84f50352 0x1dec22780230ee6) (w 0x2624260817082ef 0x47437c863b041e 0x1d444d387850b7e 0x12b447587831812)) (q (w 0x3940bb8499095e 0x15c3b7877b08fa 0x8c3b986490286 0x1dcc0578059089e) (w 0x29a02cc76d0046 0x12240dd810b1692 0x192402b831f019e 0x1be2057c0230ee6))) (q (q (w 0xfdc235410b823a 0x1dec072877b0982 0x16405787190eea 0x47602b876f0eda) (w 0x17043b887810bd9 0x6a436789190d6a 0xb3c27d8785037a 0x1dcc32480570ede)) (q (w 0xdfc08541438046 0x50c24c89a70f0a 0x15c3b780e5023a 0x1dcc32486bd0f06) (w 0x2bc38c877b0046 0x2be02c87750eda 0x8c3b984170099 0x19444d38784809b)))))) (q (q (q (q (q (w 0x29c27a86cf0932 0x1e0c08e804d015e 0x8c3b986490d7a 0x311a026c0590eea) (w 0x13b44d387850db2 0x192435e87830932 0x13422a80230ee6 0x1dbc36c81f2815f)) (q (w 0x1dcc324877500ae 0x4c43a8410b8046 0x1dc413781690e6a 0x19243c280e51232) (w 0x15c3b780230ee6 0xd438c877b07ee 0x32140fb411d8eea 0x124445d82d516fa))) (q (q (w 0xcec4cd862d0ee2 0x269c308811d068a 0x1c6408587850bf6 0x15c3b780af006a) (w 0x1dcc32486bd0f06 0x1db402c87750046 0x112c604804d08aa 0x12944b64035809a)) (q (w 0x1dcc2fd810c809b 0x14e40b140af8046 0x1dbc057898b0e6a 0xd4011877300ae) (w 0x184c24c805a80af 0x1643ba80230ee6 0x15c3b88601006a 0x8c0e787828047)))) (q (q (q (w 0x6041b2815a8047 0x15e32386f8806b 0x52a02cc3710c6d 0x1ec3c9405b8c0e) (w 0x130427d407b8f0e 0x1e8402587cc815f 0x89429e80ea8217 0x436303823281d7)) (q (w 0x45e08b8bfb0231 0x271a08cc28f0429 0x65c339411d8526 0x26c08241318306) (w 0xf020a1c04507d6 0x38c3a2414b9082 0x3114366415b8e72 0x19bc36341638392))) (q (q (w 0x2edc39b416980ca 0x24020b8c499094a 0xb1c01141779536 0x60e654878682ff) (w 0x2d720cbcba30ef9 0x6a61b287a50fd2 0x247a0dbc47d0f25 0x1e320dcc2d506ba)) (q (w 0x29a0e7c7970aa6 0x5e419741dd8876 0x17cc4e48d0c83c3 0x24a0f1c3d508f2) (w 0x152c1da40938136 0xaea0f9c3230376 0x8a0fbc54b089e 0x215401141f183e2))))) (q (q (q (q (w 0x7a60f48022842b 0x1e1a10dc6470ac1 0x176c0bb40118022 0x772116c79b0457) (w 0x2f544ad41dd889e 0x1b0a119c71b17c2 0x91438d424f8922 0x162c2c6815e84c7)) (q (w 0xa86470802282bf 0x24c215dc39b1065 0x338420442c18bb6 0x2640af82ae858f) (w 0xe6445d8bcb02fa 0xd4c432887d0c5a 0xb2624f89250bf6 0xcc2b389130e45))) (q (q (w 0x1cac31584d10466 0x1df436d858b0ae6 0x8c0be818b0cce 0x127c49284150b12) (w 0x84439785fb0c26 0x256c4748bd48317 0x1cbc0af871b0e56 0x57e2c480230422)) (q (w 0x1c7c0af82630e2d 0xe7c1cc82a9069a 0xb2438e89250316 0x84439785fb0c26) (w 0x2f2c1aa8ac682bf 0x66c317418b8bf6 0x1f2c27982968337 0x9dc03889fb029a)))) (q (q (q (w 0xd3438f80e90ef2 0x57c38a819b068a 0x249424c85890316 0x1cbc01185fb0c26) (w 0x278c007415f8422 0x3a0c5c023110a 0xe640c7871504ee 0x8c442818b068a)) (q (w 0x20a430d419b82be 0x66c38d42338c3a 0x8a0afc15f1502 0x16cc47d419b889a) (w 0xa5e1bb85010c6e 0xa12164c3d51159 0x1aa2142c2d5068e 0xeba167c44f04e6))) (q (q (w 0x57c39042f18de6 0x1cac0f78832865f 0x1c52198c82113ee 0x2cea0fac4a503ea) (w 0x7ac0fa85230b12 0x1c8c1e3872d17aa 0x27dc39587270082 0x1c2439783310636)) (q (w 0x7d6243824883d7 0x7ac0fa8bd70e45 0x27dc395853707a6 0x7ae107854f0462) (w 0xcac4fb8abf0e55 0x1c6c11882ed03d6 0x7d623e880283d7 0x4c56c82890ca5))))))) (q (q (q (q (q (q (w 0x2c1207cc0fb01f2 0x214a07dcbbf151e 0x28c2198c9f71846 0x1aec32c86670026) (w 0x153c19843438d66 0xb02198c1eb041e 0xb061988807095e 0x8e21aac0790d49)) (q (w 0xfb400986650d62 0x12404c809d12a2 0xd541ca89508133 0x83c2a7809901f2) (w 0x2b1204cc28901c2 0x1964333803d0026 0x2641eb86b30d76 0x83c07d828901c2))) (q (q (w 0x92441940138a9e 0x14241e9801308e2 0xc6c29b88310be6 0x153c1188c5d10a6) (w 0xb04198850d041e 0x394429409983d6 0x4a11cc20f0a9e 0x20c42f983310a1a)) (q (w 0x14dc62e831b0a12 0x7ac11c80990906 0x4e107854f10a6 0x38407c8bb906a9) (w 0xa1c5f240f98512 0x75c00983d101f2 0xd0c1eb80490842 0x38428480fb0512)))) (q (q (q (w 0x214c18d85371062 0xcc4107854f18ba 0x7ac11c80990906 0x69414c812c8027) (w 0xc7c1d883af0e1e 0x18fc11940998c86 0x2643e883470f7e 0x20c41a289f70026)) (q (w 0xb442e40998a9e 0xb8c172833d03a2 0x2f9c3e887bf063e 0xbb404c88171836) (w 0x20c41a289f70026 0xb64fb87970a9e 0x184c59984150ef9 0xd3c04cc61116aa))) (q (q (w 0x17cc107885302ba 0x153c418831b0a0e 0x3e64fb802d102a 0x9d415c81d714f9) (w 0x262c3a48797025b 0xb440a80f90fa2 0x17cc10789f70026 0x153c41883450636)) (q (w 0x2e940ff800e805b 0xf1c0b840f9863e 0x3e43c980410f1a 0x184c308842b0b12) (w 0x49c3cd40f99316 0x32c4fe412793ee 0x49c18f8ba51622 0x1272065c02d0026))))) (q (q (q (q (w 0x3e4065878b019e 0xb418d85f30026 0x32e0258806805b 0x13a207cc28906a9) (w 0x1adc1eb4127936a 0xdb404b8047024e 0x41f28adc812f 0x1aec09380ed07ae)) (q (w 0x199c36b86850d2a 0x83c04b867700f2 0x2a3c34981de8003 0x41ca81310476) (w 0x3dc1a78353041e 0x57429b89f70026 0x14242fb820f10a6 0x153c418802d0636))) (q (q (w 0x19745b886628003 0x227a04bca8f0482 0x25c15683950ce2 0x402080e708ce) (w 0x574284802d069e 0x214c18d85371062 0x1f72000c20f0a9e 0x75c4fb88031162)) (q (w 0x11d4107854f0476 0x199c156800108fe 0xf5c35d8351069e 0x14dc000847f08ea) (w 0x153c418820f0a9e 0x25e2a78830805b 0x1f343c9831f1131 0x4c4fb802d1006)))) (q (q (q (w 0x8a000c00108ea 0x4108402d9a0a 0x3b61ea853681cf 0x10c20b8c7930f1a) (w 0x258c40a41a58876 0x1f94246844f13ee 0x153c073880701da 0xa940008013041e)) (q (w 0xd1418f811a81cf 0x153c00980011062 0x77e15b802283a3 0x7ae2a785d109ae) (w 0xba42d188e910bd 0x20240f5802303f6 0x1f3409083530f76 0x4418834503a2))) (q (q (w 0x7ae2a7820f0026 0x19143e683531011 0x153c41881eb0c92 0x241c01141eb8002) (w 0x200a0fdc1bb063e 0x39c3c981eb13ee 0x4244e8861483d7 0x426227864903ee)) (q (w 0x126408489a7102d 0x17cc3f0848d05a6 0x3b418f831b13ee 0x153c10780e703d6) (w 0x432480130376 0x4244fb87968213 0x5960b281708213 0x83c2a7810903a2)))))) (q (q (q (q (q (w 0x42615280010026 0x4c107854f02c9 0x7ba0b2c2a50002 0x221a0b8c1650002) (w 0x256c175833f018e 0xd4c3f380230c8a 0x48404b87b5068a 0x3b400080130f8e)) (q (w 0x5940b8854f041e 0x59608481eb01ce 0x135c0a08c6b0229 0x96421d81dd09fe) (w 0x8c06c833f067a 0x306c3df864510a6 0x1f44246844f0242 0x25c4fb83450fc2))) (q (q (w 0x7ac076810902ca 0x83c2a782ed01ce 0x23fa009c0010026 0x1bec1d94097868e) (w 0x1c54072874481cf 0x135c37d84a901db 0x240a084c54b0c76 0x18443098573094e)) (q (w 0x8a0a0c60116a6 0x59639081098212 0x59407281090f99 0x288c56685b30282) (w 0xbec42b834516fa 0x1cc20b2c20f05aa 0x2df400981651286 0x59616a820f05f6)))) (q (q (q (w 0x5043a7812d0f39 0xd145be8a23012e 0x2a4012806282e3 0x13fc232811507de) (w 0x9624484b10192 0x122401288950e6d 0x92031c54b0376 0x18c39e81af0c8a)) (q (w 0xb5417d80d90462 0x5940b88141004b 0x288c56680130a9e 0xb54107885716fa) (w 0x224c2a587d480c7 0x207432687ea8153 0x18ec26b80e6822b 0xd140dd81150152))) (q (q (w 0x2a435e41158046 0x16cc08a80970faa 0x215c5be8acd0026 0x2a6031820f05aa) (w 0x1cba073c0e70045 0x2894390411599aa 0xbec108811482cb 0x83c03180a905aa)) (q (w 0x2a653a81fc80c7 0x83c5be8acd103a 0x18da0b8c063131a 0xd1400985b30c86) (w 0x4540b882d510ae 0x263416a820f05f6 0xbec566816500c6 0xf6208ac2d5041e))))) (q (q (q (q (w 0x28a456c4165949e 0x191c3e640438086 0xb5417d80e5159a 0x15fc4f24171841e) (w 0x1ba434383ff0c12 0xd6c16a80430ce6 0x1e4352824083a3 0x13040e8819301fa)) (q (w 0x317424181710c76 0x288c56680130b66 0xd6c1a282fb16fa 0x83c03182d510ae) (w 0x1c6a07ec1150a9e 0x5c638a81d710c6 0x3f42a7820f047e 0x2541aa41d1822a))) (q (q (w 0x288c16a885706b6 0x8ea0e8c1d1159a 0x83c07e81d102e2 0xbea07ec1150a9e) (w 0x3f439882d51286 0x1e7207ec20f16fa 0xb5442b8097086a 0x25e07e820f16fa)) (q (w 0xc7c531882713f9 0x1e6c3ea81158046 0x25a0b8c98d159a 0x18c0b88023115e) (w 0x2b34215817181fa 0xd14096879283a3 0x7ae10782d510ae 0x7de2a784750e8a)))) (q (q (q (w 0x223c01d8b21047d 0x33c3a280410e7e 0xbec06c8737063e 0x7dc2a7820f05aa) (w 0x6b432383b283fb 0x23d401d82410552 0x215c1a281ad01b2 0x7fe10782d505f6)) (q (w 0x7fc3c6804103d5 0x215c1a281fd025a 0x7dc2a7820f05aa 0x3f404b817103a2) (w 0x6dc38d404180c6 0x25e13c802280c7 0x8a07ec2590045 0xf4c2eb412d91d2))) (q (q (w 0xd4437441718bc6 0x7460098857042e 0x8a0f5c2c50045 0x7e401141f78586) (w 0x79e0f3802283f3 0x8a0fec5a90045 0xa0401141ff8b2e 0x8e613d80228467)) (q (w 0x8a038c0710045 0x9f4011424984fe 0x9d615f802284b3 0x8a12ec25d0045) (w 0x166c011406f80de 0x97e12f802284f3 0x8a130c2610045 0x95c011427b856a)))))))) (q (q (q (q (q (q (q (w 0x96e12d802284af 0x8a034c0690045 0x2324011406b80d6 0x9fe473802284fb) (w 0x8a140c8e30045 0x276c0114287920a 0xad637b80228533 0x8a15bc84d0045)) (q (w 0x2bac01142b98af2 0xb063808022857f 0x8a161cbcd0045 0x27b401142c593d2) (w 0xc6e4f1802285d7 0x8a198cc510045 0x1d7c011435b8b3e 0x9de13b802286cb))) (q (q (w 0x8a1bfc59d0045 0x2d6c01143958e22 0xe9e2d78022873b 0x8a1ddc8df0045) (w 0x13f401143c19146 0xace159802287a3 0x8a088c1110045 0x33dc011405180a2)) (q (w 0xf7e290802287b3 0x8a1f2c6890045 0x4fc011426d84da 0x360068022827f) (w 0x8a1f7c5a50045 0x15bc01143f78ac6 0xc06180802287ff 0x8a14ec29d0045)))) (q (q (q (w 0xe2c01144178fc6 0x107e44280228717 0x8a212c74b0045 0x7b401142018402) (w 0x10c6413802283db 0x8a21bcc8d0045 0x302c01143db87b6 0x11464638022889b)) (q (w 0x8a010c0210045 0x59401140318062 0x107c1c5800e8047 0x114e0fc800e82cb) (w 0x102222cc28105d2 0xc4153445b8336 0x201c58d87e4854f 0x1e8c4c187dc88bb))) (q (q (w 0x11a60678bd488c3 0x1ebc22ec45d0e5d 0x122e06a845888e7 0x1162247c281001d) (w 0xa84229449584a2 0x12762b48c3288a7 0x14ca12fc25f0b0d 0x1022254c5bb0232)) (q (w 0x96c04644ab8f2a 0x12b420444af8b0e 0x96e12d85868967 0x299a217c44b085d) (w 0x306419944bb83fa 0x6f41ac43338fe2 0x16842a043598676 0x258c4968bf5054a))))) (q (q (q (q (w 0x121c2278567078e 0x132e07e8238898f 0x15a418b8bc101e5 0x112c43d44d1859a) (w 0x15a40f88bda89a7 0x115c29385ea89b3 0xf2c24e82b70472 0xf440f889df06fe)) (q (w 0xade1e08569059a 0x1f9a1bfc48b0f39 0x205c0f783f711f6 0x129c363858b0aea) (w 0x18040a086130c22 0x255c4bc83690cce 0x1dac1558ac316a6 0x1d3c1cf880904ce))) (q (q (w 0x7be4c0879d06fe 0xcac1b4c03105c5 0x1f5c0f782ed0783 0x7be3ce826701ee) (w 0x1f9a274c2a70f39 0x21d422482bb12a2 0x9f40ff81bd08aa 0x97409681e7017a)) (q (w 0x3dc20f84e90502 0x1924133876b06fe 0x9f60f7817f0f3a 0xa0405e8981029d) (w 0x288c1bf874f038a 0x99c3b5827d0f8a 0x53e3ce82a70f3a 0x2a5406b81e70de1)))) (q (q (q (w 0x53c3d8827d950e 0x20720a7c79d03de 0x4020a7c14f0422 0x1f9a0f7c0df017e) (w 0x157441a81d71606 0x139426188088577 0x4ec107846286ff 0x126c1bf413b8aaa)) (q (w 0x333c4c8874e86ff 0x2072224c14f0906 0x53c241844906fe 0x203c06d812686ff) (w 0x7bc5188ba70202 0x155454b880d017e 0x8043a7881715fe 0x1dac40e8591199e))) (q (q (w 0x1b7c33086d704ce 0x53c241837f0802 0x122c3a740db8f3a 0x80605e8458824f) (w 0x49a1bfc79d0202 0x9f43eb4127897a 0x202407287b1024e 0x53c24180db06fe)) (q (w 0x2e9c3f340db8f3a 0xa0410a80bd0ace 0x99c3b584370de2 0x49e4ef879d029e) (w 0x8560938ba3102d 0x15c44238bbb0c3d 0x9f410a881c84fb 0x13ac2078616842b)))))) (q (q (q (q (q (w 0x36c0a784830942 0x117c30f427d842a 0x102c28b81d705d2 0x205c2aa84eb085a) (w 0x211c3a784a3024e 0xff413e881d199e 0x53c241821501b6 0x36e3ce82670ed6)) (q (w 0x333c3a781870151 0x61c48440a981b6 0xaec1fa8cae824f 0x111a0a7c5930066) (w 0xc44523409b8136 0x1dac12087e90f62 0x99c3ce421584ce 0x53c6708bf484cf))) (q (q (w 0x1dac4048b1b0066 0x131c3f3864904ce 0xcac4b3879c829f 0x9f617680f70462) (w 0x9f415dc2670ed5 0x53c3eb81870e9e 0x1604378414f81b6 0x1f9c40483d50066)) (q (w 0xfa41e983cf098e 0x131c3f385590772 0xb60f4802c84fb 0xb437889df086d) (w 0x13643b5804904fa 0x3dc2638a0f0fce 0x59a0a7c14f0f62 0xc0c3d84167817e)))) (q (q (q (w 0x1d3c011879c84fb 0x8e0bc8187024e 0x192443c826f05e9 0x49e06d80230fae) (w 0x1fa410a80f905f9 0x1f5c07281030182 0x3e60b3818502f6 0x3e43eb817904f9)) (q (w 0x1f9c50780491012 0x3dc093874f0736 0x192440b855502f2 0x99c3b580230fae) (w 0xb1207cc0db029e 0x21d40bf82a703ce 0x3e406d80230fae 0x288c3d840238f3a))) (q (q (w 0x845f787c51906 0x1e745aa8ba31832 0x6543eb81890e9e 0x8c06d81810326) (w 0x2a615d80a9103a 0x1d3c0ca82b70fad 0x205c06d80230312 0x1043e240f98152)) (q (w 0xc443d883f70042 0x3e43b5879d01a2 0x1f5c3a780a9102e 0x36c01181950312) (w 0x28c2b384568043 0x17b42f48233083a 0x2af44ef864702fe 0x8c19582e28047))))) (q (q (q (q (w 0xfdc55e80010b66 0x8e176823101ee 0x22ec37485fd0c21 0xf8c5568b330226) (w 0x1574000850d16aa 0x84011878b13be 0xf40a487f48147 0x108456f823f00da)) (q (w 0x2a6000854f041e 0x8a41e586e50bd5 0xcc28e8835052a 0x75c054803910b6) (w 0xbb4118878b0146 0x28e010802313be 0x1e22054c0330a7d 0x402085b300b2))) (q (q (w 0x28c323817f0152 0x8e01089df0046 0xac40a48b5d0d45 0x8fc036823b007a) (w 0x1b62a7820f15be 0x11ac4c481611021 0x8dc32a80fb01ca 0x14d416b8c5d007a)) (q (w 0x30f2051c20f0bee 0xd0c1aa83d701ca 0x28c56082410516 0x31742fb82d70a6a) (w 0x130402140a3841e 0xecc31d87d302f2 0xbec1a2815d0526 0x83c1c980a310ae)))) (q (q (q (w 0x5fc01086470b66 0x120c020854f0002 0x30c404784568087 0x2b0414583550bde) (w 0xf840248bbf071a 0x28e2d9820f0462 0x4051804300d9 0x8432383930906)) (q (w 0x191c1b9400182fe 0x9b419883288087 0x1640bf82310832 0x1ea2051c0390c8e) (w 0x20fa054c73b05aa 0x3462418b3f0982 0x3443a481db0151 0x1b641bc808f0146))) (q (q (w 0x75c021805706f6 0x191c02c82ed01ee 0x288c1aa40438072 0x1cfc39d8b030d22) (w 0xd52054c08f01a2 0x1a4451180d19452 0x2cfc39f873b1606 0x2a436c863b0982)) (q (w 0x191c02c83930906 0x32fa054c21b0072 0xe8c03580a305be 0x15c1bd86d906f2) (w 0x10c054870b0652 0x5fc000803900b2 0x8c401080f70c8e 0xb92000c02305da))))))) (q (q (q (q (q (q (w 0x532011c2a11976 0x7f43a1404380e2 0x1924169405783fe 0x22e155808a80b3) (w 0x1df2051c1f70a31 0xd2c03b8b551666 0x20f420a8a77068a 0x2d5c3a786010c26)) (q (w 0x23645aa87408153 0x1804309883d082a 0x1b9c22a845081b7 0x36c03b86450712) (w 0x2e8c0548397055a 0x29dc1fb80390e92 0x48439c883d0b12 0x2a639d8b570e9e))) (q (q (w 0x1c3206dc0cf08b1 0x1bd207cc6690602 0x16c3a740fb883e 0xe3c34687390e76) (w 0x327a02dc31301f2 0x974054874d0d5a 0xcac11283e503aa 0x79c02d87330862)) (q (w 0x16e07d818d0e7a 0xce01988a1058d 0x315202dc05b0e6d 0x2a665e86c3081a) (w 0xa7207dc72d0e6d 0x1cda07dc0fb0582 0x4b439d410388b2 0x184c1cf86010552)))) (q (q (q (w 0x33c3868715032a 0x1cf439b85890206 0xd1442841138c2e 0x1c3418d8715024f) (w 0x180439d82e915e2 0x1d24494861103ae 0x1cf439b805b01f6 0x53e42181068293)) (q (w 0xabc3998095189a 0x2dc08e815d0132 0x120c0ca8851163e 0x19f402d85010a8e) (w 0x2e8c0a4860d0666 0x3ec3a4873d0e6e 0x2bc439b40998226 0x2640cc8714816f))) (q (q (w 0x94408140998e6e 0x26604c874d0207 0x4041df86af1001 0x1ccc54987cf128e) (w 0x38c23e8739048a 0x2f2c30784110e8a 0x151c288801f0bf6 0x2f405b87150a02)) (q (w 0x75c174870d038a 0x3ec3a4805b1252 0x1cf439b81030e9a 0x8c4047800681c7) (w 0x1ce419583450dba 0x38c3a78a090636 0x1c5438681c504ba 0x75c39d80b705d2))))) (q (q (q (q (w 0x1d2402d8929107a 0x634081874d01f6 0x4b438640078e6e 0x31340fb82e9016f) (w 0xbb4090832b0e76 0x162439b818d0e7a 0x38e081874d000e 0x1d14187847d136d)) (q (w 0x9541028335068a 0x124c34f8533140e 0x1b0c03c86e90922 0x2b0c3098a7b14ee) (w 0x1ccc0b2873b0c02 0x3dc0718739048a 0x1cdc02d85010a8e 0x16342c5873d0132))) (q (q (w 0x1d3407d8749000e 0x5544d340798206 0x162c0b2873b069a 0x3ec3a480070b1a) (w 0x1e402d85fb1796 0x1cf4081874d0e2a 0x38c39c82450e66 0x46a003c73703ca)) (q (w 0x13ea02dc64906b2 0xa5c03b4079895a 0x1d24367839b0e7e 0x12b41bb864701f6) (w 0x1d1400382cb0e86 0x235a04cc0071706 0x1ce4003864700ae 0x42417d40578132)))) (q (q (q (w 0x4c10785b3004a 0xe4c16a805700ee 0x9604c8739000e 0xecc36780fd184d) (w 0x15e003864706e2 0x5fc02b80250e75 0x121c0e14025800e 0xe445687451992)) (q (w 0x194431d86cf0b66 0x1c32380fb0e92 0x23bc47580f080af 0x1de3238487089e) (w 0x11bc03b8cc907cd 0x13043a280ed08fa 0x1ce40f9871500ae 0x9439982cd0132))) (q (q (w 0xc8c40d4057800e 0xbe406c80ed0912 0x1b6439d86cf05aa 0x15c1a2837106f2) (w 0x26439c80250e66 0x191c5bb4025800e 0x1ab45ce4057800e 0x15e003874d00ae)) (q (w 0x1c5418e80010e65 0x1c39b8417031a 0x9601280570c46 0x1ce402bc3110319) (w 0x9639b8007004a 0x56c39b8057000d 0xafa003c0250e9e 0x1d4a012c6490d9e)))))) (q (q (q (q (q (w 0x15e1c98323111a 0x1cbc4038ced0f85 0x36c010873080ef 0x2660da80068043) (w 0x1af2071c48b000d 0x35400340ed9506 0x88c12b81d481ab 0x3ee258800681e3)) (q (w 0x1a081c87f000d 0xa8c125410984ee 0x86010879c8227 0x1a064c0c9000d) (w 0xf1c016411d835e 0xcac02f80068293 0x17e38b8393097a 0x299c377813f0085))) (q (q (w 0x22d409587031496 0x309c07e825d04c2 0x2cfc26081c08087 0x120c1b88043000e) (w 0x263406a40438e2e 0x1d64021875708b2 0x1a021c76900be 0x12c3b0405f90c6)) (q (w 0x12f402f413f8eaa 0x30ac09f83110eb2 0x1da438b80430042 0x4fe0dd89bc8087) (w 0x6920aac35f0ef9 0x1ee43d5415b8912 0x56a0aec7bf1006 0x1424673415b895a)))) (q (q (q (w 0x3f4367800c82f7 0x61610c824c8303 0x2ba20c6c0f71065 0x22ec49241998bf6) (w 0x12c40141a596aa 0x161a0dac7ab035f 0x9e421b40898112 0x70e64180068383)) (q (w 0x192437e81570235 0xaac3be41d58622 0x53400341e58fbe 0x7ce324884e829b) (w 0x4fa10acca1000d 0x8209fc2cd0c92 0x8dc0a7421b8c8a 0x9842c3414f83ae))) (q (q (w 0x89626f824e8447 0x2d4c5d18c1902d1 0x2814055830882d3 0x2d540f240ab8622) (w 0x7f420441e59832 0x8de205880a8453 0x7965d18b0b03c9 0x5d2023c04706d9)) (q (w 0x1f6a0bac47d01ca 0x1a4028423b81ae 0x1a60fb83de80a3 0x2542078c1e901e1) (w 0x11d420d424d890a 0x9560f48bda849f 0x13420eec48d03b9 0xd8c5d640098012))))) (q (q (q (q (w 0x7e280801e84c3 0x82133c55905dd 0x191c010426d8c7e 0x9de1c0802084df) (w 0x8213cc6330041 0x16fc01040398072 0xa2e2e3802084fb 0x82149c3770041)) (q (w 0xe24010429586e2 0xa861c38020852f 0x82158c3790041 0xe1401042b786f6) (w 0xb061c180208577 0x82163c4390041 0x135c01042cb8a96 0xb7e31d802085a7))) (q (q (w 0x82171c6370041 0x18d401042ef8c72 0xbd631184da8043 0xe4201bc623006d) (w 0x188c26e42f98c46 0x4f609e80068607 0x1a092c125000d 0x1c4003430f8972)) (q (w 0x31e063800680e3 0x1a0d6c1ad000d 0x6c400341ab8356 0x34e06980068363) (w 0x1a037c06f000d 0x684003406b80d6 0x67e0cf80068343 0x1a198c4b5000d)))) (q (q (q (w 0x68c00341b38366 0x51e0a380068347 0x1ca003c145000d 0x4ac0df40738256) (w 0x4ae09584be828b 0x1fba0dfc38d0071 0x13d40b586ff130e 0xcd6227839b0ada)) (q (w 0xb262d982c90071 0x13bc2f681bf0be1 0xa2c17141bf890e 0xd660ff84508687) (w 0x225a1b1c47b132d 0x119211dc23b162e 0xb8a1b6c0c901f6 0x11ec1f4437184ee))) (q (q (w 0xee43e6837387aa 0xde6069800e86ef 0x20e21bdc06b0299 0xbf41ea82050072) (w 0xf7402487590bc6 0x1f3423e80e50f8e 0xe0610887d486ff 0xeda003c129000d)) (q (w 0x40a1c1c323035a 0xbe40f943858c9a 0xb8a03fc07f00fa 0xa4c17741f38526) (w 0xe1e10d802085f3 0x15b422786491115 0xadc158808c8713 0x101c009871c8723))))))))) (q (q (q (q (q (q (q (q (w 0xf2e0ff8408877f 0x1d543b08ced0ead 0xf2e21183ca87a7 0x29c2f682f504f1) (w 0x7ec3cd42f58796 0x297417343df8422 0xf9612287ae87c7 0x38a14dc29b0299)) (q (w 0x36c397834d12ae 0x3540c3824c87cf 0x5943e143f5817a 0x15d42c843e787ce) (w 0xfde00b85170a2a 0x1eea1fec31b0e19 0xd34428440782ca 0x101e06d815f080e))) (q (q (w 0x101c23b8499193d 0xf9c06d815f032a 0xf9e1f38211080f 0x19a2206c0d505c9) (w 0x294c18643fd87fa 0x63c5a7440f8092 0x212220bc3e7042a 0x105c10844198816)) (q (w 0xa6e14d836c882f 0xdb61f384170f35 0xcf21f3c8b71995 0xb2c1da433d81fa) (w 0x9bc1da44178526 0x224041441b85a2 0xd1c3ea4089858e 0xb8a163c0770f86)))) (q (q (q (w 0x4843d5441d8072 0x1f0a216c8150847 0x9f4171443199f6 0x1da466a8c3c8873) (w 0x99c63787e8888f 0x37407080e5047e 0xf1c15c40e18092 0x5ec11f42678ace)) (q (w 0x3bc32e83d50412 0xc4c10e886e81df 0x5ee62683fd0862 0x11da063c0c705c1) (w 0x9b430d421d8312 0x1654305878b06da 0x4ac38484050256 0x13844e1412b880a))) (q (q (w 0x1aac0b1423f887a 0xae616982ee82c7 0xa943a988e500a9 0x6ec32480a680ab) (w 0x30fc43384f685c3 0x18bc26082e10f16 0x1e3422782110f36 0xb86472847108f2)) (q (w 0x199c2c68d0b01e9 0x3d626784cd13a6 0x29c427b811d0e35 0x10162438c3f11a6) (w 0x5e404c81ef1019 0x13ec0ed84110e36 0x24a428889cf00b2 0x17b42c483cb152e))))) (q (q (q (q (w 0x10143c5864902fe 0x1e5c280854f089e 0x1e6c3d685b50b66 0x2ec49040598422) (w 0x1643c683d512e2 0x16dc26084cd01ea 0x1e6c3d6862f0b6a 0x1404472854f0422)) (q (w 0xb8403140598f2e 0xf143c6405980b2 0x8ae472822a8177 0x18bc26683d51045) (w 0x8ac3cd80bb0a9e 0x84202cc0590a1a 0x1543c640bb91ca 0x8ae02c806308f2))) (q (q (w 0xf440fb89df1925 0x30fc27c42e18ad2 0xe643c581bb0c92 0x140407a80930912) (w 0x16dc26082e10f2e 0x1eb431785b30b6a 0x1e342a683d5189e 0x8ac05d879b00aa)) (q (w 0x1e2202ac0590ea6 0x1bcc19d87870f72 0x122422a87930e36 0x266c26084f909f6) (w 0x153420e4059868a 0x7f452440938f1a 0xa403940bb83fe 0xeca014c2490472)))) (q (q (q (w 0x27453f422b8c92 0xdcc205814b0efa 0x243a98049087e 0x141c14783450f0e) (w 0x14dc3d680e50f2e 0x133423688ad0a62 0x15341ea862b099e 0x1e34108879b0bf6)) (q (w 0x52e1a282e28013 0xcfa147c06b0119 0x9b45094125824a 0x1164128881485c3) (w 0xcf6160833c84a3 0x2172092c2bb0249 0x33c20181f903ce 0x7bc558865c83f3))) (q (q (w 0x1df43088aff0aea 0xd2c253849f0cc6 0x255c30982ab055a 0x61c3b2847d10e2) (w 0x1cac40182510c02 0x5943df41f983f2 0x7e607181f90577 0x9440fc84230575)) (q (w 0xaee1a283fc83f3 0x1c3410c81730565 0x5ce626831310de 0xec18580d901fd) (w 0x8640c3891b048e 0x2f4067870d0e56 0x1efc216831310de 0x3134128860b02ca)))))) (q (q (q (q (q (w 0x7e4626805f03f2 0x7e613b830881ff 0x86607f81d50fa1 0x91e3df82d519e5) (w 0xd1407f87d100b6 0x1f4408d82190f56 0x6c4046405b81fe 0x8660d7805a8237)) (q (w 0x6840d886b505e1 0x1eac5d782b38f92 0x16c07f87d10432 0x2ae14980aa8433) (w 0x6844c6833f0f7d 0xec413d86b50e0a 0x9ee07f87d1075e 0x7ac4c681b1076d))) (q (q (w 0x9ec14a83910f7e 0x16c07f87d10432 0x3fc3e8864900b7 0x1f445d7826e83d7) (w 0x16c0f5840d01fe 0xc00280c280b7 0xc3c038814c8007 0x16c18881b4800b)) (q (w 0xe2061c0ff0fa2 0xb8c0dac5b30026 0x17b210cc26f03d7 0xbc61d9827b89e2) (w 0x4a185c47d13e9 0xba416781d700da 0x40402480bd0fc2 0x7d440180e5020a)))) (q (q (q (w 0x1d9432483b302f2 0x16c18887ab063a 0x1b607f87d102fe 0x9040fac26106a9) (w 0x6bc00042418fd2 0x1d9418887ab00da 0x3fc3e8805b063a 0x6be14a824680db)) (q (w 0x16c18887ab0186 0x1b41a280ff0fa2 0xc440d787aa8187 0x3fc3e8806d068a) (w 0xf2c2f641af80b6 0xcec0ae424789f6 0xe841d2824708aa 0x1eb42d980c30746))) (q (q (w 0x1b41a2862f0982 0x16c18881af0bf6 0x109a02dc0ff0fa2 0x9e427d406d84de) (w 0x16c21a872a8187 0x13fa02dc0ff0fa2 0x16c12840ff85ea 0x1f240ab80ac80b7)) (q (w 0x55e14a82ee815b 0x1e5a0aec29505c5 0x1bc007405b80b6 0xa6a0d7c14d0716) (w 0x94607d84890192 0x98613a83170759 0xa6e1d882b70d69 0xcf404642cf876e))))) (q (q (q (q (w 0xcfe13b829885eb 0x67e0d5819f05e9 0x17ec0cc81a50c25 0x6ae4ca81f8834b) (w 0x8a20eec2d303b9 0xcd41fd43a183fe 0x176051805d0796 0x1b3a19ac3cb09e9)) (q (w 0xe8e149831712f6 0x234160c2c10685 0xcf4147814c874b 0x494046428f824a) (w 0xfee08488a68763 0x47410d839b04a1 0xcc430e440581f6 0xb4c1d243319506))) (q (q (w 0x86c27f84f908aa 0x3ae01c80ea874b 0x6cc0a680d307f5 0xcf4092808d00d6) (w 0x108e41e840d8f12 0x1e6a213c2110e5d 0xfec094442d81c6 0x3ec0a3814d00de)) (q (w 0x38452287868253 0x6dc2aa80bd128e 0x38638d830d040a 0xc1c16f81b50f0d) (w 0x51c094816f05a6 0xc34156820501c2 0x1e3402d871b1606 0x38607d821b0736)))) (q (q (q (w 0x1e243c98a770f9d 0x2a4c4a3800f0212 0x7640ed80bd01a6 0x202c1f640d380b6) (w 0x29dc53d858d0a1e 0xfec3c48ac3107a 0x384069814d00de 0x3ec1cd878d0092)) (q (w 0x155438d81b70436 0x9ec16f40d380b6 0xe6441e83450b12 0x234145833d0f12) (w 0x5e40d181b303be 0xcb43cd821b01a6 0x1014215833101c6 0x34c071875281a7))) (q (q (w 0x21e04381dc81a7 0xd62070c0db0f15 0x4a613e82d309da 0x12b4204827d0042) (w 0x51e05e82e48043 0x11420b7c04906c6 0x13d40b583590452 0x1f1c243844f0736)) (q (w 0x1e8419581b502de 0xb8a0b7c0210e42 0xb9c01c808305fe 0x3aa041c0310866) (w 0x20c06b88970866 0x119c08240838f8e 0x13e421e8179087e 0x11f404184c109ea))))))) (q (q (q (q (q (q (w 0x6fa041c7c70092 0x3ae16981df0742 0x20c07582c9070d 0x5bc01087c707ba) (w 0x1e2c07087210f9a 0xd6422d408380b6 0x1fbc15283f281d7 0x294075827d0072)) (q (w 0xe6c27a816b028a 0x20c243844f014b 0x8606980e10042 0x10243f781fd0851) (w 0x51405080eb04fa 0x20e1cd844f02d6 0x186a010c21b0041 0xe5a050c7e50b62))) (q (q (w 0x56c52440e18296 0xe620a2c3ff0582 0x1ba40a5c17d06a2 0x38415581450026) (w 0x30140da81210f12 0x129c3be40e19746 0x30143c48a7711aa 0xe920adcba316a6)) (q (w 0x56a0b7c27d0966 0x5ba0adc7890ffe 0x1e1c1b882c10876 0x16c0ad848901c2) (w 0x38601080d30436 0x1df20b7c4a714d5 0x36c07041a394ee 0x2a9a0d9c22d01c3)))) (q (q (q (w 0x112c1ee838d0112 0x86c2f685e9089e 0x179463385d88113 0x29c05083dd154e) (w 0x69c16980870f2a 0xd6c403808903be 0x86c176848900b6 0x21e10880e1036a)) (q (w 0x21c10889d50f5d 0x255a043c0e10366 0x2e8c38d877d069e 0x52c0b78c0516a6) (w 0x16cc52d80388113 0x56c13b8371060e 0xcb4044821b0f0e 0x20a044c22d0aaa))) (q (q (w 0x115407540a78966 0xa8414b808d01c3 0x29c25540eb85c6 0x2d4c0cb40a7890e) (w 0x1c7c60287ff14ee 0x56e02d816502de 0xd2c2c58b530ef9 0x18040b783990c22)) (q (w 0x1df411a8152832f 0x29c2808533031a 0xb8c2d9827d0072 0xe641a28b531746) (w 0xe7c15682ab02de 0x1554044815b030e 0x84043805b01a6 0xf04044415b8436))))) (q (q (q (q (w 0x16c0698021010e 0x29c050402181d6 0x201c010827d0592 0x21c0ad80d30d7a) (w 0x1d4a010c21b00b6 0x226010808781b6 0xabc04a8201020d 0x21c44ab82890696)) (q (w 0x5943b0875708fa 0x22438b8753030e 0x86010875901a6 0xec2044c03907dd) (w 0x28603780510222 0x81416f8b671071 0x223442240d3868a 0x446010823101d7))) (q (q (w 0xc6c1b1834506fd 0x107c3348897017a 0x56e1f087cd0f66 0xb544b980d313e1) (w 0xb2423e80e502b6 0x34e1f083dd0f9a 0x113c05183cb0149 0x34c3e380a5890e)) (q (w 0x1c8410d823b0f42 0x1e2c626805b0222 0x31a069c42b0042 0xbd2063cc4d0642) (w 0xd6c28c4111824a 0xcd428c415b83ee 0x3541ec41a7889e 0x11ec63080f88367)))) (q (q (q (w 0x176244805c837f 0x2d4c47d82131205 0x14043c98d0d1746 0x1e243c6814502de) (w 0x84118828500ba 0x86c069840500b6 0x24d4010405d8f36 0x51402e8010828b)) (q (w 0x1c3202ec0d30042 0xa1438f86690716 0x1cbc01082310e36 0x1d20a2c0d300ba) (w 0x98c38e40398072 0x176010805d028a 0x3ec0d981210819 0x1e4a03ac2ed01ee))) (q (q (w 0x1e34157804516c2 0x51603a81870462 0x1ed4157804513dd 0xd3c1a381450576) (w 0x61c4ab8aad073e 0x516118818d00ea 0x69c05381290105 0x121c03a81f70436)) (q (w 0x17401080f7028a 0x6fc163407581a6 0x3dc3cd87e5100e 0xbb415d84308107) (w 0x20c10d815a814f 0x1d602e80750042 0x6ca041c0fb0845 0x23543c44129848a)))))) (q (q (q (q (q (w 0xf5416480a906e2 0x2243c681cf0f26 0x16242c5821b0146 0x4a403187870106) (w 0x17407b805b0042 0xb24171408380ea 0x86c05287930f1a 0x28e07b8957068a)) (q (w 0x11404e8b3d0111 0x154c41e81970b12 0xa243d387a30f3e 0x61c0c6839f12ae) (w 0x51464483fc828b 0x3dc626890d030e 0x3dc051821b014a 0x16c01080d300ea))) (q (q (w 0x1e6a02ec08300ba 0x8403a805d07ca 0xc6415940218422 0x1d636783b280bb) (w 0x11540cd83591491 0x115407f4083836a 0xadc04183908147 0xb2c0f540838596)) (q (w 0x20e0108083014b 0xb2c15b80a30721 0x10e453340a38376 0x28c01082cb085e) (w 0x1c5c0dd848902fe 0xb3a041c0210106 0x34e16581bb063e 0xecc15b80e10721)))) (q (q (q (w 0xbc20a2c17f0596 0xac40adc2df0742 0x6d40bf81450d9e 0x20c06987170596) (w 0x122405140838042 0xe4c14983aa8147 0x65e1498786828b 0xb2c073c2d301cd)) (q (w 0x9f440941dd8376 0xb7c27c82f903bf 0x6ec165848903ba 0x34e01080d3032e) (w 0xafa0cbc0990765 0x77601082cb0526 0x1b3c0f5c28b03e5 0xb2c069871d03ba))) (q (q (w 0x1eea041c0830042 0x1ea2069c4c10616 0x1a445118355155e 0xd142aa80d305aa) (w 0x6d422a824681a7 0xa54165839301a6 0x6f404782b70d6a 0xd6452040d38722)) (q (w 0x6d622a82790336 0x6d412381df09f5 0x1ad40de80d308aa 0x8416582b70722) (w 0x7f452040d380b6 0x294145845106b2 0x1ad41d986cf09e2 0x34c17782cb05a6))))) (q (q (q (q (w 0x7ca052c0210596 0xa4c07340d38596 0xa2c06940e78596 0x20c05280e70d9e) (w 0xb2c05282f90042 0x299a052c0830042 0x9e422a819b06b2 0x34e16982cb0722)) (q (w 0xa2c22883590975 0xb4c16586cf09e2 0x5fc16580d30766 0xa4c1e940d38042) (w 0x39e0108345052a 0x39c16f828b00e9 0xb2c052817f01a6 0xbba03ac0830042))) (q (q (w 0xb2c07040838596 0x9e401082b70722 0x13ec13e84b2814b 0x6f40528455048e) (w 0xb2c15b83910102 0x20a052c0750042 0x32040c08105a6 0x8418e83230596)) (q (w 0x1b3c145815a801b 0x8416682cb001a 0x3ca006c075014a 0xb2c166800d0686) (w 0x3605280750042 0xc5c1d18081082d 0x1d401080a5001a 0x8613a8196801b)))) (q (q (q (w 0x26343c581650f65 0x10ac3ea800d00eb 0x13c0f289aa8103 0x494088808f1406) (w 0x1e3a027c0c90212 0x2ccc5a9814b069e 0x1e1c5488b9302de 0x67c0274083894a)) (q (w 0x4843c4404f8106 0x13c38d40838f0e 0x2922027c3250106 0x3240cf833f000a) (w 0x4dc00c8168814b 0xaac3be8159026a 0x2e4c1cf8b331832 0x12940c78a9116a6))) (q (q (w 0x29dc46c877c8033 0x2ccc5d18c1916aa 0x16c00c80a50f12 0x16c027871b001a) (w 0x38a027c081001a 0x3402d804f0032 0x36c3cd40198102 0x1d4c00cc0190e5e)) (q (w 0x33c61582e8809f 0x6600c8717009e 0x13e00680750855 0x13ac5c984191689) (w 0x23c0f2407596b2 0x20e3c380830222 0x3dc0fc82771401 0x306453d81a2814b)))))))) (q (q (q (q (q (q (w 0x1e245618b551746 0x3dc1968083014a 0x13c006805b01c6 0x47c1a440838032) (w 0x20c25e800c814b 0x10b4027c019009e 0x2a5c05286588107 0x1ffc339894513ce)) (q (w 0x245a052c55514ee 0x29420783f70946 0x199c0a786af0dc2 0x2b0c53b83450cc6) (w 0x1f0c54887ff073e 0x120c0ca8aff02ca 0x1e6c006805b0aaa 0x1f543cd80f70782))) (q (q (w 0x13e041804f0032 0x10c17284bd01a9 0x13c3ac87690ea6 0x66006801901ee) (w 0x8a027c19f051d 0x4ac5244023862a 0xb8400c4083896e 0x186404181028033)) (q (w 0x142052c84704da 0x32400781110792 0x313407540d38212 0x34c3c440e18f16) (w 0x31c008878d0242 0x39e13e822281a7 0x13e064804f0f11 0x31c41e86170932)))) (q (q (q (w 0x2844fd40eb9672 0x24fc0eb85110772 0x1c7c08480e91282 0x2860758b39107a) (w 0x13c18780e71491 0x39e00881210f12 0xaba050c0a10b12 0x21845f4828902c2)) (q (w 0x12940c7895f1522 0x31c05040eb88fe 0x24ca050c23101d6 0x284079c71b189a) (w 0x34a050c23101d6 0x2ce449940d39672 0x34e069871b189a 0x34c2c480c701cd))) (q (q (w 0x48c51584d481a7 0x4e409b8475016a 0x27404884eb09ce 0x26345858b55055e) (w 0xe7c5488289094a 0x100c3d140e7831e 0x4462680cf0776 0x28411880d301ce)) (q (w 0x1c740b9871a81a7 0x1c8c2b680f301ce 0x28611880a101a6 0x1e2418783ff1491) (w 0x31c0088285009e 0x48a027c5470462 0x24409c8137016a 0x2a44585839f0fb2))))) (q (q (q (q (w 0x2d544c6818f094a 0x16345aa86c70d16 0x2461188b390b16 0x440b983bb0f45) (w 0x154c2a2804f0122 0x1c74142871e809f 0x1c6c118817301f2 0x2842a38545009e)) (q (w 0x20400c800d00b6 0x1cbc49a879a809f 0xfea027c019009e 0xfea048c38f0586) (w 0xcf4048808505d6 0xc9c3c481090222 0x4a411882ed050a 0xe3c01c409181ee))) (q (q (w 0xfec1e680508073 0x4441bc833f1492 0xc08340518212 0x1df437180950952) (w 0x19f434b8c190cea 0x2d541998a7b1716 0x1e2458f83991746 0xe4280854700a2)) (q (w 0x120c09480910f0e 0x64118805b097a 0x13c006819501ee 0x29c4ab40398102) (w 0x222438640518f36 0x1443d78b7b10de 0xe43cd8c4d0252 0x8c4040804f01ee)))) (q (q (q (w 0x23200cc2e10032 0xa4c387841b098a 0xaf41da40398632 0xbbc0b5811a809f) (w 0x9bc14a82c10766 0x2063268c2080a3 0x62048c1b10721 0x2441db40a18e12)) (q (w 0x68408d4091875e 0x2d60728792814f 0x34e1c9888d10ed 0x39e1c980ab0755) (w 0xe44003c06b000d 0x3ae00c8295056e 0x1e6a079c2750705 0xf9c43541038142))) (q (q (w 0x6b414d4109863a 0xd9c00c411b8122 0x40208fc1030142 0x804091c48319aa) (w 0xc443d780e30312 0x4ac06a83e28257 0x48c05e83e2826b 0x4de09581350312)) (q (w 0x4d40c481470201 0x1ebc149830901b2 0x47c241812b026e 0x6400681030142) (w 0x24413a87168143 0x62081c26f0236 0x40c08dc71b00ae 0xa2c2f441038032)))))) (q (q (q (q (q (w 0x10944c68788823f 0x3400c812b84de 0x40c08d871b0142 0xecc06480ea8207) (w 0x640d6817f04de 0x46e14a821881d7 0x3ac3c3898d0f12 0x3405080190632)) (q (w 0x242075c71b0206 0x4ac048c26f02fe 0x6400680eb0e36 0x7ac04640eb8142) (w 0x40e1d981a10362 0x4ae149826f02fe 0x22209ac13d0681 0xb543088589190a))) (q (q (w 0x1e1c02887890c02 0x5fc1378753062e 0x51408140518122 0x14411880010652) (w 0x3dc137817f0122 0x284075805b0032 0x13040ab4051801a 0x2354044cb3f0f12)) (q (w 0x129407580f700c6 0x9bc050800d00a2 0x3ae07180518032 0xefa081c6010e3d) (w 0x2ac17183af0b66 0xe4c137817f083a 0x10d446a871f052a 0x28400680eb094a)))) (q (q (q (w 0x10a055c01900a2 0x35455c4137863a 0x4de09b8b408273 0x144050860b001a) (w 0x6605580f70032 0x19409980b9092d 0x1114365866d0d0e 0x4040a880750b1a)) (q (w 0x235457f89531462 0x1340c48861094a 0x3ac10084830aaa 0x28402880ab0032) (w 0x27a006c05b001a 0x660c980450886 0x73a022cbed014d 0x14602d85470b7a))) (q (q (w 0x32032c9250019 0x32b43c94075975e 0x26407d839a813f 0x1e944cd40a18c92) (w 0x2ae3dc87cc814f 0x1de3e1835d00ed 0x4b205cc7090f5d 0x4243cd40eb8b12)) (q (w 0xdb41c087690422 0xcea099c211001a 0x60410f413d86f6 0x175c3c48345004a) (w 0xe3c3c983dd0f72 0x51632481f7001a 0x1e340a28c610f25 0x9c42268787031a))))) (q (q (q (q (w 0x2b3a0a2c44d0e36 0x121c1c481a70b66 0x3409985fb028a 0x1620a2c64903ee) (w 0x19242fd86130932 0xc8c0fb83b5028f 0x340fd86490376 0x1e220a2c133028a)) (q (w 0x33ba0a5c78b0bce 0x2d4c1cf8805013a 0x16c2a3839902de 0x171204ec187001a) (w 0xc3f6415187ba 0x248433f810701be 0x19840c889230286 0x2dbc31484cd01ea))) (q (q (w 0x27405489cf0b1a 0x2f2c1ea88fb0b6a 0x6342fd878b0f1a 0x16c2a3800d0a02) (w 0xcbc122809d8f26 0x5140998151001a 0x1e8405587b28153 0x37e29d89568157)) (q (w 0xd4c2eb40ab8156 0xcbc3c9878b0f0e 0x3d61c783dd001a 0x3a0a1c41f112d) (w 0x2ac20f892501d6 0x34197809d0252 0x3e40558128813b 0x7dc054809d01ea)))) (q (q (q (w 0x340a2832f0266 0x52c0f08a60813b 0x14c08c40a98f12 0x14cc31581c7099a) (w 0x16342f585b30f5a 0x233428885890b16 0x151c15283f10772 0x342fd805b0a02)) (q (w 0x14c0f6878a80a7 0x121c22781f70f9a 0x51404e82ed0ada 0xd9400740ab8266) (w 0x2d5c3c48c3f0602 0x5cc3c980530442 0x7dc09982ed0156 0x15b4243844f001a))) (q (w 0x10444244053813a 0x183c288801f0922 0x16cc2da85eb0b12 0x1e1c5d483530f5a) (w 0x16c2a385010bf6 0x1f801a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,58335319938915715913162777),(1,151734953672725),(2,112710680477724),(3,6862909458231684374556),(4,33234614845373203191244281526673399833),(6,1867902),(7,1327236),(8,810740851927425078),(9,60480052191273),(11,97926238358055094761816089),(12,3578997139462407987212),(15,38552236782190262004198293503153340481),(16,9445602264932319756316),(17,864791745917034560),(18,106115624190048),(19,7711626289117695385670),(20,8707782033883324874781),(22,15369535651),(23,9445795941159391469737),(24,1482917),(25,1876070),(26,572010482681241625),(27,1076488965479981159),(28,869295345074643070),(32,56628808704041),(33,76169152746272812272721960),(34,58337570707452373144707100),(35,31435871668058053327265809),(37,69825498636343),(38,4612122915975123410969),(39,9445602264933327036576),(40,8412584592957032964201),(41,8412539549262298218536),(42,54407307158369097782845502),(43,106115288473640),(44,5192841610489831459229369052930144),(45,1867876),(46,1153027619761102876),(47,12148047900),(48,900803498022609028),(49,12080840793),(50,15301845100),(52,140752857989289),(53,9731940380),(54,106115154255998),(55,9463439388),(56,13758472220),(57,918813498284212253),(58,125352714969117),(59,9297996766251712479287),(60,9445732879219534594144),(61,100067638763617),(63,7121280982047867789408),(64,16980123828),(65,1139532213839994909),(66,819750800901554279),(67,11275542568),(68,42539210815867312623491323504804208665),(69,3837386673830488252424),(70,11678236816),(72,106115221143580),(73,9445633790130449793129),(75,96768433094796),(76,106113677393948),(77,1513262256791060513),(78,8412616110455963516968),(79,810717758828060745),(80,110513871388700),(81,7121303496748006621280),(82,139100301541473),(83,14462819379666749939728),(84,4462664965771565785000668518154305),(86,1153027619828457568),(87,9445723872017259429983),(88,8052366703741283899272020667547652),(89,396364600662204435),(90,98959737692183),(91,1062952328544780437),(92,106115086909494),(93,1941684),(97,633897541549340921010334974048),(98,69825498669118),(99,99517144965148),(100,10268876828),(101,1134976933408022583),(104,29319919509892569751732254),(105,106115020038184),(106,12147925020),(109,1482905),(111,6863008520375485308953),(112,864784047455862824),(113,1482780),(115,9445602259981631406108),(116,684629060869128216),(117,842272647933091949),(118,16979574880),(119,4427076333182397991314861566485774543441952772),(120,125906363736227),(121,1153027618821578780),(124,102816485285990),(125,14831845404),(126,12550791339),(127,633890589783079709683548930144),(129,837753101964238872),(132,1135013221117534332),(133,864791192536883264),(134,738679957609734199),(135,727940178971584252433408524322),(136,102814001905692),(137,72241877803954047448023176),(138,1135013221117403260),(139,534850550051423518200377278596),(141,869297540875870249),(142,88520954478620),(143,9445795942806511280254),(144,68723839295543),(145,76166901865131320547680276),(146,102815008538652),(147,105009870544921),(149,106115154034716),(150,1062952328544780451),(152,1765464384605634593),(153,125352647852072),(154,7010605014609241939996),(155,9298028307393700175912),(156,101167216787484),(157,31133566484728744641896473),(158,66498041382307400399355932),(159,106114214731872),(160,4649142517555083460637),(161,105565264298048),(162,1026926829254737960),(163,58337718263377917109051488),(164,15369576611),(166,990879888884989980),(167,54707140185217867249352729),(169,396351403905458184),(170,314468809833462618975482658832),(174,1153052359444095102),(175,83571407069208),(177,2576168109073461088155297496268872),(178,1532085),(179,3247018786085058797576),(182,7969822202239789465736),(183,68726255362077),(184,574442565386721367666364702745),(186,423386197419933721),(187,140754468372576),(189,76169337213714097244741695),(191,1581233),(193,819754095140741145),(194,4706014259680241662268149599502485),(197,12752216245),(198,13422501913),(203,9445602264932789518364),(204,572025879535558743),(206,21104030009140724960297831622408257561),(208,106113677910044),(210,572025878864470103),(212,314455812589472028022488039428),(213,463045192032510336915808641097),(214,106113677860892),(215,990894733097336860),(216,106113677795356),(217,864791196161212444),(219,12080324633),(220,69822948237354),(221,106113677860960),(222,106113677795424),(223,56523960549494767456018457),(224,15772459141),(225,106115154485276),(228,436900847076179985),(230,101167284011036),(232,311992930234457660347581276176),(233,314474552821514189913232580637),(234,106115154485344),(239,8818539062814829183030),(241,4538362960727824130103),(243,12148056227),(244,15369281699),(246,100617462030438),(247,3247018787734594723859),(248,15369314469),(250,4685761255338236166160),(251,1450153),(254,1941709),(255,1941739),(256,1482773),(257,100617462030489),(264,2072672),(266,2072604),(267,499935296457424943),(269,17248010336),(270,4685909894469454635033),(272,100616656707686),(274,3911137636723416375324),(275,4685941425712683933737),(276,1941738),(277,869299193499615328),(278,12080611424),(279,100067035111527),(281,129754184581260),(283,3542139691658289332240),(284,129754184630436),(286,69825297080375),(287,584377822734063076419677331489),(288,21103603962157268527388535864007131140),(292,129754184630412),(294,328785314934104084),(295,572010484828872721),(296,8412616105508228300828),(298,15571132579),(299,11745452195),(300,1062946280492531852),(301,130857723322543),(302,12550758563),(303,130857723322531),(304,869299193969451168),(306,7449960498),(307,15369576629),(308,3579091737044815364113),(309,106115154485288),(311,17248559230),(313,15638012006),(314,12953460905),(315,105015911309438),(318,16040943742),(319,125906430795912),(320,12148039828),(323,12550856879),(325,16040452222),(329,106115691372670),(330,106115691405438),(332,15772139707),(334,15369273493),(338,1630311),(339,1482914),(343,220701673193193488),(346,869297544701935769),(347,106115691176062),(348,1153025968882827360),(351,140750441922720),(354,129204428767395),(357,141300197212256),(361,122606217838688),(366,67076786446355),(367,1153052361390276734),(369,140753461821566),(377,3837386676579804274711),(384,102815679930470),(385,1157563655585259617),(386,57430765657765662059315344),(390,328785315336847385),(391,14832738332),(407,105563317854232),(412,314474552673751080640507617306),(413,106115691405456),(432,4685869343927108313108),(436,1507509),(438,8523841601),(440,1153052359041409150),(441,31435871731112847029248008),(443,487806407755168008740316323848),(444,10872856604),(446,38387896255756103330775116),(450,16980123676),(454,1049464070926041191),(455,15637749862),(456,106115691053182),(458,125905088528524),(461,1153042464376094816),(462,125904685727877),(464,237),(467,1053968221651796121),(469,100059853537308),(480,864791196161343640),(482,1876169),(485,1941725),(488,15369535657),(491,179226167279687),(493,9445602263284059603040),(495,106113140752480),(503,1153052362329628774),(506,6678392431163872714777),(510,104466155479209),(511,15772115046),(512,222658218901580),(515,815221359864717377),(516,1917132),(521,16980476000),(527,1482885),(528,3800358072196287201305),(530,1153027620029792409),(531,83571205996568),(533,12885426204),(535,1153040265621274720),(536,9297996782744185086015),(537,56631157776457),(538,12953493657),(539,15839568005),(541,95668317397088),(543,360328107062009881),(544,122602459422793),(547,623972559259484900800522821649),(549,14027432032),(550,12953493673),(551,14027399264),(552,1153052362329948318),(553,12349513893),(554,14026940512),(556,1482900),(558,9298059816646294167607),(560,7379517324202783236121),(561,3837377653436489867269),(564,99516675170328),(569,9298059833140847804519),(576,436889297707253777),(579,14564270176),(580,14563876960),(583,12147916932),(586,2072757),(590,129207985578148),(598,14832738400),(599,1071986469458133136),(606,563003284097572889),(613,1062952328209227940),(617,9445777926760680521824),(636,9445732885817342558304),(637,9445732885816805687392),(639,9445723876418527690848),(653,109962437927015),(662,70124486763715967778242662),(669,837769594772398143),(670,1071967224515027046),(683,31133566426178101195382809),(711,490950640211279948),(804,17248559200),(810,450380305984012292),(811,213862125879372),(813,27202085455049552476389380),(814,218255339962372),(816,220459195646028),(817,217706389553168),(820,12148088980),(826,216061149134924),(828,3252551),(832,3579082729848245305361),(833,3252503),(840,32439284260889),(853,4686022487209253994527),(855,3252549),(858,12953460894),(863,4095654622005155168302),(864,217710416576588),(865,3911142140323983622172),(871,106114550341728),(884,4649079464410648657936),(887,92369849450536),(889,106115691372688),(899,12215066678),(900,2072769),(902,12148031637),(914,105559089479705),(916,3800475185030400983044),(931,16980123744),(942,38385571736285695195611140),(958,3911115109377417396240),(982,69827377872958),(988,572004985391734809),(1012,16624242828372074685399044),(1014,32040260867454665727688722),(1015,15705120965),(1017,38388006913699795450445840),(1019,35738288906269),(1023,35738087579677),(1029,3542139695506580029456),(1030,3911115109376611991556),(1033,1053963821054165046),(1041,37783433336942139647148102),(1042,13422567513),(1049,13423018073),(1054,8389492795),(1059,2072813),(1060,3911115109379162546180),(1061,77379960349964539975245969),(1067,463904850171019305),(1074,572025878998425655),(1077,106115020169364),(1080,35737349365785),(1081,2576168109073645564602134200680478),(1096,1049448671051579432),(1107,12080922756),(1109,1153049062788432048),(1116,15705350341),(1126,56631627382820),(1127,38388006913682202928848921),(1130,8389361723),(1149,495452590436966473),(1150,98964570120287),(1157,4095654622002202001424),(1158,824258248953856152),(1160,490951190168395849),(1162,8389361715),(1164,69822948237334),(1170,8523849836),(1178,12148088985),(1187,328785314464317460),(1193,3578997135614385790996),(1195,35738288889881),(1199,53330676416541),(1205,1153051260939010159),(1214,31435650374687562276347921),(1222,68725986779165),(1229,69827377741886),(1230,436899197540294726),(1234,9445602264933326987424),(1235,8523849820),(1237,100066430844982),(1247,1153027620231053345),(1250,3246874671996763054100),(1272,391843407506751513),(1275,495452590638030889),(1277,89070643478552),(1285,109961364119641),(1288,900819991233503286),(1292,139104127287360),(1294,671084724667727880),(1297,32439284391977),(1300,436900846807425041),(1305,38387305919409498479771664),(1308,463926291654434857),(1309,69825498456095),(1310,100617462030484),(1312,128656552149046),(1316,15705145524),(1322,571992890763616281),(1323,1031445275443667077),(1326,138550613155964),(1328,69825297129531),(1331,128656552034344),(1332,69825498406943),(1339,35738087710761),(1341,35738087579673),(1347,106115154485396),(1351,468400752277372933),(1353,3246919713490326421521),(1354,106115154485412),(1361,3246811620502199762961),(1362,14832083003),(1364,4095654622005155168305),(1365,468400752277348360),(1367,3837377657284981891077),(1377,35736879570961),(1380,69826370822199),(1387,69823350825001),(1407,3246811622151735681029),(1408,38387305919409498479984711),(1414,31435318297265438351237145),(1423,53330676416537),(1433,53330676359185),(1446,3914960668636651497293875316981847),(1449,8389353501),(1463,463922444571959369),(1470,69822948237350),(1481,68726658211932),(1487,7379517376985113370756),(1489,8389484645),(1495,69827377766429),(1500,3578997148809330630676),(1503,3800358068347996520473),(1509,572024229798092847),(1511,8560118009301034123397),(1523,572013781484757033),(1529,16980475997),(1538,35736879603729),(1539,128656552181818),(1544,4685936917165052977193),(1551,688321261383786147337877004296),(1558,6641399880319473745993),(1567,14832099453),(1570,69827176415279),(1574,12148088997),(1582,30239120105491),(1584,3800425643785031442457),(1615,2072796),(1622,572013784035156041),(1630,418884799030812742),(1642,1134975279509479447),(1654,391847256401567769),(1670,463924643527991334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2470950 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1e2c01d8a1d0cd1 0x39424382a507f2 0x2ae3e687a108fa 0x2ac18081430f15) (w 0x1f343d087b90f66 0x14ec1cc40ab801a 0x7c071818702ca 0xd4c0b8401f801a)) (q (w 0xcbc3c98787036e 0x3e406f80e281cb 0x14c055801f01ca 0x2741f0844f0ada) (w 0x340a281f7065e 0x474128401f8266 0x7c0a280e080a7 0x344328010813b))) (q (q (w 0x1e4c1a980548157 0x2ac00685fb0022 0x7c099809d126a 0x7c1358752803f) (w 0x1ee40b2875680ab 0x1543aa87530ec2 0x15600f8717001a 0x184415480eb0ead)) (q (w 0x11644388a550e1a 0x4cc00685fb01c6 0xe6204ec01f0ea6 0x29544d3858d044a) (w 0x16c41e834d14c2 0x2743ac40ab801a 0x21c00f871700aa 0x7f4039401f803e)))) (q (q (q (w 0x79c12b80970472 0xe6c00786cf037a 0x107c050864902fe 0x1e6c326817680ab) (w 0x2761ea87a6812f 0x104a03bc0770f5d 0xa1c01240a19432 0x193452e402586d6)) (q (w 0x1dc1888a95015a 0x1d1c04b8165001a 0xbf416c81a880ef 0x59438f409785f6) (w 0x1e243dc8792815b 0x1e1c0bf864907b6 0x7c00682310652 0x251c06e824081bf))) (q (q (w 0x340fa8aaf0092 0x1ed2070c05b0aaa 0x2abc0b280e10eba 0x2f455189c503ea) (w 0x16c2aa800d08b2 0x37c00f8393031a 0x119c21e843e81c3 0x266c26087a709f6)) (q (w 0xecc16283451026 0x251c4d5817903ce 0x1dc05e80d7049a 0x19240bf801f001a) (w 0x37c07087a308b2 0x3408680ac81bf 0x11a422c40ad83ce 0x37c38d871d015a))))) (q (q (q (q (w 0x51c0bf822a815b 0x7c006824d02f2 0xcdc0e5830c81bf 0x203409781d905b6) (w 0x2d4c46a816f1746 0x2fc06080250f12 0x342fd878d01be 0x75438d801f00b6)) (q (w 0xeca056c077015a 0x38c0bf864900b2 0x26600680fb0132 0x1a440b78ba310e5) (w 0x1e245a987b917ce 0x17ec194878707b6 0x1c6c118864902fe 0x1b3a060c05b001a))) (q (q (w 0x30fc3be839b0506 0x2d4c1b0816f1746 0x2f455180250f12 0x7c02d800d0c92) (w 0x6f414f802881bf 0xe6c2f683c30d9e 0x20f461f858908ca 0x30406f80250f12)) (q (w 0x18c0bf8649089e 0x2b4243800d0e36 0x9600f80770132 0x9cc2d980131355) (w 0xf2c45585ed025a 0x5fc3248055089e 0x301a060c1d5083e 0x17b401488d50b0a)))) (q (q (q (w 0x1fc24c84ad0796 0x5fc3248055089e 0x7c00681d50182 0x1dc04c80ad004a) (w 0xa60678a86804b 0xafa02ac3df0049 0x10d40dd800d00b2 0x15461f8649004a)) (q (w 0xcec15f4025801a 0x16624a87d480ab 0xdb43ea80250141 0x1e2a03bc025001a) (w 0x266006805b119e 0xcac006832f06d2 0x7c01280770462 0x26c3f683ec8143))) (q (q (w 0x93436587cd02ce 0x943e386750092 0x16c00f818d0aaa 0x29541fa87b48137) (w 0x5bc5a981c50136 0x2f406b800f1746 0x16c04c845902ca 0x9403b800d065e)) (q (w 0x2a8c0aa409b803e 0x16cc23e84cf0f5a 0x17ec29e837d0f9a 0xd7c2db87ac815b) (w 0x2a8c1b0877c8183 0x2d4c05680c10e4a 0x5943d98ba302de 0x26c05e82a70142)))))) (q (q (q (q (q (w 0xcbc02d809908b2 0x7c0128077001a 0x34197805b119e 0x26600f802500ee) (w 0x343be81d30fed 0x2b5c6028b5300b6 0x1e2c492816f0b16 0x264006805b01b6)) (q (w 0x26603b801f004a 0x26e012878b01c6 0xee43f78b0d0f19 0x1024038844b0852) (w 0xd141ab82991016 0x2ac24887891336 0x2b0c2c4858d0d86 0x249456b89a71746))) (q (q (w 0x34197855501f6 0x1dc04d8063004a 0x38c02d801f0132 0x113c054401f8132) (w 0x3404d8053035e 0x36c064811d0912 0x9404c80fb003e 0x962d98450803f)) (q (w 0x341c9804b0755 0x269c0064053803e 0x14c21a879280e3 0x26609e83ac80ef) (w 0x14e02980770e4d 0xeb43798375000d 0x2a1c38d400782fe 0x1dc06a871a80ef)))) (q (q (q (w 0x107c14089fa80ef 0x1a04dc71b01d2 0x6b418c82b50192 0x14c03b8053000f) (w 0x3f409a824880a7 0x6c435a833b011a 0x123c19440778342 0x2660a6809900de)) (q (w 0x5fc04c83a100ed 0x26424c80708133 0x1eec02980f70462 0x286006801f0096) (w 0x140c32d81db0a25 0x3740ce83390b16 0x8f451180c5040e 0xd745648b7d1232))) (q (q (w 0x7c01a85550906 0x1e4a054c00d00b6 0x12c05480a101aa 0x286029800d003e) (w 0x76424d84a11019 0x317418685b500e2 0x83c4fb813b08c6 0x7c2aa804b0142)) (q (w 0x286006805300b6 0x28605080e30f0d 0xffc04c830f14cd 0x8f4148819c8133) (w 0x7c2418ac916fa 0xb545648265001a 0x6c08340a9801a 0x64c26f80a68037))))) (q (q (q (q (w 0x2922053c01f001a 0x1dc04c800510d6 0x21ac3ab400587fe 0x402002c0050f12) (w 0x1405e80d5016a 0x16242c5837d09be 0x126c25080a900ca 0x17ec24180f700e2)) (q (w 0x284006801f00b6 0x54082400580a6 0xf5c00b82f3119a 0x3400f804b0906) (w 0x233200ac05b0a8e 0x541de803f0036 0x17e416b82d90cba 0x19d43578679014e))) (q (q (w 0x342fd84830d82 0x128424d805b0a02 0x2e8c02d4015803e 0x5c00a8070802f) (w 0x1e1a002c053000a 0x140e68755063a 0x32c00f40058142 0x1600287af001a)) (q (w 0xe3c2968bcf114d 0xc5c13a800d0442 0xdac02282608037 0x2c04087403f862e) (w 0x40424082690006 0x9840d0830501b2 0x64c33f86990de6 0x1df43308401011e)))) (q (q (q (w 0x7c241831705da 0x16c280800d00a6 0x304534849b0942 0x14401f8789002e) (w 0xe006801f0ea6 0x6c0018b4d0f25 0x120c3a98275062e 0x342fd8053003e)) (q (w 0x7a001c00504d6 0xdf400dc00d11fa 0x128424d800d0bf6 0xfe02d8ba3003e) (w 0x18ac62281c91215 0xfc5c986ab0036 0x16c00f85fb0906 0x54c068403f801a))) (q (q (w 0x1554241803d155e 0x1e2201ec05b003e 0x1bc453825d05ba 0x14442c482330472) (w 0x23340eb81d9101a 0x14042aa800d0bf6 0x7c250849b00b6 0x1df45148018808b)) (q (w 0x114424804902a6 0x266c622803d00ce 0x5c32b866b0036 0x5fc2fd849b0942) (w 0x120c0068393007e 0x5e0e18053003e 0x138c1f0838d047d 0x163400d816309ca))))))) (q (q (q (q (q (q (w 0x5c3078b930b12 0x17ec241803f02fe 0x14c02d801f0462 0x1400181c3001a) (w 0xc0e1879a8007 0x1ec00f4003800a 0xe140014005801a 0x66407187928007)) (q (w 0x3400f83ef0b66 0x5c1e08752802f 0x6600180f70b12 0x6e006836d0fa9) (w 0x31c2d981990f25 0x3400f830307de 0xcbc04380030036 0x7c18185890032))) (q (q (w 0x66001801b001a 0xf600180650035 0x42c00640198032 0x314554403f803e) (w 0x1e1c1a983970c5a 0x10ac2fd80f70366 0x16342c5800d003e 0x116001801b00b6)) (q (w 0xa3416c8a8f0161 0x1afc36082170416 0xd4c3d680c51552 0x162c006801f0aaa) (w 0x1e1a028c05b0b1a 0xcbc064805108b2 0x10ac006801b008a 0x6c49280030032)))) (q (q (q (w 0x10aa00cc00d0006 0x1a0415740458006 0xd4c00a8035072e 0x1145e581b30f0e) (w 0x17ec00f80f70906 0x6c2c58019001a 0xe6200ac05b0006 0x3145e586750262)) (q (w 0x114063878706a6 0x642fd801f010e 0x6c02d858d0b16 0x340018015065e) (w 0x12c2ab813a802b 0x7c07b81b30f0e 0x12e001805b001a 0x304451980471601))) (q (q (w 0x7c02d83531472 0xcbc383800d044e 0x163400a842b0096 0xc00d800d0b16) (w 0xf402d80190a8e 0x5c3a94015842a 0xc00d85890606 0x4e200bc01f001a)) (q (w 0x7c00b81ed0086 0x80c0084017802a 0xbb400b8011810e 0x1fca00bc045002a) (w 0x7c56b8b331476 0x5c00cc00d00b6 0x5e02280030036 0x1a0c04a824f183d))))) (q (q (q (q (w 0x1b0458f8a3b0fe6 0x6542c6858b0936 0x16c00f800d0906 0xbb40af8bcb134e) (w 0x11400685fb002a 0x44001801b002e 0x64022801505da 0xf4001801b008a)) (q (w 0x1d400f4003842a 0x335404b40118006 0x48c05f84470fd2 0x4243b4803515fe) (w 0x1ebc3cd81890906 0xc008872f0faa 0xfc384801f001a 0x1e6c52e8a94802b))) (q (q (w 0x6600a8011002f 0x6e54a831108a5 0x5600c80150102 0xc3e68bf30439) (w 0xcbc423800d003e 0x5400887d5001a 0x5421a8004802b 0x1600f800d0216)) (q (w 0xa40088081002d 0x1e2a008c005002a 0x4400a80050046 0xc5d7836c800b) (w 0xe002801f001a 0xf1400140058a1a 0x462608174801b 0xa00ac0330005)))) (q (q (q (w 0x15a40014017878e 0x7e29280028033 0xa011c5230005 0xf3c00140298a3e) (w 0xd600288908067 0x163a01ec27f0005 0x22e4001403f800a 0x1161ca80028087)) (q (w 0xa023c39d0005 0x295c001404b874e 0x14e1e8800280a3 0xa02dc84b0005) (w 0x14411406580d2 0xb6016800280cf 0x1952034c29d0005 0x7a4001406f800a))) (q (q (w 0x1d612a800280e3 0xa03bc4370005 0x3c4001408183e2 0x23e0a48002810f) (w 0xa04ac4d30005 0xbc0014097893a 0x2660e08002805f 0xa002c0050349)) (q (w 0x1c4007400384ce 0x156402483e88143 0x115416880fe814f 0x1da03ec07d0c92) (w 0x45a03bc0990452 0x2a6028816d173e 0x192402a807d057d 0xb403b800e80fb)))))) (q (q (q (q (q (w 0x1d4c0208788805b 0x23203bc0150f0e 0x13a055c6b5023e 0xa4c18c803904de) (w 0x23c1bc84648073 0x5e00b848701f6 0x132a027c5890051 0x92a047c6cf0752)) (q (w 0x8e4035822f00c2 0x14c04082330066 0x54166800d0742 0xa2058c019015b) (w 0x27c3c640298102 0x30b204fc015001a 0x54006878d00c6 0x1f946568806816b))) (q (q (w 0x540068007175e 0x1e384807b016a 0x1d4a03dcb6f0029 0x1e3205ac43d005e) (w 0x2c419440c1801a 0x2d2048c0070122 0x13413780010742 0x1363cd871b0f0e)) (q (w 0xa61d080190051 0x282c003804d0121 0x136003812b001a 0x1c6c137898d0111) (w 0x1340038a0b0f36 0x11c050404d801a 0xadc1c8806b0466 0x9bc1d0817f0766)))) (q (q (q (w 0x15c2124047835a 0x1e2413787870236 0x134023879b131a 0x1c026806d000e) (w 0x1bcc05640078e12 0x115400c80f30042 0x1ca010c64900ca 0xa8c04282590016)) (q (w 0xf41258317045e 0x10f422a83ed0076 0x2042f480950772 0x192400c805300ca) (w 0x8400a817f0742 0x343c687530a9a 0x44c01b400b802a 0x54019809700c2))) (q (q (w 0x34419800a8043 0x32f4033400b800e 0x122403e875711aa 0x11e428d81bb0bf6) (w 0x3409f875b07aa 0x1d1c09f8769002a 0xce00387930016 0x22012c4550049)) (q (w 0xe840bf85ed0b66 0x10f400a8649001a 0x1e3438d83d5087e 0x1e4c4198033000e) (w 0x4a004c015001a 0x1e1c19d836f004a 0x5fc02e819700ee 0x5411886490742))))) (q (q (q (q (w 0x11544b587ac804b 0x192415f8055068a 0x1224025403782fe 0xfc2b889a70932) (w 0x2d4c4d384a7124a 0x240198007004a 0x2aa004c007045a 0x19422a83910572)) (q (w 0x961d082cb0032 0xbc2f783cb0185 0xb34165839108aa 0xce6308760805f) (w 0x543c681830e35 0x1b3c26080788077 0x9f4145807b1492 0xf5421f843d0bda))) (q (q (w 0xb2c05d817f0f26 0x1c6c00a800d0f1a 0x1c00688330016 0x110416f400b8012) (w 0x11b417982f7068a 0x542a683d508f2 0xc8c01789a4807b 0xbe0dd82cb0032)) (q (w 0x9f404c825f0ddd 0xe84244842f14ce 0xbe01781bb0596 0x112c046825b0811) (w 0xb4c1d0845108aa 0x5400985b305be 0x112c2578a40808f 0xb7c2f682d308aa)))) (q (q (q (w 0x77c27c404b8742 0x10cc3d3404d8912 0x5fc025804d0982 0xb2c01780470f46) (w 0xbe00a800d0376 0xbc15b86b50145 0xbe003800b0012 0x2c01781bb0071)) (q (w 0x38c003c0070012 0x2e1b480068013 0x22017c0d3000d 0x23c01b4039975e) (w 0xde1d080070062 0x94c01b81b90ead 0xe840bf831d0472 0xe400380310016))) (q (q (w 0x17a4010801e8017 0x102200fc58900b6 0x8604b82cd012a 0x64166801f0c21) (w 0x2c3aa8c4d063a 0x19242fd8007001a 0xda2005c02f0072 0x8a00fc007006e)) (q (w 0x8cc22580730056 0x1fc1d0817f0bda 0x1c018801f0c92 0x2c00985b30072) (w 0x19a00fc009002a 0x153c2fd8b53013a 0x343d180090016 0x1172004c015003e)))))))) (q (q (q (q (q (q (w 0x54005c00d0e12 0x7e00480b90012 0x7c00387090229 0x4dc00340098012) (w 0x3134010401f8c16 0x9bc003875b006a 0xcc00a4021801a 0x20cc01080250e2e)) (q (w 0x7e004800d003e 0x343da826f02b9 0xf400087268043 0x24020802104de) (w 0x7c00985b3041e 0x443ee4001802a 0xb2c006829505be 0xb544f887dc8023))) (q (q (w 0x83c39180110f6a 0x5400680130b66 0xa544df814e8023 0x2efc3dd82a9000e) (w 0x54165820f0842 0x3400488330e4e 0x215c1a280468043 0x4401e802105aa)) (q (w 0x83c2d980010596 0x54004801f0026 0x1c22687548003 0x8044a940118002) (w 0x9bc073800d0f46 0x2ba009c009000e 0xa2c0ef807b0d9e 0x343d3826f0f46)))) (q (q (q (w 0x7fc520401f8012 0xadc35a85ed03fa 0x7c171800904de 0x1e9c1ea843f087a) (w 0x1c74004826f0026 0x3400087a31422 0x2c000c0150022 0x600080b9002a)) (q (w 0x6c0008435000d 0x1e3c58001800e 0x1e4c1b983b90059 0x1e342a687590092) (w 0x260008015001a 0x741218aab00dd 0x202c54982ad0166 0xdcc21f84cf0816))) (q (q (w 0x1243c983d50866 0xa40048bcb0ea6 0x340c6878d0a9a 0x5419785fb013e) (w 0x20c64f40098002 0x1e6c10882150017 0x2ebc21540098012 0x12f407140118002)) (q (w 0x419780090022 0x4402c80088023 0x2400884070002 0x313402789248023) (w 0x28f40c2870c8027 0x2400c80128037 0x4410887d50027 0xddc011401d8002))))) (q (q (q (q (w 0x5400080490a9a 0x1f1c00480310742 0x743ac832f001a 0x255c02f401d8002) (w 0x419787af06a6 0x7c189801a803f 0x2462680190026 0x74008800d0422)) (q (w 0x1d5c02487b48023 0x2f43868107025a 0x29541cf82a908b2 0x2407183a1030e) (w 0xcbc006818d0022 0x1162004c001003a 0xc40114011816e 0xf5405383b9000e))) (q (q (w 0x340c687c70f9a 0xa43ac83a10e42 0x112009c0150002 0x44409281d700d6) (w 0x1d4c3c380770842 0x49c1844019802a 0x12408280d90032 0x1d4c196800d0f1a)) (q (w 0x2424181950052 0x6e38d80010026 0x1e245618a7b1015 0x29c0d5808b0816) (w 0xcb400c8049087e 0x4c41980290ea6 0x243c983d50a9a 0x5400d80170f1a)))) (q (q (q (w 0x9c03240198002 0x32f4361401d80a6 0x20f446a8911082a 0x1c9c04d801507aa) (w 0x5c41980190e46 0x5e10a879b0036 0x5c00984bd0e35 0x1e6c00480a48033)) (q (w 0x6ac3c440198032 0x19c19686010076 0x1e343c983d50052 0x24006821b0126) (w 0x255c1a28b530032 0x54009801700c6 0x1e6a00bc71b0002 0x2400c801701da))) (q (q (w 0x5a00cc0e3002f 0x1a0c077401b8006 0x54c08280bf0cc6 0x2ee45618aff05da) (w 0x5c3b483c10092 0x257c14484bd0906 0x4c2a6818f0732 0xd140bd8001002a)) (q (w 0x6c3f2818f0732 0x5c24a8019097a 0xaa4008401b8026 0x185c1cf871f0b12) (w 0x125439784a5131a 0x4c00c818f002e 0x10c467640118036 0x1ed200dc7c30f5e)))))) (q (q (q (q (q (w 0x78c033401f88c2 0x2d4c3dd879f07aa 0xfa010c0150a9a 0x129c3d380239222) (w 0x8446a8121107a 0xc448683fd003e 0xc4ab834516a6 0x540098019002e)) (q (w 0x860c58016803f 0x197439482090a65 0x7bc0a08663094e 0x2bfc15687ff11aa) (w 0x243ad87b50fba 0xe7c4ab828916a6 0x5428d8013030e 0x20f42538022804b))) (q (q (w 0x2d4c3ab876111aa 0xfd41744023802a 0x7c01080250046 0x4c00c8957068a) (w 0x5c00188330062 0x1ebc0df801a803f 0x201c0188013121a 0x1254001801f0fca)) (q (w 0x9dc010401b802e 0x8dc1f540238012 0x29dc1568a7b06e6 0x1241ea854d073e) (w 0x11cc01187c3002a 0x1f94403801b0ed2 0xc4198495003e 0x4400c8187002e)))) (q (q (q (w 0x7200dc0150026 0x2439383d50436 0x5400b80030e46 0x19c0108102803b) (w 0xf545a98399068a 0xc391854d0e4e 0x109c0098019002e 0x7e00a801b0022)) (q (w 0x23ec686820d0dd1 0x153403385f30bfa 0x5f4010c01507aa 0x7438b8c05003e) (w 0x1c8c5a9854d0e4e 0x5c00480030032 0x4c008801b084e 0x344194003802a))) (q (q (w 0xa43a940038006 0x4600688248013 0x5401084c90865 0xf544be899d000a) (w 0x24060854f0f26 0x1a2002c011002a 0x36c002401180e2 0x8543cd40058006)) (q (w 0x2c3cd4013800a 0xc06d80050026 0x1424480a8800b 0x600083250006) (w 0x10ec2e985d509fd 0x1224043807504be 0x400181ff000a 0x144232800f0086))))) (q (q (w 0x3400482310912 0x1e1a000c003000a 0x24540e8878906e2 0x86c13e8c05154a) (w 0x8b45248c3f0ae2 0x3ec24c8009000e 0x400a8005095a 0x33400888a68003)) (q (w 0xc06d80030002 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h22 h26 h28 h30 h33 h56 h58 h59 h60 h64 h73 h94 h105 h107 h109 h120 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u124 := (R u60 Z3052 60)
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
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470950 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4140 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,Z913,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u57 Z3112 57)⟩,⟨(R u71 Z322 71),(R Z1128 u94 94),Z2241,Z3424⟩,⟨(R (R Z569 u28 28) u140 140),Z1373,(R u57 Z2490 57),Z3910⟩,⟨Z765,Z1592,(R u101 Z2729 101),(R Z4012 u22 22)⟩⟩,⟨⟨(R u65 Z63 65),Z952,(R u101 Z1938 101),(R (R Z3210 u94 94) u122 122)⟩,⟨(R u71 Z362 71),(R u71 Z1172 71),Z2343,Z3545⟩,⟨(R Z621 u5 5),Z1434,(R (R Z2591 u113 113) u122 122),Z3945⟩,⟨Z787,Z1637,(R u120 Z2791 120),Z4035⟩⟩,⟨⟨Z157,(R (R Z995 u28 28) u148 148),Z2026,Z3293⟩,⟨Z451,Z1220,Z2382,Z3665⟩,⟨Z685,(R (R Z1497 u94 94) u125 125),(R (R Z2644 u113 113) u123 123),Z3969⟩,⟨Z808,(R (R Z1737 u33 33) u42 42),(R u120 Z2836 120),Z4060⟩⟩,⟨⟨Z189,Z1058,(R u106 (R u105 Z2152 105) 106),Z3324⟩,⟨Z499,(R (R Z1335 u89 89) u94 94),Z2444,Z3817⟩,⟨(R u7 Z725 7),Z1569,(R u120 Z2679 120),(R Z3991 u107 107)⟩,⟨Z891,Z1818,(R u120 Z2902 120),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4146 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,Z921,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),(R u57 Z3123 57)⟩,⟨(R u71 Z331 71),(R u7 Z1137 7),(R u106 Z2262 106),Z3445⟩,⟨Z574,(R (R Z1390 u89 89) u123 123),(R u57 Z2503 57),(R Z3924 u107 107)⟩,⟨Z771,Z1598,Z2753,(R Z4018 u26 26)⟩⟩,⟨⟨(R u65 Z67 65),Z964,Z1957,Z3231⟩,⟨(R u71 Z367 71),Z1182,(R Z2351 u42 42),Z3610⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),(R Z1444 u124 124),Z2600,Z3953⟩,⟨Z794,Z1649,(R u120 Z2795 120),Z4043⟩⟩,⟨⟨Z161,Z1018,(R u120 Z2049 120),Z3300⟩,⟨(R u106 Z479 106),(R u120 Z1224 120),Z2389,Z3689⟩,⟨(R Z702 u94 94),Z1555,Z2650,Z3974⟩,⟨(R u1 Z821 1),(R u106 Z1753 106),Z2843,Z4068⟩⟩,⟨⟨Z285,(R Z1072 u69 69),(R (R (R Z2191 u41 41) u59 59) u171 171),Z3351⟩,⟨Z512,(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R Z2460 u64 64) u176 176),Z3824⟩,⟨(R u71 Z739 71),Z1579,(R u120 Z2686 120),Z3997⟩,⟨Z897,(R Z1842 u164 164),(R u120 Z2907 120),(R Z4116 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4152,Z35,Z35⟩,Z932,(R u37 Z1910 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z337 7),(R u7 Z1148 7),(R u37 Z2278 37),Z3488⟩,⟨Z591,Z1421,(R (R Z2562 u58 58) u178 178),Z3936⟩,⟨Z775,Z1605,(R (R Z2777 u22 22) u56 56),(R Z4024 u26 26)⟩⟩,⟨⟨Z87,Z970,(R u37 (R u7 Z1973 7) 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z386,(R (R Z1206 u22 22) u56 56),(R u106 Z2368 106),Z3641⟩,⟨Z665,(R (R Z1469 u30 30) u157 157),(R (R Z2615 u59 59) u179 179),Z3959⟩,⟨Z798,(R Z1655 u94 94),Z2799,Z4049⟩⟩,⟨⟨Z179,Z1022,Z2055,(R u120 Z3310 120)⟩,⟨Z483,(R u120 Z1228 120),Z2404,Z3746⟩,⟨(R u7 Z710 7),Z1559,Z2657,(R Z3980 u22 22)⟩,⟨(R u65 Z843 65),(R Z1761 u97 97),(R u120 Z2889 120),Z4073⟩⟩,⟨⟨Z293,Z1105,Z2223,Z3382⟩,⟨Z525,Z1353,Z2470,Z3868⟩,⟨(R u71 Z746 71),Z1583,Z2700,(R Z4001 u22 22)⟩,⟨Z903,Z1865,(R u120 Z2911 120),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4160,(R u1 Z40 1),(R u1 Z40 1)⟩,Z945,(R u101 Z1933 101),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u7 Z342 7),(R u71 Z1165 71),Z2329,Z3505⟩,⟨Z596,Z1426,Z2579,(R Z3941 u22 22)⟩,⟨Z779,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2784,(R Z4029 u26 26)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z991 u28 28) u148 148),(R u101 (R u71 Z1999 71) 101),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u1 Z398 1),Z1213,(R u106 Z2373 106),Z3649⟩,⟨(R (R Z678 u30 30) u142 142),(R Z1473 u157 157),Z2639,Z3963⟩,⟨Z802,Z1712,(R Z2829 u56 56),Z4055⟩⟩,⟨⟨Z185,Z1051,(R u106 (R u105 Z2144 105) 106),Z3319⟩,⟨Z493,(R u57 Z1251 57),(R (R Z2430 u107 107) u109 109),Z3756⟩,⟨(R u7 Z719 7),Z1564,(R u60 Z2667 60),Z3984⟩,⟨Z868,(R (R Z1788 u3 3) u33 33),(R u120 Z2893 120),Z4103⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z1123 u94 94),(R u60 Z2231 60),Z3388⟩,⟨Z547,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2484,(R Z3902 u22 22)⟩,⟨Z758,Z1588,(R u37 Z2710 37),(R Z4007 u22 22)⟩,⟨Z907,Z1869,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4141 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,Z915,(R u101 Z1889 101),(R u57 Z3116 57)⟩,⟨(R u71 Z327 71),Z1129,(R u60 Z2242 60),Z3425⟩,⟨(R (R Z570 u28 28) u140 140),Z1384,(R u57 Z2493 57),Z3916⟩,⟨Z768,Z1594,(R u101 Z2736 101),(R Z4015 u22 22)⟩⟩,⟨⟨(R u65 Z64 65),Z954,(R u101 Z1939 101),Z3211⟩,⟨(R u71 Z364 71),(R u71 Z1174 71),Z2344,Z3546⟩,⟨(R Z625 u5 5),Z1437,(R (R Z2592 u113 113) u122 122),Z3948⟩,⟨Z788,Z1638,(R u120 Z2792 120),Z4038⟩⟩,⟨⟨Z158,(R (R Z996 u28 28) u148 148),Z2029,Z3294⟩,⟨(R (R Z465 u26 26) u42 42),(R u120 Z1221 120),Z2383,Z3666⟩,⟨Z693,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z2646 u113 113) u123 123),Z3970⟩,⟨Z809,(R u106 Z1749 106),(R u120 Z2837 120),Z4063⟩⟩,⟨⟨Z190,Z1060,(R u106 Z2161 106),Z3325⟩,⟨Z500,(R (R (R Z1336 u89 89) u94 94) u122 122),(R (R Z2456 u64 64) u176 176),Z3820⟩,⟨(R Z728 u143 143),Z1571,(R u120 Z2680 120),Z3992⟩,⟨Z892,Z1822,(R u120 Z2903 120),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4147,(R u65 Z22 65),(R u65 Z22 65)⟩,Z922,(R u37 Z1906 37),Z3158⟩,⟨(R u71 Z332 71),(R u7 Z1139 7),(R u106 Z2264 106),Z3449⟩,⟨Z575,(R (R Z1391 u89 89) u123 123),(R Z2511 u33 33),Z3926⟩,⟨Z772,Z1600,Z2758,(R Z4019 u26 26)⟩⟩,⟨⟨(R u65 Z68 65),Z966,Z1958,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z368 71),Z1187,(R Z2354 u42 42),Z3612⟩,⟨Z652,(R Z1445 u124 124),Z2606,Z3954⟩,⟨Z795,Z1651,Z2796,Z4044⟩⟩,⟨⟨(R Z162 u3 3),Z1019,(R u120 Z2051 120),(R u120 Z3304 120)⟩,⟨Z480,Z1225,Z2392,Z3690⟩,⟨(R Z703 u94 94),Z1556,Z2651,Z3975⟩,⟨(R u1 Z823 1),(R u106 Z1755 106),Z2858,Z4069⟩⟩,⟨⟨Z287,(R Z1073 u69 69),(R (R (R Z2193 u41 41) u59 59) u171 171),Z3372⟩,⟨(R Z514 u3 3),(R (R Z1340 u94 94) u122 122),(R (R Z2461 u64 64) u176 176),Z3825⟩,⟨(R u71 Z740 71),Z1580,Z2689,Z3998⟩,⟨Z899,(R Z1843 u164 164),(R u120 Z2908 120),(R Z4117 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4153,(R u1 Z37 1),(R u1 Z37 1)⟩,Z935,(R u37 Z1911 37),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z339 7),(R u7 Z1149 7),(R u37 Z2285 37),Z3489⟩,⟨Z593,Z1422,(R (R Z2563 u58 58) u178 178),Z3938⟩,⟨Z776,Z1606,(R u120 Z2780 120),(R (R Z4026 u26 26) u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z971,(R u37 (R u7 Z1974 7) 37),Z3257⟩,⟨(R u1 Z389 1),Z1209,Z2370,Z3644⟩,⟨(R Z674 u142 142),(R (R Z1470 u30 30) u157 157),(R (R Z2616 u59 59) u179 179),Z3960⟩,⟨Z799,(R Z1656 u94 94),Z2806,Z4050⟩⟩,⟨⟨Z181,Z1023,(R u120 Z2056 120),(R Z3313 u124 124)⟩,⟨(R u106 Z484 106),Z1229,Z2406,Z3749⟩,⟨(R u7 Z713 7),Z1560,(R u60 Z2661 60),(R Z3981 u26 26)⟩,⟨(R u65 Z849 65),Z1765,(R u120 Z2890 120),Z4074⟩⟩,⟨⟨(R Z295 u69 69),Z1108,Z2228,Z3384⟩,⟨(R (R Z541 u73 73) u107 107),Z1355,Z2479,Z3896⟩,⟨(R u71 Z748 71),Z1584,(R u37 Z2703 37),(R Z4002 u22 22)⟩,⟨Z904,Z1866,(R u57 Z2923 57),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4161,(R u1 Z43 1),(R u1 Z43 1)⟩,Z947,(R u101 Z1934 101),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨(R u7 Z343 7),(R u71 Z1167 71),Z2332,Z3506⟩,⟨Z597,Z1428,Z2583,(R Z3942 u26 26)⟩,⟨Z780,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2786,(R Z4032 u26 26)⟩⟩,⟨⟨Z141,(R (R Z992 u28 28) u148 148),(R u101 (R u71 Z2000 71) 101),(R Z3262 u123 123)⟩,⟨(R u1 Z401 1),(R u120 Z1215 120),(R u106 Z2374 106),Z3651⟩,⟨Z679,Z1487,(R (R Z2641 u113 113) u123 123),Z3964⟩,⟨Z803,Z1724,(R Z2830 u56 56),(R Z4057 u107 107)⟩⟩,⟨⟨Z186,Z1053,(R u106 (R u105 Z2145 105) 106),Z3321⟩,⟨Z494,(R u57 Z1253 57),(R (R Z2434 u107 107) u109 109),Z3757⟩,⟨(R u7 Z720 7),Z1565,(R u120 Z2674 120),Z3987⟩,⟨Z880,(R (R Z1791 u3 3) u33 33),(R u120 Z2895 120),Z4104⟩⟩,⟨⟨(R u71 Z319 71),(R Z1124 u94 94),Z2232,Z3390⟩,⟨Z548,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2485,(R Z3904 u26 26)⟩,⟨Z759,Z1589,(R u37 Z2712 37),(R (R Z4009 u22 22) u107 107)⟩,⟨Z908,Z1870,(R u57 Z3106 57),Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4142 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,Z917,(R u101 Z1892 101),(R u57 Z3117 57)⟩,⟨(R u71 Z328 71),(R u7 Z1132 7),(R u60 Z2243 60),Z3427⟩,⟨(R (R Z571 u28 28) u140 140),(R Z1388 u89 89),(R u57 Z2497 57),Z3919⟩,⟨Z769,Z1595,(R u101 Z2742 101),(R Z4016 u22 22)⟩⟩,⟨⟨(R u65 Z65 65),Z958,(R u101 Z1940 101),Z3225⟩,⟨(R u71 Z365 71),(R u71 Z1175 71),Z2345,Z3550⟩,⟨Z628,(R Z1442 u124 124),(R Z2593 u122 122),Z3950⟩,⟨Z790,Z1639,(R u120 Z2793 120),Z4040⟩⟩,⟨⟨Z159,Z1009,(R Z2034 u56 56),(R u120 Z3298 120)⟩,⟨Z477,Z1222,Z2385,Z3668⟩,⟨(R Z699 u94 94),Z1553,Z2647,(R Z3972 u107 107)⟩,⟨Z811,Z1750,(R u120 Z2839 120),Z4064⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z1064,(R (R u106 Z2169 106) u122 122),Z3327⟩,⟨Z503,(R (R (R Z1337 u89 89) u94 94) u122 122),(R (R Z2458 u64 64) u176 176),Z3821⟩,⟨(R u71 Z733 71),Z1572,Z2683,Z3993⟩,⟨Z894,Z1825,(R u120 Z2904 120),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4148,(R u65 Z26 65),(R u65 Z26 65)⟩,Z924,(R u37 Z1907 37),Z3166⟩,⟨(R u71 (R Z333 u69 69) 71),(R u7 Z1145 7),Z2267,Z3469⟩,⟨Z577,(R Z1392 u123 123),Z2541,Z3928⟩,⟨Z773,Z1603,Z2770,(R Z4022 u26 26)⟩⟩,⟨⟨(R u65 Z69 65),Z968,(R u37 (R u7 Z1962 7) 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z369 71),Z1199,(R u106 Z2366 106),Z3613⟩,⟨Z656,(R Z1446 u124 124),Z2610,Z3955⟩,⟨Z796,(R Z1653 u94 94),Z2797,Z4045⟩⟩,⟨⟨(R Z164 u3 3),Z1020,(R u120 Z2053 120),(R u120 Z3305 120)⟩,⟨(R u106 Z481 106),(R u120 Z1226 120),Z2394,Z3696⟩,⟨(R Z704 u94 94),Z1557,(R u60 Z2655 60),Z3978⟩,⟨(R Z833 u145 145),(R u106 Z1756 106),(R u120 Z2886 120),(R Z4071 u107 107)⟩⟩,⟨⟨Z288,(R Z1075 u69 69),(R (R (R Z2194 u41 41) u59 59) u171 171),Z3373⟩,⟨(R Z515 u3 3),Z1341,Z2463,Z3854⟩,⟨(R u71 Z742 71),Z1581,(R u120 Z2692 120),(R (R Z3999 u22 22) u26 26)⟩,⟨Z901,(R Z1844 u164 164),(R u120 Z2909 120),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4156,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z938 u3 3),(R u37 Z1913 37),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u7 Z340 7),(R u71 Z1161 71),(R u37 Z2290 37),Z3495⟩,⟨Z594,Z1423,(R (R Z2565 u58 58) u178 178),Z3939⟩,⟨Z777,Z1614,(R u120 Z2781 120),(R Z4027 u26 26)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z976,(R u101 (R u71 Z1988 71) 101),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u1 Z392 1),Z1210,Z2371,Z3645⟩,⟨(R (R Z675 u30 30) u142 142),(R (R Z1471 u30 30) u157 157),(R (R Z2618 u59 59) u179 179),(R Z3961 u22 22)⟩,⟨Z800,Z1657,Z2817,Z4053⟩⟩,⟨⟨Z182,(R (R Z1046 u5 5) u22 22),(R u120 Z2057 120),Z3317⟩,⟨(R u106 Z485 106),(R u57 Z1248 57),Z2408,Z3752⟩,⟨(R u7 Z714 7),Z1562,(R u60 Z2662 60),Z3982⟩,⟨(R (R Z859 u89 89) u113 113),Z1773,(R u120 Z2891 120),Z4077⟩⟩,⟨⟨(R Z296 u69 69),Z1109,(R u60 Z2229 60),Z3385⟩,⟨(R (R Z545 u73 73) u107 107),Z1358,Z2482,Z3898⟩,⟨(R u71 Z749 71),Z1585,(R u37 Z2706 37),(R Z4005 u22 22)⟩,⟨Z905,Z1867,(R u57 Z2925 57),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4167,(R u1 Z44 1),(R u1 Z44 1)⟩,Z948,(R u101 Z1935 101),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨(R u7 Z344 7),(R u71 Z1169 71),Z2333,Z3519⟩,⟨Z598,Z1431,(R (R Z2588 u113 113) u122 122),Z3943⟩,⟨Z782,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2788,(R Z4033 u26 26)⟩⟩,⟨⟨Z155,(R Z993 u148 148),Z2011,(R (R Z3263 u123 123) u125 125)⟩,⟨Z440,(R u120 Z1217 120),Z2375,Z3661⟩,⟨Z680,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R Z2642 u113 113) u123 123),Z3965⟩,⟨Z804,Z1728,(R u120 Z2833 120),Z4058⟩⟩,⟨⟨Z187,Z1054,(R u106 (R u105 Z2148 105) 106),Z3322⟩,⟨Z496,(R u57 Z1254 57),Z2435,Z3767⟩,⟨(R u7 Z722 7),Z1566,Z2676,Z3988⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z1813 u97 97) u107 107),(R u120 Z2896 120),(R Z4106 u107 107)⟩⟩,⟨⟨(R u71 Z320 71),Z1125,(R u60 Z2233 60),Z3415⟩,⟨Z551,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2486,Z3906⟩,⟨Z761,Z1590,(R u37 Z2714 37),(R Z4010 u22 22)⟩,⟨Z909,(R u37 Z1875 37),(R u57 Z3110 57),Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z4145 u107 107),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z919,(R u101 Z1896 101),(R u57 Z3118 57)⟩,⟨(R u71 Z330 71),(R u7 Z1135 7),(R u106 Z2260 106),Z3443⟩,⟨(R (R Z572 u28 28) u140 140),(R (R Z1389 u89 89) u123 123),(R u57 Z2499 57),Z3920⟩,⟨Z770,Z1597,(R (R Z2748 u113 113) u125 125),(R Z4017 u26 26)⟩⟩,⟨⟨(R u65 Z66 65),Z961,(R u101 Z1941 101),Z3226⟩,⟨(R u71 Z366 71),Z1177,Z2349,Z3609⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R Z1443 u124 124),Z2594,(R Z3952 u107 107)⟩,⟨Z791,Z1641,(R u120 Z2794 120),(R Z4042 u107 107)⟩⟩,⟨⟨Z160,Z1017,(R Z2035 u56 56),(R u120 Z3299 120)⟩,⟨Z478,(R u120 Z1223 120),Z2388,Z3670⟩,⟨(R Z701 u94 94),Z1554,(R u60 Z2649 60),Z3973⟩,⟨(R u1 Z814 1),(R u106 Z1752 106),(R u120 Z2841 120),Z4067⟩⟩,⟨⟨(R (R Z272 u5 5) u22 22),Z1067,Z2188,Z3328⟩,⟨Z509,(R (R Z1338 u89 89) u122 122),(R (R Z2459 u64 64) u176 176),Z3823⟩,⟨(R u71 Z736 71),Z1577,(R u120 Z2685 120),Z3994⟩,⟨Z895,(R Z1839 u164 164),(R u120 Z2906 120),Z4113⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z4151,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z926,(R u37 Z1908 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z334,(R u7 Z1146 7),(R (R Z2274 u107 107) u124 124),Z3472⟩,⟨Z579,(R (R Z1393 u89 89) u123 123),Z2560,Z3930⟩,⟨Z774,Z1604,(R (R Z2776 u22 22) u56 56),(R Z4023 u26 26)⟩⟩,⟨⟨(R u65 Z71 65),Z969,(R u37 (R u7 Z1971 7) 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z370 71),(R (R Z1205 u22 22) u56 56),(R u106 Z2367 106),Z3635⟩,⟨Z659,Z1447,Z2613,Z3958⟩,⟨Z797,(R Z1654 u94 94),Z2798,Z4048⟩⟩,⟨⟨Z178,Z1021,(R u120 Z2054 120),Z3306⟩,⟨(R u106 Z482 106),(R u120 Z1227 120),Z2401,Z3742⟩,⟨(R u7 Z707 7),Z1558,(R u60 Z2656 60),Z3979⟩,⟨(R u65 Z840 65),(R u106 Z1758 106),(R u120 Z2887 120),Z4072⟩⟩,⟨⟨Z290,Z1103,(R (R Z2195 u59 59) u171 171),Z3380⟩,⟨(R Z519 u3 3),Z1352,Z2466,Z3866⟩,⟨(R u71 Z745 71),Z1582,(R Z2697 u124 124),(R Z4000 u22 22)⟩,⟨Z902,Z1857,(R u120 Z2910 120),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4157,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z940 u3 3),(R u101 Z1932 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z341 7),(R u71 Z1163 71),(R u37 Z2291 37),Z3501⟩,⟨Z595,Z1425,(R (R Z2567 u58 58) u178 178),Z3940⟩,⟨Z778,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u120 Z2783 120),(R Z4028 u26 26)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z982,(R u101 (R u71 Z1997 71) 101),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u1 Z395 1),(R u120 Z1212 120),(R u106 Z2372 106),Z3647⟩,⟨(R (R Z676 u30 30) u142 142),(R (R Z1472 u30 30) u157 157),(R (R Z2619 u59 59) u179 179),(R Z3962 u26 26)⟩,⟨Z801,(R Z1658 u94 94),Z2824,Z4054⟩⟩,⟨⟨Z184,Z1050,Z2059,Z3318⟩,⟨(R u106 Z486 106),(R u57 Z1250 57),Z2418,Z3754⟩,⟨(R u7 Z716 7),Z1563,Z2663,Z3983⟩,⟨Z864,(R (R Z1787 u3 3) u33 33),(R u120 Z2892 120),Z4078⟩⟩,⟨⟨(R Z297 u69 69),Z1121,Z2230,Z3386⟩,⟨Z546,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2483,Z3900⟩,⟨(R u71 Z751 71),Z1586,(R u37 Z2708 37),(R Z4006 u22 22)⟩,⟨Z906,Z1868,(R u57 Z2927 57),Z4123⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z950,(R u101 Z1937 101),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨(R Z360 u136 136),(R u71 Z1171 71),Z2339,Z3524⟩,⟨Z605,Z1432,(R (R Z2589 u113 113) u122 122),Z3944⟩,⟨Z785,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u120 Z2790 120),Z4034⟩⟩,⟨⟨Z156,(R (R Z994 u28 28) u148 148),Z2022,(R u120 Z3292 120)⟩,⟨Z441,Z1219,(R Z2379 u109 109),Z3663⟩,⟨Z682,(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z2643 u113 113),Z3968⟩,⟨Z805,(R (R Z1734 u33 33) u42 42),(R u120 Z2834 120),Z4059⟩⟩,⟨⟨Z188,Z1056,(R u106 (R u105 Z2150 105) 106),Z3323⟩,⟨Z497,Z1328,Z2439,Z3816⟩,⟨(R u7 Z723 7),Z1568,Z2677,Z3989⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z1817 u97 97) u107 107),(R u120 Z2900 120),Z4107⟩⟩,⟨⟨(R u71 Z321 71),(R Z1126 u94 94),(R u60 Z2240 60),Z3417⟩,⟨(R (R Z567 u28 28) u140 140),Z1372,Z2487,Z3908⟩,⟨Z764,Z1591,(R u37 Z2716 37),(R Z4011 u22 22)⟩,⟨Z910,(R u37 Z1885 37),(R u57 Z3111 57),Z4131⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
