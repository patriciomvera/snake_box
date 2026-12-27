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
private def s2470668 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125356808634426) (lf 155653) (lf 155653)) (lf 6778298373) (lf 3837319128084159971396) (lf 17114718443)) (node (lf 253969) (lf 129205167038635) (lf 1777861) (lf 140203706269886)) (node (lf 18143619768341) (lf 3691405347) (lf 140202833862815) (lf 3178821)) (node (lf 10805829787) (lf 106115691405495) (lf 130857454854310) (lf 10201194520))) (node (node (node (lf 11074084997) (lf 123158724870216) (lf 11074084997) (lf 11074084997)) (lf 30239724216359) (lf 1695949) (lf 17248886993)) (node (lf 3288473609) (lf 1062944631225090188) (lf 53332287348761) (lf 3252619)) (node (lf 119309428007063) (lf 105015777091735) (lf 141302345490641) (lf 3342673)) (node (lf 35736342732825) (lf 7084410014100092207262) (lf 128108608659657) (lf 10469687324))) (node (node (node (lf 22541666230281) (lf 17047347326) (lf 22541666230281) (lf 22541666230281)) (lf 127005875364007) (lf 15906480325) (lf 8389615675)) (node (lf 3422724115) (lf 16040452267) (lf 68725987057755) (lf 3178773)) (node (lf 12483543195) (lf 1531963) (lf 13060772241828668530722) (lf 3309933)) (node (lf 123705863954585) (lf 869299194036617376) (lf 7449960491) (lf 126455112319016))) (node (node (lf 6198790635083801870468) (lf 101716168335497) (lf 53331750395977) (lf 140754468831452)) (node (lf 85772108734596) (lf 106114751766697) (lf 14832738461) (lf 3227941)) (node (lf 990879889489084564) (lf 69823350956091) (lf 127558718357668) (lf 13422878792)) (node (lf 2617548835) (lf 15369609413) (lf 15906676941) (lf 105565330604086)))) (node (node (node (node (lf 1106053) (lf 109964048269376) (lf 1106053) (lf 1106053)) (lf 125905692565667) (lf 3837319128084159971336) (lf 140203773485287)) (node (lf 1187975) (lf 1053937981860438178) (lf 14832836805) (lf 17249067233)) (node (lf 18143619751945) (lf 409620) (lf 53332690051153) (lf 3227975)) (node (lf 10671579287) (lf 106115691372719) (lf 130857387475110) (lf 125354526933016))) (node (node (node (lf 13221601413) (lf 139651399532616) (lf 13221601413) (lf 13221601413)) (lf 56628540203047) (lf 1679437) (lf 1153052362330144944)) (node (lf 5436219409) (lf 3288719399) (lf 6510288969) (lf 3326211)) (node (lf 6789122479188201341064) (lf 104465954168982) (lf 141302345441441) (lf 3277149)) (node (lf 53330676293661) (lf 35738356162593) (lf 128108608430249) (lf 138548935098396))) (node (node (node (lf 9740061028098951421956) (lf 16912449622) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 1384489) (lf 15906480269) (lf 8255266875)) (node (lf 1220629) (lf 8781505959783715651750) (lf 53332555702301) (lf 3211543)) (node (lf 51129237069845) (lf 549473243359428634) (lf 59930162520101) (lf 3309935)) (node (lf 123705863938201) (lf 9445602264933327044768) (lf 1941613) (lf 12483657786))) (node (node (lf 1155085) (lf 8560081976655523119240) (lf 12396644407632502292496) (lf 69827243663423)) (node (lf 30238650343447) (lf 12953460909) (lf 1826911) (lf 3326247)) (node (lf 1302559) (lf 69823350956079) (lf 61029942616135) (lf 15033491552)) (node (lf 3615787041520735256611) (lf 1630279) (lf 15906480301) (lf 12214517814)))) (node (node (node (node (lf 1089541) (lf 123158187999296) (lf 1089541) (lf 1089541)) (lf 125905692565637) (lf 7969930299079227113608) (lf 17248936173)) (node (lf 1302663) (lf 97318390292621) (lf 52232641372183) (lf 17249050817)) (node (lf 396330512580509704) (lf 1499191) (lf 436900847076180048) (lf 3195211)) (node (lf 14966841503) (lf 140200686117023) (lf 57731273498665) (lf 92369446043676))) (node (node (node (lf 1122439) (lf 15034081376) (lf 1122439) (lf 1122439)) (lf 96218610196643) (lf 5436448781) (lf 1153051262549885104)) (node (lf 11879456905) (lf 4228243495) (lf 15101272265) (lf 3227913)) (node (lf 7969822190145161576584) (lf 106115288719529) (lf 9445746397716005126304) (lf 3277151)) (node (lf 53330676293649) (lf 4362469408) (lf 15638012073) (lf 102265856147496))) (node (node (node (lf 110510650499205) (lf 138553498501216) (lf 110510650499205) (lf 110510650499205)) (lf 26940786663433) (lf 647239) (lf 68727664902236)) (node (lf 1946361877) (lf 1369121227842846736) (lf 12839492372788972978204) (lf 3195163)) (node (lf 414348759850500108) (lf 12752216218) (lf 486445941139456068) (lf 3219847)) (node (lf 106113677861009) (lf 55530236715013) (lf 1639378441399517260) (lf 1695916))) (node (node (lf 95118293082253) (lf 1400875) (lf 123709085556881) (lf 69827176415294)) (node (lf 47832447049751) (lf 11879653521) (lf 69825498701911) (lf 3244337)) (node (lf 6375612447) (lf 69823216705591) (lf 56631493189671) (lf 17046757502)) (node (lf 93469629776035) (lf 1468229559387799623) (lf 139104127393965) (lf 138550679928886)))) (node (node (node (node (lf 2483200005) (lf 139650862661696) (lf 2483200005) (lf 2483200005)) (lf 1026915284316102788) (lf 8560262142083443753096) (lf 16040730801)) (node (lf 927837191354318982) (lf 792728653582860428) (lf 423386749323493398) (lf 3162371)) (node (lf 88520954929289) (lf 34088551858214) (lf 123710025212113) (lf 3342667)) (node (lf 35736342749209) (lf 140200551866543) (lf 7047258185) (lf 105563585773596))) (node (node (node (lf 1122313) (lf 15436734566) (lf 1122313) (lf 1122313)) (lf 127005338443943) (lf 7315496973) (lf 8188084274)) (node (lf 14027202705) (lf 11879702695) (lf 123159866572952) (lf 3244303)) (node (lf 10404369013426501156891) (lf 105565532897448) (lf 7181475939) (lf 3228003)) (node (lf 88521357631641) (lf 141300197744801) (lf 7315742819) (lf 13892911144))) (node (node (node (lf 92919001391241) (lf 139653278580836) (lf 92919001391241) (lf 92919001391241)) (lf 468396903785332744) (lf 1695943) (lf 8389492828)) (node (lf 86321931657349) (lf 11879702701) (lf 139103322218701) (lf 3178785)) (node (lf 121506840682651) (lf 1564735) (lf 130307766132933) (lf 1409159)) (node (lf 8264866511433774596240) (lf 125907840344261) (lf 139104127639781) (lf 15436447846))) (node (node (lf 112711552835717) (lf 102816082665643) (lf 14027399313) (lf 140754603065566)) (node (lf 100615985504407) (lf 483379) (lf 69825364418591) (lf 3244351)) (node (lf 4228112407) (lf 69823216672799) (lf 468430992672604198) (lf 100065759117336)) (node (lf 6778298403) (lf 1646665) (lf 69826438291503) (lf 12482895930))))) (node (node (node (node (node (lf 286725) (lf 126456320278586) (lf 286725) (lf 286725)) (lf 10773348921001831055364) (lf 3246987285079943315464) (lf 17114718439)) (node (lf 385041) (lf 129205167055019) (lf 1810629) (lf 17249067261)) (node (lf 13745439023113) (lf 3691405331) (lf 123160269275294) (lf 3227973)) (node (lf 10805829783) (lf 106115691405487) (lf 1071984270166769830) (lf 13892780056))) (node (node (node (lf 13221568645) (lf 125357748158536) (lf 13221568645) (lf 13221568645)) (lf 56628003282983) (lf 1925325) (lf 17248886961)) (node (lf 5435957257) (lf 1062946280693858444) (lf 5973401673) (lf 3260675)) (node (lf 119307280490633) (lf 105015642742935) (lf 123710025113761) (lf 3178845)) (node (lf 53328528777241) (lf 9371810785588751483038) (lf 128108608659625) (lf 123155772080156))) (node (node (node (lf 40133852274697) (lf 15033172054) (lf 40133852274697) (lf 40133852274697)) (lf 6715398561535624495238) (lf 13758931085) (lf 8523833451)) (node (lf 1812127763) (lf 12819226791) (lf 53332555816989) (lf 3195157)) (node (lf 1286173) (lf 279255615845777434) (lf 1876069) (lf 3211631)) (node (lf 123708011454623) (lf 1153027620231119024) (lf 16040960235) (lf 138549740404776))) (node (node (lf 7379382255801213173892) (lf 128104984289445) (lf 53331750395921) (lf 16980476124)) (node (lf 1237015) (lf 97318390276241) (lf 16980353181) (lf 3211559)) (node (lf 990879889489084556) (lf 35738356211759) (lf 129757741613220) (lf 1105999)) (node (lf 2885984291) (lf 13758931077) (lf 15906676909) (lf 109963377180726)))) (node (node (node (node (lf 1335429) (lf 12885549120) (lf 1335429) (lf 1335429)) (lf 95119098552453) (lf 3837319128084159954952) (lf 140203773485231)) (node (lf 1302673) (lf 1053944579064430763) (lf 14832672917) (lf 17249067201)) (node (lf 48930482233365) (lf 3355738132) (lf 53332690051105) (lf 3260743)) (node (lf 12819095707) (lf 106115691372703) (lf 1908841) (lf 126454038577176))) (node (node (node (lf 11074183301) (lf 704591) (lf 11074183301) (lf 11074183301)) (lf 10846928735012546469922) (lf 5436448837) (lf 1071986469257216176)) (node (lf 10805715085) (lf 4228259887) (lf 53332287234073) (lf 3350935)) (node (lf 7969714099905612644488) (lf 101167352037526) (lf 9445746397716005191888) (lf 3342685)) (node (lf 35736342700049) (lf 4362584112) (lf 15638241481) (lf 139648446742556))) (node (node (node (lf 9740205152083120300036) (lf 17046683734) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 26940786663461) (lf 8707854109071898083468) (lf 8255135803)) (node (lf 1677893651) (lf 1450033) (lf 68725987057693) (lf 3227927)) (node (lf 51129505521685) (lf 549471593488007194) (lf 55531981545509) (lf 3342703)) (node (lf 106113677893777) (lf 1153027619828400288) (lf 68726792478821) (lf 12886310976))) (node (node (lf 1207006482650996740) (lf 8560118005452542083208) (lf 14027432137) (lf 69826438225983)) (node (lf 47830836387863) (lf 11879686289) (lf 53332690034775) (lf 3195179)) (node (lf 2214846491) (lf 69823350956063) (lf 57731273252903) (lf 15301927012)) (node (lf 11208532131) (lf 56630687899719) (lf 139104127590605) (lf 123157516910646)))) (node (node (node (node (lf 1409359877) (lf 125357211287616) (lf 1409359877) (lf 1409359877)) (lf 1026915284316102818) (lf 8560226109437932765320) (lf 17248936169)) (node (lf 1433735) (lf 130304007577771) (lf 51682952798278) (lf 141304224555201)) (node (lf 396334361072549896) (lf 34638307680295) (lf 436900847076180000) (lf 3244363)) (node (lf 1318945) (lf 105015911309487) (lf 7047274569) (lf 11544002588))) (node (node (node (lf 1237127) (lf 15301640271) (lf 1237127) (lf 1237127)) (lf 100616656707747) (lf 6241755205) (lf 1007715)) (node (lf 14026940553) (lf 7449468967) (lf 15101272217) (lf 3178765)) (node (lf 7969822190145161560200) (lf 106115288719513) (lf 9445746397715736690848) (lf 3318163)) (node (lf 87045020344130017658339344) (lf 106115691389105) (lf 1049465172316979368) (lf 105564391079976))) (node (node (node (lf 92919001325701) (lf 139653010145376) (lf 92919001325701) (lf 92919001325701)) (lf 26940786647049) (lf 778319) (lf 8389607532)) (node (lf 1677893637) (lf 1369129474381430800) (lf 15101305037) (lf 3244315)) (node (lf 414348759850450956) (lf 104466155389082) (lf 486445941139456036) (lf 10201653272)) (node (lf 123705863905425) (lf 1459208065542299652) (lf 15906726117) (lf 1409110))) (node (node (lf 112711552868493) (lf 1342130966160039970) (lf 14027432081) (lf 69826371108926)) (node (lf 10256632915856673923090) (lf 12953460881) (lf 53332690001951) (lf 3309873)) (node (lf 2080595991) (lf 69823216705583) (lf 61029808136231) (lf 85772107743256)) (node (lf 1351717) (lf 113263121064070) (lf 9298226494919463764140) (lf 139650191573046)))) (node (node (node (node (lf 4630683653) (lf 13422420040) (lf 4630683653) (lf 4630683653)) (lf 1368103) (lf 745549) (lf 17248919785)) (node (lf 1187857) (lf 1062946280693907620) (lf 1777753) (lf 3187075)) (node (lf 119307817394327) (lf 34088551858198) (lf 123710025179345) (lf 3178833)) (node (lf 53328528793625) (lf 140200551866527) (lf 7047258153) (lf 109961632350236))) (node (node (node (lf 22541666164741) (lf 16912449615) (lf 22541666164741) (lf 22541666164741)) (lf 127005875314855) (lf 14027432133) (lf 8523849851)) (node (lf 7674638256168252833928) (lf 12819243183) (lf 6376104027) (lf 3260687)) (node (lf 10404369013426501148690) (lf 105565532897432) (lf 6778806307) (lf 3178861)) (node (lf 106113677910173) (lf 106115288670369) (lf 7315742763) (lf 11274993704))) (node (node (node (lf 110511187435657) (lf 138553901154406) (lf 110511187435657) (lf 110511187435657)) (lf 468400752277372936) (lf 1827023) (lf 140754468831452)) (node (lf 10537345173) (lf 106114751783081) (lf 123709890863261) (lf 3244321)) (node (lf 121506840682637) (lf 35738356244535) (lf 129757943210180) (lf 12214919222)) (node (lf 8265006124671624773776) (lf 15369576645) (lf 130307900350637) (lf 16912842876))) (node (node (lf 112711552966797) (lf 129204361732267) (lf 15101206673) (lf 140754603065534)) (node (lf 86871620378758) (lf 417827) (lf 105784551419033653416149022) (lf 3277119)) (node (lf 6375596055) (lf 96111964126363120197550110) (lf 495453140528185382) (lf 102264782405656)) (node (lf 2751766533) (lf 44535120453701) (lf 13503516619794991923246) (lf 13893058618))))) (node (node (node (node (node (lf 286739) (lf 138550948364346) (lf 286739) (lf 286739)) (lf 95119098552483) (lf 3837283095438648967176) (lf 16040911023)) (node (lf 385055) (lf 129205167022243) (lf 1810581) (lf 141304359002337)) (node (lf 18143619768329) (lf 3422855189) (lf 139652943691934) (lf 3342661)) (node (lf 12819112095) (lf 106115691405471) (lf 127558852591782) (lf 10201251864))) (node (node (node (lf 10000375941) (lf 126457259802696) (lf 10000375941) (lf 10000375941)) (lf 56628540153895) (lf 1925327) (lf 15638077617)) (node (lf 3288604689) (lf 1433647) (lf 48934106505241) (lf 3285391)) (node (lf 119309428072601) (lf 855785096552431766) (lf 141302345474257) (lf 3195229)) (node (lf 35736342732817) (lf 9371810785588483047582) (lf 15638257865) (lf 125354795368476))) (node (node (node (lf 40134926016521) (lf 15301640278) (lf 40134926016521) (lf 40134926016521)) (lf 8486285992611741450374) (lf 15906611405) (lf 8523833435)) (node (lf 3422740499) (lf 16040452263) (lf 68725718605853) (lf 3227925)) (node (lf 18143888236565) (lf 549473243359494186) (lf 59930430972003) (lf 3244399)) (node (lf 88521223381137) (lf 1153027620231119008) (lf 15906726059) (lf 139649252048936))) (node (node (lf 7379454313395251101828) (lf 6789194545579406164104) (lf 53331750363153) (lf 140754468831452)) (node (lf 30238247673875) (lf 11879686313) (lf 139103053652125) (lf 3227943)) (node (lf 990878240020267148) (lf 35738356211743) (lf 1062977070777794724) (lf 1695879)) (node (lf 6644080675) (lf 15369543813) (lf 16980484301) (lf 12214460470)))) (node (node (node (node (lf 1335431) (lf 13893107776) (lf 1335431) (lf 1335431)) (lf 125905692598437) (lf 114912455598217) (lf 9372022478413690945710)) (node (lf 1433745) (lf 1053944579064422562) (lf 120960776175764) (lf 141304358772929)) (node (lf 144128933447761928) (lf 3355738132) (lf 53332690018337) (lf 3342663)) (node (lf 14966579355) (lf 140200686117047) (lf 7047274597) (lf 138548666662936))) (node (node (node (lf 13221798021) (lf 1695830) (lf 13221798021) (lf 13221798021)) (lf 10847144907794660253730) (lf 6241787981) (lf 1153052362329948336)) (node (lf 14026940557) (lf 7449485359) (lf 6510288921) (lf 3178761)) (node (lf 7969822190145161576596) (lf 855785096552431766) (lf 8302034753247350751392) (lf 3211615)) (node (lf 53328528744465) (lf 4362584096) (lf 15638241449) (lf 11544100904))) (node (node (node (lf 84122371432581) (lf 125359358771296) (lf 84122371432581) (lf 84122371432581)) (lf 22542605918217) (lf 1695823) (lf 2072701)) (node (lf 1946329107) (lf 35737416622121) (lf 68725718491165) (lf 3277079)) (node (lf 144131132739452940) (lf 105015911211163) (lf 59930430971941) (lf 3252619)) (node (lf 123705863938193) (lf 1613893) (lf 68726792429645) (lf 13423181896))) (node (node (lf 86321394720901) (lf 8560118009301034123400) (lf 114912724066449) (lf 69827176546398)) (node (lf 47832447000599) (lf 106114751733905) (lf 69825498701915) (lf 3309867)) (node (lf 2214846487) (lf 34638576148527) (lf 61029808365639) (lf 15436144742)) (node (lf 11476967587) (lf 1468220762757857351) (lf 139104127590573) (lf 125356540198966)))) (node (node (node (node (lf 2483101701) (lf 126456722931776) (lf 2483101701) (lf 2483101701)) (lf 1026913085091496068) (lf 8560262138234951729288) (lf 16040927441)) (node (lf 1695903) (lf 130303739125925) (lf 51682952798230) (lf 17248821441)) (node (lf 396334361072533512) (lf 34638307680279) (lf 436900846807679008) (lf 3260747)) (node (lf 35736342749213) (lf 105015911309471) (lf 7047274537) (lf 100066027552796))) (node (node (node (lf 1368199) (lf 15302516836) (lf 1368199) (lf 1368199)) (lf 127004935774371) (lf 7315497029) (lf 1007667)) (node (lf 11879587985) (lf 7449600047) (lf 14564270233) (lf 3162383)) (node (lf 1269787) (lf 101717107875993) (lf 9445746396616225063072) (lf 3342687)) (node (lf 87046200935750735069642768) (lf 106115691389089) (lf 1925227) (lf 109962437656616))) (node (node (node (lf 110511187370117) (lf 126459138850916) (lf 110511187370117) (lf 110511187370117)) (lf 216195324652584968) (lf 909391) (lf 8389607516)) (node (lf 1946329093) (lf 97318524526761) (lf 16980386013) (lf 3277083)) (node (lf 88521223397525) (lf 12550750362) (lf 468429893160960036) (lf 10470088732)) (node (lf 123708011454617) (lf 1459221259950268420) (lf 16980484331) (lf 15033794656))) (node (node (lf 95118293049477) (lf 1342130966965370923) (lf 15101206729) (lf 141304358756543)) (node (lf 10256777031044749778962) (lf 7084346957107568115856) (lf 69825498701855) (lf 3326257)) (node (lf 4228112411) (lf 69823216705567) (lf 495453140528414790) (lf 92369177608216)) (node (lf 2751766563) (lf 1035941177416278150) (lf 1957999) (lf 105565599039546)))) (node (node (node (node (lf 4630814725) (lf 13893173320) (lf 4630814725) (lf 4630814725)) (lf 30239321546787) (lf 876635) (lf 15906709713)) (node (lf 3288473613) (lf 8707655931444491223180) (lf 53332287348809) (lf 3195139)) (node (lf 101715094462601) (lf 30239925518358) (lf 141302345490649) (lf 3211601)) (node (lf 53330676293663) (lf 140200551833775) (lf 7047028777) (lf 10469629980))) (node (node (node (lf 40133852209157) (lf 16913129596) (lf 40133852209157) (lf 40133852209157)) (lf 100617059360931) (lf 14832771277) (lf 8389615723)) (node (lf 1543675923) (lf 11745452199) (lf 6241869851) (lf 3293455)) (node (lf 102815008792731) (lf 101717040758936) (lf 7181492323) (lf 3195245)) (node (lf 123705863954589) (lf 141300197695649) (lf 7449960547) (lf 123156577386536))) (node (node (node (lf 110512261177481) (lf 139653412798566) (lf 110512261177481) (lf 110512261177481)) (lf 468400752277356552) (lf 1958095) (lf 17181941996)) (node (lf 10268876933) (lf 11879702697) (lf 139103322218653) (lf 3178789)) (node (lf 720662262378037388) (lf 35738356244527) (lf 129757943210148) (lf 12483354682)) (node (lf 8265006124671624741008) (lf 13490495621) (lf 139104127639725) (lf 17047060606))) (node (node (lf 918820095555379332) (lf 102815948431523) (lf 8265082710607389065360) (lf 140754602934462)) (node (lf 100066162565254) (lf 417811) (lf 105785658228184424664121374) (lf 3326271)) (node (lf 6375858207) (lf 96114251527134608856825886) (lf 495452590436827174) (lf 105563317338136)) (node (lf 6778331173) (lf 40136939708425) (lf 13503584176538449985582) (lf 12482953274))))) (node (node (node (node (node (lf 141839281831940) (lf 139650460008506) (lf 141839281831940) (lf 141839281831940)) (lf 125905424130211) (lf 3837319124235667931144) (lf 17114718383)) (node (lf 1216014783430770704) (lf 837765199746654370) (lf 1613973) (lf 141304359002305)) (node (lf 48930482233367) (lf 409636) (lf 1843297) (lf 3211591)) (node (lf 14966595743) (lf 140200686117051) (lf 1071984270166769830) (lf 123155503644696))) (node (node (node (lf 11074117765) (lf 138551887888456) (lf 11074117765) (lf 11074117765)) (lf 56628540137507) (lf 15705161932) (lf 1153052362330144976)) (node (lf 5436088337) (lf 3288719403) (lf 5973401625) (lf 3293443)) (node (lf 119309428007049) (lf 104465954168998) (lf 123709622460577) (lf 3244381)) (node (lf 53328528777233) (lf 1581121) (lf 15638257833) (lf 126454307012636))) (node (node (node (lf 40134926082057) (lf 15435874390) (lf 40134926082057) (lf 40134926082057)) (lf 8486322024707295297670) (lf 14832738445) (lf 8523833403)) (node (lf 225194276496244755) (lf 16040583343) (lf 68725987057741) (lf 3326229)) (node (lf 51129505521691) (lf 549473243359494170) (lf 59930162520133) (lf 3285391)) (node (lf 106113677893785) (lf 1153027620231053472) (lf 130857723322538) (lf 12215222326))) (node (node (lf 7379454317793297612932) (lf 8560118009301034123428) (lf 12396576851988690042896) (lf 2089087)) (node (lf 47830433718291) (lf 106114751766673) (lf 1135030266232406172) (lf 3309863)) (node (lf 990879889489035404) (lf 69823350956087) (lf 1892455) (lf 1106006)) (node (lf 2886000675) (lf 1026932878649892996) (lf 16980484269) (lf 13893025846)))) (node (node (node (node (lf 10872733828) (lf 12885606464) (lf 10872733828) (lf 10872733828)) (lf 125905424130181) (lf 8560262142083443769540) (lf 16040960233)) (node (lf 1695889) (lf 97318390292645) (lf 52232775720983) (lf 17249050849)) (node (lf 396334361072549908) (lf 294932) (lf 53332689952801) (lf 3162443)) (node (lf 12819095703) (lf 140200686117039) (lf 57731273498697) (lf 139648178307096))) (node (node (node (lf 7231862348606289805445) (lf 15033172047) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10847144912193109418018) (lf 7315529805) (lf 1153052362061512880)) (node (lf 10805715081) (lf 7449468971) (lf 5973286937) (lf 3211529)) (node (lf 7969822186296669536392) (lf 104465886920854) (lf 9445746397716005191840) (lf 3244383)) (node (lf 53330676293657) (lf 35738289045536) (lf 128108474212521) (lf 100066832859176))) (node (node (node (lf 92918464454789) (lf 126458870415456) (lf 92918464454789) (lf 92918464454789)) (lf 57727112241189) (lf 663631) (lf 68727732019293)) (node (lf 15944596496389) (lf 35737416572945) (lf 12839366271999406604316) (lf 3326231)) (node (lf 414348759850500116) (lf 12752216234) (lf 59930162274341) (lf 3187075)) (node (lf 123708011454621) (lf 55530505183301) (lf 1639370194860933196) (lf 1409103))) (node (node (lf 95117487743109) (lf 8560118009301034107016) (lf 15101206733) (lf 69827176546366)) (node (lf 47832446984211) (lf 12953460905) (lf 53332690034719) (lf 3178801)) (node (lf 4228128799) (lf 34638576148511) (lf 61029808365607) (lf 16912539772)) (node (lf 11476983971) (lf 1468229558850879559) (lf 130307497500845) (lf 126456051843126)))) (node (node (node (node (lf 4630585349) (lf 138551351017536) (lf 4630585349) (lf 4630585349)) (lf 1026915284114751620) (lf 8560262142083443769480) (lf 17248936145)) (node (lf 1695919) (lf 130303739076749) (lf 48384350666774) (lf 1157564759124213952)) (node (lf 101715094462613) (lf 34638307581975) (lf 436899747296051232) (lf 3293515)) (node (lf 53328528793629) (lf 140200551866551) (lf 57731273269289) (lf 102265050841116))) (node (node (node (lf 1630343) (lf 15435874383) (lf 1630343) (lf 1630343)) (lf 100617059377319) (lf 7315628109) (lf 811059)) (node (lf 14027071633) (lf 11879702699) (lf 123709622395033) (lf 3211535)) (node (lf 10404368998033204142098) (lf 106115288604825) (lf 6913040483) (lf 3195235)) (node (lf 87046201075363972919820304) (lf 141300197744817) (lf 7449976939) (lf 11274936360))) (node (node (node (lf 110512261111941) (lf 138553766936676) (lf 110512261111941) (lf 110512261111941)) (lf 468400752277372964) (lf 1712335) (lf 68727664902236)) (node (lf 10182728842672787832836) (lf 106114751783085) (lf 15101304989) (lf 3326235)) (node (lf 88521223397517) (lf 104466155389082) (lf 486445941139210276) (lf 11275395112)) (node (lf 123708011454609) (lf 13758963909) (lf 15906726061) (lf 15302230116))) (node (node (lf 112710479093893) (lf 96218878664867) (lf 123709085524113) (lf 140203773386943)) (node (lf 10256777044239291965458) (lf 450611) (lf 69825364451415) (lf 3211583)) (node (lf 6375596059) (lf 69823216672815) (lf 495453140528414758) (lf 11543969816)) (node (lf 55528088969251) (lf 126457663250566) (lf 69826438324327) (lf 109963645616186)))) (node (node (node (node (lf 10000343173) (lf 13422477384) (lf 10000343173) (lf 10000343173)) (lf 56627600613411) (lf 1486246157188972620) (lf 17248919729)) (node (lf 2214731785) (lf 1062946280693907596) (lf 6510288983) (lf 3227907)) (node (lf 119307280507017) (lf 34088551759894) (lf 123710025179297) (lf 3244369)) (node (lf 18143888220177) (lf 140200551833759) (lf 15638257893) (lf 13892812828))) (node (node (node (lf 40134925950981) (lf 17046683727) (lf 40134925950981) (lf 40134925950981)) (lf 127005875298467) (lf 15906513101) (lf 8389615707)) (node (lf 1812111379) (lf 12819226795) (lf 1810525) (lf 3326223)) (node (lf 10604478619) (lf 105565532782744) (lf 6913024035) (lf 3244397)) (node (lf 106113677910169) (lf 141300197630113) (lf 8255299691) (lf 125355600674856))) (node (node (node (lf 110512261243017) (lf 139654889193596) (lf 110512261243017) (lf 110512261243017)) (lf 128104447402149) (lf 1712209) (lf 17181941980)) (node (lf 10537312389) (lf 12953460911) (lf 16980353229) (lf 3195173)) (node (lf 8117288054694580748428) (lf 35738356244511) (lf 1062977070777794724) (lf 12886007872)) (node (lf 1335331) (lf 125907571875973) (lf 16980484325) (lf 102266795671606))) (node (node (lf 918828891648401540) (lf 129204227498147) (lf 1810649) (lf 1153061708313116862)) (node (lf 1253401) (lf 3959873587) (lf 105785658223678075989245982) (lf 3350935)) (node (lf 3468267126628559306774) (lf 96114251522628260181950494) (lf 130857454854342) (lf 109961363914776)) (node (lf 55528088969221) (lf 44535120453641) (lf 16040943847) (lf 123157785346106))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21863f4849f0fd5 0x218e24f84ad0f09 0x219642184a31041 0x219e24f84a9103d) (w 0x13ac289486590ca 0x13cc24a48698986 0x128424b486b81e2 0x18dc18c486d81da)) (q (w 0x21c6112857710df 0x21ce2d3823b04d9 0x21d60e681bd0131 0x1bba43bc34d053d) (w 0x21c16886b50e9e 0x1c35586a890f3 0x21ee32086528d53 0x9b413781eb048d))) (q (q (w 0x21fe26a865a90fb 0x107c34f874d0e25 0x137c2134881800e 0x221617b83089107) (w 0xc1a443c5e5084d 0x1a8434f488985f2 0x1ada350c0070d3f 0x1c043869d0ea2)) (q (w 0x9bc05986309117 0x14c2446c5ad05e2 0xbe4184488f88f6 0x224e0d783ac9123) (w 0x9b244ac1fd060d 0x157244bc2f100b2 0x16443e48998bc6 0xcdc1c882ef0132)))) (q (q (q (w 0x226e112831890fb 0x22760e181d70131 0x91a44fc1cb0131 0x1c405d48a183de) (w 0x229626585129147 0x1afe04386ab0d7d 0x1c415148a78e1a 0x22ae25f86589153)) (q (w 0x22b62bb86370639 0x1ab2457c13d06a1 0x21c02586b50e9e 0xbbc0df83c89163) (w 0x22d60f9855c9167 0x209243ec38d10f9 0x74c04c48b78b2a 0x22ee0f9826e9173))) (q (q (w 0x207a45ec5c90ca5 0x64c1d648bf894e 0x230e0d783ae9183 0x198a462c2250aed) (w 0x6841d848c789c6 0x232e27885129193 0x158a466c4f10929 0xf9400748cf8906)) (q (w 0x234e09a834691a3 0xa8a46ac3e50ac5 0x121c2b1406980d2 0x23661b383aa91af) (w 0x1c4246dc4e30cbd 0x21c20f86b70ea2 0x237e0c6813e91bb 0x18ba2b7c56f0cdd))))) (q (q (q (q (w 0x16b441148e185de 0x1a4c29a48e38f6a 0x204c0ea884c91cb 0x23a6342881091cf) (w 0x3a475c75d001d 0xf6c2ad48ed8ebe 0x23c623a841691df 0x1582479c3db0ac1)) (q (w 0xf6c2d788f5841a 0x1bae3a886ea91ef 0x197247cc759001d 0xbbc3e548fb8bda) (w 0x1d4436848fd85ca 0x23fe2e184268da3 0x1972480c1d50255 0x241634889038bce))) (q (q (w 0x109a483c5ab11e5 0x7ac10b49098bae 0x26210bc26f04da 0x116420b490b85b6) (w 0x8dc136490d88ae 0xe24192490f85b6 0x244e119832a9223 0x61404c4915801e)) (q (w 0xc9248cc2bb122f 0x8dc488491b8466 0x24761c280989223 0x155248fc38d0cf5) (w 0xc2a490c5370b1a 0x8cc132492385ee 0x249e47e826e924b 0x3a118c23104d1)))) (q (q (q (w 0x24a6136826f03d6 0x262495c6410ca9 0x1d1c385492d85ba 0x24be301867a8e17) (w 0x109a498c23b04d5 0x81c13549338baa 0x24de15f8098926b 0x24e6172820d04dd)) (q (w 0x9ba49dc2370131 0x26249ec26d03d6 0x24ca49fc38f0722 0x12dc29a49338bca) (w 0x127c407494188ea 0x251613881f09287 0x4aa4a3c3db0919 0xe4c192494981b6))) (q (q (w 0xe641a7494b846e 0xca24a7c279129b 0x61449b4951872e 0x60449bc35106aa) (w 0x2556278867092a7 0x1c6248ec3831239 0x1aae367841f0d56 0x109a4abc3950651)) (q (w 0x72409549598b8a 0x257624f87fc92b7 0x7c24afc3711031 0xe6c04c49618436) (w 0xe4c1a749638732 0x259e05083b092cb 0xca24b4c711083d 0x1a1c32e496b86b2)))))) (q (q (q (q (q (w 0x25be17783c092db 0xd424b2c27912c9 0x259404c813d072a 0x25ce31a865492e3) (w 0x19b24bac5c9053d 0xdc418d49778bee 0x71c0e4881092f3 0x181c16e862e92f7)) (q (w 0x25fe31a867092fb 0x10024c0c6470689 0x15424c1c4070146 0x194a4c2c5b70b7a) (w 0x16a41f949878c76 0x1d4434e498987ee 0x263629b85529317 0x1a6e34d870f083d))) (q (q (w 0x262387c47b0a65 0xb7c04c498f88f2 0xe34497499185e6 0x1541ee84149327) (w 0x265e2e9855a932b 0xc1a4ccc5ff0b01 0x75429a499b83e6 0x3e404c499d8d2a)) (q (w 0x26862ff857e933f 0x268e2ea85ff0c4d 0x8e41c3820d050d 0x19ec2e3855d046a) (w 0xa1e30485d90b02 0x15824d2c5df0cb5 0x23ca4d3c20f07ca 0x1d3c36049a98b42)))) (q (q (q (w 0x1b0600380d70d32 0x1bea4d5c0b50131 0xdfc4d6c6bb0e8e 0xcdc1e449af810e) (w 0x25624d8c1d105da 0x2c10c4959888a 0xe041a842138426 0x8942cb82588433)) (q (w 0x26d60c4813e9367 0x154c4dbc6330ca5 0x26ee2d182669373 0xf0c1e58391113d) (w 0x26f6076884a913f 0xa8245cc1c11171 0x18cc2a949bf8502 0x5024e1c6571383))) (q (q (w 0x7bc14649c58312 0x1ec151428d857a 0x107c3528714938f 0x158a38ac7290d4b) (w 0x8cc19349c987c2 0x27362d886309397 0x15724e7c11904c9 0x7cc18549d18b46)) (q (w 0x2756023811493a7 0xd6419349d78346 0x276e0d083ac93b3 0x15724eec713083d) (w 0x6a41d849df8b3e 0x278e11d832693c3 0x15d24f2c18d0281 0x1adc04349e78a6e))))) (q (q (q (q (w 0x275e25589d68d6f 0x2624f4c1a30a2d 0x15e24f5c2e705ae 0x3b418d49ed87d6) (w 0x27c60fe892293df 0x27ce07480e51115 0x22024fac2f7060d 0xcba4fbc53d0a7e)) (q (w 0x8dc19349f986b2 0xca4161891693f7 0x119420449178656 0x135c258848c93fb) (w 0xf6c2d5855e93ff 0x28062ef88ee8abf 0x280e429849f1095 0x27ba502c4a71095))) (q (q (w 0xbdc18e4a0786b6 0x282e2f185649413 0x107a506c5c30c5d 0x132c32a47198e32) (w 0x1232508c641141f 0x111c03e4a138972 0x285e17083c2942b 0x1972488c3311221)) (q (w 0x15fa4acc65f12b2 0x1d343584a198c06 0x286e07184968d63 0x145a50ec05f04d9) (w 0x1d343814a1f8326 0x1d3c34c80068e07 0x1c40e281669443 0x289631d86709447)))) (q (q (q (w 0xc22513c4eb0925 0x1741364a2992e6 0x9f40f84a2b85e2 0x81413e8298945b) (w 0x28c62f182a2945f 0xf22519c75d0131 0x18ec32a4a3585de 0x28e62d5855a946f)) (q (w 0x28ee22e84570c5d 0x26251ec0590175 0x242a51fc39d073e 0x22dc3da490b85da) (w 0x16742c987c0916f 0x264431648b7916e 0x290634685190a02 0x1ec2521c3591135))) (q (q (w 0xe2404c4a458702 0x38c1964a478716 0x38c24a4a4986b2 0x18c422288fe9497) (w 0x3e449d48ff8c5e 0x161a49dc329064e 0xd3a2c3c45d08b2 0xbdc44a4a4d86b2)) (q (w 0x294619b83ca949f 0x1804529c5d70c59 0x295e0c983c694ab 0x29662d286030c5d) (w 0x18b252dc387078d 0x11e44514a5d8bd2 0x201c27887fc9147 0xbdc44d4a5f8ffe))))))) (q (q (q (q (q (q (w 0x298e0fe87d694c3 0x15e2532c33d0781 0xc5c24b4a678922 0x1aee3a386ba94d3) (w 0xdf44d6c9ad010d 0x1b7e3a886de94d7 0x29b622d84570a65 0x1b62537c6090cf5)) (q (w 0x6cc36cc6b50e9e 0x17d42c44a71810e 0x29d6064812a94e7 0x18a236cc6d9010d) (w 0x213253bc68b0c06 0x22bc4c84a319462 0x271409548af870e 0x29ee19e83ca94f3))) (q (q (w 0xd4253ec3870cfd 0x22bc52d4a7f827e 0x10f4222862c9503 0x1dd40fe87889507) (w 0x2a1e31d8656950b 0xd3a544c6010cf5 0x17c0994a8b8502 0x28ce3fd8a32951b)) (q (w 0x2a3e01980350649 0x443504a918132 0xcc01a832e9527 0x1114223829e952b) (w 0x1c443a88742888f 0x1b4a388c41f0bf6 0x1a7e09b80070d3e 0x228a54bc27f03e1)))) (q (q (q (w 0x9f41a748a380b6 0x2a6e09b834a9533 0xb6617582d90131 0x140429886190cfd) (w 0x1a643a786dc8c33 0x154a34cc0070406 0x2d448c4a9d8c6e 0x2a7e2fa85769233)) (q (w 0x1ce2550c27f0535 0x107c2a087130e9a 0x1ce611282588e27 0x582551c52d1061) (w 0x172414d4aa58192 0x1a7634e8006954f 0xc72554c2711301 0x26b41bd4aab81da))) (q (q (w 0xbec0fd86a0935b 0x17d43404aad85fa 0x1c4c586c8955f 0x1aee35d80869317) (w 0x1fda558c0ed0929 0x15da559c8030b26 0x1a2c1e44ab58a6e 0x11dc04c4ab7871a)) (q (w 0x116c22b8aa29573 0x19e01880669547 0x140a306c45d0c19 0x116c282450388b6) (w 0x91e01a82468a0b 0x912121c0350485 0xaf44504245806a 0x3f601980fc9143))))) (q (q (q (q (w 0x11f207dc03301f5 0xc4031447d88ae 0x186018806080c7 0x1a02032c03100c9) (w 0x113c2344abb872e 0x13f622984fc88d3 0x13fa27dc45309f5 0x11542fd44ff88a6)) (q (w 0x119e22784668bf7 0x243a2fec4550bf9 0x16b449c490f8662 0x25e617f89789273) (w 0x26fa4c6c58d1319 0x12d44ca49bf8bba 0x28ae2d88a2a932b 0x254a459c3371165))) (q (q (w 0x11543884953812a 0x23fe51d88fe8e23 0x290249dc3351275 0x1a8c0034a3b88b6) (w 0x1e35380068d47 0x21a353c6b9010d 0x1af404346b58d6a 0x107e38b841e810f)) (q (w 0x1ad22a0c7370a81 0x1d4436146b58e9e 0x1af63a887248d73 0x1a72361c7510e79) (w 0x1d444b4469d8ea2 0x15063a885408e2f 0x1b12384c74d0e11 0x1d3436546c58e9a)))) (q (q (q (w 0x1b863a686e08d97 0x1a8a372c74d0dc9 0x1ccc00346a38e8e 0x21e3998086800f) (w 0x1b1a20fc733083d 0x1bfc36746c78dfe 0x1b5e37f86d68d9f 0x1bd2374c6ff0dd1)) (q (w 0x1bfc37e46f58dfe 0xfb622883ec8dfb 0xfc21f7c45107dd 0x1d9400743f188a2) (w 0xfd622c83f48dff 0xfda1f9c45907e5 0xd445043f788b2 0x1cce01b800e8e4b))) (q (q (w 0x109a39bc763001d 0x11644c4473d8eca 0x1d363b0800e8e8f 0x3a3a7c757001d) (w 0x1dac00747518ee2 0x1d563aa800e9143 0x3a4b4c76d001d 0x1d6c00749898ece)) (q (w 0x2af63a9800e9483 0x3a55fc76f001d 0x2444a94ac18ed2 0xa1e2d1828692a7) (w 0x21f2540c68b1501 0xa04213487d871e 0x242414f4ac3901a 0x27742e682029213)))))) (q (q (q (q (q (w 0x1b7651086a10dba 0x262562c02900f9 0x1bfe13c827d0dfe 0xc6a563c2f70631) (w 0x7f43d24ac985ee 0x3f40944acb8f22 0x133431e89dc959b 0x2b3e32c8653098a)) (q (w 0x247404c813d06a5 0x1aa429d863895a3 0x18e2569c4ed0e32 0xb9c5684ad58a72) (w 0x13c05d42d785ae 0x2b5e1cb834e95a3 0x2b6617d82fd0d41 0x2b6e02d84790175))) (q (q (w 0x1dfa1abc39706ad 0x208256ec4ad0952 0x2b7e56e8787095e 0x2b8625184af0f09) (w 0x22fe57088bf0efd 0x2b861a683b7053d 0x2b8e3c784af1051 0x2a8c572c49f1059)) (q (w 0x129c3c34aa38936 0x2622431c8631086 0x20c2573cabd094e 0x20c2574c81d0952) (w 0x12b43c14ae595ca 0xcdc1e04aeb9062 0x3e41944aed85c2 0xe0419983c113d6)))) (q (q (q (w 0x81411981f095df 0xb545484af184fa 0x19d42964af385c6 0x38c53a46758a6a) (w 0x29d617b8ac90612 0x4b239bc7371115 0xc74071812b04c2 0x1a2431842618436)) (q (w 0x1a2429a4af588f6 0x20bc4454af788f6 0x2bee0c480fc95f3 0x2bf6426859b0f79) (w 0x2bfe17f82210631 0x2c0622888a707e1 0x203a581c21d13e5 0xdb457f4b0581da))) (q (q (w 0x2c1e274867c95ff 0x582581c2211605 0x1bb41394b0991a6 0x1bb62e08273800e) (w 0x2c2e04387490bf5 0x4d45524b0d8b82 0x2c3e3248344954b 0x962443c7d1110d)) (q (w 0x6b408a4b118076 0x237258ac0411627 0x15e258bc4ed09ea 0x8942c88b198a6e) (w 0x1a9c38483ee9637 0x11942308b16963b 0x2c863238954963f 0x1e8a591c7e7084d))))) (q (q (q (q (w 0x3ea592c1af0342 0x2c9e193832b031e 0x2552594c0e30221 0x1c6a595c64706c2) (w 0x154a596c4670d36 0x1a9a597c5370b22 0x15fa598c36906d6 0x109a599c3e90bea)) (q (w 0x38c1974b35901a 0x2ce62748494966f 0x2cee1ec85a10ab5 0x19c21ecc3d91471) (w 0x119c28a4b3d86ea 0x2d061b08670967f 0x198a539c21b14e5 0x1ee42134b438bda))) (q (q (w 0x191c27a8b3c968b 0x1154229866c967b 0x6de36c81b6968f 0x2d260b781710ce1) (w 0x13ea5a5c98b01ed 0x1a0c40c4b4d8e5a 0xd741d54b4f8d22 0x1a3c4174b51859a)) (q (w 0x6641af83ac96a7 0x113c229851496ab 0x1a0c347885296af 0x23a6474881896b3) (w 0x2d6e343869310a5 0x15e2277c4ef0a25 0x11c12c4b5d8a7e 0x95c00a825a96bf)))) (q (q (q (w 0x2d8e0d483ac96c3 0x43a5b2c2f9068d 0x2da60cd8b6782f2 0x1ada5b5c1f70aa5) (w 0xca25b6c37906ee 0x1f5a5b7c49501c6 0x11bc2984b718bbe 0x2dd62f28b3496e7)) (q (w 0xc6a5bbc83d084d 0x1ec2254b7986de 0x2df60cc83ac96f7 0x9725bfc075005d) (w 0x1a9a5c0c03b03fe 0x2c0c18d4b838356 0x18644c84b038632 0x1f3c46e4619878e))) (q (q (w 0x2dae29d8b6a970b 0x14425c3c10304b1 0x133a227c44f08a6 0x79431c47158e2a) (w 0x66c07481129713 0x213434488589717 0xb3c0d583b0971b 0x2e460528114971f)) (q (w 0x2e4e2e7841f0e81 0x226a5cac6f305a5 0x3dc0894b9785fe 0x2e6e0fa869c9733) (w 0x16025cec2b511b9 0xeaa5cfc5a5047e 0x96a5d0c2cd06d2 0x14ec3504ba3862e)))))))) (q (q (q (q (q (q (q (w 0x180433c4ba593ba 0xbfc0748b78974f 0x2ea6156871096f3 0x95a0b5c16b068d) (w 0xeb25d5c2b3055a 0x144a0b5c35f02d6 0x59a5d6c16d02f6 0xb9c4544baf80e2)) (q (w 0x2ece1ac867e9763 0xdb61b7836d0d4d 0x18e25dac3711641 0x1b5c38c4bb78b7a) (w 0xd141a385bb026e 0x124c599866c9773 0x2eee278866c9667 0x96a5dec2e9078d))) (q (q (w 0xe5c5444bbf844a 0x29725e1c6891783 0x15e252ec2eb08e6 0x18dc44d4bc5844a) (w 0x1a725e2c597178a 0x222a5e3c3010606 0x7c25e4c0eb01ce 0x9044cf4bcb850a)) (q (w 0xccc52383270652 0x2f3631a866e933f 0x4525e7c0d10611 0x2ae2067c03b019e) (w 0x2ae629785350a02 0x15d411188a707d9 0x1c244ee48a78aee 0xd9c18d4bd187da)))) (q (q (q (w 0xbc44964bd385ee 0x2f560f78288925b 0x2f525ebc2010615 0x11ac2254bd5857a) (w 0x1a7438383ec97b3 0x5e436680f497b7 0x1a8e18e83190d46 0xd945eec19d0759)) (q (w 0x1f7c32087f097bf 0x2f8e2ef865c97c3 0x8440074be58d22 0xfac5e24be78412) (w 0x2fa60d1810e978b 0x1972441c7fb1105 0x220a499c7fb1266 0x220e32e865f0bba))) (q (q (w 0x23aa5f5c3eb0ff9 0xfac24b4bed81ba 0x2fc607684a517df 0x2fce0e582ed0795) (w 0x14425fac1af0761 0x12fc32f4bf789e2 0x19ec0c8850297f3 0xfac2ba4bfb8cf2)) (q (w 0x2ffe1f4849897fb 0x275a597c1fd165d 0x128424a49d781a2 0x19143364c0181da) (w 0x3016011812e9807 0x1022603c2cb04c9 0x191446e4c098072 0x30360d883b09817))))) (q (q (q (q (w 0x302a607c3d115b1 0x27ac1e14c0b8c86 0x304e11f832e9823 0x305627884f3135d) (w 0x195a60bc01b0d81 0x2f407946578c66 0x159401180629833 0x307610d857a9837)) (q (w 0x44a60fc1a31149 0xc22524c3ad1492 0x2372556c30f155a 0xc3a610c36906d6) (w 0x30960f98c238192 0x309e1ed89a9091a 0x1042614c1f3061d 0x2b6431c4c2b816e))) (q (q (w 0x30be2e589dc985b 0x304232bc6570aa1 0x30460e581bb148e 0xc1a618c1830651) (w 0x32c1844c33953a 0x1adc353869d15b2 0x30de0698ad8986b 0xc1a61cc30f060e)) (q (w 0x18cc2a84c3b85f6 0x13cc27588dc987b 0x30361678c0c987f 0x2f7c1b181b111b9) (w 0xf02620c3ab0762 0x2892621c3590326 0x92c1834c458a16 0x13044ee4c478632)))) (q (q (q (w 0x195432984371893 0x313631f86549897 0x36c0964c4f8982 0x16dc4404c51838e) (w 0x3156260865898a7 0xeaa62bc0db0919 0x2b1a623c2f7188e 0x18d43294c5986ce)) (q (w 0x31765f5857898b7 0x44a62fcbc70639 0x2f1c35b4ba39746 0x88410e888a98c3) (w 0x31961f5849898c7 0x2372633c19b0225 0xbdc4f74c698bee 0x27740f086a098d7))) (q (q (w 0xd8c1b2887898db 0x31c60f0830698df 0x18e2639c2e50c51 0xfac2494c758a92) (w 0x28c04f851498ef 0x19e40c8867a98f3 0x30f43294c7b8c06 0x31f62cf8a18987b)) (q (w 0x197263fc1c714a1 0x31ec4c74c818baa 0x8342ae498f94b2 0x6ec04c4c838bc6) (w 0x321e17289c6990b 0x155a642c1cb1909 0x167c2ad4c8983fa 0x32360fe82d09917)))))) (q (q (q (q (q (w 0x1a82647c6830cbd 0x18dc2aa4c9183f2 0x1ff264ac3071927 0x3341844c97892a) (w 0x80456c869d1933 0x152461e4c9b83f2 0x1ff261ec637060e 0x1a3c4994c9d8946)) (q (w 0xaac6464c9f8ffe 0x1a841d683070de2 0xec406680d50152 0x18dc64f81a90612) (w 0x151c61e4c9f8a76 0x151631986530a8a 0x151e2a28c9f1009 0x1a3c2f284d90cc1))) (q (q (w 0x109a26cc545100a 0x1fec34784d91346 0x151440285371006 0x18dc44a44d988ea) (w 0x201c341892e8cc3 0x9bc19a87df06ce 0x3440f9877b00be 0xc2418383590596)) (q (w 0x19843d883ad0762 0x18dc26c87ff0352 0x151440285371006 0x16a433087b089b3) (w 0x136629b880309b2 0x102c20284a307e1 0x1240d28966880b 0x1a7438386af080a)))) (q (q (q (w 0x33406880d50a96 0x16643308309060e 0x14ec2a384d90fee 0xc9a202c6370a6e) (w 0x1f7c26cc23b066a 0x1a1432d454585ee 0x2cc42a888070b92 0x33424686a1079a)) (q (w 0x13542a283090192 0x1dec1d583590966 0x1fe41d881a1034a 0x1ec410081f9080a) (w 0x16644f087ff03fa 0x172c62686dc8a8f 0x1a841d88acf0296 0x8040fc87f9019a))) (q (q (w 0x15143bd454b83fa 0xec418483590342 0x151c402854b0756 0x1a9a2a3c1fd0f62) (w 0x6540d28a33054a 0x9941d680f900b2 0x151419a83590656 0xbdc3ef823b0ff2)) (q (w 0xeb407189f88a8b 0x1dec0d084af021e 0x2b643ef823b0a8a 0x28622a2c30905ee) (w 0x201c1f9854b8b4e 0x1d7426c87df06ce 0x200c3d883590ef6 0x8ec19a826689b3))))) (q (q (q (q (w 0xaa456385a70fbe 0xeb40ca81a50d6e 0x34434e877b09b2 0x151c1658545019a) (w 0x7cc3fb87f91006 0x7f43d8820103f2 0xab4154857689b3 0x151e56c8c988a8b)) (q (w 0x6942a286a70d42 0x4ea497c3ad032a 0x2740a68153097a 0x323404ec081034a) (w 0xbf456c86d30de2 0x5362a282010612 0x24bc1b2822b18b9 0x7e40fe87f90d6e))) (q (q (w 0x10142cc85450402 0x2845f5840882a7 0x1a7437381530152 0x10140a680cd000e) (w 0x327410081f90b32 0x6941b186a6829b 0x54e1d883ab032a 0x1a824d1c5e710fd)) (q (w 0x54c4fcc309019a 0x1b94353415385ee 0x15d42bc82b50456 0x6940a987fd07d6) (w 0x1fe41d883ab032a 0x7e410084d9029a 0x1fdc2cc840503fa 0x13544b98804829b)))) (q (q (q (w 0x54e259848d097e 0x32406883cd0ef6 0x1ffc183830f0aaa 0x1fdc2cc840513c2) (w 0x5f435344d9829a 0xaac28b85130152 0x30f6341865a97d7 0x16dc3fe8bbb100e)) (q (w 0x132c261880513ba 0x6a41d68beb097e 0x18d43fc81530ffe 0xf3c350877b0b92) (w 0x32406880d5079a 0x15542a982fb05fa 0x16642028307061e 0x53626c814d0fee))) (q (q (w 0x5320a9c3cd02a5 0xf4a0a6c7f7193a 0x13662aa8553086a 0xcac13680f91259) (w 0x200c19a823b00be 0x162c2cd858d0f62 0x28843bd870109b2 0xbf406880d50fbe)) (q (w 0xc1c18782f705f6 0xfe420287fb0eba 0x60c49644d9829a 0x8ec1368133025e) (w 0x60c0974c5d866a 0x180c3404c9d8266 0x32863018580993f 0x4c2651c33510e5))))))) (q (q (q (q (q (q (w 0x30d2652c33501f2 0x12b45b481150142 0x329e15581a901a2 0x17d440386830c51) (w 0x179c3ef857706ce 0x9a440283350436 0x145c2d884cb04de 0x17c16581a90152)) (q (w 0xbdc4fc86a69953 0x9bc19a87df17be 0x5f428a49f98ff2 0x32a42d889f89957) (w 0xec416583ad0556 0x9a24fcc05f0352 0x32b62d88ca98436 0x329c3bd895d13f1))) (q (q (w 0x1fe40d483ad0762 0x7e40f9814d080a 0x1f240fe87b10402 0x9824aec58d09b2) (w 0x1a24134897d1172 0xec416584750b62 0x33435086a7034a 0xd8c18488070192)) (q (w 0x1fe417b836506ce 0x27e602f87fb0eba 0x8cc45c8bed0265 0xcd43fd875d046e) (w 0x2bcc45c8ca497db 0xcd45f6826505aa 0x1d741ac89f90fbe 0x1d7602f84b10ff6)))) (q (q (q (w 0x432497c92f0755 0x2740258c3502f2 0x151434e86d30d5e 0xc241d882fd15b2) (w 0x1d743bd80d10342 0x16344ae87ff125e 0x5341fc84050ff2 0x1ec410081f903e6)) (q (w 0x12e26c87c903fa 0x9a407180390219 0xbdc3ef823b065e 0x3440a685a903e6) (w 0xeb41d882cb06b2 0x1ec402588030342 0x34418484d903fa 0x43619a8930813b))) (q (q (w 0x12d43ae88c114e9 0x17c08687df0f92 0x5342d4809d0ef6 0x7f43d8804b1006) (w 0x13640fc820103e6 0x28cc0c38c9e880b 0x9a404d823904c2 0xd8c16588070d4e)) (q (w 0xeb41d8835906ce 0x4343ef87f917be 0x1a8420287ff0352 0xbdc18480c9019a) (w 0x12d402f810d0fbe 0x200c2d4809d0ef6 0x7e410087b10096 0x53426c81f303fa))))) (q (q (q (q (w 0x2764b983068097 0x1c041e9414d8996 0x308c24642619442 0x180448f4405879a) (w 0x154c2e4865c89b3 0x1abe33081fd0b36 0x1d7626184ed0a21 0x12c3fa86910d5d)) (q (w 0x155406481528d5f 0x19843ff8307061e 0x166c3578805029a 0xc3a0a9c7b103fa) (w 0x3443d886af83fa 0x24ca0a9c1530ef6 0x24be02587f50d26 0x194c26284cd185d))) (q (q (w 0xbec4b986a11263 0xc1c06680d50c6a 0x2b644984933861e 0x3132498c63512e6) (w 0x172c4ee895d898a 0x3343508acf0b9a 0x7e410089310612 0x1fe449788051266)) (q (w 0x24c60688a28925f 0x33436e49f98996 0x29d651481f90402 0x25cc31f85cb060e) (w 0x9243fc86590caa 0x54c49787ff0996 0x1f24348888282a7 0x12c3fa8153100a)))) (q (q (q (w 0x54e07c832c8097 0xbb416d8a470132 0x5f41bd42ed866e 0x220e348865e865b) (w 0x992497c5391749 0x13b42894af38436 0xfcc50c44c38986 0x18f42e58652974b)) (q (w 0xbf4065830a97db 0x17b44b64c2f83fa 0xafc16181f092db 0x11c25581148587) (w 0x26ae0c089aa989b 0x19b264fc3670ce1 0xfac27885750c66 0x32be016800e994f))) (q (q (w 0x16123cfc79f084d 0x32c610782070e66 0x9aa659c63b141d 0x19c2058c2670162) (w 0x7c0984cb589d2 0x1940984cb7825a 0x32ee11f832a9973 0x32f6069803d0229)) (q (w 0x32fe06d84b50919 0x31320c4c18901f5 0xa9c4454c4d835e 0x6c41d4834503c6) (w 0x330e02f826e9983 0x331622e845b0cf1 0x1adc663c4f50ce1 0x13a45254cc996da)))))) (q (q (q (q (q (w 0xe3c303867a9997 0x333e1c083c2999b 0x3346018803504d9 0x9ba669c71b08cd) (w 0x335e02b8cd5841e 0x33661b485f90cdd 0x336e02b83df0825 0x13c66ec20b04dd)) (q (w 0x841364cdf85c6 0x17242ae4ce184ce 0x8dc1ce832699c7 0xcc01a832a99cb) (w 0x301e0f98c0699cf 0x3212674c3eb0f09 0x33ae1e583c3071e 0x19b2676c3970cf5))) (q (q (w 0x63c1934cef8c76 0x13c42494cf18656 0xf3c1e8888099e7 0x33de232840a99eb) (w 0x27b267ccbed1895 0x14524f6c58f0a6e 0x6c428b4cfb88ca 0x13c43c24cfd88ca)) (q (w 0x163e2c78b1899ff 0x321258cc2350b01 0x34061e183c505b6 0x340e11b8393064d) (w 0x9aa682c381064d 0x243a683c0b100c6 0xfca684c08d00c6 0x8413343f3806e)))) (q (q (q (w 0x243c11b82db1a12 0x342e27887ba9a13 0x198a686c5a30b09 0x2fcc5234d0f897e) (w 0x13b45e84bf39a02 0x8ec6864bd189e2 0x112c0ac813e9a03 0xa3c14a83510176)) (q (w 0x3436037802d0042 0x1552688c841084d 0x19621e8c3d10402 0xd6c5cb4d138b92) (w 0xc1c06a8b9a972f 0x10e40a84b9b8612 0x34561ad83ac8873 0x345e07684a117d1))) (q (q (w 0x19268cc5dd0cb9 0x327407e40af815e 0x347613c834e9a37 0x3186020803b18c1) (w 0x1d4268fc1ef0489 0x2a82690c16700ea 0xdc1fa4aa18412 0xfde01b83f687eb)) (q (w 0x2b123a3c0370e8d 0x1fec2134ac58886 0x34963e884269a47 0x23a25b8c5e716e1) (w 0x177c64548e996b6 0x254e045895296b7 0xf62443c5e7110d 0x1a2c66643d98bc2))))) (q (q (q (q (w 0x33362d78cd69917 0x2a8266bc5af19b5 0x1a1c1434aa18bb6 0x336e17c8bce850f) (w 0x3422643c5e9190d 0x168c6584d098662 0x245e67389169963 0x2fca693c83f11b9)) (q (w 0x114c5e84bf38662 0x2c5e2298b1697a3 0x2ae25b4c4ad16d1 0x114c61f4a6d94da) (w 0x30562298c149573 0x186258fc453163d 0x169c62e46198d2a 0x2fae5ab8bea987f))) (q (q (w 0x4a2569c45315a5 0x171a62ec33700b2 0x34a614085d70bfe 0x34ae2f485d716ed) (w 0x226a516c2051459 0x1b640da4d2d92fe 0x1b661998328836b 0x34be2f085d316ed)) (q (w 0x34c60fd81f50d41 0xc9c0f882bf0745 0x30dc67c4d3399e2 0x237261bc30f060e) (w 0x261c32a85cd0982 0x196269ac63b17da 0x34e62e68d37898e 0x34ee35d86cd01ed)))) (q (q (q (w 0x2c8a69ec1fd0db9 0x2c8a69fc5e50baa 0x350e2f48d418bae 0xa626a2c5c5069d) (w 0x36c19e4d4784f2 0x352e27187f09a93 0x29026a6c5d30ab9 0x11f26a7c34f050a)) (q (w 0x354631686290b62 0x1fca6a9c92b0fbd 0xa0c1a74d55946e 0x355e25f8a368507) (w 0x354a6accd4b0fe6 0x1d6c3f38d591502 0x24fa6a9cd4b097e 0x35661e583c505e6))) (q (q (w 0x354c6428c8b1aa9 0x352c25f875b0fce 0xa0e1c182829a97 0x44a6a9c0870e91) (w 0x356e0d68d558082 0x357633882b50cd9 0x26426afc0750545 0x1a2c6758d590376)) (q (w 0x358e300867e9ac3 0x353c5914d658d16 0x359e06488909a9f 0x7cc5534d698fbe) (w 0xd2c183865304e2 0x1fc417c8be105d2 0x4d43e387df1106 0x2a9e6a58d6902c2))))))))) (q (q (q (q (q (q (q (q (w 0x1c40b18d4310ed 0x352c3ad87e7123a 0x2f8655387c705d2 0x37c19e8a2f1481) (w 0x353a6b4c16701b6 0xf046b4807b00ea 0x1f1c1748aa717c2 0x350c14f4aa79a96)) (q (w 0x1f1c13c835302ae 0x1f9c64281bb1322 0x284a5f0caa70eb6 0x10fc3144a399472) (w 0x16b43f64d438c5e 0x1a843d781f904ce 0xd2c09b86d31a62 0x7cc17c8271057a))) (q (q (w 0x353c14d87c69a9f 0xc1c4c381f30b92 0x34c06584c1167a 0x1de417c8309146e) (w 0x35843f98d4f8c8e 0x6ec4c881cf0fd6 0x71c3ad87e7190a 0x1a443f88143154e)) (q (w 0x1d6c0dd89910786 0x2f843ef8aa70fce 0xa6c1608d509ac3 0x321419e8c871a82) (w 0x1d6c0dd89910396 0xef40e781c70fce 0x21ea6a0caa71ac2 0x35043e34d518b92)))) (q (q (q (w 0x7cc44487de9a83 0x1fc25f0cd4117c2 0x352c0a18d4f1106 0x71c0dd8991190a) (w 0x1f7c1da81cf0fd6 0x2f8449f87f3123a 0x1f9c55381cb0eb6 0x2f861c18352954f)) (q (w 0x8ba6a0c387069d 0xc2a6a5c69d0dc6 0x35456c4a9d953a 0xc1c1678b311a9f) (w 0x35861d883ad061e 0x1fa6b4c3710631 0x35ae0b081650156 0x226c2bd866b0925))) (q (q (w 0x165c11283eb0946 0x27f602289fc9adb 0x35be32e84450cbd 0x109a6b8c0d1061d) (w 0x17a44844d738bde 0xa5c2e34909853e 0x25c41d282c3058e 0x24744b183550316)) (q (w 0x3403d8071084e 0x9f4484429784fa 0x176c6b94297852e 0xe9613e83548587) (w 0xb626b9c63b12a9 0x3414b83a50316 0x8242f789c8852f 0xa5e14b8a98874b))))) (q (q (q (q (w 0x272610482c30541 0x28b26bac4e10895 0x13840b34a2d846a 0x35e619f8b269aef) (w 0x1ab24c5c98b1831 0x45c1934d7b9442 0x2a6208bc23f1826 0x7f442a4c1386b2)) (q (w 0xb642f4829e9afb 0x33c468180989aff 0x35466a887fa9b03 0x20f26b4c2ff1ad1) (w 0x132c3cf4d519aa2 0x10840ea81c71062 0x3b44164d83884a 0x261c66288409b0b))) (q (q (w 0x161c6c4c61b1b0f 0x172404b82490486 0x354413e8839107a 0x109421085430be6) (w 0x363622c8a189b17 0x36346c7c9871081 0x129c4164d8d8b4e 0x362c6c687b89b23)) (q (w 0x362e41e88390b92 0x178c2cf8bd50b0d 0x17244c34d8d884a 0x116c55d88411b27) (w 0x20d441e8d8b08ba 0x362e41c8d8d1aa2 0x363618180e50639 0x29f622d845d14f9)))) (q (q (q (w 0x36562bc83eb1059 0x362641e85c91b11 0x9a424681270f05 0x1c9406480cb04ce) (w 0x18fc55d830919ea 0xf3442084bf0c6a 0x19643298bed03f2 0x11744dc8551130e)) (q (w 0xf4c3dc844d08b6 0x18fc4ee8703165e 0x194c5f682010866 0x16344dc85510cb2) (w 0x35442b385c9089a 0x20d429b883d052a 0x362c6c482930bc6 0xa4e2658658824f))) (q (q (w 0x1f426a8c3590755 0x3b45f74127824e 0x161e2d385869b17 0x49e2128887024d) (w 0x1a026cbc6831989 0xd646b94d9986b2 0x1fec1b083aa9b37 0x367605e831c8ff7)) (q (w 0x80455d86a90fce 0xc24691871903f2 0x190431f84c7060e 0x194c32c8bed0c6a) (w 0x108422e86891062 0x363c226842508b6 0x20d42f38d2b0b92 0x363e10d87d10bc6)))))) (q (q (q (q (q (w 0x361a6cfc38d0cfd 0x179c69585c91b1e 0x2aec4204d878fa2 0x1174320863b1a46) (w 0x2aee212845b0842 0x29f26c7c5c90ca6 0x29345644a7d8d16 0x7e444286a1017a)) (q (w 0x196421989dd003a 0x18fc31e8d230aa2 0x10844c686530c82 0x14dc2e4844d084a) (w 0x20d42c388390b1a 0x1ee46c787e70bc6 0x179c69581271b0e 0xf7403045878fa2))) (q (q (w 0x962486c40f121a 0xbe431c4a4d83fa 0x34aa6c7c6471b0f 0x36863e885e71b26) (w 0x348c3f38a43069d 0x194c31a86411576 0x20e26d1c4250842 0x36844208da31432)) (q (w 0x11643e885e71a56 0x49e2c381270b92 0x16222c3c2e90fa1 0x36240934a198436) (w 0x144a093c425110e 0x310e27889551886 0xd646218d830781 0x20f4416863b12aa)))) (q (q (q (w 0x188c34586911082 0x360e57288310666 0x11742c3c5870c59 0x161a6c4c457024e) (w 0x49c22b845d1b06 0x368634a8d889b07 0x1a542c34d839b06 0x199634886649b47)) (q (w 0x116c22e868b1b3d 0x22445b489ac9b3f 0x26b25b4c44d162a 0x17dc38b4da5889a) (w 0x119c2d2871d1072 0x13042638047103a 0x3ac28985150226 0x13c42268da50336))) (q (q (w 0x2a4698825c8e3b 0x6b41bd85150df2 0x162c38e80810082 0x34c4625471d89e2) (w 0xbe44c383070b6e 0x35745b480cb0e3a 0x20f455d8d7319de 0x21042788d890d22)) (q (w 0x3684418882d1b3e 0xc446c187831b22 0x20b238ec80d089a 0x33125b4c3711642) (w 0x1f9c5b488410d16 0x331618b849496d3 0x20b44aa8d8389e2 0x89441c85a515d2))))) (q (q (q (q (w 0x348c53e88410c76 0x141c212842116d2 0x2ba6406871d0fce 0x2f466486b901ad) (w 0x24cc18e803f008a 0xbdc4f88a4d03fa 0x20d440e863b089a 0x3fc2c5859f0b4a)) (q (w 0x20d429b8638949b 0x20e46b6881d0b56 0x25541bb82f7149a 0x203453e88410c76) (w 0x10845b48d23105a 0x203438e87e7084a 0x96400c8110949b 0xde46648c61178e))) (q (q (w 0xc7418f8d5b06ee 0x1e0c5758d85089a 0x210431d8ae9149a 0x10845b48d2314fa) (w 0x1f9c406858b084a 0x161a38ec5070e3a 0x117438e883d0d22 0x161e406812708ae)) (q (w 0x11742c38da31061 0x161e406812708ae 0x11341e88c2d19f1 0x293631d871d8a6e) (w 0x20f253ec20b1abd 0x1a444208831149a 0x2074316868b0d2a 0x16c417788351072)))) (q (q (q (w 0x161c3dc85ad0b4e 0x49c22b845d101a 0x89418f45878b16 0xa6c03a86fe949b) (w 0x173441a4ae98546 0xb3441c88dd18fa 0xeb41d5889b0362 0x2da65ef8459089a)) (q (w 0x3662664c1b10d7d 0x35426afc45b08ba 0x18b433f8d518596 0x115c22d845d0d12) (w 0x64c2984d85824e 0x116c16586230762 0x2ff441c462388ae 0x20d42d5859f103a))) (q (q (w 0x162c2dc85b70b96 0x2d2405288dc9b13 0x16dc15684370976 0x19bc4c38a37075a) (w 0x18ec1b388d90ce2 0x23662268d851082 0x367e6c28a371081 0x2da40f080bd0db9)) (q (w 0x642268ac71592 0x210418387e71b32 0x25cc31f863d1576 0x28a432c8655146e) (w 0x367c418845b08ba 0xf4456c830696d3 0x207467c81fd0cc2 0x11342cf85a5106a))))))) (q (q (q (q (q (q (w 0x20b26cfc58b1062 0x150c5c98da19b12 0x368e124844d0b66 0xc3c490801b15b1) (w 0x20d467c81fd060e 0x367c41c8da30b56 0x194c26384c1089a 0x367e2c3883116d2)) (q (w 0x20d441c871d1039 0x1ee42d685a70b62 0x1c762c588311b3e 0x7cc62082cb15d1) (w 0x2aec1838d230fce 0x1c7431a86410c7a 0x130426384cb0f3e 0x23c21284211062))) (q (q (w 0x49c3b2844d012a 0x18e238ec58716d2 0x7e444048398b72 0x1c545c980cd1577) (w 0x10dc226882d1b12 0x19b41b584fa9b3f 0x27742db8d890cde 0xc1c56c872f09f7)) (q (w 0x10dc31d844d1b3e 0x8ac6ca83d29b13 0x173c2fd8b8f0aaa 0x1d1459887010dce) (w 0x288400386c10e7e 0x18dc17d82fd15b2 0x3614420844d060e 0x1c0f98ae8800f)))) (q (q (q (w 0x357433683611a46 0x257425d879f144a 0x10942108d89083a 0x49c3b28095011e) (w 0x12fc31185070b16 0x261c21b863b11b2 0x13ea003cd851082 0x13ee397863b089a)) (q (w 0x13ec4ae8ae90f3d 0xc3c6918ad903e6 0x108400388910612 0x1d9404a808f084a) (w 0x12fc3118507024e 0x36144208987086e 0x45400a830e800f 0x7243c18d9101a6))) (q (q (w 0x6ac6a944fb8326 0x20741f58cbd0bf6 0x12cc25884930f06 0x20b427d852d1546) (w 0x28946ae866d06d6 0x10744ae84bb0f3e 0x109422b845b0842 0x13ee31d84bf089a)) (q (w 0x7ec41a85ad0f71 0x368438a46238402 0x13ec311830f01aa 0x21044c38437000e) (w 0x2da438e85071b0a 0x1e3e88587089a 0x13ee28984f11059 0xeac1d680bf1981))))) (q (q (q (q (w 0xd8432383470032 0xbe459e88891122 0x1e7c09388c68c47 0x109421085130352) (w 0x20c441684f115ca 0x1c040938d0e8e03 0x1c0641e8d971082 0x1c0238ec36716c5)) (q (w 0x21fa2c3c587000e 0x20f42c381270d1e 0xcd44e54007800e 0x23c21282f50512) (w 0x59a04bc7e7012e 0x1bfc14880d909c6 0xd3c3b28095011e 0xd641b3834f012e))) (q (q (w 0x64c0d4879f0756 0xb2c21284210762 0x2034347862b1062 0x189c34188410d22) (w 0x25622e8457024e 0x210433184bf09f5 0x1e0c0d78aeb0d06 0x1a3c4188691101a)) (q (w 0x117422b81270c4e 0xb2c3fd8007012a 0x1a443418841101a 0x115c22e862b0c4e) (w 0xeaa04ac007024e 0xba440680978596 0x25417486971abe 0x115c22e862b0c4e)))) (q (q (q (w 0xbd63e88007024e 0xec425f81930a59 0x108622b845b146e 0x20f4420880d0596) (w 0xbd434a86890966 0x49c00386270c56 0xbd604a845d08ae 0x19b424983eb0bf5)) (q (w 0x107425d882d103a 0x1d2c28384cf0962 0x6845a486bf0e56 0x2e844c38b8f086e) (w 0x11342108a370762 0x203417a87830596 0x1a24420863b0d2a 0x1ee404a883d0c4e))) (q (q (w 0x1174003862b05ca 0x2072210c12708ae 0x108424d84af121a 0x18ac22c808f05ca) (w 0x49c22b845d000e 0x23e3e882f50f06 0x203434b8d991185 0xb2c22d845d05d2)) (q (w 0x23c3e888310f06 0x49c00386270c56 0xbd404a845d08ae 0x23e29d81e8800f) (w 0xc3a04ac2ff0631 0x7f454e41279a9e 0xbd6330855283d3 0x108619981c70781)))))) (q (q (q (q (q (w 0x222a212c1a70a29 0x27c205444d83c2 0x116600280d688af 0x1aa222dc06304c9) (w 0xc9a22ec0cb01a6 0x1a40a844fb8662 0x161e1ad83aa80d3 0x198a37fc3610759)) (q (w 0x137c3cf47018bce 0x13845bb476589c6 0x1ee63b287838f52 0x1f46289842d0a29) (w 0x1e523f3c0df157d 0x277a3fdc7f109c6 0x2dc4697480d8bc6 0x2cc05c826c903b))) (q (q (w 0x8c00f848c905b 0x26ea011c20b04d2 0xa043c948319962 0x109a41ac4e30eca) (w 0x109a41ec0071516 0xf8c2464427800e 0x59a43fc0df1083 0x1ec14c84470056)) (q (w 0x19742ee8d10888f 0x1c43a488b9ade 0x266003809890eb 0x247243ec00710f9) (w 0x1c4b848c3800e 0x2436003893691b3 0x227244fc007113d 0x1c45c489d800e)))) (q (q (q (w 0x247600389909173 0x245a49bc00712b1 0x1c16c4917800e 0x25660038a9085b3) (w 0x2a0249dc0071275 0x1c4574971800e 0x24fe003893e915f 0x28fa4b1c00712c5)) (q (w 0x1c48c4991800e 0x28860038a469233 0xb5a51fc00715dd 0x1c4f542d7800e) (w 0x1866003861893d7 0x267a496c0071259 0x1c642499f800e 0x2a060038c3e948f))) (q (q (w 0x30424c7c007131d 0x1c5f94a91800e 0xbb600382ec953b 0xa5a4d5c0071355) (w 0x1c4e44297800e 0x2a8e0038d589393 0x2422572c00719d5 0x1c1614909800e)) (q (w 0x242e003890a8587 0x3602574c0071afd 0x2fac1d64007800e 0x2bbe1f0842695d7) (w 0x12ec27f4b69891a 0x298c3d64bf38a2e 0x17742f88b449823 0x137c2134c3f8f5a))))) (q (q (q (q (w 0x90e0f58242990b 0x30d2660c18906a1 0x5e40894ceb8556 0x221a6a7c3ad1a1f) (w 0x356632e88878baa 0x262536c87514d9 0x1a0c4d24d5f8c0e 0x2dd62ea8b749aff)) (q (w 0x2c9a6c0c1f30ac5 0x1a2c4c94b27847e 0x21fe270887e9327 0x15926c2c3dd001d) (w 0x236a2b2c3e10bde 0x3443c94d898d0e 0x137c2f5865a9b23 0x365e5de87d89b2b))) (q (q (w 0x208a6ccc4670a21 0xc1a6cfc59d0b36 0x137c6884da19596 0x36960f988889b47) (w 0x15826d3c5a71941 0x8dc04c4da995de 0x36b62dd834a9b57 0x10026d7c397065d)) (q (w 0xe42034db18866 0x36d62fa8cec9b67 0x16226dbc5f10511 0x169c2c24db98c12) (w 0x169c30185829b77 0x16243a385809b7b 0x36fe67388d88e8f 0x2ea26e0ca2311b1)))) (q (q (q (w 0x7140994ba98b6e 0x371602d80989b87 0x4ca6e1c05b1b85 0x1b40174dc7809a) (w 0x8cc49a406d841e 0x339c4c8893a926b 0x372e11f85849b93 0x18a26e6c5ed0ac5)) (q (w 0x228a6e7c6270172 0x138c62b48a3838a 0x37462fa874698af 0xcaa6e4c3351b91) (w 0x24b44394dd3866a 0x375e05f86c09bab 0x2626ecc3e511d9 0x3645bf4ddb838a))) (q (q (w 0x377e1ac83ac9bbb 0x4ca639c5a718e5 0x6fc04c405b80b6 0x8442b14de183a2) (w 0x8ec1764de387ca 0x379623c8a5885db 0x4aa6f3c45f0801 0x3640268de9838a)) (q (w 0x37b6059862a9bd7 0x37a26f7c4bf0a25 0x260c0244df181b2 0x8ec6d34df3880e) (w 0x37de4d88dc89beb 0x37e6010802d0825 0x37ee1208393065d 0x26226fec2cb0531)))))))) (q (q (q (q (q (q (q (w 0x1c443364dff81b2 0x8ec6dd4e019aba 0x380e525832a9b77 0x381625a83f31b75) (w 0x381e27188870cc5 0x38262718c3f0cc5 0x2dc46cf8a6305e9 0x198c2e485e70bbe)) (q (w 0x2cac3e442f589c6 0x16dc7004e0b8fa6 0x383e26084c71c1b 0x28dc4c384f11776) (w 0x1f6c3e98e118c76 0x26246cd832e9c27 0xcc00480350ede 0x36c14b8a2311b2))) (q (q (w 0x159c23f8e131b37 0x34840928dbe9c27 0x1f7406d82971446 0x4967038e1308fe) (w 0x20126dfce0f130d 0x1bfa707c8491656 0x33ba622c361188a 0x131c6228a5f1c1a)) (q (w 0x18ec51b89870982 0x277c42c4e139c1e 0x194c0f981fd0b92 0x217c40386411112) (w 0x4942b38e130f8a 0x12fc38041259c0e 0x186c308857e9c27 0xfcc23f865f0cc6)))) (q (q (q (w 0x1e8459587969c2b 0x49e09383069c2f 0x130426385b70e21 0x261c3d08bbb1c33) (w 0x386e3d4863b146e 0x7f442b881d13bd 0x6a441d8d6103e6 0x159c5d08e1b1966)) (q (w 0x1f0c65987909c37 0x26ba70dce1b1c3b 0x5f467e82cd1422 0x229426589e1075a) (w 0x20a43d5885f0352 0x126c70d883f0f8a 0x49618881251c2a 0x2c7270ac0091311))) (q (q (w 0x3141844b1d88a2 0x2f72062cc1901e6 0x12d40924e1b86d6 0xf342b1884c824b) (w 0x97420581f303fa 0x6d41678045014e 0x18ec4c38b490b92 0x167441782f510a2)) (q (w 0x50c4298ba11042 0x7cc0fe8a309c3f 0x4403a8ad9060e 0x1f5459882971582) (w 0xec41d682cb059e 0x1ef441780ff1c3e 0x2940da4a3190a6 0xd8437f816b0756))))) (q (q (q (q (w 0x28c43ff82f90c8e 0x2e8441780ff0286 0x3262518c8530f7a 0x34c40934c9985fa) (w 0x6540d286a69c3f 0x388e1678b309c43 0x389671083b1075a 0x389e3d18c991c3e)) (q (w 0x1ef425a8ba11462 0x126c0928853105e 0x31e09c80c6824b 0x138c09ccb750cc5) (w 0x11450c825a9463 0x10742fd4a19814a 0x38a6395874b09a2 0xc1c24a80bd1a61))) (q (q (w 0x6cc31a86db0612 0x158a041c0831aba 0xf346778813103a 0x102c2fa81f303fa) (w 0x1142328a1904ba 0x20c53841b3814a 0x20c0b684948107 0x1674278880b0366)) (q (w 0x18ec17a88168107 0x191426841b39032 0x1af435d8d5d0c76 0xbd606286c90d9a) (w 0xbd40bc81b312a9 0x1f4428a8465092a 0x202427880830a26 0x50c25a83f3101e)))) (q (q (q (w 0x126c405831101fe 0x49440888190f66 0x12543648c188107 0x326431a83091736) (w 0x1af60d38cfa8367 0x387c0d98d5d0d4d 0x5e424a46db9932 0x27743218955103b)) (q (w 0x1b6c0cb84c30fa2 0x203c40484f10d7a 0x1e6464c8e1f096a 0x20643d988110106) (w 0xc4407f81251016 0x646eb40838936 0x286605e86c0824b 0xeb25cdc04b1001))) (q (q (w 0x381404149d993b2 0x375e11d8e028107 0x2122701c80f09e2 0x6a43c94e0589e2) (w 0x377c1944e2b875a 0x1d1e16387469c5b 0xcbc1a782bd0489 0x38be0fe8d60848b)) (q (w 0x7be19781ef069d 0x37122afc5df0abd 0xb3c5964dc58062 0x38c61d787d10a2a) (w 0x38c416683eb0e21 0x38c622883af0fa2 0x1c02719c5d5084d 0x1af436d4e3589c6)))))) (q (q (q (q (q (w 0xeb470f8e229c6f 0x1e840d48c9913c2 0xfac3cd4e239056 0x6a471dc7a71c73) (w 0x19cc32186451c62 0x38f6278895519e6 0x13c43d38c770f35 0xb3c36d4e3f8936)) (q (w 0x38fc0d489e116ae 0x13c471e836b01fe 0x1f4438c4e3f8936 0x12d471f8e229c83) (w 0x38fe70380830622 0x21a43e885f71739 0x1af46538e1b075a 0x13c425a88b70f6a))) (q (q (w 0x1edc3c887bb0352 0x126c7038e3f0f82 0x7bc1224b9d8106 0x91671a87dc83df) (w 0x5e46324e3f973a 0x1a9c425882909e6 0xeb416782cd096a 0x6a464c8e1f0762)) (q (w 0x1f1442e8e3f0f56 0x20c24d8b9d107e 0xd8405283aa973b 0x1bfc5a8816b036a) (w 0x1f5271fc64705f2 0x2e847124e439c6a 0x1e8c712cc991c3e 0x391641787bd1c86)))) (q (q (q (w 0x198a5cecb9d10a6 0x6e40ae4e478bbe 0x12d463b88089c93 0x392e40a880f09e2) (w 0x2064726c49b0106 0x31da5cecb9d1022 0x1f4c3e68e4f89e2 0x393c4134e518fb2)) (q (w 0x31e412e4e539092 0x23740fe82cf1cab 0x395e67785f71726 0x130472b8d9b14bd) (w 0x386c25f84c7188a 0x394c4c38a371742 0x2e8470c8cee9cb3 0x216c2788987146e))) (q (q (w 0x12d47288e59108e 0x206a70cc49b0106 0x20dc4158e51994e 0x12d445b8e1908aa) (w 0x15ea70cc083173a 0xb3411183ab056a 0x13cc06286cd0d76 0xfac249849713fa)) (q (w 0x212c2ca84b51052 0x3fc70c883f10ba 0x386624d80830622 0x396e62586cb0189) (w 0x2eec1f585f70932 0x12d43dd87b509e2 0x1edc3e18e1b0c76 0x3fc70c87c50f82))))) (q (q (q (q (w 0x2e74041849b0622 0x1ea471b88269c33 0x395c3d34e3789e2 0x28dc4c384c70982) (w 0x2e8470d8e371966 0x394441b4e3789e2 0x3fc7118e3708aa 0x387424d84b5116e)) (q (w 0x326470f8aea9c3b 0x6a42658aeb93c2 0x1f1442f87ab1c6f 0xc4470c849b1c3a) (w 0x6d270ccb9d0106 0x38761d583ad059e 0x1ffc3ea80db1b81 0x20bc07f81431c7e))) (q (q (w 0x28dc25f87bd0ed2 0x18ec66c8e2710a6 0x213c41787bd10a2 0x2e740418e1910a6) (w 0x2d240538a70973b 0x38666ae85130a22 0x2e7440c8e4b1021 0x347a5cec0830936)) (q (w 0xd3c19382bd857a 0x178c16c82a29a3f 0x392e28583ac9c4f 0x86c2bc4e51944a) (w 0x200c3238b409cbb 0x2a3c6d583249683 0x376e0dc8dda9b57 0x397e02c81c50251)))) (q (q (q (w 0x26430f861b19a1 0x252c46d89570cc6 0xfac203461f89c6 0xc4029891499a3) (w 0x393c3fe4915866a 0x4a40c986ff0fee 0x187c19a80db122a 0xcd424d80db1cbe)) (q (w 0x393c4c44915973a 0x2641ca891b0e9a 0x252c018805300b2 0x23040944e61866a) (w 0x1252730c3351cc2 0x25ac7304e63818a 0x17dc38c4e61866a 0x302c35f84c30cda))) (q (q (w 0x39963e88b570f42 0x2622733c97f0611 0xd6448d874d18ee 0x398406480dd1cce) (w 0x329a733c49b066a 0x1ff4559846518d2 0x2d5c28a87d10fee 0x6a4261836106d2)) (q (w 0x399c70b8b631c36 0x2e74041849b122a 0x36c72f861e922b 0x6a4716461f866a) (w 0x24545a0861f0f4e 0x24565ce83350106 0x2e7430f862314bd 0x27da559c91508a6))))))) (q (q (q (q (q (q (w 0x2c7c06a85170992 0x15dc31b853d0612 0xda433583250436 0x6a464c83ad06b2) (w 0x211c40f87a10b26 0x13b422983350936 0x20c48a8ab309e2 0x25dc46e4915973a)) (q (w 0x25de1b480a91816 0x325a48ac4b51229 0x31943fe4ab38c8e 0x19c41b08b1f8fee) (w 0x188a559cb411566 0x31a65598a5f08a6 0x386c1d683691cc9 0x207c3d081a90d7a))) (q (q (w 0x211a716c495192f 0x2a4a716ce2d092a 0x8cc2bb89890a7e 0x49c0f982650436) (w 0x25644b287d29527 0x19ac5498b310136 0x278416583ad06b2 0x1e842c981a91932)) (q (w 0x114c2788847103e 0x126c6348e071c5a 0x38c07c811f096a 0x2e7419a8083122a) (w 0x256619a8328922b 0xe5404c8a250edd 0x397c4a5895906b2 0x1aaa732c33501b6)))) (q (q (q (w 0x10dc2608b470bee 0x28dc31d8cef018a 0x2d047078e1b130e 0x312c41346ab9566) (w 0x2d1c24985f707d6 0x32418486351776 0x325c06286cb1cc2 0x2ace18880ff1c36)) (q (w 0x2acc42d8cb30f4d 0x3fc3558e651c5a 0xd644ac46ab8622 0x212451b850b075a) (w 0x20c24d86ab09e2 0x33ea355c915173a 0x13042fb88dd0362 0x33bc66c8e1b098e))) (q (q (w 0x212440f863b146e 0x33ba559c4951056 0x2d0631d8a371b7e 0x21e2559cab310b6) (w 0x24ea67dc4f508a6 0x33641ac8cfb0136 0x28dc28583b1075a 0x13c442488470c76)) (q (w 0x1aac07180331566 0x20c24d8915096a 0x262355cb9d0492 0x397c4a58959072a) (w 0x26248ac33501b6 0x36472f81290372 0x177c315495980a6 0x264451821708f2))))) (q (q (q (q (w 0x16c44ac8957125a 0x1fd42fa88171296 0xcd45908673144a 0x393210bc05f0ebe) (w 0x78c09246ab8d56 0x22241a38891068a 0x496323836105f2 0x3fc0a189150ffe)) (q (w 0x1b8c11548a38ed2 0x33642bc89578d3a 0x35431a863705f6 0x2ace64c830f060e) (w 0xc9267dc3951235 0x30761ac866b183a 0x15e42a281e115f1 0x101c215801d13ee))) (q (q (w 0x69409480390812 0x30741d683ab0326 0x124c27b84f91566 0xfac45187a31932) (w 0x92418888210b26 0x210c24d882f066a 0x301c1d54dbf896a 0x2b0460e8ab30466)) (q (w 0x36c06e84930f46 0xc44410859307d6 0x210c24d83350492 0x262091cdbf0246) (w 0x8cc48d83951456 0x28ae19a894b0ed2 0x48a603c0d91581 0x2082091c84f096a)))) (q (q (q (w 0x12d4421849b17de 0x213c5ce812301c6 0x48e35588110106 0x36aa355c23704c9) (w 0x4a40c981b91bbe 0x2dfa6dfc3351cbe 0x11e449d4b7f8416 0x9b413783231bf2)) (q (w 0x3e402f8335125a 0x393617180989bf3 0x3986102826505aa 0x1b04732c1e10af1) (w 0x2f424b4e6793ee 0x10ac00e8e671cd3 0x101c20488891122 0x36fc48a8039100e))) (q (q (w 0x1dc441f80ff0286 0x13cc4c5491587d6 0xc24249849701aa 0x86c2bc86370a7e) (w 0x32641d68359064a 0x3fc48a87ab0352 0x289c2c983350622 0xfac50d491587d6)) (q (w 0x217425a88291317 0x377c48d4dbf8936 0x3743d587510352 0x20a46df891501b6) (w 0x217419a849b096a 0x214c0418b9d1096 0x17f2041c1231032 0x117c28b41238e86)))))) (q (q (q (q (q (w 0x2646e28de8973b 0xeb26dfc3950726 0x1a9a286c6710a1a 0x130472b4de9859e) (w 0x28dc32984f1086e 0x1f6c3e787d30c76 0x395e70d8ba10b2a 0x36fe3b78dbf1ca5)) (q (w 0xd646df8e51146d 0x50c3c18d9a9b7f 0x39446ab8d9a9ca3 0x395c6df8e519516) (w 0xf7465f4dbf8106 0xa5c51b8989097e 0x127c43287d31092 0xec2729ce071b7e))) (q (q (w 0x6a41b586db059e 0x38ac3e784f1093e 0x4aa735c7d30f26 0x190c3228e310326) (w 0x255467986731b8a 0x159c1ac83951c7a 0x388c0f78e3d89e2 0x39b64b285670106)) (q (w 0x7cc0fe89071089 0x1e8441581a91ac2 0x39ac736849f10ca 0x394e729831101fe) (w 0x28941d681a90f51 0x7ec2a38e1e9cdb 0x32cc41d8d611662 0x6a41d683b1059e)))) (q (q (q (w 0x39be2e284268a8f 0x1f4a728ce511cad 0x212451b84bf1b36 0x381c728849f1ce3) (w 0x39ce3e889dc9ca3 0x39d607188cd1c45 0x1bc73bc3dd005d 0x3584007809903e6)) (q (w 0x20ac54c89650352 0x127c43287d30f42 0xc8472880331cea 0x47672980f9023a) (w 0x27841678d311661 0xc2431a82fd168e 0x35860d483ad061e 0x3744aa8c130ea9))) (q (q (w 0x18d47358d610f42 0x32418880ff0612 0x47608e8d6181b6 0x198c2ea84411689) (w 0x1452220cc5709c6 0x6c41d88e518152 0x33bc70d85f711ba 0x28dc26384c119b2)) (q (w 0x394e31d84f1093e 0x110473ac7c30f76 0x39e608e87b70106 0x14543e8886912ed) (w 0x127c1d88e1b075a 0x1eec4bbc1a909e2 0x1edc73c8e7b8f22 0x1c04705411d823a))))) (q (q (q (q (w 0x25dc3fe4e0b89c6 0x385c0d486ff0ff2 0x39f608e8e799c16 0x2d1c6228e530ff9) (w 0x39fe707863b146e 0x39fa73ac7b71ce9 0x98208ec11d1cfa 0x16ac4774e7d886a)) (q (w 0x393e24e8e4e9d03 0x391c2e48b2f1025 0x3a02741c4e30cc6 0x13245d64e858bda) (w 0x19140d9849513ba 0x6ce24f84f10c86 0x17dc0cb84c31ce5 0x35744aa8bbb06f6))) (q (q (w 0x326470f86f90366 0x1e64739c49f09e2 0x3fc4078e839d06 0x4743d9880b0622) (w 0xfac2334e878682 0x2d240bc85150932 0x1c6c37d837b0102 0x131c260869b0d4a)) (q (w 0x2eec6ae8e190bee 0x203c278849f1ae6 0xd04405831101fe 0x205c65988170c76) (w 0x3a1e08e8e871d13 0x69c35484c31c81 0xc1c36d80d503ea 0x231c3cc88911932)))) (q (q (q (w 0x127c5dd85f70bce 0xc4407f880f09e2 0x2cf417c86471016 0x203a36dc7f50f96) (w 0xf6c05e8865119a 0x7ec24688130d82 0xc1c25f81f503fa 0x205c4488a111256)) (q (w 0x3a1c3fa82f90db6 0x4743d9808301fe 0xd04739880e8db7 0x1fd259ec80b0622) (w 0x36c3cc8b3d1122 0x4743d986db0192 0x38f4194411d81fe 0x39ac24a896501c6))) (q (q (w 0x388c278831101fe 0x1b6e08e80831c0e 0xf3442285c91911 0x315c2718e470cc6) (w 0x6a47178844967b 0x2cf43e987a11d0a 0x1b6c24f88651056 0x1e4236dc0830b2a)) (q (w 0x110473d4c8992ee 0x1b6e04186db0f6e 0x123414b8d851cb1 0x28dc01984bf1cae) (w 0x20c424882b1b7e 0x292c6df4d858b2a 0x23626c2cd8509e2 0x14341ac87d3151e)))))))))) (q (q (q (w 0x21944248dc30c76 0x14360418d85093e 0x151c3d4879d1ca5 0x1e82286c50d1c46) (w 0x127c547c8491966 0x1b6c2868e749b0b 0x16ac207450d823a 0x304c1d646db87b6)) (q (w 0x1e844c481a90fa6 0x35866b0850c9827 0x304c6b087b71911 0x143628680dd01b6) (w 0x14362868e7f1cf2 0x202c18880ff1d05 0x14343d9880f0682 0x1e62609c50d1d12))) (q (w 0x21a446e4c899966 0xd645b74d618fa2 0x203c278849f1642 0x143408e8c130fea) (w 0x143664c8e1e823b 0x1346f883211515 0x288c2728ac1084e 0x190c76911b2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,56524071293054690715107462),(17,574470677118281420653844545669),(37,102261359853597),(45,65289410679057909309145233),(48,756688309946753156),(49,900803498022609028),(50,900812294115631236),(51,900812294652502148),(52,584360897662074623858149924890),(54,567035781593571926162277466245),(65,9371954915070881226905),(67,1824000733125787664),(71,3726467505962992566307),(74,34088820334630),(75,11878801470),(76,95668115996806),(78,8389361700),(87,900812295256481924),(88,8560118005452542083217),(98,1252030385236410391),(99,5719862354968111621945484153880595),(103,3246811622151735681029),(125,10604445847),(126,12215107735),(134,70126220757662197494259848),(139,8523251546599267180693),(142,5152286694500315744567793277526113),(145,1765480330611736622),(146,571992890763608088),(147,26642513949),(156,139102986436672),(166,68725986590749),(169,7010591510957521100953),(181,549474892626935839),(196,10403119255),(217,65799361961935568796296272453424095256),(218,237708063293524588113074257936),(219,237708063957665923211175624720),(244,486445941138989076),(247,8486358060652213633174),(265,125355869667493),(267,18362255439623302562010452507695513609335581704254),(268,106115422937242),(280,70124191579785292424700040),(289,819750800968704165),(290,139654956556414),(291,1035927981531652258),(304,2804229396312455528452),(313,3910916932851065831428),(321,129205569806511),(323,77078356111406828315222185),(326,128655344099495),(329,68726725287965),(331,102815948365981),(350,126455314186407),(353,15906676909),(363,58337570675921678262050950),(364,97318390186118),(374,69822587350213336656715910),(378,172879062711244446958217745219573724143632),(400,2821349196507834143149272251051535320873074784),(406,96113107829002038864691246),(427,1148520721598988442),(438,14610172621787475927056),(466,125907840114851),(488,468429893161000965),(492,15369609417),(502,179226167279687),(503,179227241021511),(504,179227241136199),(505,1638599),(506,15436677319),(507,1884359),(514,120960775135268),(527,1824016129241759820),(528,7121298996998213705881),(530,3579091737048506408977),(531,1917132),(540,4021804581567745728538),(544,9335025371186059223080),(547,61963942288379895728021637),(550,193132550214457578549212741636),(551,53332488683599),(555,31435318297265438351171601),(556,10182760370069404033028),(557,4056937535863762914958918949142660),(558,224852409786389),(563,1513254010118275088),(564,1513262256791060496),(574,1008921229187940496),(609,4685909893919765954589),(620,1153061708111552695),(631,3579082731499056005151),(637,869299193969451174),(638,12913288357932669026334),(639,12913288357382577635358),(641,15034212510),(642,17047478430),(646,26642554909),(672,14499618279578013556770),(674,468430992672432175),(675,9297731023632966426653),(677,140203236311209),(687,139103590490276),(690,1044961021390069924),(695,4686022490508258426919),(707,35738087776304),(711,463926291855884326),(765,1648378493627318318),(766,1648386740300103726),(774,1144045712696983726),(780,77077323026163812831330438),(783,76471457997160513751163030),(785,572010484225024059),(811,4612172464368527310916),(816,6778806313),(818,139104060408001),(826,77077323026176458423263392),(844,3689528979070252105732),(845,1751958535203831884),(846,216056316706820),(847,27202085455049552476389380),(848,218255339962372),(849,212942311331950671283905249284),(850,1806001730732277836),(851,1783468336479453200),(852,224852409729028),(853,55617340003333672759754888),(855,6778331156),(856,3252489),(858,1751943139087859728),(859,1765453937969971216),(860,3219733),(861,1805986334616305680),(862,3579091737048036646929),(863,1842015131635269648),(864,1254504710997364850692),(865,3219821),(866,3252501),(867,3350805),(869,3252503),(871,3350807),(872,3219739),(875,3350811),(876,869299193969320086),(877,1031443075883933894),(878,20771398479256600583512382829347618820),(879,3219749),(880,3252517),(882,3252519),(884,3350823),(885,3219755),(886,4095384373588161347588),(890,3350833),(894,3350847),(895,69823350923296),(896,16980345005),(897,3252549),(900,3252551),(901,3285319),(903,9445746397715736297617),(904,4095654622005155168302),(905,262474119626695511910847709218),(906,32040076413534073967443996),(907,1769972933713313868),(908,1837526928123871308),(910,572010483352526877),(914,126456052408487),(921,13355991172),(923,401132468977764085492573405188),(924,3837386668332527419400),(926,15705145479),(931,1040436529028472998),(934,109962035494984),(935,92369849450536),(936,139648849444990),(938,89070911914012),(942,4685909893919766347805),(946,139103926198300),(961,1135035763789889564),(975,128656551936028),(988,128657692524572),(1000,436900846807654432),(1011,1134996177076527228),(1021,995395581528948764),(1030,127008962355364),(1038,423386749323436063),(1046,8560230603689764896913),(1048,8523427187535362990246),(1050,1139532214310363164),(1052,67077525037106),(1054,112162938249389),(1056,990910679035838597),(1072,123157516853302),(1073,15033630809),(1074,15034024025),(1075,13422567513),(1076,3579078226250094084125),(1077,436897548205482015),(1078,436896997308817433),(1079,54429986775078),(1080,4058752127206357917737),(1081,8523224525002375504008),(1082,1013405584475791494),(1083,71333670855769177309012108),(1084,2877912777171883245584),(1085,8389492795),(1086,631419546219453162339865665670),(1087,118761014403205),(1088,32039854985043495507607556),(1089,16980345025),(1090,450580),(1091,2072813),(1092,483364),(1093,1153061159563534462),(1094,77379960349964539169898641),(1095,9445746397716004733073),(1096,483348),(1097,53330676531225),(1098,6778404905),(1099,8560118005452541993105),(1100,127558718169252),(1101,463904850171019305),(1102,1013416030708703366),(1103,633902376256387104910263689350),(1104,125355198283876),(1105,4543712888355261469635239681458241),(1106,4612122919274195189789),(1107,18278994567686642974711633671136460816),(1108,8707655931444088512657),(1109,14832083052),(1110,4058752127205888016406),(1111,9408708775136170582150),(1112,193140408490553001469529890820),(1113,9445602264932320272537),(1114,129757943210021),(1115,126457260343401),(1116,1013405584475758726),(1117,8560118009301033877541),(1118,15905824890),(1119,13423018073),(1120,10805059646),(1121,869299743993495686),(1122,4058752127208773836841),(1123,16980476061),(1124,35737349365785),(1125,4685909894469522219040),(1126,572010484896292886),(1127,129757741818020),(1128,125907303153798),(1129,698125016612954162),(1130,129757741351045),(1131,129757741351061),(1132,6899906537417474179206),(1133,17181941917),(1134,32039854985043496313012240),(1135,14966554779),(1136,9445804950007913652393),(1137,1049448671051579432),(1138,76472860116369143835926688),(1139,8412440461270913384512),(1140,1157564200911634496),(1141,102265454100538),(1142,105563988983872),(1143,129757943210185),(1144,8560302678878136615048),(1145,127558718398628),(1146,1044961020786090153),(1147,125907571679401),(1148,11544051844),(1149,140754468774061),(1150,11879653440),(1151,1153049062788432048),(1152,68010047216041584393093256),(1153,17181941933),(1154,16980123821),(1155,15369576612),(1156,96768634470540),(1157,869292046204256390),(1158,842261651340263558),(1159,8560158545546373832840),(1160,869295345141883030),(1161,828762948092846230),(1162,23203379240870053945202643939246280387028109041729),(1163,828762947555868816),(1164,105015240040582),(1165,7010591510957722460310),(1166,106114751643782),(1167,1153061708312879287),(1168,56631627382820),(1169,3691282452),(1170,55617340003330373889319048),(1171,8560118005452407636032),(1172,70124486732194069525610628),(1173,8389361723),(1174,97318121750662),(1175,30529029805962833669799940),(1176,68725650989081),(1177,563005483993301021),(1178,70126146975197199200444552),(1179,17181941931),(1180,1031425481348817032),(1181,7010586999660439797894),(1182,8560118009301034098824),(1183,1148524020670529670),(1184,9445746396615218036889),(1185,105559626555456),(1186,91270472294443),(1187,1031445275444060308),(1188,7969714102104837243016),(1189,6899911046515867852950),(1190,140200283332778),(1191,140200283332781),(1192,1148520721666203798),(1193,12550676639),(1194,572024229395619902),(1195,16322195845417702990692356),(1196,455614528965879823710009999493),(1197,68010047053911997807755400),(1198,8389353501),(1199,9371810715761507786807),(1200,93469495549991),(1201,1148522920890466438),(1202,102816619552941),(1203,35736275525641),(1204,126454709911654),(1205,101167351906367),(1206,1148557008569901229),(1207,869299194036560032),(1208,9408708775135029731462),(1209,8389361715),(1210,792728653582663789),(1211,38387195238940658310324253),(1212,69822948237334),(1213,725165861937872960),(1214,9445881511201578803369),(1215,69825297104947),(1216,571991241496346666),(1217,3837319124235667931153),(1218,499958389490360388),(1219,8523849836),(1220,10872717398),(1221,680100174488068169),(1222,59380540940324),(1223,77380661335255885706281094),(1224,1148522920622030982),(1225,140203236270263),(1226,1044945627757355141),(1227,129208187396292),(1228,129208187412646),(1229,1351730),(1230,8302025743848535761049),(1231,8523265057397478129798),(1232,129208187412678),(1233,140754468741293),(1234,140754468774108),(1235,127558718136453),(1236,127008962584740),(1237,797232802361991302),(1238,193137991266184148706750873616),(1239,311984466277949306299178270736),(1240,9445602264932320223377),(1241,3800358072196287201288),(1242,10470252695),(1243,8389492835),(1244,563009334029361188),(1245,69823915520289693616095396),(1246,1143983578275848215),(1247,9335110950025413558412),(1248,554002134774620196),(1249,4612172464368527310884),(1250,12483518615),(1251,8707786537483153735837),(1252,1031419433833488524),(1253,855785096552456355),(1254,9445795929614049476777),(1255,455615133428830169469295992983),(1256,1062976521021759652),(1257,11073372180),(1258,3246955742287815188500),(1259,436889298781052953),(1260,828762947890716704),(1261,35738288889881),(1262,1783483732595425356),(1263,129757876101284),(1264,53330676416541),(1265,1040435979876753577),(1266,14966800539),(1267,495453140528439366),(1268,3579082729849251667993),(1269,869292046472691846),(1270,463926292795432998),(1271,391847256133091353),(1272,55529028526100),(1273,193135270555792614949463916548),(1274,450596),(1275,31133492715770148257153028),(1276,68725986533401),(1277,855785096552505513),(1278,31435650374687562276347921),(1279,1013420430231576724),(1280,139103792046281),(1281,139653010145369),(1282,139646433173529),(1283,3210026235240525479961),(1284,3691298838),(1285,1044961020786090148),(1286,9445800448059164459184),(1287,68727664812061),(1288,68725986779165),(1289,8265132246904217993364),(1290,995381289220677764),(1291,9445602264933327020201),(1292,1254504710997499092996),(1293,83019034189894),(1294,70125113957525223174881433),(1295,725132872495333456),(1296,869299743725060230),(1297,8117346601489669456017),(1298,69827377741886),(1299,436899197540294726),(1300,8389361684),(1301,4543757459637801234347542841573472),(1302,1040434329870999715),(1303,6899875012220888047756),(1304,139101107101760),(1305,837765198806908986),(1306,9445602264933326987424),(1307,8523849820),(1308,71335072974976156246933652),(1309,631421359829687645951894233222),(1310,62870636635070971071570060),(1311,58337570702943275355152518),(1312,100066430844982),(1313,860244157367992361),(1314,7121303500597303394344),(1315,869290396399935622),(1316,455617248937982695422675853320),(1317,83019436851287),(1318,463904850170945558),(1319,6778445865),(1320,9445602257235738886297),(1321,9445804951657180954797),(1322,9445881512850846253229),(1323,1153027620231053345),(1324,9445881510651823202480),(1325,9445881489759692783776),(1326,1153052360249286801),(1327,1144037463137443898),(1328,56629010030633),(1329,125355868626981),(1330,58337681378905767789461656),(1331,31435871780664538833403927),(1332,3247018808627597598759),(1333,311984466314865314643757482000),(1334,5192928275965058066074050271355014),(1335,1153061708111863998),(1336,193137990638882247014594314256),(1337,127006881472551),(1338,20771398479259925646250359645205209117),(1339,9408902454662783312048),(1340,65288857168646558186635400),(1341,77378373718300619548393624),(1342,8707655931444424056965),(1343,104466155290780),(1344,571993586896374400416123781254),(1345,1153052361323290800),(1346,1026913084218056728),(1347,69827377856604),(1348,140754603040958),(1349,129205368479917),(1350,65289410679062857581273236),(1351,1134992876527951958),(1352,633883637574137179581516587142),(1353,4426948400140043030438983222578528276292280338),(1354,12752183431),(1355,1058441031329284259),(1356,104466155413667),(1357,5719941592802364574673127533150226),(1358,9445602261084029558918),(1359,1076417492459208742),(1360,1058471818326024355),(1361,9445881489759491326086),(1362,990879889488044053),(1363,106115087179830),(1364,770185359429951538),(1365,391843407506751513),(1366,26642554900),(1367,140202632265839),(1368,423386749323370521),(1369,2576123542324356194949165794754589),(1370,495453140528439334),(1371,9408708773487305949344),(1372,32040113316027771239383056),(1373,262473817026211143487854886916),(1374,89070643478552),(1375,138549337817212),(1376,123156175028320),(1377,7527136376017900625984),(1378,108312365498509),(1379,4161200166),(1380,4161200150),(1381,1026913084486492188),(1382,55617303037778584380014728),(1383,1783494179163848733),(1384,62870636635070970534658181),(1385,21103969149531002270681780360933687300),(1386,67077390770226),(1387,140200283398314),(1388,26642636804),(1389,7416383839136856023180),(1390,109961364119641),(1391,123158725328985),(1392,636372513937346227216120504460),(1393,1144024266716463193),(1394,77380661164109754017226886),(1395,89070643478617),(1396,7563944286425543966854),(1397,29319845722916824132354077),(1398,7121298991500185829529),(1399,15705350341),(1400,842273747243442339),(1401,6789194545579271716903),(1402,9408902454662380519569),(1403,9408852908468805566609),(1404,554626153516774707917492453380),(1405,12215083159),(1406,1026943871617933408),(1407,32439284391977),(1408,3763523139640452431888),(1409,193137386508090400267556749316),(1410,864726316518416407),(1411,140754602672223),(1412,544741980111296145086623473714),(1413,33551602663459632055566352),(1414,33551454981403058934890512),(1415,481919248948936746),(1416,3837107435809445978117),(1417,3579064680812099280904),(1418,3579064689608527872017),(1419,38387305919409498479771664),(1420,1071984270166532259),(1421,463926291654434857),(1422,3763460089245669244944),(1423,60453153633449323260231702),(1424,572010484828979259),(1425,128656552149046),(1426,1008892082800304153),(1427,1040432681274597528),(1428,680091923922452488),(1429,572010484829003835),(1430,32039854998555396720361488),(1431,59380540940329),(1432,14610393306415957008400),(1433,70126220505434775140106327),(1434,128656552230976),(1435,104465886920727),(1436,122601452789782),(1437,1062976521022054601),(1438,76472527791214398943182889),(1439,831925026319285443900576366608),(1440,572025878998687838),(1441,139103590645933),(1442,128656552034344),(1443,8523825231),(1444,69827175915551),(1445,25993897523213369436422148),(1446,14462679751585358856222),(1447,141304223744064),(1448,35738087710761),(1449,141304223498319),(1450,35738087579673),(1451,53332220174368),(1452,141304223744096),(1453,139103724937412),(1454,468430990793293859),(1455,3837251552646923583513),(1456,468400752277372933),(1457,53330676531229),(1458,67074370527258),(1459,3246910701343672049684),(1460,1053968221651796116),(1461,486445941138989091),(1462,14462819353826146312208),(1464,16980484196),(1465,9445746397716005101728),(1466,139104127287360),(1467,138554170245244),(1468,32439284260889),(1469,71334740861516989100040349),(1470,35738288906265),(1471,59243748495760991687082117),(1472,3837377657284981891077),(1473,119686534126683053747322905),(1474,51987721358538431929761808),(1475,31433584114150981452881941),(1476,67073565040675),(1477,3579064697305511960584),(1478,1157550457016320096),(1479,35736879570961),(1480,3246847647099859902472),(1481,4021867644610805350476),(1482,1819489437118480400),(1483,463906499706937385),(1484,5638727773255976118991888419274760),(1485,125356808290333),(1486,941305654609117216),(1487,1071983718397567139),(1488,69823350825001),(1489,2109588495269298967992738181750792),(1490,1148545463832084614),(1491,140754603040990),(1492,4095668132804037279793),(1493,499956736397221924),(1494,436899747295649815),(1495,8117346603139205333137),(1496,8707732492637753811089),(1497,1153061708313116735),(1498,572010484828954679),(1499,67077659254834),(1500,166075907614470545595552214958998208872466),(1501,572024230268117079),(1502,1153027620231028896),(1503,3837386668332997222408),(1504,1153061708111503543),(1505,1148547112696766647),(1506,3800421132488084480041),(1507,216057726263300),(1508,215425142586392244015402713092),(1509,1058448727910678691),(1510,69826370846771),(1511,3355680793),(1512,38387305919409498479984711),(1513,69823350890518),(1514,128654404575399),(1515,55528692809733),(1516,8707854107422362206348),(1517,3173164278886158188548),(1518,53330676531231),(1519,53330676473887),(1520,869297544165146778),(1521,17181941989),(1522,16980418753),(1523,125905692565638),(1524,3579064683011458121748),(1525,119687235224578136406892576),(1526,8389484645),(1527,463919145969852438),(1528,463918595274367001),(1529,7099155351487940967603626408411166),(1530,53330676416537),(1531,4685909894469522219088),(1532,17181941853),(1533,140754603065568),(1534,4058752127208774099017),(1535,896268008799526934),(1536,436900846740365337),(1537,69826371108955),(1538,65289263105101471140708485),(1539,8264871014483444801632),(1540,5054876298941544603718),(1541,38387933023129164310626320),(1542,53330676359185),(1543,1787984582302801971),(1544,125355869667365),(1546,240189082819596848264777154576),(1547,2545803819954022293522),(1548,10256632915856673923093),(1549,584377824689746734099123536009),(1550,3732416498465689984161216064962623),(1551,4612122919274195165209),(1552,314468809833471633321965903888),(1553,1220644),(1554,1351829),(1555,1040457422769684681),(1556,1351700),(1557,65289410742128095838478472),(1558,218261246197764),(1559,55528088870931),(1560,855785096552390815),(1561,59380608049188),(1562,23575750736078931868385284),(1563,37783433323428040753315865),(1564,26642513945),(1565,294947),(1566,140204713017564),(1567,139104127090728),(1568,262472608100391528860559532080),(1569,3914960668636651497293875316981847),(1570,4686035998008203026491),(1571,35738289102889),(1572,119688268305301608740798540),(1573,14610384323408709820494),(1574,3578997148809330630676),(1575,8389402715),(1576,7969862735736215904406),(1577,274855635270704175494994214916),(1578,68726725288027),(1579,1139529466135158937),(1580,69823350890534),(1581,8389492787),(1582,58336906516562834594365585),(1583,1769944892676685828),(1584,193135270740314107678650736649),(1585,193135270371347694958948777988),(1586,3800452665933491150870),(1587,3579064684110969749512),(1588,42207654375037509602485282550088998934),(1589,47832917008409),(1590,262470492037476317948375351300),(1591,23576451842971867531247632),(1592,3355762723),(1593,9445804952208480247977),(1594,549499084701319205),(1595,463922444571959369),(1596,436900846807162889),(1597,140754603008159),(1598,140203236565190),(1599,9445602257235738861721),(1600,17181941995),(1601,127558718169257),(1602,16980459741),(1603,923333042709495965),(1604,7084252355673715384384),(1605,17114341551),(1606,11216075287318893994000),(1607,17114833116),(1608,1787984579886465028),(1609,468429891147554852),(1610,57181383196708),(1611,4056868196409786362379726056243265),(1612,237587),(1613,1788145112879243293),(1614,7969822189595405746312),(1615,572024229194113079),(1616,140203303690406),(1617,8523220017553987543176),(1618,65288746528717261757423752),(1619,38387453524891685003911241),(1620,8560081976655388672039),(1621,3579064711051554848799),(1622,7416383844085396471847),(1623,108312969625734),(1624,1040457419346722981),(1625,69827377766429),(1626,122604070322238),(1627,7969822190145161576581),(1628,4381495706021261492624337459609732),(1629,1040432681274597526),(1630,396356901530705925),(1631,990902432094724249),(1632,104466155241623),(1633,70125113957525223174865049),(1634,3468384250457588424743),(1635,572024229395415071),(1636,123616244075262640916799518),(1637,122605680656471),(1638,8449514110450958409861),(1639,9445602263284059660464),(1640,31435871735624143573909512),(1641,1747441190741540880),(1642,70126146975193350909526149),(1643,8449545644995675234437),(1644,572024229798092847),(1645,3959660569),(1646,70124486732196270763475077),(1647,8560118007651766509701),(1648,8560118009301034123397),(1649,127558718095469),(1650,1148519072331587753),(1651,12349530247),(1652,684603773108674584),(1653,193137688518112311398983925764),(1654,1153061708312830135),(1655,69827377872990),(1656,101167352037535),(1657,572010484896292934),(1658,262473817026211141840735059986),(1659,31435650374687562141933576),(1660,14610384323408374276174),(1661,56524071293054690513903766),(1662,3579082729848782200849),(1663,684616968859017240),(1664,1040457421293019305),(1665,842274297670394025),(1666,869297544769233062),(1667,574464631308560197744541761668),(1668,70125077104573321095487640),(1669,756674562896945192),(1670,34564086254850299881791036889486205061),(1671,3246910701343672049672),(1672,139653681873022),(1673,15905824860),(1674,35738087776288),(1675,3579060193705750372372),(1676,140754468823213),(1677,65288783480748355504734344),(1678,104466155430061),(1679,8486358060652280864936),(1680,628940037260355104867970351230),(1681,128656552181818),(1682,15705145516),(1683,628911625031406149845175746576),(1684,129208119943341),(1685,138554371317884),(1686,4685936917165052977193),(1687,138554371776636),(1688,218255809880082),(1689,628931575259332240216985731235),(1690,314474552637028741923312222224),(1691,68726725288013),(1692,68726255525965),(1693,212949262803023434589264822288),(1694,20771398479259925572409317614447378436),(1695,139104127205430),(1696,140200686084266),(1697,1153052362061488304),(1698,130307900031163),(1699,6899875013320668119180),(1700,833265997897244821),(1701,30829600855720030204215300),(1702,129208187396260),(1703,3246919708542926790664),(1704,12819243073),(1705,1652863947285708816),(1706,3246811622151467221009),(1707,14832099453),(1708,2097405),(1709,3579064689608527888401),(1710,69827176415279),(1711,1148549307223376006),(1712,144295842370691207100615514867959786086416),(1713,1153061708111790270),(1714,1148547112495489214),(1715,1220667),(1716,69822948237350),(1717,66498447125092136012382340),(1718,38387195193896963911598121),(1719,17181941965),(1720,2416156697),(1721,572025878663061566),(1722,8707800064226497896588),(1723,923325895078477964),(1724,864791745044725912),(1725,145687572529156),(1726,1035953265466220581),(1727,140204712960220),(1728,129757741613093),(1729,38386973837479376142655527),(1730,1134992876527951961),(1731,8188084283),(1732,140204712665245),(1733,3800425643785031442457),(1734,30239120105491),(1735,8523628603),(1736,94568469176341),(1737,15905841277),(1738,140754468774093),(1739,9445768899769209716838),(1740,831925026319303464896424378384),(1741,5111711970261540868679612018712673),(1742,247725469846380563),(1743,125357748199465),(1744,1026913084486598684),(1745,1144053409278304382),(1746,1351739),(1747,140203236073638),(1748,128658431582372),(1749,57430765657765662059315344),(1750,4501496505172345896986),(1751,1148520721598955670),(1752,31435502800738821360656454),(1753,5054876298941074817092),(1754,1153061704890245231),(1755,76473302901271258052518050),(1756,1148547113099509926),(1757,127006882062505),(1758,1148544911861424294),(1760,544750141319921844904694808710),(1761,65289410679056260041703569),(1762,905319193217540233),(1763,65288783381669163501232261),(1764,1148518521636069520),(1765,1044962120432017571),(1766,1139536612960870564),(1767,1153052362330144913),(1768,127004935766127),(1769,824251651682672790),(1770,69822255308815611099938950),(1771,69822255308815606804578391),(1772,1031432629449408576),(1773,783714856385847430),(1774,59243748473242993885773957),(1775,12818325536),(1776,869290396399902854),(1777,129757741424773),(1778,9445881510651353235601),(1779,7711207445555250249796),(1780,119686534126684703887269918),(1781,7969700589106730508421),(1782,8781713156152967176329),(1783,995348850271780896),(1785,5354813653491273922465216791248900),(1786,140203236188329),(1787,77380661164113053021970585),(1788,4706016739791560601673853389815941),(1789,1040434330542137494),(1790,779216205030457393),(1791,729669461565677654),(1792,38387896255756103330775116),(1793,4685712043035961425739458567405632),(1794,1134976933408022623),(1795,2072733),(1796,139099496489000),(1797,9334890257147910430785),(1798,314473646311652968818511921228),(1799,9297996752507615584321),(1800,572025878998687831),(1801,16979959901),(1802,10872741974),(1803,6862891426787321454620),(1804,21103969127245965758861644977657839640),(1805,69825498456095),(1806,1947304460244021052212809321119768),(1808,14610172622886114959389),(1810,572000037991948317),(1811,8449387998665067561094),(1812,1010196552852914960480004849692),(1813,774704904324784190),(1814,4665449432008391224483934292680726),(1816,1237835654360820280514395700397278241803804704),(1817,16980484300),(1818,16979959965),(1819,4612122915974116876317),(1820,7379400247656378327068),(1821,8486403079599613861916),(1823,314465787076142182837384347672),(1825,139103254585440),(1826,9335061399981064454209),(1827,16980418780),(1828,5866771765253798789260),(1829,436901396898914366),(1830,6530931123547442233478),(1831,572013784035156041),(1832,3579091737046426058769),(1833,38388006922706997457043521),(1834,257520848090868980952139595793),(1837,2535603289866157675228914342101015),(1838,752158319288533062),(1839,55616823408919120069165201),(1840,455614226734465457947457683590),(1841,84023812847467184626319384),(1842,3837386691973973581859),(1843,1159778961614160998724236199383107235414687748),(1844,396364600662204435),(1846,76168082591883120685359166),(1847,15906472107),(1848,623978303834114122703432327254),(1851,7416329789343385321605),(1854,4021714505177285935108),(1856,15839568073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2470668,get4 s2470668 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2470668 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1da451b84bf1b81 0x4cc0268ac089cb 0x214419088d9038a 0x1e8c3ea829709ca) (w 0x1ef43b4882f1c4a 0x1ffc7128e3e809b 0x20bc07f804d0643 0xa5c3ea404d8f7a)) (q (w 0x20bc71287a3180e 0x474408804d0f7a 0x1ef440883210106 0x13607f811d105e) (w 0x138c2cd8e471089 0x4f4724411d967a 0x1d46f580990643 0x1dbc3ed8297157e))) (q (q (w 0x4747384b3d9bf6 0x125208ec7a10106 0x386c5b7c5b71cb6 0x301e31d898719de) (w 0x127c278883710b6 0x261c5b78cee9827 0x13c43ed87cf0c76 0xc4407f8e1b093e)) (q (w 0x366c6ab8b3c96df 0x127c2788b6f1496 0x381c07f83111826 0x2cf608e804d0106) (w 0x2dbe1aa88350e01 0x20f43aa87651081 0x4fc1ca8a991516 0x1ea2609c79316de)))) (q (q (q (w 0x2cf43ce8c13180e 0x3fc08e84f1093e 0x109a08ec0830622 0x3a0459ec3d90ba6) (w 0x304e4158e24980f 0x127c6dfcb571c49 0x47608e81a91826 0xbd424a4deb9c16)) (q (w 0x297c3fe849f181a 0x28dc2638b47188a 0x37ac7078e1b0c76 0x47418880ff1c2e) (w 0x1fe428686a694bf 0x386c5d08361059e 0x297c0d48b630762 0x1b34731411d823a))) (q (q (w 0x2a41b48a5f8d76 0x145470d83ad0762 0x3fc22087910352 0x13c43db80830622) (w 0x110608e87bb093e 0x13c42208b410f85 0x47608e804d0f76 0x110641b8e250f4d)) (q (w 0x2dba5a0cc130f41 0xd641ca8e2b027e 0x37406d8755022e 0x2dbc0d48dbe96df) (w 0x36c2208b41093e 0x6a46ef81169683 0x4740268b4096df 0x36c7128e169683))))) (q (q (q (q (w 0x47406488910ff2 0x392c73647f99682 0x1d5451b811706b2 0x36c06e87a90882) (w 0x47402687f90a8e 0x1e445b7874e822f 0x1f0408e80db01ba 0x96a08bc117009a)) (q (w 0x366c3e5411d98f2 0x13c424f8e19097e 0x28c440b863b101e 0x110640580ff0286) (w 0x25fc6ae881d06f5 0x2d6a0d9c1b30df2 0xc1a1bdce470906 0x204c0fe850d0366))) (q (q (w 0x203c278849f06f6 0xd04405831101fe 0xdee65988168367 0x205422087990366) (w 0x204c2f689de8367 0xbe418381f303fa 0x2512220c7f50f96 0x2fc476834b047e)) (q (w 0x1234360881307ca 0x12fc0f981f503fa 0x24ac18380c90032 0x110440b8cb31122) (w 0x6cc3fa864705f2 0x20543d9808301fe 0x2042026c117009a 0x1f5208bc04d1c8a)))) (q (q (q (w 0x38fc06d87ff09ca 0x20bc07f8e250f46 0x2cf447741b38f7a 0x45c0d988508883) (w 0x198a026c04d1022 0x45e2718c570ab2 0x6ce1f5849d0925 0x26c02c8a931661)) (q (w 0x325c1ac866b1276 0x6a464c82cb075a 0x1e84432859313c2 0xcd440f88471056) (w 0x33cc5b18e3a893b 0x38b4071832906b2 0x127419a84f110ca 0x38c30f87c8893b))) (q (q (w 0x1f4c27884951656 0x127471a804d10ca 0x1276026833519ce 0x377a272c3cd0aad) (w 0x151e09883290326 0x16c44968df91251 0x17c19a854701f2 0xcd424e8ce707ee)) (q (w 0x105a24ec083009a 0xc409745478b62 0xf6c2d784148ab3 0x24a23fcc05f0c3f) (w 0x17c2d8892d132a 0x13419a8dd69253 0x6a44ec494589e2 0x2a4e11d83350f42)))))) (q (q (q (q (q (w 0x2624a2c49f1289 0x2a4a595c0590e8e 0x32c40864945928a 0x3752086c23b0b46) (w 0x374c07c83351656 0x8ec19a83270476 0x13424e833519ce 0x2a4e06c88ec893b)) (q (w 0x6e46d58359042d 0x202402f8131038a 0xcd4278849f18ee 0x2cae06e88ec842f) (w 0x17c19a8913025e 0x127c63b88091496 0x20c40a880f09e2 0x3e46ea4913809a))) (q (q (w 0x203c24f8e02967b 0xcd424e89131683 0x397c48b449d809a 0x244e06d8335025a) (w 0x264681892918d1 0xfdc19a8133038a 0x244c07c80e301b6 0x2646818c68922f)) (q (w 0x3e448b805900be 0x20c673891301c6 0x24a248bc04d066a 0x17c0978c9d0066) (w 0x20c48b886501b6 0x245e1fb804d066a 0x292c19a896b1cd9 0x245c6c28a8f09e2)))) (q (q (q (w 0x33ba48bc49d009a 0x28dc4ec850b1ba2 0x2336466823b1092 0x64c68186ff0ff9) (w 0x17c6e181330132 0x3e4466849f10ca 0xcd406d891301c6 0x20c48b8ce7128a)) (q (w 0x233624e804d066a 0x31dc07c89291011 0x203c278849f042e 0x13419a808307ee) (w 0x205c64488150ebe 0xcd424e88cd1682 0x28ac3ff4217809a 0x233610b8e42893b))) (q (q (w 0x286c60e88c10261 0x230663b83eb0b26 0x15d42bc85f718d9 0x1024215801d13ee) (w 0x13dc4608039080e 0x164c1f58c771566 0x127248bcc990622 0x32406e8ac11122)) (q (w 0x127602f8335025e 0x251624e80f91251 0x210c1fb89171042 0x13419a82490106) (w 0x213c4088769105e 0xfdc4a2886492d7 0x20c46687a312d6 0x85c3b4804d066a))))) (q (q (q (q (w 0xfac6d988c0919b 0x24a441048c18b26 0x123407c83cd1182 0x36c451884307ee) (w 0x12fc4278769066a 0x245c42148a3946e 0x2306427882f1042 0x127407c83f71251)) (q (w 0x20c45187a31182 0x1da402683350492 0x3274494449d9022 0xfdc43288a380be) (w 0x23063b4833501b6 0x22ea48bc0dd1581 0x1f5449985b105ca 0x219402f861f109a))) (q (q (w 0x127446087a307ee 0xcd404188cd10a2 0x127610b882f009a 0x2b0404c87471395) (w 0x14c02c832b01f2 0x1d1e11d8769066a 0x8ec3a38b3d0655 0xcd410b8769093a)) (q (w 0x8446ee404d809a 0x217a1efc3df042f 0x824403892b1b9a 0x167c6e5449d852e) (w 0x1da63b888d88e8f 0xb544038da504c9 0x22ee11b877111b2 0x71435d82a50131)))) (q (q (q (w 0x31409586cd0372 0x124c24b84f301c6 0x1dc404180ff01b6 0x1341888853107e) (w 0xa960bc8498818b 0x143416686a709e6 0x1eac0d483b1075a 0x212c1f589fd018a)) (q (w 0x165441f88290952 0x13440c885310ba 0x12fc24e800e818b 0xf6c1ef849d997e) (w 0xbf460b43df8ee2 0x2306183830f05f6 0x233642c81fd1242 0x1f7407f814307be))) (q (q (w 0xf7e062804d10ba 0x1a9c26484f3167d 0x30341668beb0e3e 0x6a41d883ad0a1a) (w 0xfe41ef89298f56 0x2064429883f018a 0x399c18340c5809a 0x25cc24b80bd0036)) (q (w 0x123442f84bf1452 0x3fc0a180db1c6a 0x20fc3ee85950106 0xf340268853144e) (w 0x1a9c28482a487bf 0xeb428682cd17d6 0xf7c3d581a90762 0x27f4203840908c2))))))) (q (q (q (q (q (q (w 0x214c2ca883f07d6 0x1272152c04d1032 0x50c466877107b6 0x13442e87dd01fe) (w 0xa9441480551252 0x280c42580c50072 0x214c3e2883f10ba 0x288a02ac04d1032)) (q (w 0x7cc3b485630906 0x24ac18385c9100e 0x31606d89730cb2 0x31425f88d10919) (w 0x1f7471a874710be 0x1b02062c0db0ee2 0xf44152c2fb05fa 0xf7e3308307061e))) (q (q (w 0x1674062885903fa 0x50c07f882907e6 0x217a062c083009a 0x12fc27185c90cb2) (w 0x12762d08c2711de 0xbec17e801b1cf9 0xc1c18785550aa6 0x166c3a3c1fd0cc2)) (q (w 0x3141fc849d10b2 0x217a062c04d0106 0x2fac25f84cb0e02 0xec43ee83ad0a1a) (w 0x127642981a91406 0x15424e80c50f55 0x15602687c51032 0x64062c1e10d81)))) (q (q (q (w 0xfac50d8914893b 0x1da445188288ed3 0x21744258a0307ee 0x36c42983350ee2) (w 0x71445d80989147 0x22ee19a87710266 0x1d4451682051a65 0x3e43ee88bb00a6)) (q (w 0x36c451823b1226 0x20640418055066a 0x12a43b448a3809a 0x1d4450d891a8ed3) (w 0xd643b4833501ba 0x12a442583eb075a 0x1da642e81a91052 0x32740ed80b70a8d))) (q (q (w 0x151e02f83350266 0xc3c3a881f31249 0xb2c2a380c901ba 0x1da402f83f70762) (w 0x1eac42981a9066a 0x206404180551146 0x8ec4ec4083809a 0x228c3d581a90106)) (q (w 0x15419a881910a6 0xd843ef404d809a 0x19a42bb405586ce 0x88438840838c72) (w 0x15543198c9e8a8f 0x190c22a8b0a8ed3 0x160a451cc9f0ce6 0x394245dc5f50436))))) (q (q (q (q (w 0x21bc53348cd814a 0x8942ca8d2d149a 0x244e31d8c9e91a3 0x24ba48acc1113e9) (w 0x198a492c4370976 0x251627189299a7e 0x1f4a1f3c02907cd 0x367c4e0496b8e02)) (q (w 0x30443eb85c9193e 0x391c27887010cc6 0x12d44a284e312d6 0xbd24b5ce09009a) (w 0x28dc26384951c36 0x1fc42788c0d05eb 0x126c07f87e50fd2 0x27661b38c469383))) (q (q (w 0x88445181b11c61 0x27064ec89c09457 0x190c3228a2b0631 0x2554679897f0ce6) (w 0x50c4e04a2b90d6 0x1f0c27889129383 0x2704489c7af0f76 0x28c44b5c04d12d6)) (q (w 0x156c21d847c9383 0x17d42f1859f0c4e 0x2a3e527881294cf 0x20543e58a2314ce) (w 0x33bc06d82f71ada 0x50c31d8e19097e 0x205c07f880b09e2 0x270434b8a679012)))) (q (q (q (w 0x25ac3f087b3101e 0x25ae25a849b009a 0x1ef402689d90fd5 0x25ae4b589c19022) (w 0x151a559c19d1991 0x190c322831908c2 0x34b44bf86730a22 0x6941d745478ce2)) (q (w 0x2f145154b0b859e 0x1e843cd836709e2 0x28ae24d87950f22 0x229425f89290fe1) (w 0x6a43f484f10a26 0x12d44b58a2b0e3a 0x302a494c04d0936 0xebc35e87d10552))) (q (q (w 0x327c31a831910d6 0x1ed427883670352 0xacc2648c0a9457 0x19cc2a380f10632) (w 0x1af424a895512fe 0x11fc723454789e2 0x2cf611289ec88ff 0x16d460585fb1775)) (q (w 0x137c2888b3508c2 0x1afc3a584f1097e 0x2f542c14b419016 0x1c0430d85d50c22) (w 0x20545a0865f0cc6 0xd3c23f8813167a 0xdec24d880f0fc2 0xdc41bc83770fea)))))) (q (q (q (q (q (w 0x13c435e854706b2 0x1ecc3cc880f1012 0x134494880b0fc2 0x12d41f9896b0936) (w 0xc6415988a288ff 0x12544bf867301e2 0x18463f5836711a2 0x1ffc2e382ff1551)) (q (w 0xd9c2ee8d290bfe 0x3214380461b9022 0x186e3ea884f0c36 0x28dc1d584371751) (w 0x214431d89870cde 0x2c2c30884f70c36 0x1e8c421836711a2 0x11fc3f587bd1022))) (q (q (w 0x11fe026849b12d6 0x18465638a730ce5 0xaa41568bcd0631 0x228e1128d688c37) (w 0x4fa494c2251569 0x1fec723496b8316 0x276432687e51c4a 0x25143ca4a73809a)) (q (w 0x251602687e51c4a 0x30442cd84f10ed1 0x38d41e687d70fa6 0x11fc4a28a7318ae) (w 0x1da45b18da08ed3 0x251417b836714e6 0x168451587908ed3 0x45e24f87b7022e)))) (q (q (q (w 0x245471a8b630f21 0x17d43e08583022e 0x19cc10d83e90ae6 0x13c424f8c590926) (w 0x1da43d787bb06ce 0xbd208bc04d08fe 0x21846068cb309e2 0x3fc3f287f10fd2)) (q (w 0x13408b891313b2 0xbd62718e46822f 0x1c443a584630d7d 0x25ac1aa47698bf6) (w 0x17c43cf4355869e 0xd5441a82810cc6 0x244e2da8aee906b 0xd3c43f8281084d))) (q (q (w 0x2a3a48ac297001e 0x123424f8a6707b6 0x13c424f8e19097e 0x1a5c40b863b101e) (w 0x3fc0a180db1462 0x1ecc3f0880b08fe 0x2c724a2c04d022e 0x8842498769084a)) (q (w 0x151c321864501e2 0x12544688ac70ce6 0x109624f84f112aa 0x60409684850271) (w 0x12540718351027e 0x10941ac83710fea 0x1f84405847f0672 0x25143cc804d0f66))))) (q (q (q (q (w 0x45c407849f09e2 0x45c4a2879906f6 0x4e60648884822f 0x351a08bc1171381) (w 0x2a428b437b85aa 0x11fe0f0822c884b 0x4ba242c58d13cd 0x233452f454780a6)) (q (w 0x1f9433983ab055a 0x234670d87e909e2 0x54406a843100d5 0x1b54359813b029e) (w 0x145c05486bb0d6a 0x1a9c64d812680d7 0x351459141278d6e 0x19343fd86630bca))) (q (q (w 0x302c2d38b32829f 0x13c43e887e50d7a 0x233458e849282a3 0x25dc1d887ef02a2) (w 0xda402a814f0352 0x2344278835906d6 0x45c07f87e910c2 0x127202ac04d0fca)) (q (w 0x2f4c5b189f5017a 0xd9c17b830918b2 0x15602a814f81fe 0x13045dd8e0d130d) (w 0x28dc2788e53098e 0x1f943f887e90c76 0x15602a804d029e 0x49a0a7c5a30ac1)))) (q (q (q (w 0x204c0fc86c10d7a 0x7cc3088377029e 0x205418483070032 0x12541f580ef01e2) (w 0x45c07f84810926 0x127c27882f71016 0x202402687e1101e 0x53e25a83f300aa)) (q (w 0x1b0434e86bd0d6d 0x78407780f10566 0x13c45638ac90ce6 0x391c40941518032) (w 0x1e6435e81271682 0xde41bb8c771462 0x3fc184830702a2 0x127c27882f71016))) (q (q (w 0x15402687e1101e 0x10c62cc898482a3 0x1f8224ec0c90611 0x1f2a2b0c04d0272) (w 0x4ac0c985131c26 0x158402f849501c6 0x53c0a88809093e 0x15440784f1022e)) (q (w 0x3c0298b7e829f 0x115c28a41518902 0x1664218876911ba 0x202c1e68dd91026) (w 0x1f2c14b81508863 0x1e646b983710fea 0x205c3af8cb3101e 0x28b421841518272)))))))) (q (q (q (q (q (q (q (w 0x202463b88150f96 0x18ec2788d5d1776 0x35cc1b887f506f2 0x3a218c817093e) (w 0x10c41ee87cb1532 0x131c26087f5091a 0x38641ac8371097e 0x13c424f8cb31ae6)) (q (w 0x3fc09c8151101e 0x205c31d875f1016 0x1343f0814f022e 0x35457c405580aa) (w 0x7841548195014a 0xeac1d68309017a 0xd9c4fa8ac918b2 0x390a0a7c7a305ee))) (q (q (w 0x1fac408814f00aa 0xfda0a7c055009a 0x8d413441518ace 0x15bc62c4431840a) (w 0x115e17b83670c72 0x3164337821b1ba1 0x18ec22b456186ce 0x213c31d856088af)) (q (w 0x1343f5811708ae 0x1540a788511022 0xec42868de880ab 0x294154844c822f) (w 0x53e1d583ad158e 0x198c2f285d51a21 0x15860228c62889b 0xd3c33182811b45)))) (q (q (q (w 0xd641ad88070bce 0x1eac0d483ad0fba 0x214c02687f3048a 0x1ada2b7c0551032) (w 0x31041b183a9084a 0x277c42e44258e2e 0x1a8405e831d044a 0x7d40fd86a70b92)) (q (w 0x27d41b1865903e6 0x28a46068c4717be 0x175642982f7107e 0x18f431c85b90ca5) (w 0x311c5ef83631a4e 0x130426382f7181a 0x293c42c45e590a6 0x53a2eac5e50baa))) (q (q (w 0x53e00c8ac9017a 0x1d4402983e5042d 0x1ac1d84217852e 0x85c3d581a91932) (w 0x18fc3ee814f06c6 0x27d44958655100e 0x179641f8a2917be 0xd6c40382170fb9)) (q (w 0x1eac5ef89f5029e 0x280c18485e50996 0x1f1417b8853107e 0x173421242178baa) (w 0x19645f6814f0c7e 0xc245ef89f50caa 0x214c41f8a0305ee 0x20a2212c21710b2))))) (q (q (q (q (w 0x14c1f582690b62 0x86c1168751092e 0x233418e829709fe 0x1b8c39680bd100e) (w 0xd8c1ad82cb18de 0x1f7462087170d82 0x7cc10081f9029e 0xc245ef89f517da)) (q (w 0x1f1417b883f01fe 0x131c2608a030f56 0x85c42c84250996 0x15bc42f88530baa) (w 0x15440c804d0fe6 0x10cc21b8556809b 0x1914276867080ab 0x28400a8c34842f))) (q (q (w 0x1774140829a884b 0x236417588a88adf 0x17960fe8b928bab 0x3662308c2b10aed) (w 0x1ace35f8b170e42 0x99236ac2c10c19 0x972390ccf1125a 0x18c23f2c0470b3a)) (q (w 0x84471347fb8bc6 0x1c462de871090c3 0x1ada468c5d7084d 0x2de45dc49458356) (w 0x23c62d888f092d7 0x4ca4bbc5c91319 0x5c470e49c180b2 0x53a4f3cba1075a)))) (q (q (q (w 0x11c12d4a0382da 0xd140f3822c9457 0x297e0cc8b8283cf 0x3f2533c1710369) (w 0x4f416c40fd8116 0x2a3e165862894e7 0x349226ec4dd0cbd 0x6644a245eb8bd6)) (q (w 0x279e4f38670928b 0x27d2554c37b10e9 0x2f4c1d688851406 0x2be65e3831a9407) (w 0xc220d2c1a50761 0x1641324b0b85fa 0xf9e22183e69667 0x34aa59ec5df1a5d))) (q (q (w 0x74462e4b418bce 0x2dbe2cf8c8296b7 0x1b2551c68b1545 0x34730406d809e) (w 0x24a62c8892896ff 0x21824acc00912b1 0xa5c69048618012 0x1e67380069707)) (q (w 0x1c825d0c0eb18cd 0x11543b4472199ce 0x2f160458d0c8ed3 0x1aca5eacb571ac1) (w 0xaac035444f889e 0x1ace2508ba080d7 0x299a492c4531249 0x299e1d683ab014a)))))) (q (q (q (q (q (w 0xc6a552caa5068d 0x5ce0bb817312fe 0xbfc32381e71ad1 0x2d2431a831a83cf) (w 0x37142084ba182da 0x2f365e689ee8823 0x1d2a609c23b065d 0x17040f385fb0dd2)) (q (w 0x35a44c0866f0566 0x10dc5dc41e785fe 0x3ee0c180fa9773 0x324a60bc0df1579) (w 0x371a60ec307079a 0xfc2b04c2781ba 0x3c1d284268ac3 0x3116577848d01ba))) (q (q (w 0x277c2ad8dcb195d 0x3742464c578b3e 0x69616781a498b3 0x329262cc3e518b1) (w 0x35346d44c5d8382 0x2f3445d831e98c7 0x13dc24948bb81da 0x11bc2f48b7a979b)) (q (w 0x319e25d849296f7 0x2b02634c3e702cd 0x233443c4c6d81be 0x322606f81669907) (w 0x2ab2649c0ed1091 0x325e61c8d310196 0x326e2db853d0ae9 0x11a264fc5e10ab5)))) (q (q (q (w 0x1c52234c6b50e36 0x12ec5d44cbf886e 0x2ea64c38a37086e 0x27ba41ac8350f25) (w 0x7f44444cc985fe 0x343625f89a499e7 0x27ba690c68f09b9 0x13a46f74d2792e6)) (q (w 0x18401088f29a57 0xf6c20a840f0166 0x2f562fb8bd480c3 0x334e3e88cd30a29) (w 0x1f64696c29712d1 0x30062788c009a5f 0x232a5fccbf90a25 0x89c4f944a18942))) (q (q (w 0x232e18c831b0452 0x34ce0fe86610aa9 0x2d1c38b8b4d1c01 0x34fe0048abc969b) (w 0x7a26b0c2970f8d 0x36162e48b710b36 0x5940b080711219 0x366e05088789b33)) (q (w 0x20ea6d0c05d0175 0x23a41dcb470c76 0x173432c408f84ea 0x2d1e70a887484eb) (w 0x357a6d0c92d1b41 0x1a2433e867b0a02 0x2d9e0b78b669abf 0x140a6d1c17d1039))))) (q (q (q (q (w 0x170c213418d831a 0x170e33d8d6f0cba 0x19f26d4c35b0fe1 0x34ae3418c8f1a56) (w 0x36ce3ff835b0fd5 0x271a6dfc33f0651 0x2d0416c8473178a 0x4f41a782790132)) (q (w 0x136c5b949c786a2 0x2dce33c8601084e 0x2dca193c397064d 0x2dce33c860710ea) (w 0x1f626e1c4bf12e5 0x3716401876d11b2 0x371e0f98a0b0fb1 0x1f7a6e6c1850741))) (q (q (w 0x170a6e8c2f705f2 0x22143f545c3872e 0x357e4c88d5e9ba7 0x357a4e6c4791399) (w 0x82c0174af795ee 0x2f142ea404f809e 0x136e26d873c9baf 0x32426eec2c30ac5)) (q (w 0x25f45364c918402 0x377e0f0869894db 0x37a631f84c71101 0x37ae4ee863f1895) (w 0x15726f7c4e1084d 0x345c4244df18b5a 0x37ee10382669bf3 0x36f2701ce3b0931)))) (q (q (q (w 0x2bbc64f4dbd8476 0x38c2748498993f 0x382e57785629c13 0x306a706c0d11109) (w 0x178c2d68939111a 0xf6c5054c1b841a 0x12c426b8a6c9c1f 0x39da536c5b108ea)) (q (w 0x33044a8405780ae 0xa5c5604cc1872e 0x82c03a80569c27 0x321c4688a7c80af) (w 0x385e27488cc9c2b 0x26270ac20b1c29 0x1384027816712a6 0x1d41bd800907c6))) (q (q (w 0x380c3d04e198416 0xb0e16188d69c07 0x6245e1828906ad 0x17843184e1d92a2) (w 0x388e0be84949c3f 0x38ae31f84fd0929 0xec41d680a118dd 0xbfc5034e2d8226)) (q (w 0x30d40d58e2c940f 0x27d41b1836503c2 0xc240698c6b063a 0x1f4c17b80ed094e) (w 0x2b22716c7cf0f8e 0x2df2083c3ad020e 0x354c2fe4b7d86ca 0x5bc6874d5388aa))))))) (q (q (q (q (q (q (w 0x38be0fe825c9a1f 0x38c6015802702b9 0x38ee1f585930af1 0x38f60e98de10099) (w 0x5ac1d582a710f1 0x592720c641068a 0x184c33e4e438282 0x19043e44e458d02)) (q (w 0x3926256878a9c8f 0x3a725cbed0fad 0x1562728c03100a6 0x346c09745598066) (w 0x394e1248e2c9a37 0x32d623d8cb50a65 0x18f40be80a911b9 0x307c28b8b57085e))) (q (q (w 0xaac4ae86590caa 0x6bc25684cb17ea 0x10bc31e88dc9caf 0x2d5c28b86590caa) (w 0x6bc256851302fa 0x1fee2d687fa9cb3 0x2cd272dc23316fd 0x23b2730c5d30bc2)) (q (w 0xaac6054e6381be 0x2c72733c66d0ce6 0x39ae24a849301e2 0xf6447785d31669) (w 0x39b62788ab087b3 0x19ba738c4a7101d 0xabe1b98345055e 0x3821b9c3eb101d)))) (q (q (q (w 0x31d43294e738056 0xbe432088891ceb 0xb2c69b8c409cef 0xa8414c87790b92) (w 0x1d4213828115ae 0x1dcc14b8abd1c32 0x38660648781019a 0x386444086dd1a6d)) (q (w 0x39d431f863b0f1e 0x7f41008a8503f2 0x1e04183830903e6 0x1dec3bb8bed0a86) (w 0xa5c55e4d379cee 0x132c56c87730022 0x34dc31a897319f2 0x1e0473b87770ef6))) (q (q (w 0x6040b34d378f0e 0x39e61eb84269c33 0x2f86523827917c1 0x39ee14082d7053d) (w 0xdd41a381770ce1 0xa5c03a800e82ef 0x10dc64d8b9286eb 0x280a64dc6530caa)) (q (w 0x17842134e7f86ce 0x1dda742c5d31d07 0x1ac25f8e878e02 0x3a2e2cc8c329d13) (w 0x191c1b08cff0ce1 0x13c424c4cff8ef6 0xd9c3c08a029d1b 0x19bc5d483aa9407))))) (q (q (q (q (w 0x19525d4c63b144a 0xa5c3bb4e8f897e 0x3a4e1b08ba89d23 0x194274ac4790c5d) (w 0xc7274bc63d0b96 0x3f4032424b8496 0xa7c17588d881fb 0x1d7c59a8ac30bae)) (q (w 0x3a6e47e8a7c9d33 0x385614b8e1511d9 0x24a418e82b518c1 0x3852526c225149a) (w 0x28aa70ac7cb11fa 0x39f42aa4a2b8b2e 0x1c1c1f784969d3b 0xc7410e82250d3a))) (q (q (w 0x129c4f880cb01a6 0x22243fa4e9f81da 0x249e0f989269d43 0x44a68bc0d11a2d) (w 0x3192751c043035a 0x180c6764ea589d2 0x17bc2ed8b349d4f 0x286e50d832a9d53)) (q (w 0x1412126c24d08fd 0x30a42b1447f8322 0x237c1a94eab87b6 0x3abe6e883069d5b) (w 0x2112758c1fd1371 0x7843764eb381da 0x35a44c0866f017a 0xabc00c837112f2)))) (q (q (q (w 0x78c05f82728ddb 0x26041a3866f0b82 0x3d24c0c2af0032 0x3d618e831902f2) (w 0xf2275ac43d08f9 0x32e275bc0f9123a 0x3adc0984cb7996e 0x230a65cc0651442)) (q (w 0x3ade1e583c303a2 0x118434e803f0811 0xfe4fe88dd0d6e 0xf662d883d91025) (w 0x195431e895d14e9 0xbe473a4a758cb2 0x7345d74eb98c82 0xa5c26b8e63175f))) (q (q (w 0x17c2d4826a9d77 0x59c03a88ec9d7b 0x37f47174ebf852e 0x4f456680390042) (w 0x2b5c03a833902ba 0x1342708ac311da 0x166c1248ebf09ae 0x1326fec2971526)) (q (w 0x37f40e48ddb129e 0x7f475087cb0ebe 0x3a645bd8810929f 0x2b641e687e119f2) (w 0x193c1838d33149e 0x7f42cd87cb1016 0xaa4582822e96f7 0x11c3f282590226)))))) (q (q (q (q (q (w 0x155c34e82610dc6 0x1545bd8b6b131a 0x1f2c03a8011185e 0x2f12117c1fd0b36) (w 0x9e4561809908e6 0xb6448482a310ee 0x2dae03a875f0b92 0x1944246849b045d)) (q (w 0x154c2ab8633079a 0x1d40b2818116d6 0x64c2cd81fd0f96 0x8be3e5829711da) (w 0xd4c4e1891912e9 0x56c0ac84e11586 0x398c3af822f097e 0x166c3e5829703fa))) (q (q (w 0x574539829e82b7 0x23b44e180750b92 0x3afc25f84e11586 0x253c3be8e6302b6) (w 0x1d7c75087cb052e 0x56e0fe859b102e 0x8be14b8a931d7d 0x25ec26b8ea10f96)) (q (w 0x2034409494f8a0e 0x39a4360480d8f96 0x128c1f5889112eb 0x1fd40a18809101e) (w 0x141c4bd87cb045e 0x8be40a84d70efa 0x203411785ab1c1d 0x7ec0fa87cb1026)))) (q (q (q (w 0x56c3be894f03e6 0x20360658b0a845f 0x37644a7cea90ac5 0xa7c0ab890c94e7) (w 0x6f443a82d904f2 0x178c3af8ebf1d76 0x11c1b9840690eb 0x205440488b7095e)) (q (w 0x253c4ef83cd07b6 0x92443a8ea103e6 0x204c2f1822f09ae 0xa5c3fa422f82b6) (w 0x8bc0648e631122 0xdce1ed89fe845f 0x30ea117c22f0f95 0x244c440487583ea))) (q (q (w 0x16e4389490d901a 0x1b04734863907d6 0xf6c404880f121a 0x194c26384c1129e) (w 0x24ac0f981fb03ea 0x3a8417c86411122 0x204440b880b0fea 0xa5c53947139026)) (q (w 0x243410888ec921b 0x204c0a18713052e 0x250c3e5822f02b6 0xfa0adc22f1022) (w 0x21bc18e82b501de 0x13cc31b853f0a7a 0x6cc71d8a270af6 0xfe2ce822507d6))))) (q (q (q (q (w 0x8be58082251a75 0x1c4e2d285ff0c51 0x10428b80a904b9 0x324461c486f835a) (w 0x1afc0938e28921b 0xda44668e671a6a 0x224c1d887d10942 0x244e2788e1b035e)) (q (w 0x49c4a1c9670229 0x30da4a7c0d10342 0x18ec4ffccf91922 0x20dc489884694e7) (w 0x17ec48687449227 0x173438a84bb0cda 0x18ec4c38a3717da 0x244c4278d2110b6))) (q (q (w 0x203441b894f0f4e 0x1f62489c36906d6 0x173a2eac76d0baa 0x7cc2ea4a93883a) (w 0x26c6e245d58b92 0x1fbc41b8c391662 0x261c2ea836106ce 0x1fbc1b088030bab)) (q (w 0x129c4234b0186ce 0x2c065808ba896d7 0xec47128d9b0229 0x276c1b5836916d6) (w 0x2c043d380d10342 0x109408a4b01906e 0xdac1b482fb061e 0x3444ed83090762)))) (q (q (q (w 0x1a3c4d144258342 0x12fc5d78dc49347 0xc3c4b987a70192 0x1f6467983071266) (w 0x20dc6be89f50fde 0xe5c41e4b7b90aa 0x18ec26a885a986f 0x59a61dc85d009a)) (q (w 0x127c4234d3581b6 0x35f639f85ce9a77 0x39226cdcbe102c5 0x32226ecc84f009a) (w 0xa5c4b48c8980ea 0x12f40a38bb89bfb 0xeb432986550186 0xbfc18d834702d6))) (q (q (w 0x20dc061c64106b6 0x8cc5998dc8828f 0x395c5b14b33866a 0x268e4d187d89773) (w 0xb7c44e4e0f90b6 0x242a714c3c3078a 0x39261e583c50716 0xf0a72bc695109d)) (q (w 0xe1c42e4e6385be 0x3a66320863b1006 0x2640c98b9d12f9 0x1a2c45989b10792) (w 0x317a43ec2ef10fa 0xfbc58e87070442 0x67e0cf8d548443 0x1b6a459c5c9150d))))))))) (q (q (q (q (q (q (q (q (w 0x21724d8c4750962 0x295c28a4b9d9966 0x211a312c45f0c4a 0x13a43124a579776) (w 0x2a2654484268c4b 0x18a431686250cfd 0x18961e38a470c0e 0x2ea62fc9ef108d)) (q (w 0x17a446840218042 0xb646aac2a311a3 0x3aee06d876d0642 0x34be3ec80751a5d) (w 0x1f64697899b1d75 0x3b0617b899a9d7f 0x51c40182f71d7d 0x1f646978d549d7f))) (q (q (w 0x2fd418382cb03e6 0x200c17b8ebf0f16 0x25740354d55828e 0x6a469d84cb1932) (w 0x20dc42d81470f4e 0x35543d389e116c6 0x1f62035cbdf10b6 0x217403586831206)) (q (w 0x1ac41b8e7e80d7 0x28400a8cea80d7 0x4541d683b102f2 0xbec18781af021e) (w 0x305440e4ceb8612 0x2ccc3e08c0d022e 0xb2c15580dd12d2 0x1e9c4f081a916c6)))) (q (q (q (w 0x33ac3c5884701b6 0x324448830f03e6 0x34ec03587ef106e 0x254460a8a4a9aab) (w 0x372419a809b108e 0x216a75fc7ef0682 0x14345f584cb1a56 0x34ec0358ebf0f82)) (q (w 0x2d8c15583590352 0x13a46414d2b93c2 0x216c08b86830cfa 0x34ac4018a1106be) (w 0x6a45b183590556 0x34ec41b87a713c2 0x34ae34188da9907 0x131c26088391725))) (q (q (w 0x190432a86531cee 0x320c41b8d2b10b6 0x3aea75fc80305f2 0x3aee0f987d91a5e) (w 0x25cc25f8dc10fb1 0x370675d83070eda 0x370442d86830b85 0x1ac3f78c831d7e)) (q (w 0x375c4b445c39aaa 0x22c57485e908e6 0x37146978c37052e 0x1fbc1a0876d0fb2) (w 0x325c3534c3790ba 0x2e4a6aac8791907 0x233431c85b9124a 0x194c26384c11aaa))))) (q (q (q (q (w 0x34ac42d86411256 0x30dc40182f916aa 0x34c1ac82ab0f4e 0x33ac1d683b101a2) (w 0x170c3c581af101a 0x1ac41b885d1a76 0x1ac2ea87ee8b87 0x10943d386231006)) (q (w 0x1343c58893106e 0x141c1d386671bb2 0xbd442d406b8b86 0x244c3d3885500d6) (w 0x37643c584251126 0x20dc2e18667009a 0x2fea035c3a70a0e 0x30f426f84270c02))) (q (q (w 0x296c2178a1e85eb 0x217431e880313ba 0x283c508865912ba 0x2f9442d8cb30996) (w 0x12a428687d905d2 0x170e0358815106e 0x1a443458b9d10b5 0x21f22eac06b102a)) (q (w 0x27e442e878b066e 0x20543b68cb30996 0x2f8c42d487d80d6 0x1f042d684a910fa) (w 0x1e2a2e1c5d50b86 0x1784273487d9c1a 0x141c6118e81091a 0xf6c6e384b50286)))) (q (q (q (w 0x28042e188250b56 0x139e2e188250b56 0x1e2c4fc8a0110b5 0x170c41285ab09ce) (w 0x177c33244e790aa 0x1892332c4e30b87 0x1892489c68b05d2 0x200c2e4868b115e)) (q (w 0x24ac32c885d1d32 0x20543b68a370caa 0x244c3ec462580d6 0x22be03588150eda) (w 0x3744401896b0ca5 0xe341c38e990fde 0x205441b88af06b2 0x22be40687a700d6))) (q (q (w 0x295a489cd73108d 0x18ec4c38b930b6e 0x131c41b88af10ba 0x1e2c25686250982) (w 0x139c3d3866510b6 0x22be035881510aa 0x1f62492c2f90695 0x22be42a88af0bc6)) (q (w 0x25ae42e8e11108d 0x24fc5de4a018d16 0x1f640f985c91762 0xbe432083070ca6) (w 0x1db434589711006 0x216c45781c712d6 0x215403588150cca 0xa7a273c4e70f4e)))))) (q (q (q (q (q (w 0x291c5f0827902ae 0x22be1198dfa8ccb 0x10824b5c05319a9 0x25544234a1f8702) (w 0x2174323842106b2 0x71c50f8ab71006 0x1ac40a833105de 0x1a4450b87d8943f)) (q (w 0x1ac40a8a1110b6 0x38041fd8984942f 0x145443487d11d1a 0x35744d6819702f2) (w 0x13c435e89551776 0x216c3488cce87f7 0x285c40183fb0c76 0xc441778837108e))) (q (q (w 0x1e9c03588150662 0x20942cc84a9143e 0x1a2c6fb43fb89ce 0x243c6f083c08d7b) (w 0xcc4177805f0b62 0xfec3b6806b102a 0x1ac40a86bd10ba 0x5dc586866e87f7)) (q (w 0xd6441b8345055e 0xbe43b68a210136 0x21741c088030c8e 0x1ac40a83fb071a) (w 0x1db454887d887f7 0x333c40149858662 0x205419882ef19b6 0x1e9c1fd878b00d6)))) (q (q (q (w 0x26160358815130a 0xf2a50bc927060d 0x205419882ef130a 0x20344ff498580d6) (w 0x1a2c42d885d0c76 0xfec3c589850d22 0x1ac40a84e7106e 0x25a44688e9a87f7)) (q (w 0xdc40f34985852e 0x17544c287a693ff 0x18ec3ec89ff1006 0x1a44345885b10ba) (w 0x1fbc124806b102a 0x3adc40145d587f6 0x27e43c583371422 0x1ac40a82ef0eda))) (q (q (w 0xbbc63f49858baa 0x1e9c2ea806b102a 0x37a43124a1f930a 0x32c3508cf917da) (w 0xc1c184820103f2 0x1e9c50f878b095a 0xbdc2738837130a 0x220a312c3fb0fde)) (q (w 0xc2406887a709c6 0x27fa4c2c06b102a 0x74449f885d0c8e 0x3adc1e183cb1006) (w 0x1e2c19b82490eda 0x1ac40a82ef130a 0xfec3f785d505ee 0x3ada1fdc62510b6))))) (q (q (q (q (w 0x293c3f745d5866e 0x20544fc878b0666 0xfec3e084e700d6 0x26166ac885a8c4b) (w 0xf0c312c7a70c4a 0x27fe0358815070e 0x27fc42e8cb31309 0x27c43f749858f4e)) (q (w 0x60c3c5832901a2 0xfec3e083c51bc2 0x24741c282df09ce 0x189403588150eda) (w 0x230a0c1c7a7130a 0x371419e462585e6 0x26160c1834107f6 0x18961e286250795))) (q (q (w 0x72c52388c31cc5 0x72c4c249ff8c4a 0x20540c189ff038e 0x216a4c2c76d00d6) (w 0x21741ac88db1226 0x1db40c1898512e2 0x20546cb806b102a 0x200a0c1c98500d6)) (q (w 0x1f040fe81831112 0x216a0c1c4e707f6 0x20540c186911402 0x37c696406b80d6) (w 0xfee1c0834e8307 0x230a06cc0d91a59 0x139e1e583c505ce 0x27720aac15517c1)))) (q (q (q (w 0xcdc13749139922 0x26444e5498580be 0x1db4029805912d2 0x12d43fc4a01866a) (w 0x378408d89108ff3 0x295e105837a943f 0x2a4619f83fb0679 0x4ca55bc09f0811)) (q (w 0x2602245c4890916 0x191c3764b0d8c8e 0x357c0e68af68ddb 0x1ac72b4af790ba) (w 0x2f8e0e783ca973b 0xb845f18cdb0f4d 0x1ac4278b9d0fb2 0x75c4614bfb8f16))) (q (q (w 0x2fec40183cb0786 0x213c3b687d905c2 0x213a5cecb9d00d6 0x21524d1c06b1346) (w 0x22245368eb91836 0x1a2418480d10f4e 0x1f6417c878b0eda 0x1ac4278e9310ba)) (q (w 0x2e7440a89a310b6 0xbc445e8af494db 0x16b4580885d1abe 0x1e2c035884f0eda) (w 0x268c329885a97f7 0xa5c53e8968986f 0x22042628a2899ab 0xc2418782fb0402))))))) (q (q (q (q (q (q (w 0x3442e585cd101a 0xb9466a87a71a57 0x20dc61b85c90fb2 0x200c4d1885b0f16) (w 0x2aa46fe4c3794da 0x135c69787d903e6 0xc2406887a7060e 0x1e2c3b68c370c6a)) (q (w 0x29b4401806b109e 0x33944e58e1c9553 0x26c460d8e2d072e 0x2c0442e868907ee) (w 0x9243c58aa910aa 0x268c42d8b9d102a 0x29b4401806b109e 0x216c5bd87c087ef))) (q (q (w 0x1ac42783f71346 0x1f641748be29363 0x29b6035884f0d2a 0x200c3f783811c51) (w 0x1e9c0688cdb110a 0x1e2c3b6869514da 0x452536c06b109e 0xc3c1d8825316d6)) (q (w 0x2aa63c580d10342 0x60c7138e1902c9 0x1db40f987d91a5e 0x2dae035884f09ae) (w 0x211c45f8ccb16e5 0x3243f7837312a2 0x1db45b5830f13ea 0x1e2c580885d0d12)))) (q (q (q (w 0x205442d8aa90f4e 0x213c4d189b114da 0x26c61fb87c100d6 0x200c5a88b550d4d) (w 0x205464b8b8f1362 0x1f043c5883714da 0x1db430c43f787ee 0x1f6230cc06b109e)) (q (w 0x18046b28a3b0bae 0x213c3b684d3084e 0x357c3f749b180d6 0x211c253810f01da) (w 0x75c0e787a701a2 0x1db44d886190326 0x1866035884f0f16 0xe346e88c5f0fdd))) (q (q (w 0x1e2c30c8359070e 0x37444f787ee8c33 0x11fe30c847e9363 0x223c51088c31361) (w 0x1a543b6884708fe 0xd643c5806b109e 0x213c34a8d9688ff 0xf1a23fc47f00d6)) (q (w 0x28dc42d488f85de 0x1ac42784bf09aa 0x1f6230cc61910ba 0x1e2c66d880312ca) (w 0x73c3d3876d113a 0x1ac427861908fe 0x227443e87ee913b 0x186423f81cf0f4e))))) (q (q (q (q (w 0x2eba23fc06b109e 0x11fc19d8dc50306 0x1ac42784d707ee 0x1f6473b88030682) (w 0x2bd45e18e828307 0x19046af880305e2 0x16b45808bfb10ba 0x213c3b6818310aa)) (q (w 0xcec19f878b00d6 0x60e23f881507ee 0xcfc5fd86350611 0x11fc40a83f70676) (w 0x1e2c0c187a701a2 0xaac6d1894e87ef 0x211c25388c913b6 0x60c3d383f710aa))) (q (q (w 0x11fc40a878b106e 0x60e035884f1c1e 0x21721fbc1d30e1d 0xd644b1847f9752) (w 0x268c42d876d0c33 0x60c25983f70e1f 0x22e21fbc06b109e 0x1ac427876d1a3a)) (q (w 0x358c61d478b8306 0x14bc25f8655084e 0x216c1d383f70f16 0x1ac42784b31346) (w 0xa0475643f78306 0x11ec30c878b884e 0x213c4d1885b0eda 0x32d230cc3f700d6)))) (q (q (q (w 0x109c52a885d1876 0xb6438781d30a6a 0xe9c3b683590322 0x60c035884f0966) (w 0xfde1fb86190f16 0x1a244d1847f10b5 0x20f41ac806b109e 0x37442043f787ee)) (q (w 0x12cc2698a9912d2 0x18660c1806b109e 0x258c0e984710ce9 0xd6425984d308fe) (w 0x213c3b683f70c32 0x268c42d818300d6 0x237c1a843f78fb2 0x133444044718cfa))) (q (q (w 0x3540668a7503f2 0x2fb44ae888513ea 0xc844308d2c88ff 0x60c3ec8d2f01b2) (w 0x2dec427461987ee 0x18644d1885b00d6 0x344c53e46198f82 0xb940b38d2d097e)) (q (w 0x7243ec8d2f01b2 0x1ac427861907ee 0x3664d1885b0306 0x216c06c8e771005) (w 0x16b442a43f79346 0xae4726461987ee 0xcd462e826b04de 0x2804749885c8ceb)))))) (q (q (q (q (q (w 0x216c0a387ef0306 0x1c3e06c88031346 0x213c3b686190ce9 0x1f64106818300d6) (w 0xfdc42a81470fde 0x36440189a310b6 0x60c035884f0966 0x38fc57b43f78e1e)) (q (w 0x213c41b876d0f4e 0x1f040c180ff00d6 0x216c0a387ef07ee 0x51e06c88031346) (w 0x5ac0a3814b022d 0xbe441b8b511122 0x1f0406c88030c82 0x12fc4d1885b07ee))) (q (q (w 0x216c06c88031256 0x1ac42784b31346 0x12cc42740d98306 0x21720a3c18300d6) (w 0x288449f87ef03ce 0x92419b83c906b2 0x36440a81d50eda 0x79e035884f0306)) (q (w 0x296a1fbc0f90db1 0x217440187d905d2 0x12fc42d8a371256 0x36440a81d50d2a) (w 0x1866035884f0306 0x3a6446181e71005 0x1db419b82ef0792 0x51c4ce847b10b6)))) (q (q (q (w 0x20540ea86950c32 0x60c035884f01b2 0x4ac2518a4a83cf 0x215462c8065108e) (w 0x11ec24683cd1a66 0x14bc2748825133a 0x18644a088b7028e 0x36440a81d50d2a)) (q (w 0x1f040c1806b109e 0xccc65c406583ce 0x32406e88850fde 0x250423d81e700ca) (w 0x1db434a8619133a 0x60c06c881503aa 0x1960a3806b109e 0x1a4c32d843f1c65))) (q (q (w 0x60c0ea84d511ca 0x1940a3806b109e 0x31a032c0d9102a 0x1a8436880cb01ca) (w 0x1d6c1be86f90dee 0x3400487511b5e 0x24c5198033006a 0x1cf2035c0910112)) (q (w 0x231c1a78d451b6e 0x34fa063c093001a 0x261a06cc00d13b6 0x1d8c0a18a37197e) (w 0x17dc33884f712aa 0xcbc1ac863b0cde 0xcc01a8daf0ee2 0x51c2c4876c828f))))) (q (q (q (q (w 0x19bc2fa80d90eaa 0x18ec3b38359006e 0x24197838111da 0xd46d78771001a) (w 0x38944f340d98066 0x13419a85070eae 0x1d8c31d80d901fe 0xe0447683590656)) (q (w 0x1dc40068009065e 0x36601980351b5e 0x38943aa81c91291 0x13419a87570966) (w 0x23b419580310ec6 0x34004832f0702 0xcc01a8daf0ee2 0x364690876e828f))) (q (q (w 0x3644498ac081b3 0x23b40a38d3f06b2 0xcc01a832f0702 0x1d5206cc00d0012) (w 0x51c69f80d913b6 0xcbc1c088ed06b2 0xcc01a800d0012 0x24c04880891466)) (q (w 0x45c3aa40d98eb6 0x64c0e4816b16a2 0xcc18480c90256 0xc43b1800d0012) (w 0x51e259864105f2 0x1d6c0a38dc90ead 0x51e044876f01b2 0x51c0c1c3a3065d)))) (q (q (q (w 0xe9c1a080930122 0xd43ad803301b2 0x2d4441c88dc828f 0xbe40b58763181a) (w 0x9946a8832483cf 0x13040f38757066a 0x194c32a81f3086e 0x240a38ac11112)) (q (w 0x3643208031001a 0x1dbc01a875b0066 0x79e1ac8a94828f 0x2d545c78b511905) (w 0x16dc2ba43a38ec6 0x164c633871513ee 0xdcc032876107d6 0x141c75c876b1a02))) (q (q (w 0x10dc3ad80370ec6 0x3406c8cdb0eaa 0x79c44943738012 0x32406983731582) (w 0xc2440688890eae 0x194c3ad82f90746 0x34fc0048ae70caa 0x3643208767001a)) (q (w 0x1d520a3c76f028e 0x32406884bf1612 0x1dc469f8309146e 0xd641da838d0666) (w 0x24019832f19ce 0x19043ad8035001a 0x1dbc0a3875f05f2 0x33cc06c414781b2)))))))) (q (q (q (q (q (q (w 0x2447d88f883cf 0x79c3b58147001a 0x34446d875483cf 0xcd469f82f90612) (w 0x3643ad81e70eae 0x1a0c0068009028e 0x51c00680090ea2 0x1d6c01a80330656)) (q (w 0x79c333818283cf 0x24c04880350066 0x60e06c83410eb6 0x7f447c8b430ed5) (w 0xbe40068009060e 0x34fc5e7875509c6 0x339c19883330eae 0x51c3ad800d0012))) (q (q (w 0x36606c818305f2 0x1d820a3c5f10e79 0x23c20c1c7670946 0x60e0c180370062) (w 0x79e560849f0ecd 0xcc0ea849d0255 0x36417b849b0062 0xce424e8558865f)) (q (w 0x36417b849b0622 0x126c0c1432f865e 0x340048ae7065e 0x60e006800903ce) (w 0x140a0f3c0bd0929 0x3914134432f8122 0xec41d682cb06b2 0xd40e388ed0672)))) (q (q (q (w 0xcbc00680090622 0x32409581930ab2 0xc1c0f980310066 0x1a2197c0d905ee) (w 0x2b3c279813b0b92 0x1dbc4528a110996 0x1dac47c86d312da 0xeec3ab8a4f0a1a)) (q (w 0x76c64c8869066e 0xc1c0f9832f0eaa 0x2b0404880890ec6 0xbdc3b3800d0012) (w 0x64c2ac80d90306 0xc401980c90256 0x4ee68c873c80d3 0x36417b80690611))) (q (q (w 0x28544df873c80d3 0x76e044800909be 0x76c33185dd028d 0x76e44280d8828f) (w 0x4ac0c983bd17f1 0x1dbc0ed80c90ab2 0x60c01880331966 0x36c0e3812a83b7)) (q (w 0x13427881db0eaa 0xc401980690ee2 0x1d9c00680091582 0x3a40cd810e80d3) (w 0x43c285849483b7 0x19f2197c0d901da 0x13c41b9c7510d16 0xe8e0068009092a))))) (q (q (q (q (w 0x1d9c00680091582 0x774048850306b2 0x2443b380ed0112 0x340348d3f0306) (w 0xdcc3af43bb81b2 0x24475835b12f2 0xdce1ac80d9001a 0x18040b384430e79)) (q (w 0x12341b387510d02 0x132c1d1875511da 0x140c1dd83590ede 0x3b419780c90122) (w 0x34fc0c184bf0ece 0x2456080d900d2 0x24453f43a3801a 0x1cf42ee807e8887))) (q (q (w 0x59c33184498892 0xeec1b983a30886 0x12fc04880890a06 0x1d9c19780c901da) (w 0x1a469f80d90306 0xd6400680091582 0x1d9c63580d8865f 0x340348d3f065e)) (q (w 0xdce1f58064865f 0xe8e06c81831cd9 0x180c01b80350b11 0x1a469f83a30ea2) (w 0xeee00680091582 0x1dac2acc0d317ad 0x13ac3b0806b0c3e 0x21b424a83eb09e6)))) (q (q (q (w 0x31ac15880370062 0xc741128757044e 0x1ae06c80ed05ee 0x43c08980130d41) (w 0x29ac1be81ad0df2 0x24ac03545f18ec6 0x345c3aa8d890ede 0xe8c3a883bb00ca)) (q (w 0x60c0048ac10ebe 0x1a469f80d9065e 0x31c221406b801a 0xd8c5198e590ede) (w 0x244044835906b6 0x1ada063c0d90126 0xc7c57c83af0552 0x4c27580a3018e))) (q (q (w 0x43c08985130a2e 0x3b403581af10d6 0x34fc0048ac10ec6 0x3640c1800d00d2) (w 0x362034c767065e 0x742a8406b9cda 0x5449140c7931a 0x1dba197c0d90026)) (q (w 0xdf43aa8d891256 0x6bc0d1850b0ebe 0x1bec00680090ea2 0xe8e3b182b10d76) (w 0xebe06c856b1411 0x1d4406c8aaf1159 0xeee1ac800d0012 0x28e42e9846b0e79)))))) (q (q (q (q (w 0x6b40518517097e 0xcbc2d788b10826 0xeec15882250eae 0xdc018876307b6) (w 0x125427984e907f2 0x2b04035886d075e 0x3b403484b90012 0x3469f80d90306)) (q (w 0x19f430b86808777 0x104e01b80310826 0x17243278c3d0edd 0x16c420983cd0aa2) (w 0x6b40518517097e 0xac418988b10c72 0xd641fc80d90ec6 0x259a209c7570a6e))) (q (q (w 0xad439b85f1128a 0xc0418182ff178e 0xcbc209831d115a 0xebc1dd876b149a) (w 0x21b403587510ec6 0x12e424a84f309d2 0x60c69f80ed00d2 0x340048ac101b2)) (q (w 0xd42d485848603 0xec110432f806e 0x1db419787571ab6 0x13cc43683f90602) (w 0x3b403484b9092a 0x2b0406c81831a7e 0x34fc635800d0012 0x362110c00d01b2)))) (q (q (w 0xe8c18e43019a4e 0x364076830112e6 0x1dbc28581ad09e6 0x1d440d7875f1b12) (w 0x2400681a30eaa 0x3b424a82210226 0x60c5608d3f00d6 0x4e4006800901b2)) (w 0x6b81b2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,6899911046515465175184),(16,62870636617056572025176197),(17,574470677118281420653844545669),(31,255044967790932804413021413417),(37,102261359853597),(38,139653010686105),(39,59243748495756043683463301),(42,468429892825489444),(43,7416370333286044696709),(45,65289410679057909309145233),(48,70126147119322284827148440),(49,900803498022609028),(50,1884262),(51,900812294652502148),(52,15034155143),(53,123155503964247),(54,69218235057809073017856133),(65,38387232159456449800847398),(67,1824000733125787664),(71,6044420535704043279741769153282083),(74,34088820334630),(75,11878801470),(76,95668115996806),(78,8389361700),(87,900812295256481924),(88,8560118005452542083217),(97,562992838737354807),(98,11788391926418074075545604),(99,3984965150914137309189),(103,3246811622151735681029),(108,1105974),(122,84023517550922875531362322),(125,10805772439),(126,7379517376985113370756),(131,400856105125077017),(134,8523427186985137283208),(139,23576451766402976143622173),(142,257520848090868980952139612177),(145,1765480330611736622),(146,571992890763608088),(147,3726593608951045267472),(156,1220663),(157,1153060606519386247),(163,9334894769546114334855),(166,68725986590749),(167,23576451838468267098488853),(168,1630311),(169,7010591510957521100953),(170,58337570657900681810321542),(173,1135012669750247465),(181,549474892626935839),(185,571991241227755547),(187,572024226845179935),(193,1106009),(196,10403119255),(198,15034212507),(207,3246811620502199779345),(210,35736879603729),(217,463924094242054217),(218,237708063293524588113074257936),(219,237708063957665923211175624720),(237,3579064697305511960596),(243,423386749323091987),(244,486445941138989076),(247,8486358060652213633174),(265,125355869667493),(267,69825498669118),(268,106115422937242),(279,14290783158438320202267231978667524112),(280,70124191579785292424700040),(289,819750800968704165),(290,139654956556414),(291,1035927981531652258),(293,2029367055030205849622),(294,10847144907794593128457),(304,2804229396312455528452),(313,3910916932851065831428),(314,68726255485005),(321,129205569806511),(323,77078356111406828315222185),(326,128655344099495),(329,68726725287965),(331,102815948365981),(338,229698975769468932),(343,572024226845179951),(350,126455314186407),(353,125905692557461),(363,58337570675921678262050950),(364,97318390186118),(374,69822587350213336656715910),(378,1153061709319864544),(400,6899798442230055862412),(403,1148520721666203814),(406,96113107829002038864691246),(426,12550750364),(427,1148520721598988442),(438,14610172621787475927056),(441,126449676263495),(442,842268248611332230),(445,6899870508621260685452),(466,125907840114851),(488,468429893161000965),(492,905329089559953472),(495,31435797881068563074351128),(499,125357748953229),(502,179226167279687),(503,179227241021511),(504,179227241136199),(505,1638599),(506,15436677319),(507,869299193969369241),(509,106115422937258),(514,120960775135268),(520,534852968530387177594783252633),(527,1824016129241759820),(528,7121298996998213705881),(530,4685869354374750511129),(531,1917132),(536,70126220726139199461548168),(540,4021804581567745728538),(544,15571132617),(545,104466155274375),(547,61963942288379895728021637),(548,9335119933583020580996),(550,139654957072510),(551,21103644608691702721597055422102224912),(555,572025879065534519),(556,10182760370069404033028),(557,4056937535863762914958918949142660),(558,224852409786389),(563,1513254010118275088),(564,29017208394613596604317712),(568,1153061705091604636),(574,1008921229187940496),(575,4612140924874397122589),(578,60480052568134),(581,8154348190872022229128),(590,1220658),(592,4685909894469454659609),(609,4685909893919765954589),(620,1153061708111552695),(621,1053966022695166087),(622,140754468741277),(626,887268507200036900),(627,77378373740823016067301510),(631,3579082731499056005151),(637,869299193969451174),(638,12913288357932669026334),(639,12913288357382577635358),(641,15034212510),(642,17047478430),(646,26642554909),(672,14499618279578013556770),(674,468430992672432175),(675,65288783422201560281809029),(677,140203236311209),(684,55528692850693),(687,139103590490276),(688,193140711054053807001964789769),(690,1044961021390069924),(695,9335110950025614958756),(707,35738087776304),(711,463926291855884326),(737,139103590645953),(746,77378373740818617752297606),(754,32947139699609123953123365),(757,1139541013557977260),(765,1648378493627318318),(766,1648386740300103726),(774,1144045712696983726),(776,4058752127208773902383),(781,571991241227903023),(785,572010484225024059),(786,9445602263284059472006),(811,4612172464368527310916),(816,6778806313),(818,584366036113370907830417334406),(844,3689528979070252105732),(845,1751958535203831884),(846,216056316706820),(847,27202085455049552476389380),(848,218255339962372),(849,212942311331950671283905249284),(850,1806001730732277836),(851,1783468336479453200),(852,224852409729028),(853,55617340003333672759754888),(855,6778331156),(856,3252489),(857,436896994691325960),(858,1751943139087859728),(859,1765453937969971216),(860,3219733),(861,1805986334616305680),(862,9408708776785840775321),(863,1842015131635269648),(864,1254504710997364850692),(865,3219821),(866,3252501),(867,3350805),(869,3252503),(871,3350807),(872,3219739),(874,1144045712696983723),(875,3350811),(877,1031443075883933894),(878,20771398479256600583512382829347618820),(879,3219749),(880,3252517),(882,3252519),(884,3350823),(885,3219755),(886,4685738737340166479893),(890,3350833),(894,3350847),(895,69823350923296),(896,16980345005),(897,3252549),(900,3252551),(901,3285319),(904,4095636605957378244654),(905,9445795944459469922480),(906,32040076413534073967443996),(907,1769972933713313868),(908,1837526928123871308),(910,572010483352526877),(912,6789226070776797757576),(914,126456052408487),(921,13355991172),(924,3837386668332527419400),(926,15705145479),(931,57181383229481),(934,109962035494984),(935,92369849450536),(936,139648849444990),(938,89070911914012),(942,4685909893919766347805),(946,139103926198300),(948,274854729019146898384798203934),(961,1135035763789889564),(975,128656551936028),(988,128657692524572),(1000,436900846807654432),(1010,328789163828871193),(1011,1134996177076527228),(1020,1031434828875374745),(1021,9445764404414980137129),(1030,204819),(1038,423386749323436063),(1046,8560230603689764896913),(1048,8523427187535362990246),(1050,139100771549212),(1052,67077525037106),(1053,16912474191),(1054,112162938249389),(1072,1031419433027993733),(1073,15033630809),(1074,15034024025),(1075,13422567513),(1077,436897548205482015),(1079,257520848017082000808675057681),(1080,4058752127206357917737),(1081,8523224525002375504008),(1082,335907),(1083,71333670855769177309012108),(1084,2877912777171883245584),(1085,8389492795),(1087,118761014403205),(1088,32039854985043495507607556),(1089,16980345025),(1090,450580),(1091,2072813),(1092,483364),(1093,1153061159563534462),(1094,77379960349964539169898641),(1095,1153027620230996128),(1096,483348),(1097,53330676531225),(1098,6778404905),(1099,8560118005452541993105),(1100,127558718169252),(1101,463904850171019305),(1103,633902376256387104910263689350),(1104,125355198283876),(1105,572013781484757033),(1106,4612122919274195189789),(1107,18278994567686642974711633671136460816),(1108,8707655931444088512657),(1109,14832083052),(1110,4058752127205888016406),(1111,70126146975197199670255779),(1112,193140408490553001469529890820),(1113,130300651741276),(1114,129757943210021),(1115,126457260343401),(1117,574474000999981850562608422937),(1118,15905824890),(1119,13423018073),(1120,37935567306776),(1121,869299743993495686),(1122,4058752127208773836841),(1123,16980476061),(1125,255039224433914812507084685316),(1126,436900846807425041),(1127,129757741818020),(1128,1941677),(1129,698125016612954162),(1130,129757741351045),(1131,129757741351061),(1132,6899906537417474179206),(1133,17181941917),(1134,32039854985043496313012240),(1136,9445804950007913652393),(1137,1049448671051579432),(1139,8412440461270913384512),(1140,1157564200911634496),(1141,102265454100538),(1142,105563988983872),(1143,129757943210185),(1145,127558718398628),(1146,1044961020786090153),(1147,125907571679401),(1148,11544051844),(1149,140754468774061),(1150,11879653440),(1151,1153049062788432048),(1152,68010047216041584393093256),(1153,17181941933),(1154,16980123821),(1155,15369576612),(1156,96768634470540),(1157,869292046204256390),(1158,218259836313618),(1159,8560158545546373832840),(1160,869295345141883030),(1161,32040260867457414976544786),(1162,7969849226587675009158),(1163,1008895387241717856),(1164,105015240040582),(1165,7010591510957722460310),(1166,106114751643782),(1167,1153061708312879287),(1168,56631627382820),(1169,3691282452),(1170,67074169061402),(1171,8560118005450527997989),(1172,495452590638030889),(1173,8389361723),(1174,97318121750662),(1175,30529029805962833669799940),(1176,68725650989081),(1177,563005483993301021),(1178,70126146975197199200444552),(1179,17181941931),(1180,1031425481348817032),(1181,7010586999660439797894),(1182,8560118009301034098824),(1183,1148524020670529670),(1185,3246919708542524096529),(1186,14462598670296438546457),(1187,1031445275444060308),(1189,6899911046515867852950),(1190,140200283332778),(1192,1148520721666203798),(1193,12550676639),(1194,572024229395619902),(1195,16322195845417702990692356),(1196,55617007930405251917725829),(1197,68010047053911997807755400),(1198,8389353501),(1199,9371810715761507786807),(1200,93469495549991),(1201,1148522920890466438),(1202,102816619552941),(1203,35736275525641),(1205,70126146975193350909665413),(1206,1148557008569901229),(1207,869299194036560032),(1208,9408708775135029731462),(1209,8389361715),(1210,217903743633500854668237119492),(1211,130299040931876),(1212,69822948237334),(1213,725165861937872960),(1214,9445881511201578803369),(1215,69825297104947),(1216,38387896057574077273251861),(1217,3837319124235667931153),(1218,70125113998057619821199513),(1219,8523849836),(1220,10872717398),(1221,680100174488068169),(1222,59380540940324),(1223,77380661335255885706281094),(1224,1148522920622030982),(1225,140203236270263),(1226,1044945627757355141),(1227,129208187396292),(1228,129208187412646),(1229,1351730),(1231,8523265057397478129798),(1232,129208187412678),(1234,140754468774108),(1235,127558718136453),(1236,127008962584740),(1237,797232802361991302),(1238,193137991266184148706750873616),(1239,311984466277949306299178270736),(1241,3800358072196287201288),(1242,10470252695),(1243,8389492835),(1244,563009334029361188),(1245,69823915520289693616095396),(1246,1143983578275848215),(1248,65288783422205408773832849),(1249,4612172464368527310884),(1250,12483518615),(1251,507612846983299100218003333244),(1252,1031419433833488524),(1253,855785096552456355),(1254,9445795925764081000593),(1255,455615133428830169469295992983),(1256,1062976521021759652),(1257,11073372180),(1258,3246955742287815188500),(1259,436889298781052953),(1260,69823350890537),(1261,35738288889881),(1262,1783483732595425356),(1263,129757876101284),(1264,53330676416541),(1265,1040435979876753577),(1266,14966800539),(1268,3579082729849251667993),(1269,869292046472691846),(1270,463926292795432998),(1271,391847256133091353),(1272,55529028526100),(1273,193135270555792614949463916548),(1274,450596),(1275,31133492715770148257153028),(1276,68725986533401),(1277,855785096552505513),(1278,31435650374687562276347921),(1279,9445602263284059447430),(1281,684616966711205912),(1282,139646433173529),(1283,391848905669009433),(1284,3691298838),(1285,1044961020786090148),(1286,9445800448059164459184),(1287,68727664812061),(1288,68725986779165),(1289,8265132246904217993364),(1290,995381289220677764),(1291,8560118005450527998002),(1292,1254504710997499092996),(1293,6789226069122295193670),(1294,70125113957525223174881433),(1295,65591346981557735961862278),(1296,869299743725060230),(1297,8117346601489669456017),(1298,69827377741886),(1299,436899197540294726),(1300,8389361684),(1301,3800358068347996520473),(1302,1040434329870999715),(1303,6899875012220888047756),(1304,139101107101760),(1306,9445602264933326987424),(1307,8523849820),(1308,71335072974976156246933652),(1310,62870636635070971071570060),(1311,58337570702943275355152518),(1312,100066430844982),(1313,860244157367992361),(1314,7121303500597303394344),(1315,869290396399935622),(1316,455617248937982695422675853320),(1319,6778445865),(1320,9445602257235738886297),(1321,9445804951657180954797),(1323,6899870508621260488837),(1324,9445881510651823202480),(1326,1153052360249286801),(1327,14610172622886114959385),(1328,56629010030633),(1329,125355868626981),(1330,58337681378905767789461656),(1331,237713202408993703785947955224),(1332,3247018808627597598759),(1333,311984466314865314643757482000),(1335,1153061708111863998),(1336,193137990638882247014594314256),(1337,38388006913699797597888530),(1339,9408902454662783312048),(1340,65288857168646558186635400),(1341,77378373718300619548393624),(1342,8707655931444424056965),(1344,571993586896374400416123781254),(1345,1153052361323290800),(1346,1026913084218056728),(1347,69827377856604),(1348,140754602787006),(1349,129205368479917),(1350,65289410679062857581273236),(1351,1153052362330144817),(1352,842274846553735320),(1353,1639370194458206284),(1355,1058441031329284259),(1356,104466155413667),(1357,5719941592802364574673127533150226),(1358,9445602261084029558918),(1359,1076417492459208742),(1360,1058471818326024355),(1361,1148524020200898694),(1362,544741980111179018510761607189),(1363,106115087179830),(1365,391843407506751513),(1366,26642554900),(1368,423386749323370521),(1369,15089873544343584096289),(1370,495453140528439334),(1371,31435318297265438485389329),(1372,32040113316027771239383056),(1373,262473817026211143487854886916),(1374,89070643478552),(1375,138549337817212),(1376,123156175028320),(1377,7527136376017900625984),(1378,108312365498509),(1379,4161200166),(1380,4161200150),(1381,1026913084486492188),(1382,55617303037778584380014728),(1383,1783494179163848733),(1384,62870636635070970534658181),(1385,21103969149531002270681780360933687300),(1386,67077390770226),(1387,140200283398314),(1388,26642636804),(1389,7416383839136856023180),(1390,109961364119641),(1391,123158725328985),(1392,636372513937346227216120504460),(1393,1144024266716463193),(1394,77380661164109754017226886),(1396,7563944286425543966854),(1397,29319845722916824132354077),(1398,7121298991500185829529),(1399,15705350341),(1400,842273747243442339),(1401,6789194545579271716903),(1404,1769948742108233732),(1405,12215083159),(1406,1026943871617933408),(1407,32439284391977),(1409,193137386508090400267556749316),(1410,864726316518416407),(1411,140754602672223),(1413,163859),(1414,4685752250338071846933),(1415,481919248948936746),(1416,3837107435809445978117),(1417,3579064680812099280904),(1418,3579064689608527872017),(1419,38387305919409498479771664),(1420,1071984270166532259),(1421,463926291654434857),(1422,3763460089245669244944),(1423,60453153633449323260231702),(1424,572010484828979259),(1425,128656552149046),(1426,1008892082800304153),(1427,1040432681274597528),(1428,680091923922452488),(1429,864780199165861952),(1430,32039854998555396720361488),(1431,59380540940329),(1432,14610393306415957008400),(1433,77075773301490041740353689),(1434,128656552230976),(1435,104465886920727),(1436,122601452789782),(1437,1062976521022054601),(1438,15906676860),(1439,831925026319285443900576366608),(1440,15906218108),(1441,139103590645933),(1442,128656552034344),(1443,8301818548575708356694),(1444,69827175915551),(1445,25993897523213369436422148),(1446,2576168109073645564602134200680478),(1447,141304223744064),(1448,35738087710761),(1449,141304223498319),(1450,35738087579673),(1451,53332220174368),(1452,141304223744096),(1453,7121204404911619604625),(1454,468430990793293859),(1455,3837251552646923583513),(1456,468400752277372933),(1457,53330676531229),(1458,67074370527258),(1459,396351403905458196),(1460,1053968221651796116),(1462,14462819353826146312208),(1463,127008962355369),(1464,16980484196),(1466,139104127287360),(1467,138554170245244),(1468,32439284260889),(1470,35737819144217),(1471,55616971036922052972101768),(1472,3837377657284981891077),(1473,628940037776913478527738871934),(1474,51987721358538431929761808),(1475,31433584114150981452881941),(1476,67073565040675),(1477,3579064697305511960584),(1478,1157550457016320096),(1479,35736879570961),(1480,3246847647099859902472),(1481,4021867644610805350476),(1482,1819489437118480400),(1483,463906499706937385),(1484,5638727773255976118991888419274760),(1485,125356808290333),(1487,1071983718397567139),(1488,571991241227771935),(1489,2109588495269298967992738181750792),(1490,1148545463832084614),(1491,140754603040990),(1492,572025878998425662),(1493,499956736397221924),(1494,436899747295649815),(1496,8707732492637753811089),(1497,1153061708313116735),(1498,572010484828954679),(1499,67077659254834),(1500,563003284097572889),(1501,572024230268117079),(1502,1153027620231028896),(1503,3837386668332997222408),(1504,1153061708111503543),(1506,4219248810406530747288944932692101),(1507,216057726263300),(1508,215425142586392244015402713092),(1509,1058448727910678691),(1510,572007186361409606),(1512,38387305919409498479984711),(1513,69823350890518),(1514,1416248422593385538386968887930174970599284752),(1516,8707854107422362206348),(1517,3173164278886158188548),(1518,53330676531231),(1519,53330676473887),(1520,58337570657900681810362502),(1522,16980418753),(1523,125905692565638),(1524,3579064683011458121748),(1525,119687235224578136406892576),(1526,8389484645),(1527,463919145969852438),(1528,463918595274367001),(1529,7099155351487940967603626408411166),(1530,53330676416537),(1531,4685909894469522219088),(1532,9445872429777638064160),(1534,4058752127208774099017),(1535,896268008799526934),(1536,572010484828921881),(1537,69826371108955),(1538,65289263105101471140708485),(1539,1876169),(1540,5054876298941544603718),(1541,38387933023129164310626320),(1542,53330676359185),(1543,1787984582302801971),(1544,125355869667365),(1545,1040435979809530006),(1546,240189082819596848264777154576),(1547,729669461498568728),(1548,10256632915856673923093),(1550,108308875485220),(1551,4612122919274195165209),(1552,314468809833471633321965903888),(1553,1220644),(1554,1351829),(1555,7969822190145161535621),(1556,1351700),(1557,65289410742128095838478472),(1558,218261246197764),(1559,55528088870931),(1560,855785096552390815),(1561,59380608049188),(1562,23575750736078931868385284),(1564,26642513945),(1566,140204713017564),(1567,139104127090728),(1568,262472608100391528860559532080),(1569,3914960668636651497293875316981847),(1570,70730610047152242583347334),(1571,35738289102889),(1572,119688268305301608740798540),(1573,14610384323408709820494),(1574,3578997148809330630676),(1575,8389402715),(1576,7969862735736215904406),(1577,274855635270704175494994214916),(1578,68726725288027),(1579,8707903660212201382022),(1580,1031445275443667077),(1581,8389492787),(1584,193135270740314107678650736649),(1585,15571132580),(1586,3800452665933491150870),(1587,418884799030812742),(1588,68916889186254533269102740),(1589,47832917008409),(1590,1008895387510153312),(1591,23576451842971867531247632),(1592,3355762723),(1593,9445804952208480247977),(1594,549499084701319205),(1595,463922444571959369),(1596,436900846807162889),(1597,140754603008159),(1598,140203236565190),(1599,9445602257235738861721),(1600,17181941995),(1602,16980459741),(1603,923333042709495965),(1604,990887036516016261),(1605,17114341551),(1606,11216075287318893994000),(1607,17114833116),(1608,218259836411922),(1609,1134975279509479447),(1610,57181383196708),(1611,26642554905),(1612,237587),(1613,309521885896230007989437317190),(1614,7969822189595405746312),(1615,128658431582413),(1616,140203303690406),(1617,8523220017553987543176),(1618,65288746528717261757423752),(1619,38387453524891685003911241),(1620,8560081976655388672039),(1621,3579064711051554848799),(1622,7416383844085396471847),(1623,108312969625734),(1624,1040457419346722981),(1625,69827377766429),(1627,534850550051423522048869318800),(1629,1040432681274597526),(1630,396356901530705925),(1632,1148520721666203800),(1633,70125113957525223174865049),(1634,3468384250457588424743),(1635,572024229395415071),(1636,391847256401567769),(1638,8449514110450958409861),(1639,9445602263284059660464),(1640,31435871735624143573909512),(1641,117269383594356077916061712),(1643,8449545644995675234437),(1644,572024229798092847),(1645,3959660569),(1646,70124486732196270763475077),(1647,8560118007651766509701),(1648,8560118009301034123397),(1649,127558718095469),(1650,1148519072331587753),(1652,684603773108674584),(1653,3579064709952177381396),(1654,1153061708312830135),(1655,69827377872990),(1656,101167352037535),(1657,6778478633),(1658,262473817026211141840735059986),(1659,31435650374687562141933576),(1660,14610384323408374276174),(1661,56524071293054690513903766),(1662,3579082729848782200849),(1663,6862873412388811972632),(1664,1040457421293019305),(1665,842274297670394025),(1666,869297544769233062),(1667,574464631308560197744541761668),(1668,70125077104573321095487640),(1669,756674562896945192),(1670,140754468773981),(1671,396351403905458184),(1672,139653681873022),(1674,35738087776288),(1677,7969822202239789465736),(1678,104466155430061),(1679,8486358060652280864936),(1681,128656552181818),(1682,15705145516),(1684,129208119943341),(1685,4612176966317343219737),(1688,218255809880082),(1689,57181383196713),(1690,990879889489076364),(1691,8264825960891494703128),(1692,68726255525965),(1694,20771398479259925572409317614447378436),(1695,89070643503128),(1696,140200686084266),(1697,1153052362061488304),(1698,130307900031163),(1699,6899875013320668119180),(1700,833265997897244821),(1701,30829600855720030204215300),(1702,129208187396260),(1703,3246919708542926790664),(1705,4649079464410648657936),(1706,2877912777171212115984),(1707,14832099453),(1708,2097405),(1709,3579064689608527888401),(1710,69827176415279),(1712,842273196816441398),(1715,1220667),(1716,69822948237350),(1717,66498447125092136012382340),(1718,38387195193896963911598121),(1719,17181941965),(1720,2416156697),(1721,572025878663061566),(1722,8707800064226497896588),(1723,923325895078477964),(1724,864791745044725912),(1725,145687572529156),(1726,1783485382936789068),(1727,140204712960220),(1728,129757741613093),(1729,38386973837479376142655527),(1730,139104126050324),(1731,8188084283),(1732,140204712665245),(1733,3800425643785031442457),(1734,30239120105491),(1735,8523628603),(1736,94568469176341),(1737,15905841277),(1738,140754468774093),(1740,66497819940297229514997894),(1741,544751954856225219438200324230),(1742,247725469846380563),(1743,125357748199465),(1744,515043811100873989199422914694),(1746,1351739),(1747,140203236073638),(1748,9297978736455878959163),(1749,57430765657765662059315344),(1750,4501496505172345896986),(1751,1148520721598955670),(1752,31435502800738821360656454),(1753,8264979114614571147327),(1754,1153061704890245231),(1756,1148547113099509926),(1757,127006882062505),(1758,1148544911861538985),(1759,7084405508850257690774),(1761,14832082995),(1764,1148518521636069520),(1765,1044962120432017571),(1766,7084410014100092207265),(1767,1153052362330144913),(1768,12483739699),(1769,123157516910612),(1770,69822255308815611099938950),(1773,783714856385847430),(1774,125907236135076),(1775,3689528980169965060100),(1776,869290396399902854),(1777,129757741424773),(1778,9445881510651353235601),(1779,7711207445555250249796),(1781,14610384314612012662860),(1782,8781713156152967176329),(1783,15705284765),(1784,129757741392036),(1785,5354813653491273922465216791248900),(1786,140203236188329),(1788,76166901865131320346353684),(1791,729669461565677654),(1792,38387896255756103330775116),(1793,69520614028083886188363798),(1794,1134976933408022623),(1795,2072733),(1796,1004385735937810502),(1797,129758077427876),(1798,3691225113),(1801,8264983613270490382432),(1802,864793944135016512),(1803,1004356049123549201),(1805,69825498456095),(1807,9445777926760882086064),(1808,14610172622886114959389),(1809,396364600192524310),(1810,572000037991948317),(1813,7099155359951454758604055366582294),(1814,819749694543822873),(1815,468429889805295624),(1816,743181909983707269),(1818,16979959965),(1819,4612122915974116876317),(1820,7379400247656378327068),(1821,463924643527991334),(1822,9371729704300569567366),(1824,309508586273183539191775297552),(1825,8117405148834849521804),(1827,102266125131899),(1828,77378373727311667160940678),(1829,125355869315179),(1831,572013784035156041),(1832,92919605436553),(1833,819749701523349529),(1834,257520848090868980952139595793),(1836,2535541388632694724605089060954128),(1837,55617339989819574940057736),(1838,752158319288533062),(1839,55616823408919120069165201),(1840,130307497394240),(1842,3837386691973973581859),(1843,314470018906865200539743010832),(1844,396364600662204435),(1845,252568181017997329591599218704),(1847,15906472107),(1848,105559089479705),(1849,90720179519637),(1850,563017030409011237),(1851,8389435451),(1852,15705120965),(1853,584378730055887329916898869382),(1854,4021714505177285935108),(1855,69824223387703),(1856,15839568073),(1858,1941733),(1859,139102986108952),(1860,189330961440559142394072351289112007507281794081947666),(1861,59380406493220),(1862,4685909892270431715350),(1863,14832083066),(1864,842262751053283352),(1866,9445804950007443751057),(1867,68726658211932),(1870,2211040168855196266694229803286532),(1871,30528587003027625219530777),(1872,105565599039524),(1873,3579064707200713932817),(1874,8227711776020429873174),(1875,1153061707843068087),(1876,1067479018654507072),(1877,129757741654036),(1879,12483739684),(1880,563009334029361193),(1881,1026875694313054231),(1882,1008927826593251472),(1883,77378373740823016268570758),(1884,68726255214629),(1886,69822882502617717389164697),(1888,1351735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2470668 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d9a110c0470e71 0x138439e406b80d6 0x10242d383728603 0x9a423280a10b16) (w 0xc43b182cb18de 0xcbe12480d9006a 0x39a418e83eb0459 0x1b9406b8005017a)) (q (w 0x6c435b86a70d72 0xd8c19783b113c2 0xc1c0a781f30032 0x3fc3b182490612) (w 0x21ac17b84b50ec2 0x1a4035876711da 0x24560818301b2 0x31f43b5432f801a))) (q (q (w 0x36401b8a4f06e7 0xcbc3ab803f0eda 0x12d43b08ac10ec6 0x240c180690ece) (w 0x1ac06c804d001a 0x293c1b9876c865f 0xdc3b186dd007e 0x340048cb30ea2)) (q (w 0x132c32c86550c7a 0xc2400c895d1932 0x3640c182f7060e 0xb844dd876c86e7) (w 0x1d5c71d876b066e 0xdcc0fa81e103f2 0x132c32a863311f2 0x340048ac1006a)))) (q (q (q (w 0x1ac3b384b50ec2 0xc1c0f9832f00d2 0x1d421b9c0d905ee 0x2f424a84f118fa) (w 0x7d43b6876b0d82 0xcdc3ab803f149e 0xdcc3aa81c7159a 0xc2418380c90032)) (q (w 0x24401b80310ec6 0x340048ac10622 0x1d9c25a876101fe 0x60c17b806900d6) (w 0x1cf2034c32f01b2 0xc04048c16700f6 0x34d422488c68603 0x22400481c709c6))) (q (q (w 0x1a1c6b7813a86e7 0x51c4758bb50ea2 0x1d6406c800d0012 0x340048ac10286) (w 0x1a43b7832f0ece 0x36417b830703e6 0x4ec1b987548277 0x2419780690ede)) (q (w 0x962034c06b001a 0x18e2035c2570142 0x4ee45683130ae2 0x64c0ea8d1511d9) (w 0xc2425980c90256 0x240198cdb0ea6 0xbdc0348031001a 0xcc4ad414781b2))))) (q (q (q (q (w 0x27940b043138062 0x1d440e7868d0a5e 0x3b450389790ebe 0x3643b383131a7e) (w 0x23ac0a3875509ae 0xcbe0348009001a 0x36e42e48e0b0ed5 0x1db432981f31d72)) (q (w 0x1dbc6c586411112 0x25e43af87511b12 0x1d843b380ed140e 0xd425984b11a7e) (w 0x3640c18069006e 0x2400681470eaa 0x51c6b3832e828f 0x51e006800911d6))) (q (q (w 0x2402197c16d0759 0xcc06887530966 0xc4a1b9c0c90062 0x2a2c18043a38966) (w 0x1d9c6358359039e 0x1d541d18d3f028e 0x324004875f06e6 0x3403482f70612)) (q (w 0xa241a7430181b2 0xd64180807f0846 0xe8c69f876718d6 0x24c04484d702ce) (w 0xdcc3aa81cf0192 0x1a406c82f70612 0x51c3af8009001a 0x12cc06d831280ff)))) (q (q (q (w 0xf14170833c8113 0xd642214289878e 0xcc0958193075a 0x3443a984b30062) (w 0x343aa83090192 0x36417b807f0012 0x1372004c069028e 0x1cb471540338d0a)) (q (w 0x15cc2b5869d0276 0x2df418e8497044e 0x34fc63580ed101a 0xc2418380190112) (w 0x141c00680330ede 0x3640c182f700d2 0x194333800900fe 0x1d9c01b80351b72))) (q (q (w 0xcc73f87708067 0xce03f80d90ec6 0x994076824b0ead 0x34fc19d82cb168e) (w 0xc40c981c90762 0xe9c1888093006a 0x2417b830703e6 0x3406c807f00d2)) (q (w 0x340488758801b 0xcc26d83090192 0x36403482f70012 0xbbc2d686308013) (w 0xc626f865a801b 0x192019c59f00c9 0x159c1fa403590e6 0x1a62b3860c806f)))))) (q (q (q (q (q (w 0x19203fc60300c9 0x160403240898afe 0x24e2c180648123 0x91a06cc58900c9) (w 0x159c392413b8ace 0x60e2d28064828f 0x16ca123c5a100c9 0x16a4032424b8ace)) (q (w 0xc4e2d180648603 0x1921b9c5a700c9 0x17fc032423b8476 0xebe30480648747) (w 0x1921ddc60500c9 0x8d4032423f847e 0x8e611c8064846b 0x192120c24100c9))) (q (q (w 0x26a40324287850e 0x104e52c806487eb 0x192221c567116d 0x29dc0324449973e) (w 0x11ae59d806488cb 0x19226dc99f00c9 0x31ec03244dd98fa 0x15ae4ef806489d7)) (q (w 0x1922b8c99900c9 0x263c032457f9502 0x160e5d280648b03 0x1922c2ccb100c9) (w 0x34a40324589945a 0x168641880648b3f 0x19215ec5670579 0x264c03245a39b96)))) (q (q (q (w 0x169e53780648b4b 0x1922d4cdd500c9 0x31cc03245af96de 0x17c66f280648b67) (w 0x1922ffc9e300c9 0xbb40324603964e 0x181665d806485db 0x1920f7c56703dd)) (q (w 0x159c68f410d821a 0x18366dd80648c13 0x192218c43100c9 0x2c6403246179a02) (w 0x187e62b80648c33 0x19233acc1300c9 0x268403246859176 0x1b4e65180648d27))) (q (q (w 0x19236cc5671c05 0x328403246fb9b7a 0x1c966d380648e1f 0x19239bcdf500c9) (w 0x274403247399d7a 0x152e2a580648e7b 0x1923a9cea700c9 0x159c36a40658e26)) (q (w 0x181c1c7867e8acf 0x3e004800e8dab 0x156431f81f91a79 0x25cc32a8659060e) (w 0x2fa2389cbed101a 0x2d24289475781a2 0x2a9c3ca475989ea 0x1e523afc7e10eb7))))) (q (q (q (q (w 0x35d23b0c7df1ac2 0x2f1404c476387c6 0x111c151887704f2 0x1d409e815913d6) (w 0x566004843d088a 0x2623b3c3ed16b9 0x2446140998012 0x1db600488d88ed7)) (q (w 0x24723b7c009113d 0x2416c47718012 0x1e2e004893a85b3 0x24fa3d3c00912e1) (w 0x244b147c18012 0x1fbe00489908fb3 0x2882401c0091231 0x2451f48158012))) (q (q (w 0xb5e00482d6904b 0x24b2418c00913d5 0x2426d48378012 0x21060048be689b7) (w 0x15fa423c009148d 0x242c0457f8012 0x160e00485828b03 0x2a8a427c0091355)) (q (w 0x2457248558012 0x2176004890a90b7 0x16a2434c00915d1 0x246f045a98012) (w 0xbb600482ec90d7 0x187a436c0091229 0x24622461f8012 0x21de0048da090e7)))) (q (q (q (w 0x271a43ec0091b31 0x2475b489d8012 0x22de0048cae913f 0xdd245cc0091bb5) (w 0x245f043758012 0x230e0048e7a9177 0x366a464c0091c79 0x2433248d98012)) (q (w 0x175600485d48ccb 0x27fa312c0090c49 0x2427348df8012 0x556004815489cf) (w 0x2a72472c009143d 0x2472448eb8012 0x9f414b83548013 0x227c0df883086ab))) (q (q (w 0x3b44bc489f89ce 0x53e197814e91e3 0x2564197c0f90131 0xcd411d87389203) (w 0x242e19a85fe8e73 0xcdc1db815310b9 0xf2c1798814876f 0x24661998915878a)) (q (w 0x205235ec38d0d79 0x21aa48ec5ff00b2 0xe2648c83c30712 0x2466782b7109d) (w 0x8661c0834f0432 0xd419580391651 0x1fbc1d042b78476 0x373c0c887d90576))))))) (q (q (q (q (q (q (w 0xdcc33d86790c52 0x30d40da43a180fe 0x6541d641b5905e 0x134431484f86be) (w 0x231e46387a290c7 0xe9c0268cdb0f0d 0xd742a283aa925b 0x213e29b884f024e)) (q (w 0x1ffc496868305e9 0x24b671a87a30bce 0x24ee10582051581 0x24b43318c850ade) (w 0x21443ea85e705ca 0x179e06889d48adf 0xbd64298b5905e9 0x20bc17a8e25118d))) (q (q (w 0x21442b788870f7a 0x15be29b8d8e85eb 0xbd442889051021 0x16440a878a85eb) (w 0x231e02c813090a3 0x32122d0c23b0b41 0xbd43ea49059a8a 0x866198821885eb)) (q (w 0x23ba496c0d11ba5 0xdcc04948ef848e 0x250603f8678927f 0x1dc24a4c5df0ad5) (w 0x256e1c4894f837e 0x23624b1c0f9196d 0xb5c4188291027a 0x25a603f867a91b3)))) (q (q (q (w 0x1c3a4b8c63b0cdd 0xcdc50e470f8066 0x7cc2e4856a92f3 0x26460a887f8931f) (w 0x264e19b81c70791 0xc9a4ccc2b50bf9 0x6244a8499d8436 0xfac421435786ae)) (q (w 0x2686645886a933f 0x90a26dc1d109b5 0x1dc42c049a38572 0x1f022c0cc8b09d6) (w 0x215642a83c303a2 0x20824d4c1d11381 0x8d439249ab920e 0x26c61b38ba8846b))) (q (q (w 0x194a4ddcadf021d 0x34418486351a56 0x1f5447b89ba937f 0x2b7c08a49bb81fe) (w 0x5e443c80a111ee 0x1f541d883ad0556 0x21344dd80ff0492 0x1e8c068882f137e)) (q (w 0x22624ddc2f5164a 0x22663ea820d0b5a 0xa8614085db0541 0x271e53e8e6f0531) (w 0x1f524e8c7d500ea 0x39dc3ff49df9c26 0xbd464389d113be 0x1f541728899109a))))) (q (q (q (q (w 0x26ee3ea893b1376 0xa724e8c93b0fa9 0x282c1338ac5051a 0x24e42d68d4d00b2) (w 0x16c466149e385ca 0x39dc6f8884c93cf 0x190432985c913a2 0x2524f5c2f50ffe)) (q (w 0x2563ff87eb1b66 0xdea4ffc0591b91 0xa5c560895900ea 0x14c5604a018faa) (w 0x38c18e821b04ca 0x11fc3d182971402 0x9243ea882f05ee 0x26ec3c382f513d6))) (q (q (w 0x27b44214a0193a2 0xe5c193890b0436 0x279c4108a010fd6 0x1f5417289eb13a2) (w 0xe9c4dd8787009a 0xc7423f8a1893a3 0x27d4184801903f2 0x280617b82f5105e)) (q (w 0x7e400c847f0d81 0x86c5004a1993ea 0x274419a87eb0492 0x28064dd8787109a) (w 0x187404c88b915a1 0x29f4134832106f6 0xa5c560805300ea 0xc24064847f0f46)))) (q (q (q (w 0x27ac124882f1402 0xbdc17a87d505ca 0x21344e883350fd6 0xc6a23fc9bb0f0e) (w 0xbdc4fa8309029e 0x1f5449d847e829f 0x210c4328cd088ff 0x1f5230ec8210b26)) (q (w 0xf94560493b8536 0xb944f5893b04fa 0x8342d68a0b0bc6 0xbd223fc7d508fe) (w 0x2264426493b9cee 0xb0431448999276 0x8342f185ad0536 0x1f5446886648583))) (q (q (w 0xa641408dee91a3 0x2b0410580751912 0x1f5414b881105c2 0x55c52b8ac09377) (w 0x1f5414b88471176 0x204444c87ff1376 0x38c18d489988fe 0xbdc23f881116b6)) (q (w 0x1fac70687869177 0x26ec48b88ba9377 0xd641c0876b0fd6 0x22643d1847f1022) (w 0x1e1c198892c9177 0xb8445d8aed0782 0x1e8c23f88110faa 0x26ec3d148bb9132)))))) (q (q (q (q (q (w 0x226409f49179132 0x21ac1dc827906a6 0xb8448b85d5037e 0x22ec23f88110faa) (w 0x172461482a2827f 0x11fc40882e1130e 0x214a48bc2f50faa 0x1e1c06889170d16)) (q (w 0x22643d181d10156 0xcc417083810786 0x245e23f88110faa 0x245c618878b03b1) (w 0x22ec09f83810662 0x4fe23f88111132 0xa6c4298d9305e9 0x4fc102827d1a82))) (q (q (w 0x1f5423f881105c2 0x22244ae8aba827f 0x17342e580d5019a 0xbe432086530612) (w 0x1e8c45dc2f5105e 0x245e09f87ff1132 0x3443c3833713c5 0x213410685e30612)) (q (w 0x20443ea891705f2 0x1e8c09f87ff08fe 0xa34134413f9132 0x2b605680b3053a) (w 0xa364e689770be1 0x244223fc91d0069 0x17c64358237139e 0xb8e17182d50131)))) (q (q (q (w 0x1faa42ac68b10a9 0x1ef41ac83971136 0x230c2134899827e 0x1d456049178faa) (w 0x1f5415187d5052e 0xa3e14782d6923b 0x59c7188159122d 0xac14780750cca)) (q (w 0x20c46a341598faa 0x3222147c1bb108e 0xec451b8193097e 0x277c108828e8ccb) (w 0xa5c636837502ce 0xb5c14d428f8faa 0x37bc14085db1082 0x211a147c7d5051e))) (q (q (w 0x2b0216bcc891a3a 0x24ca48bc2110412 0xccc1c4492d83fa 0xe263ea804d05d2) (w 0xf342468dc3060d 0x12d44bbc1fd1242 0x26ee09f87bd05ea 0x34cc2e682fb04c1)) (q (w 0x7f46178b2f060e 0xbd43c389df0022 0x273609f87bd0b22 0x1ffc4e689bf0f45) (w 0xfe417a882f1276 0x7f46b8493b8f0e 0x21344dd893a937f 0x24ec06486ae9277))))) (q (q (q (q (w 0x24ee09f87bd109a 0x2c6a357c6af0f79 0xe224d9c9b307fa 0xff43c385751b6a) (w 0x1fac44487ff008e 0x164429b85551366 0x213449d882103fa 0x15d21c4c13f0f7a)) (q (w 0xb2c31485f5133e 0x2cbc2e4838904ba 0x1ef42c8824b03fa 0x20844268537027e) (w 0x3ac24b425d9276 0x96415480a908d2 0x11c1f585950fca 0x101c21583cd1b02))) (q (q (w 0x20bc3c380470812 0xfac43287d50bc6 0x1ef42ca8c071042 0x158a1c4c25d027e) (w 0x1fbc04a4591879a 0x2044026867f0736 0x18b417482eb05b2 0xf34274840108be)) (q (w 0x15ec2fa856318ee 0xfac43287d50bc6 0x1ef42ca8c071042 0x2561c4825d027e) (w 0x10b439a8a8709f9 0x11a435f841b085e 0xfac24b8c7702f6 0x208443282f5105e)))) (q (q (q (w 0x1ef4111825d180e 0x37743ea42eb827e 0x260c175438984ba 0x2541c483cd0802) (w 0x301c41083eb10ca 0x97409f87bd0b2a 0x210c12e87d5122e 0x343c1d682d2812b)) (q (w 0x44c5a580850102 0x1bc452f82d2810b 0x3ac711425d814a 0xb3416784a71aaa) (w 0x13342628c5281d7 0x4c32985770d82 0x18dc17d82fd12e6 0x944183830f0c6a))) (q (q (w 0x2132175c59504a6 0x25dc246886507b6 0x5f425f8121092a 0x3246d7832702f2) (w 0x1ffc4d789730fd6 0xc1c4fa830f0436 0x165441782591112 0xbd4421813f0f7a)) (q (w 0x164430e41218cce 0x21341c4c5e31d02 0xbac09081f303fa 0xb3c16680eb0f0e) (w 0x204434b83b1075a 0x1ef43ea864d105e 0x210c04a82f5027e 0x4861c487d481d7)))))))) (q (q (q (q (q (q (q (w 0x1e1c4b2886b1049 0xc3c17b80d10fd6 0x1ffc14787a3060e 0x852147c7d51112) (w 0x172414b891d02b2 0x21344998b2f0f46 0x20bc44487ff051e 0xba417a813f0f7a)) (q (w 0x89419641598faa 0x15dc336866f0446 0x10dc2e785b70b72 0x2b3c51b86f90e7e) (w 0xd0448e87a30a1a 0xba41d38595105e 0x25434588530c76 0x21342f181f305ea))) (q (q (w 0x4fc3de815903fa 0x36b42f242158faa 0x10dc17c895d0292 0x1872147c92b10f6) (w 0x30d41e683db0082 0x1e8c21087871472 0x32425f8359051e 0x5dc15789810fd6)) (q (w 0x228c17c88911256 0x21342f182150ffe 0x5640fe81fb03ea 0xba434588530c76) (w 0x4fc3de87d5105e 0x4820acc09505ea 0xa3c42681b5013e 0x2d440f981fb03ea)))) (q (q (q (w 0x22244488cf302d6 0x1ef4417864105f2 0x56440880eb027e 0x2264340412185ea) (w 0x37bc0c689730c02 0x1d4644815d097e 0x1f5414b8c6d13be 0x4843ff80eb0326)) (q (w 0xbd432681590d2e 0xfac4d54095812a 0x7f415a884d0af6 0x88c12b83ab03e6) (w 0x1e8c2868e21059a 0x56440880eb012a 0x4fc3de8595105e 0x82445b40959086))) (q (q (w 0x178c019856b0ab6 0x2132075c0950faa 0x4fc07580c90d5e 0x37bc75a8a528243) (w 0xf9c72141598faa 0x6ec1dd81591426 0x25ec42381cb11a2 0xe9c0758121012a)) (q (w 0x5020bbc7d505d2 0x5746f7818b0b3e 0x2ef4090809502ce 0x284a0c6c7d502ee) (w 0x63403883e702b2 0x1f54174812101d6 0x37bc6348a1282b3 0x3ac04a81590746))))) (q (q (q (q (w 0x1ef2090c1770242 0x3ac426813f149e 0x4840acc3330fd6 0x1f5417481770796) (w 0x1ef44df87868243 0x1e8c075884d027e 0x22ec42641778242 0x1f5444f87ff01d6)) (q (w 0x4843d1817702b2 0x1ffc3a987ea8243 0x7f4679804d13ea 0x213404a813f0f7a) (w 0x29220acc12101d6 0x1fac166821b04ba 0x27d464b8e2f04b2 0x2b7c023833f03fa))) (q (q (w 0x48440881590f0e 0x21343de882f1042 0x48609f80eb15fa 0x6c17d82fd04c1) (w 0x173464a8307061e 0x7f457e82f51372 0x4fc3de80eb109a 0x486090815987f2)) (q (w 0x9643ff899d0fd5 0x11c0fe8cf3149e 0x21343de8787067e 0x208409f80eb15fa) (w 0x5de090868b02b2 0x3fc0fe892d07bd 0x20bc0ac882102ee 0x2bf442687bd05ea)))) (q (q (q (w 0x2b020acc13f01d6 0x23442cf8def1912 0x22243d187ff052e 0x1ef441781fd125a) (w 0x1a5c174884d012a 0x5643ea81210c9a 0x25617a813f01d6 0x3ae4fc8cb30f1d)) (q (w 0xf6c1f0847d0ff5 0x26c6068a390f22 0x1e4c3d280c91aaa 0xda44068a7319d6) (w 0x12fc2e482cb1126 0x28dc3ce8bf51c36 0x261c04a8773095a 0x25407587990f56))) (q (q (w 0x3ae3268697009a 0x56c3d98e151d41 0x244c5c941218c9a 0x1594056847c827f) (w 0x204c1ec85ad0ff6 0x23f409f85b517da 0x172409081f31c2a 0x28dc4c384c1086e)) (q (w 0x19340ad87b3101a 0x202c04a877d0f96 0x3ac32686971032 0x17a43b140ad809a) (w 0x3c68880750243 0x1f7414b8a8b08be 0xd7c0be88070a2a 0x6bc449835901d6)))))) (q (q (q (q (q (w 0x56604a84ad015a 0x77403a813d02c9 0x5de14b8b83001e 0x222443d8839027d) (w 0x5dc403864105f2 0x145c25f84c1098e 0x1f746aa809b0152 0xec444982ab01d6)) (q (w 0x2d5c67580c9101a 0x2b40d7804d095a 0x18e20acc159012a 0x13c40898b4b05f6) (w 0x2e4c46680a10b72 0x29cc26084c71aaa 0x28dc1b3836b130e 0x33ac06981590c76))) (q (q (w 0x20341d888930556 0x12b405681af16ae 0xb2c4544159812a 0x3c33282110eda) (w 0x1dec4c382970b92 0x280c31187890ef2 0x1ddc3c080951a6e 0x3ac05681590f1e)) (q (w 0x386c74440ad809a 0x130c64c8b6313c2 0x188c056878d0352 0x2543c0878f10c6) (w 0x138c74340eb809a 0x1343c680eb0ee6 0x11b409040eb815a 0x3224509895303ba)))) (q (q (q (w 0x37c03a84e107c6 0x2d42eb829e8243 0x32240b2813d03ba 0x56614080df00ea) (w 0x56425f84a11091 0xa5c0078121084e 0x6bc37f88050fb6 0x134075885f012a)) (q (w 0x1ea2090c0ad1c0e 0x2a2c3b24159884a 0x10943cb87930e02 0x2d5c09081590dfe) (w 0x224c1ac80ad035e 0x56604a80eb095a 0x5643d580d119d5 0x6bc2568b570242))) (q (q (w 0x331a075c09501d6 0x35744d6412196ce 0x2d2c278895518f2 0x18d417d80150242) (w 0xc2408a830f110a 0x1d5c66d80d10346 0x1e62090c80d095a 0x205c40581211462)) (q (w 0x3ac3be8819015a 0x3442026c04d012a 0xb946438a7d0bae 0x3ae44587dc815b) (w 0x56623084c70a2d 0x145c28980a91571 0x201467987c282ef 0x18fc72c418d90ae))))) (q (q (q (q (w 0x30341d886550556 0x13fa0dac1af1126 0x23342be81130922 0xb442fe80810142) (w 0x1cc4379874903c2 0x107c44089f71872 0x131c2608deb0d4a 0x20341d888930556)) (q (w 0x12b45ab8ceb01a6 0x10bc5c941dd835e 0x195428b87130c7e 0x6bc5ab81dd0cb2) (w 0x131c62441dd895a 0x15d210acb5717d6 0x20aa147c45108aa 0x128c63b42eb8926))) (q (q (w 0xcb6177897885eb 0x221418380190405 0x12bc02384088713 0x128c41543d98b3a) (w 0x10861f984dc87bf 0xbae229845105d5 0x83439e43df87be 0x1a4417785d488ab)) (q (w 0x1a0c347804c88d3 0x1e9c6458846809b 0x12c6258809488db 0x2520e7c1cf0129) (w 0x1a3c04a44c38d1a 0x135626a809489c7 0x252259c4b30129 0x147404a45d58d2a)))) (q (q (q (w 0x7360e680948a3b 0x2520e4c1c90129 0x1a2404a44d789ae 0x134e26980948bc7) (w 0x252237c46f0129 0x148404a45018a02 0x146628c80948a43 0x25223ac4750129)) (q (w 0x148c04a447788ee 0x11ee23d80948a47 0x252293c5270129 0x149404a451b8a36) (w 0x12de25b80948a4b 0x252294c5290129 0x75404a451f8a3e 0x70e0e1809483ab))) (q (q (w 0x2520e0c1c10129 0x75c04a41bd837a 0x74e0e9809483af 0x25229ac5350129) (w 0x14bc04a452b8a56 0x14c629880948a5f 0x252296c52d0129 0x141c28140958a66)) (q (w 0x11f6283847c8a07 0x76225cc5070971 0x141c34b41d98a0e 0x136348804c8a0f) (w 0x2322299c5ad11e9 0x1a2c36a461d811a 0x2619880088ccb 0x30c2344c3371351))))))) (q (q (q (q (q (q (w 0x16c41964185830a 0x1a360458876865b 0x256a255c4ab1d45 0xcdc23f468f8666) (w 0x17c619b85f088ff 0x2e82110c5970441 0x191c157416f82de 0x8be228822e855f)) (q (w 0x32022cbc4d50cbd 0x1a446b784270d22 0x114c22884928d2b 0xf7e1ef881a88a3) (w 0x165a229c4750c61 0x1a442cb469796a6 0x20ac24f84508d5f 0x20fa34bc6970dab))) (q (q (w 0x126c17546f39076 0x1146251845085d7 0x1c0623784d30a55 0xe8c401867f0de5) (w 0x14ac04a842711fe 0x1c041ef818308ea 0xa3a389c69705d6 0x20cc2c6828f8a6e)) (q (w 0x265c21347138e26 0xbac38083db0b56 0x20ea175c3df0e26 0x301c1ef47138d2e) (w 0x104c16c87ce87bf 0x1c4c41f8501051e 0xbac1ef883308ea 0xa3c228881a851f)))) (q (q (q (w 0x134c29a428f9056 0x2640c3842708a3 0x1cd625882eb00ba 0x1cd639a8e790831) (w 0x1cf623a84b10776 0x1cf431782dd0e69 0x1bca16ec4750962 0xe8c31788370a02)) (q (w 0x1edc40d847505ba 0x162c2cd85990b1a 0xf7c4198697051e 0x178c41f428f85d6) (w 0xa3e36a828f0e26 0x3c73c83a30c31 0xbbc1e142dd87ba 0xf7e347891885d7))) (q (q (w 0x22c2347c46f0a69 0xa3c4d74697851e 0x1bce14789f28dab 0x2b3a389c28f13ed) (w 0xa3c36e4735851e 0x1a9e14786a68dbb 0x1ad239ec28f13b9 0xa3c04346b5851e)) (q (w 0x1ade14786b6810f 0x1afa35dc28f0d75 0xa3c38c46bf851e 0x1c5e14787168e33) (w 0x1a6a352c28f0d49 0xa3c20f469b851e 0x1c561478714883f 0x23723abc28f1725))))) (q (q (q (q (w 0xa3c5b64765851e 0x1e1e1478b308f03 0x6da3cec28f1605 0xa3c1b641b7851e) (w 0x1e8e14788a686db 0x29aa3d3c28f1791 0xa3c63747b7851e 0x1f3e1478c408f7b)) (q (w 0x312a3eac28f1869 0xa3c49947eb851e 0x202e1478cf48fff 0x3182408c28f19f1) (w 0xa3c710481b851e 0x188e14786229043 0x26b2415c28f14e1 0xa3c559482f851e))) (q (q (w 0x20e6147892e9067 0x302a41dc28f1c49 0xa3c08b483f851e 0x179614785e4822f) (w 0x49a421c28f10f1 0xa3c5334127851e 0x214e1478a5e909b 0x1582431c28f1289)) (q (w 0xa3c6104561851e 0x21de14788ca90cb 0x390243cc28f1101 0xa3c5964881851e) (w 0x228e1478e669133 0xfa453c28f1935 0xa3c675403f851e 0x22c61478a729153)))) (q (q (q (w 0x1092061c28f0185 0xa3c6aa4425851e 0x23261478d2a9177 0x2862427c28f109d) (w 0xa3c0a748cb851e 0x976147825c829f 0x4fa468c28f1259 0xa3c090413f851e)) (q (w 0xa3e1478dea8243 0x2c8a04fc09f036d 0x14045d941b789a6 0x178c16582d90756) (w 0x1c0e381873c91bb 0x23d626383d387a6 0x1cc21a3c371068d 0x134c688470b8e16))) (q (q (w 0x245e04589629227 0x171c0f6c1ed116d 0xe8c6a689970ba6 0x10dc2db87569233) (w 0x24b63a285fa923b 0x32442a482fd0c71 0xf0c0eb876a925f 0x17413444e789ce)) (q (w 0x5d405f869e9267 0x17942dd8925068a 0x114a49dc01903ea 0x302413244538b62) (w 0x128c1f589ed0436 0xeb40528880928b 0x73c1e345878b0e 0x256e046847c92a7)))))) (q (q (q (q (q (w 0x11ec04a496380d2 0x25e623a841692ef 0x1c8a4bdc6830b2d 0x41a34dc4d10d36) (w 0x75c04c498186ce 0xb6431649838386 0x11ec03f862c933b 0x267e1ac87c11136)) (q (w 0x224d4c35f17b9 0x21da4d5c81503ae 0xbbc47f49ad8136 0x16c44be48ff8b62) (w 0x11ec3e085a6935f 0x1fc6a1862f0be6 0xe141e345f388ca 0x1dac1a749b38376))) (q (q (w 0x26fe0e680989377 0x53a427c58d109d 0x14044ce49cd86b6 0x2ff24e7c601174e) (w 0x11ec3f749d18b26 0x6435049dd8cf6 0x203415381e310a6 0xeac1d688891122)) (q (w 0x206a1a2c2f9068a 0xc7e18f831d06ca 0x206e16683630755 0x277e5ef8c0d0d4e) (w 0xc3a4f1c4d50cb5 0x48a4f5c01d0036 0x8ec2b841238e2e 0x11d420c49f386e6)))) (q (q (q (w 0x64c1d849f78b62 0x280e26b87aa9403 0x1d424bac3eb12e9 0x18f40bb4a0b841e) (w 0x16dc4e84a138caa 0x18f43298a198b72 0x287e6788836943b 0x15fa2d0c23b0b42)) (q (w 0x1fcc3c784b500be 0xc3c17b80c901a2 0x16643e28829060e 0x15fe4dc898d0b36) (w 0x33447b88cb10b1 0x232e3ee8249110a 0x24e40f987ff10b1 0x232c3f9833504de))) (q (q (w 0xb942d880ff00be 0x232432948cb8fba 0xc2447b863510b2 0x1f74465878f01a2) (w 0x23260fe87c510be 0xc242a880cd1015 0x18d4319863d0c7e 0x20a2465c5990ca6)) (q (w 0x15fc0fc88cb1192 0x326409f457f90be 0x23262e685cb12ba 0x217c2bf88cb8ffe) (w 0x10cc40582608aff 0xc242a88659019a 0x18d4319863d0c7e 0x19342bf42618ca6))))) (q (q (q (q (w 0x72425b85348aff 0x7fc588498d88ea 0x28b62708d109443 0x211c1c182d70ea1) (w 0xb5e51682971706 0x9e421f80bb0131 0xac223801f0546 0x1ec0b1813d0ea2)) (q (w 0xb5c0aa8d11052e 0x230a0aaca2d11b2 0x5543a880750bae 0xb9c5624155852e) (w 0x176c150829b0ac6 0x87434e42a18502 0x2f1c57c831901ca 0x1bcc384876685af))) (q (q (w 0xe0e07680e90d4e 0x10fe0fd80d31245 0x111e198823b1a09 0xa3a3b3caf30639) (w 0x172c1838c95181e 0x27c08848479372 0x17544d5409f821e 0x230c2ea83c29187)) (q (w 0x2efa461c33105de 0x13447d48d9859e 0x26ae026890291f7 0x2332516c367029d) (w 0x7541e44a3189e2 0x28c408e4a338baa 0x1c24496411d89e2 0x19cc321849307de)))) (q (q (q (w 0x28e6278849f12aa 0x1a6a51dc0a70a21 0x31e40d3840b0866 0x24c2c58d731472) (w 0x145410d85f507d2 0x124c2b987690a22 0x3c44bf83190566 0x19143398643092a)) (q (w 0x69e278849f12aa 0x158402480030459 0x1ab437384330816 0x1ad40438e6b107e) (w 0x1da42c58511034e 0xacc1f485730126 0x17d418c84930436 0x3c407786450c86))) (q (q (w 0x12544aa867312fe 0x12660084f1093e 0x69e02f84b50265 0x1342b0c9030f95) (w 0xd3c34889368d5b 0x343440049378d5a 0x1e5c0c9804b0a26 0xbbc34889930792)) (q (w 0x1ec43bd87f5066e 0xd64278849f126e 0x24de024837106ce 0x124c319856d1775) (w 0xc5424a456d89e2 0x16542b68083062b 0x127c49b8955844a 0x127c558804909e2))))))))) (q (q (q (q (q (q (q (q (w 0x28c472a493789e2 0x360a4bfc4f1093e 0x228a4c9c049093e 0x132441f8717176e) (w 0x144428a882b0eba 0x13c424984f107fe 0x264c12c82571cd6 0xde41b3897f0f02)) (q (w 0xc54600893706ee 0x1d7624f84f10092 0x25fe1bb84f11cd5 0x18e441584c9107d) (w 0xffc0f285110a2a 0xb4c5b0825b0d3a 0x125424980ef062e 0x1e0435a86ef12fe))) (q (q (w 0xc541bb837906ce 0x331408e42d389e2 0x300449b804905a6 0x17ea08ec49f09e2) (w 0x4743ae42d38b6e 0x166c4418812823b 0x166c2c58b710aba 0xc5c5ff809287ff)) (q (w 0x150438344c98436 0x18e41f781e50b7a 0x19a426482550926 0x12418a89370bea) (w 0x4742ce859b0b16 0x127c2788c791462 0x144425f83fe8993 0x1c1c0f9871708c6)))) (q (q (q (w 0x124c18b83ef04aa 0x2eec3228643092a 0x13c45188c790992 0x127c49b804906ce) (w 0x1674735811d0b3a 0xddc278849f023a 0x144a08ec9370092 0x1a4417542559476)) (q (w 0x3042175c7b10fea 0x2fe21ffcbe51356 0x1a4417783c70326 0xbaa231c77d0eea) (w 0x474231833708d2 0xd641b383711802 0x1ab424f84f10092 0xc1a175c04906ce))) (q (q (w 0xc5417587b307fe 0xd9c278849f023a 0x1114213411d8092 0x13c424f895485d7) (w 0x3b441543ff8092 0x119c1f785151d1a 0x1d9438d870d0bee 0xfbe27886b50d7e)) (q (w 0x20aa231c2db10d5 0x127c28982551562 0xddc1bc836709e2 0x16dc32944698092) (w 0x1506019862a8993 0x18e2377cab10f19 0x130426382f50e22 0xc54334837708d2))))) (q (q (q (q (w 0x11a624f84f10092 0x15b42b485730105 0xc541bb8379163a 0x56c3cc431589e2) (w 0x47427886ee82b7 0x3a4460b4569893e 0xfba334c77b0ee6 0xc544158a270fa2)) (q (w 0xddc1bc836709e2 0xfbe2648768862b 0x26415c823914c9 0x14540c98161027a) (w 0x24e2fa809307de 0x24a15cc3e90925 0x18ec1bb83790306 0x26c15c84c106b2))) (q (q (w 0x1df41b8877b0ee6 0xc5412a84bf06ce 0xc442b48cef1966 0x4e4600877f0092) (w 0x18e2049c49f09e2 0x18ec17b80930ada 0x33bc234849f0ad2 0x24e2b48cb309e2)) (q (w 0x1f0c15cc33712dd 0x144a18ac35907fe 0x24a1f7c2551056 0x1241b38817062a) (w 0x2cf42b54315823a 0xae43e181fd10ae 0xd6418a830703e6 0xd9c40b809305ee)))) (q (q (q (w 0x99a18ac11d0092 0xb7c19b83730472 0x215c59e85408473 0xeec11c87c303fa) (w 0x3a3211cc2df03e6 0x209c1f58e3b062e 0x15b43e1833713ce 0x7cc16f823907fe)) (q (w 0x21ac28a845f060e 0xbdc24f84f10326 0x1241b388170126 0x35a08ec315023a) (w 0x16dc38c86c703ce 0xc1c18489870032 0x8e6077849483cf 0xfbc26384c103cd))) (q (q (w 0x3fc08e8cef1966 0xde41bb82f70126 0x127c278804906ce 0x47612384408127) (w 0xfcc2fa80330111 0x2d0c3c94089823a 0x91e52787a483cf 0x11d436d40898112)) (q (w 0x14dc3cd87a5096e 0x89444d80831ada 0x24c04481510b2a 0x1244336408385ee) (w 0x15ec2bb88ad0c66 0x79a044c595044a 0x24643cf41e789aa 0x1e642ea80330e02)))))) (q (q (q (q (q (w 0x19bc336836709d2 0x12cc12380830112 0x18ec31c86330126 0x24c12381e70f52) (w 0x2c34448408385ee 0x91e1b880899112 0x1daa18ac2f70f2e 0xb841e084b30d12)) (q (w 0xbdc18480c90f26 0xc5619b81d5062a 0x1e4418a8a2d0f31 0x2a32041c0930106) (w 0x138c32f4315896e 0x16ac030431789aa 0x1e4c2ea828880c3 0xd643cc83110326))) (q (q (w 0x1dcc0768ac917a6 0x9a21ffc0930106 0x1e6c3c982e10b62 0xffc08980390086) (w 0x7cc10d87990f22 0x2f4c04f80d30faa 0xde41bb8093094e 0x3b450481e11592)) (q (w 0xf521ffc0830ee6 0x18ec220c653086a 0x29c3cd87a90816 0x1e9408983f503ce) (w 0x293c0208225049e 0x117438287d507fe 0x34c50481f303c2 0x2b241bc8377013e)))) (q (q (q (w 0x24c07684a717a6 0x223a041c0830ee6 0x20c183409f8baa 0x1414298408385ee) (w 0x26cc0f3c76b08f6 0x17540e782ef013e 0x79c1e3424f89ae 0x175426b81cf1366)) (q (w 0x4f46a4816083cf 0x135c0e781e70ee2 0x79e12785d511be 0x93e25884750a69) (w 0x210a1fac16d1085 0x232413043ff8552 0x77c62c800e84c3 0x12fc26586a10966))) (q (q (w 0x45a234c6590e6a 0xb1c6e644939042 0x19e433e87ef0fb2 0x11de23b80988a83) (w 0x9822b4c1d30131 0x9863ff820103f2 0x17c3fc81510219 0x8cc1f58a1a821b)) (q (w 0x2622b6c3350b42 0x1bbe0e985a18382 0x1c0621a842f0801 0x1faa388c20f11a9) (w 0x194c2e58847125e 0x1c6e32a8599098e 0x2423aec4d50cc5 0xbb423f40918476))))) (q (q (q (q (w 0x11fe06e8abe85db 0x1d423b4c711001d 0x944c4874d1c9e 0xc8c3108129147a) (w 0x164132826f0466 0xbbc15c8855102a 0x12d417688e5066a 0x214413247ef8966)) (q (w 0x4b21dbc335076e 0x21ac19a8689065e 0x20ae06e89888ff3 0x1fe411980dd001d) (w 0xede1db82370fde 0x17c23f7c4a317dd 0x261db800908c6 0x4a21dbc6330aed))) (q (q (w 0x118e19a891110d6 0x242f8c20b0f99 0x20fe59084b28ff3 0x20fc34480c90619) (w 0x1d344e58359102a 0x34143fb82f90ff2 0x2412f81f3066a 0xc3635e8829103e)) (q (w 0x1fe60ea84b30265 0x241058e4f0fa5 0x2fbc176483f85da 0x38c35e883f1096) (w 0xac23187f90952 0x1fe61868009066a 0x205241fce4f05d9 0x75451985d512ee)))) (q (q (q (w 0x12cc65288558a0a 0x98c19a883f03aa 0x1f4a131c6670012 0x241318989040a) (w 0x3412131c7f9061a 0xc36004825f066a 0xc343fcc889100d 0x98c00481f30d7a)) (q (w 0x217449e42638b62 0x12d44ca8ca5001e 0x544487886b066a 0xe2c0a9430d85da) (w 0x7ac49e885d02a7 0x1f3235ec009066a 0x118c07187d30fde 0xc34007802b0416))) (q (q (w 0x98c35e800905da 0x287c457400990a2 0x1d32015c3350466 0x4a2131c02b00a6) (w 0x20dc07c80dd1402 0x98c3a6896b0596 0x163440488230056 0x2419a858b0b26)) (q (w 0xbb617287cc84c7 0x99a186c05319b9 0xc343a68233040a 0xbb619a82ed0f9a) (w 0x1d32231c2050f99 0x4ca231c4630be2 0x127c06e8c9d0ad2 0x14c19a881f0936))))))) (q (q (q (q (q (q (w 0xc8c59c86808be3 0x1af640f85f501c6 0x209c1ac804d0cf5 0x1fdc0c98e77075a) (w 0x37435e89510252 0x86c29b85770bea 0x99411b82630be2 0xcd402987cd05ca)) (q (w 0x22206ec0091012 0x1f322f8c2f906c2 0x29f43cd46bd9356 0x209c4c382610b92) (w 0x20a43e682e50d7a 0xbb4471826301ba 0x20a206ec4630492 0x2bc459987f70be2))) (q (q (w 0x2440487cd05ca 0x2ccc1788dc885db 0x374176874c85e3 0x120409940dd88c6) (w 0xbb62e28563090e 0x2d9216ac2d50d55 0x1a62231c64706c2 0x121e71d89ed0a7e)) (q (w 0xe5404c40c5818a 0xacc4ab46ab9296 0x4cc11b85688d7b 0xbc44c4805304ca) (w 0x15a62598335106e 0x283c3a6c04d1091 0x4cc0128ad0907f 0x20fc0e9851d0a42)))) (q (q (q (w 0x178a012c3b10596 0x1a0467680250352 0x15dc1cb83350bea 0xc9c4e5821b1312) (w 0xbe46e487fd072e 0x27fc19a86350c6e 0x19ec3078c3c804b 0x5f4289883f097e)) (q (w 0xaac424826f0daa 0x6a45b18a0f0596 0x26c2b489e10952 0x25441cb8dc901f2) (w 0x199c19a83110682 0x1c444c441d393fe 0x21144248e5b0bda 0x15a44278a0f0fa6))) (q (q (w 0x27fc19a809b0116 0xc1c0f981d30ffa 0x3746e483090192 0x12cc64e856883a7) (w 0x1d3228ec9ff066a 0x1a0433d84e9114a 0x99410d85770bea 0x74c16583590c66)) (q (w 0x278425481a916c6 0x32418381f30a3a 0x37413183350612 0x96131802513fe) (w 0x74e4c4882b0a8d 0x32444886ab0ff9 0x64c098812d00b2 0x74c48d8359075a))))) (q (q (q (q (w 0x51444841d3866a 0x1f4a0a2c6ff08c6 0x118e0a287fd15e2 0x4cc30e8d030131) (w 0x118c4c4882b00a6 0x1ff419a81d301f2 0x36aa0e9c84b028a 0xcd44a8861d030a)) (q (w 0x118c728812888c7 0x2d8c1ac891b1056 0x33ec4c44463866a 0x36c72f89590132) (w 0x1e8228ec3351296 0x203c231c51d08c6 0x1642d0451d8012 0x1474259812f025a))) (q (q (w 0x12ca28ec3351296 0x16430e813108c6 0x20ac48d83950132 0xcd44a8894b0a3a) (w 0x203a098c009101e 0x1f4a0e9c00903a6 0x32cc424804d1206 0x74e42581d30966)) (q (w 0x82c644848b005d 0x1f4c14b898900ea 0x1ff4098811b023e 0x36c19a84b30c46) (w 0x1e84004880f1096 0x82c4e3402f83a6 0x2624171807510fe 0x1f4c098829701f2)))) (q (q (q (w 0x212c07f81250ffa 0x74c3d08009101e 0xf94036402f805e 0x272c4c48dc91bfe) (w 0x46e0178335072e 0x9466680b919ad 0x5444c4811b0f42 0xe5c6e4890b1396)) (q (w 0xbc004880f066a 0x46e01287a08173 0x203c41583e500da 0xfcc30b802f0012) (w 0x47e19a890080db 0x2624017806d1b91 0xa2c05a82ec80db 0x33c40f88b7f04ca))) (q (q (w 0x81c4ff8dc919ca 0xbc19a806d0466 0xc1a036c10d0172 0x337c4c440b5854a) (w 0x22c02c87d31cb6 0x2e601783351b92 0x47a098c20505e1 0xb546ff8075009e)) (q (w 0x944ff89890f42 0xbc004880f066a 0x2622012c02f0262 0x1f4c09880250416) (w 0xbc05c83730b62 0xc8c310867a804b 0x22e408f89590176 0xcd4132826f05aa)))))) (q (q (q (q (q (w 0x15dc2fa811b05ca 0x99413185370436 0xcd4172803513ce 0x21140178009101e) (w 0x27fc012802900da 0x22dc00787d3005e 0x36943904025804a 0x8cc4ff83270ffa)) (q (w 0x960178335004a 0xa9c1a186350691 0x17c25b89788053 0xd63748718805f) (w 0x379a036c1f309c9 0x17343b240b9879a 0x3661f980d88237 0x309a08fc2e513cd))) (q (q (w 0x4c625a83dd1856 0xf22017c5b1005d 0x74e198832501f6 0x1a3207dc0fb0651) (w 0x260c1e4428b88f2 0x135c29742a58baa 0x1352153c1c90966 0xebc33c81910a06)) (q (w 0x17642f542e38b4e 0xbc61128a0885db 0xd3a191c5d31a49 0x25a20f6c48d03da) (w 0x129c3e943438bc6 0x7be1cb81ee8693 0x3492231c6831ab1 0x343c36a448b89be)))) (q (q (q (w 0x13961558047059e 0x23e228ecb370225 0x1f5c34c871103be 0x32c06987ad1cee) (w 0x172444482f90612 0x1f6c3e486410ca6 0x13458388cc8a43 0xeb41ac835d1086)) (q (w 0x188c1d887dd16aa 0x1f243e584ad035e 0xbb44f145478a42 0x15a61b087dd0d06) (w 0x22245868d7f0fb9 0x1f5c3e482f90612 0x1f243e587d70ad2 0x15a6290854709aa))) (q (q (w 0x6ac3ea869f0051 0xd1432583ad0756 0xc2406580d313b6 0x1f72014cb5505f2) (w 0xa41b085a192f6 0x151c2b4888903f2 0x148629087c90f96 0xc5c31184630fb9)) (q (w 0x121a2a3c7cb0f92 0x169e73485699bbe 0x169a2ecce770f91 0xc241f583070032) (w 0x1f341f984a30c2e 0x1f6c2ec87d7021a 0x14843bb80250a8e 0x14863e482f90f5a))))) (q (q (q (q (w 0xd6402c809704c9 0x1f2c11d890b000e 0x25e3d683350a42 0xfac4e88e690d79) (w 0x7e404b853713da 0xc24183801903e6 0x1eb401284a30622 0x27b435e89d0812f)) (q (w 0x33c402c85a88a8f 0xf442a3823b000e 0x25c31b82fb05fa 0x166419a85210622) (w 0x265204bc7ad004a 0x54411988f90b62 0x10540f98c1c8b4f 0x27ac73e426b84d6))) (q (q (w 0x325461982fb05fa 0x16c41354415860e 0x16340a884b50b4e 0x25c3e6805f066a) (w 0x225c003426b8f5a 0x1f34135823b0602 0x1eb419a8521012e 0x1c2c280b0812f)) (q (w 0x9ae19a83130476 0x2c449a820f11f1 0x148419a800700b2 0x16b404b87d70f5a) (w 0x2c63d680970fae 0x1eb404b85ad0fad 0x1f5c4d388f8841f 0x1eb40588233012e)))) (q (q (q (w 0x178c2384097841e 0x83e2d689a68163 0x14860268d951a49 0x83e3d6820f001d) (w 0x16b4107820718c5 0xbec638420f8f5a 0x10922c2c80d12ae 0x236c4f18793095a)) (q (w 0x8aa2d3c04d0bbe 0x17662ba85790566 0x1c1c37185df87da 0x8040fc880d0d3a) (w 0x163425784a71242 0xd243bb45eb8a6e 0xaa41d54349812e 0xeaa307c22b0562))) (q (q (w 0x18aa30bc2b5055a 0x22c416585c908ea 0x214c2fe83b1130e 0x183c2bb85f50c2e) (w 0x8040fc869d0dc6 0xfe42c68537082a 0x2034486874517da 0xd64050851c8c1f)) (q (w 0x214c1d883ad05a2 0xd2404b87770f96 0x178c209451d8de2 0x2ea423a87dd0827) (w 0x187616582ab1126 0xda4310c3430fb9 0x18741d58bf506b2 0x2434307823b0a3a)))))))) (q (q (q (q (q (q (w 0x1f2c18885b1101a 0x1f5c04b87770f5a 0x6bc2d0460f841e 0x16861d583b106d2) (w 0x276c02688db0f25 0x1e9a2d0c5a10556 0xbec1008b4b0142 0x43c08a8b670762)) (q (w 0x32644ed8309061e 0x381c3c980d10342 0x83c3eb83490b42 0x25c18887cb0eee) (w 0x183e30787db0b43 0x28431c82fb0109 0x14dc63b83b1197a 0x28942fd88530f0e))) (q (q (w 0x133c25d866d1aba 0x261c51b88b10b9a 0x2fb42cc82610c76 0x24343a287270de2) (w 0x185c2fe4085901a 0x86c55a823a8c3b 0x151415883aa8c97 0x1bea346c5370aee)) (q (w 0x192c28e868d07e6 0x2fb42cc87ad0c3a 0x1f74406890d0e8a 0x1f342d087db010a) (w 0x83c3eb83490c1e 0xc443e580970eee 0x9746a787d4810b 0x1f9417d8ad9059a)))) (q (q (q (w 0xc1c4f584af008e 0x7f46998b8f082a 0x25e04287cb0b36 0x1f7461e85b50915) (w 0x234441d87db0ba2 0xbf456c86c10e7e 0x27ac1e785c905f6 0x34cc6198307061e)) (q (w 0x2143e5859b03fa 0x166c0fe8415012e 0x2e3c3ea4097810a 0x325c166825c841f) (w 0xd5a1a4c3ad0756 0xc9c1248753057a 0x131c2338caa857b 0x2fac16684e51176))) (q (q (w 0x178c25681af17ea 0x1c7c3c387dd057a 0xc441a48b8f192e 0x21412480ff067e) (w 0x1f7215ec3410f96 0x1342d385211782 0x25c3eb82bd0fb6 0x325c35342bd8f96)) (q (w 0xd241af835d171e 0x2cf4026865c864f 0xc9c3e443498fb6 0xaf604287cb057a) (w 0x16ec18481491249 0x21ec4ae84cd0eae 0x52632082f91256 0x24ec2b584bb05e9))))) (q (q (q (q (w 0x1f34184830703e6 0xbe42e484371d02 0x24ac32086530fa6 0x1f5c3e483490292) (w 0xfac63387568293 0x172421b861f1432 0xd2625180970fae 0x13740fd81f512e9)) (q (w 0x18d43ee8309060e 0x128c1a48653130e 0xaf43eb87d307e6 0xaf604283f9012e) (w 0x20ec3ee83970161 0x1f2c15e81430996 0x2c604280970292 0xf6c4cb8c9f1a49))) (q (q (w 0x2c43e641498b56 0x2c604b87d70292 0x128c15ec3eb0e01 0x1d5c0f9856b0fa6) (w 0x18f431f83070b92 0x167432a89730cb2 0x2c404b87d7010a 0x2c40a487cc8163)) (q (w 0x2baa058c0970fae 0x6a474087cd0952 0x26944f18793097e 0x1f6c59e804d1c0e) (w 0x1f5c04287cb0162 0xc46924085812e 0x1a2c48f8601110e 0x19046c34031810a)))) (q (q (q (w 0x1f4c4e887cc812f 0x25c3e440b1849e 0x25a429b87db08da 0x134c05840978d16) (w 0x2c634589691306 0x1ddc46880090f59 0x25c058879313f2 0xe34645891f0bea)) (q (w 0x14dc01887db0d16 0x1a2c26c4031810a 0x21401885a4812f 0x2c66c088888063) (w 0x3a043e682f50fa5 0x19f427489690bc2 0x1f5c042838d0d16 0x21404b8d250062))) (q (q (w 0x33423487768063 0x18d418480d501a2 0xbb432d43498ca6 0x13ea1abc4d50d22) (w 0x261c3ee435f8476 0x3a043eb43cf8062 0x119e2ce859b0f9a 0x122e74083f30c3d)) (q (w 0x28643808bcd0ead 0x102a26cc4a307d6 0x1f4a27dc435085e 0x172423387cd09b2) (w 0x1eb42458e810a86 0x135c127448b8b92 0x1dda28ec5d5039e 0x254c1ef82cb0fca)))))) (q (q (q (q (q (w 0x18ec38d80850baa 0x30444688793082a 0x1eb4233848b0fae 0xf3c2e480310fba) (w 0x6b45a48b8488cf 0x144428a84370982 0x16dc2fc862b08be 0x18ec5dd84f10bea)) (q (w 0x114a245c4a70b92 0x122c3e945a18baa 0x1ddc2e485b10b42 0x23f419885ff0012) (w 0x74a245c085074e 0x393c2c785d50436 0x164c3e983eb09b2 0xcc42ff848b0f9a))) (q (q (w 0xf3c233800911fa 0xc43ee8085074e 0x1f2466d8792879f 0x2410c88eb0eee) (w 0x179a233c04d010a 0xf0c042448b895e 0x393c4a444d9809a 0x95c3e981f31822)) (q (w 0x54c48b821b0966 0x1eb42ce8085037e 0x4843c941538f9a 0x1f9460888db06ae) (w 0xb2c3b881530eee 0x13404283a709b2 0x54e3e684670f5a 0x3444eb8d8513c5)))) (q (q (q (w 0xccc3bb88db0f26 0x1f3423387ad02a6 0x10520a9c04d010a 0xfe43eb8c110b36) (w 0x1f741e787db02a6 0x34920dfc7ad0062 0x16ac1ed84df132e 0x7541274357934a)) (q (w 0x54c1ab81be88cf 0x1f6c02680310fba 0x3ec1e44153879e 0x54c00488fd0662) (w 0xe9c1e787db009a 0xbe40444153810a 0x1f241ac87dd0113 0xc40a980850702))) (q (q (w 0xf0c0e187708063 0x2d7a042c5d5078a 0x1e043ce41538b3a 0x70e36186b6837f) (w 0x36721abc5951189 0x6412c43038606 0x18fc39e40138026 0xeec16443cf8c7a)) (q (w 0xbdc376888889b3 0x1f4a2c7c0310f8e 0xa9c36084e90472 0x50c01887c701fe) (w 0xa9e71d87d28473 0xdcc13385f30675 0x304407f8e5311fa 0x78405e870f0d82))))) (q (q (q (q (w 0x19345638ac90436 0x640f980310f8e 0xd644b445a58bc6 0x16962f185a50b4f) (w 0x1f1c3e98bf112e9 0x394c3bb45e78062 0xc428e898d0f96 0xa9a28ec5e309ae)) (q (w 0x642f381e103ca 0x14744a38c1083cb 0x1f32153c4d70962 0x50c2d282a703ca) (w 0x39a406241e58192 0x1f1c5f883eb007e 0x50c3e980190062 0x1f1c17b830703ca))) (q (q (w 0x304228ec7cd0062 0x2b1a2d2c70f0e4a 0x14742d2821b0b4e 0xc43e382f7060e) (w 0x160e1b985828a3b 0xfe42c189ed0fa5 0x179e25187d28b4b 0x16962a185a51821)) (q (w 0x1f4a2f9c4a3092d 0x150c60887250fde 0x1e4c28e87dc8c1f 0x1f2c1308309145a) (w 0xc43e382f70fb6 0xc409c87c68c97 0x1a7e38087568cb7 0xfac1a4895d143a)))) (q (q (q (w 0x150c3e985e70b26 0xf843498d248693 0x1f7465984b3091a 0x196c1a4803309ba) (w 0x8e21a4c3f907e6 0x175447c801903be 0x12cc3e58c59060e 0xbdc0498309145a)) (q (w 0x31211cc0310f8e 0x7947348019007e 0x13741f589f5110a 0xd243c982390fba) (w 0xfcc3e980ff0bce 0x1f6c01887c707f2 0x79627482f4818b 0x8e631d8c75130d))) (q (q (w 0xfac0668d7b1be5 0x178c28e854b0f26 0x3fc259848d079a 0x293c3d683f907e6) (w 0x7e444280190192 0x166418382390fba 0x3143eb82f70bce 0xc43e387d30fb6)) (q (w 0xa4c06686dc8693 0x2f4307454b8032 0x2fb431f854b0d82 0x169410d83490e36) (w 0x640fc82390fba 0xbdc5278885060e 0x1f1c3ed80c50fae 0x62c0ff0062)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,6899911046515465175184),(4,106115154387097),(6,9445795941159391469737),(7,1327236),(9,468396903785209861),(16,62870636617056572025176197),(17,574470677118281420653844545669),(18,100616656592982),(20,292768064599244825),(21,8560320675132556468377),(23,905332388095271008),(24,1499308),(25,15638241382),(26,162185079373900),(27,13423403111),(31,31133418919791601765507113),(36,572010484828979255),(37,102261359853597),(38,2105597),(39,59243748495756043683463301),(42,468429892825489444),(43,7416370333286044696709),(45,65289410679057909309145233),(48,8449581673792694190232),(49,900803498022609028),(50,9445795944457456451686),(51,900812294652502148),(52,1144045712696524903),(53,468396903785332753),(54,887299843549888613),(63,17114718310),(65,702631366697082908),(66,106115624271968),(67,222654191878160),(68,8523333691),(71,6044420535704043279741769153282083),(72,1071984266945306726),(73,69825498636343),(74,9445732883617782431840),(75,140203504705719),(76,11678236816),(78,8389361700),(79,869299193029853280),(86,76773172880176963614974078),(87,900812295256481924),(88,129757741613115),(90,162144981358911492),(92,7711626289117695385670),(97,68723839295543),(98,1135028063920398409),(99,3984965150914137309189),(103,3246811622151735681029),(108,130855306838118),(110,7379521881134630494280),(117,140754536079486),(122,84023517550922875531362322),(125,855785096552390808),(126,7379517376985113370756),(131,400856105125077017),(134,1031434827868741785),(139,2398283917707236851741),(141,309517956961094224039691665424),(142,15369576550),(143,7416419875081774465177),(144,572010483285205017),(145,4649079464413601824814),(146,571992890763608088),(147,454888853145362448),(152,60755828175034758819020933),(156,1220663),(157,819750800901554279),(159,4021867639112307351570),(162,69823350923293),(163,100067035111527),(164,15369576620),(166,68725986590749),(167,4362584119),(168,1630311),(169,328785315336847385),(170,9371815286988483043454),(172,4612122915974922444832),(173,1135012663508934684),(181,549474892626935839),(183,69822679621663),(185,571991241227755547),(187,2150175606163239298660135277543456),(193,15638012006),(194,101167351996575),(196,10403119255),(198,1135032462906556540),(207,3246811620502199779345),(210,35736879603729),(211,7416419872882147139732),(217,463924094242054217),(218,4612122918173140131865),(219,1053963821054165046),(222,88521357631584),(223,970583376223877950628295737348),(224,88521357598816),(225,200663959322640),(228,88521223381088),(230,88521223315552),(231,106113677893728),(233,633883637795498110115835592856),(234,106113677860960),(235,106113677795424),(236,5940563246247708852321),(237,3579064697305511960596),(238,311998672742952454155009327129),(242,122602459422793),(243,9371815286989087023200),(244,486445941138989076),(246,8117540274417870086292),(247,9408681751338779066471),(263,19646741853858783801057284),(265,125355869667493),(266,980486293957030776054835716128),(267,69825498669118),(268,1153027620029784233),(272,3800358072196287201305),(279,1744463027303781914697658664108048),(280,70124191579785292424700040),(282,140199075274854),(285,100616656707686),(287,100616522457190),(288,100617059360870),(289,819750800968704165),(290,139654956556414),(291,69822948237362),(293,1049464070926041191),(294,10847144907794593128457),(295,1153042464376094816),(298,436900847076179985),(302,1783452393560875033),(304,68726456885277),(305,7379521881134630510695),(309,8449451059505949515878),(313,3910916932851065831428),(314,68726255485005),(321,129205569806511),(323,77078356111405726387478630),(324,77378373754332715437785240),(325,905316444572622988),(326,633902376551498977442360238116),(327,1783494179029786700),(329,68726725287965),(331,102815948365981),(336,71032841380442767019507868),(338,7121298997547969658976),(339,77076437366255698630672421),(343,69822948196399),(347,455617249307282388811407106068),(348,869299193029853337),(350,32947065971185122567364681),(352,9445764386822726983849),(353,125905692557461),(361,1648378493828644910),(362,55617339998828973620756616),(363,14499420095351925972996),(364,11879686302),(366,1044945627690377318),(369,9445881522748263211110),(373,15906717917),(374,139104127590572),(376,56628540153878),(378,56631157776457),(384,128106594902118),(385,30239120072723),(390,70124486732196270763614341),(393,128108473950310),(394,60755311598650549368684640),(395,2072672),(399,160948829534404260146438127625),(400,6899798442230055862412),(401,130307497492652),(403,35738087661593),(406,905329639316308121),(407,824254399589310608),(417,140200484061280),(418,549474892828336153),(419,4686022466316049727514),(426,12550774947),(427,495452590436704297),(431,869299193969451110),(438,1783460091014864912),(441,15637749862),(442,102815948316813),(445,6899870508621260685452),(449,17282053211673072554189224399710846980),(452,10773348929249040728098),(464,9445881513399528267878),(465,16040943718),(466,125907840114851),(471,140203773485158),(475,554003234286264358),(477,16040452198),(487,217711691915340),(488,468429893161000965),(489,3911115109379162546180),(492,360328107062009881),(495,140750441865369),(499,125357748953229),(502,179226167279687),(503,1967626492090138448963675242070040),(504,179227241136199),(505,1638599),(506,1807988106798842437648),(507,869299193969369241),(509,106115422937258),(511,220698374591201296),(514,120960775135268),(520,534852968530387177594783252633),(521,9408776336827094974560),(522,57181383229476),(527,222658218901580),(528,140203102109798),(530,572005535549988889),(531,1917132),(536,70124191570778093102628966),(540,4021804581567745728538),(543,30239321432069),(544,11954053176794131505156),(545,109962437927015),(547,869297544702009446),(548,1071967224515027046),(550,139654957072510),(551,21103644608691702721597055422102224912),(552,9445705857621770371168),(553,9445795925764081000544),(554,1062975417752035430),(555,572025879065534519),(556,10182760370069404033028),(557,4056937535863762914958918949142660),(558,224852409786389),(561,2089213),(562,9408902454660233035878),(563,9445723868171183792224),(564,69216648439633404370239492),(565,1062975419899781222),(566,140200686084253),(567,14027432032),(568,1153061705091604636),(570,14027399264),(571,941362834717261920),(573,14026940512),(574,941364485729419361),(575,1134996176808091772),(578,60480052568134),(579,255041944922769754453662908420),(581,328785314934136857),(585,14610114065645263110173),(590,1220658),(592,4685909894469454659609),(597,436889297707253777),(600,14564270176),(601,14563876960),(603,119310501748832),(604,119310434631777),(609,141304358510688),(612,68727664926827),(617,14832738400),(618,16980353120),(619,14832345184),(620,7010555477762724118630),(621,869295344202227814),(622,140203102093414),(625,17249050720),(626,20937125966416439450017518172783321113),(627,77378373740823016268734560),(629,140754602418278),(631,3579082731499056005151),(637,4021858630813608386568),(638,12913288357932669026334),(639,12913288357382577635358),(640,140202699120736),(641,14966571105),(642,17047478430),(643,1157564759123951713),(646,26642554909),(652,122610379268192),(653,122610110832736),(654,633902376514587468298019602453),(655,122610110439520),(656,139103926263980),(657,122609573568608),(658,141302076940384),(659,119311038685280),(660,141301808111712),(661,9445732885817342951520),(662,8191345279406278180960),(663,9445732885817342558304),(664,9445732885816805687392),(665,125907236135081),(666,9445723876418527690848),(672,9445881505702946807952),(674,468430992672432175),(675,17115859211763305212328337772254478340),(684,55528692850693),(687,139103590490276),(688,140754468470848),(690,1044961021390069924),(691,1144045712696500327),(692,255045874448340955949563002884),(693,129757741351014),(694,567031852584685202960177356873),(695,69825901404219),(696,129208186880102),(703,1143983582974091293),(704,1153061705829851238),(705,140201155698790),(706,1992455547536340623364),(707,37781330218942360132665384),(708,842268249416818790),(711,94566523297813),(712,129757741350981),(715,17181941856),(719,129205167038566),(720,8707768532430694457440),(721,1044943977483362406),(723,140754601951295),(724,6789226070776260657254),(727,125905692598374),(729,9445804952204587901030),(737,139103590645953),(746,17248559200),(748,727940178971584252433408524322),(751,54172004114181457039098139679637438498),(753,17249067104),(754,4021867639112307384357),(755,11543453769),(757,31133566498237344433635353),(760,8523358267),(761,47833655328790),(765,1648378493627318318),(766,1648386740300103726),(767,855785096552456294),(769,828762947690102886),(770,828762947690086502),(772,7010605022307299950695),(774,108863933456486),(776,4058752127208773902383),(779,7449616431),(780,1071984266005733478),(781,571991241227903023),(782,1648386740300103745),(783,1062975419429871718),(784,855778495656935520),(785,69825498456123),(786,1153027620029792416),(805,633901469820312837563614011480),(811,4612172464368527310916),(816,6778806313),(818,140202632290479),(820,684629060869128216),(826,855784545856962662),(834,574464024742419781414476505113),(836,7969862727489610219665),(838,4058752127208975245359),(839,9445723876418326364256),(842,2072769),(843,21762362033678585266511876),(844,3689528979070252105732),(845,4575269962973801185308),(846,216056316706820),(847,269902968935805864379392008262),(848,218255339962372),(849,212942311331950671283905249284),(850,220459195646028),(851,217706389553168),(852,224852409729028),(854,16980115520),(855,16980123744),(856,3252489),(857,436896994691325960),(858,213858098855952),(859,215507366297616),(860,3219733),(861,220455168622608),(862,33549683922831348083081220),(863,224853215133712),(864,1254504710997364850692),(865,3219821),(866,3252501),(867,3350805),(869,3252503),(871,3350807),(872,3219739),(873,6752301057431114416230),(874,38083487868852574695440400),(875,3350811),(876,60452046828804900686888982),(877,1031443075883933894),(878,2535571103424877829778603610619908),(879,3219749),(880,3252517),(882,3252519),(884,3350823),(885,3219755),(886,4685738737340166479893),(887,95668317397088),(889,16624427273292065200537604),(890,3350833),(894,3350847),(895,69823350923296),(896,4021858630813608386630),(897,178677753790540),(900,3252551),(901,2875719),(903,140203101831270),(905,3800475185030400983044),(906,3911142140323983622172),(907,216061149134924),(908,224307486343244),(909,563017030409396297),(910,572010483352526877),(921,13355991172),(922,217711691792413),(923,140200014848102),(924,7416415369282788204646),(926,217710416576588),(931,57181383229481),(935,92369849450536),(936,139648849444990),(938,89070911914012),(939,490950640211279948),(940,4686022487209253994527),(941,106115086336028),(942,16980476000),(943,100059853537308),(944,819744746271850524),(945,8707800064223880511621),(946,3911115109377417396240),(947,455615133428821146869764079638),(948,129757741392034),(949,106115691405456),(950,842273747243344016),(951,77380661164109754017366173),(952,12953460894),(961,1135035763789889564),(963,1783495275789672464),(965,855784545856987280),(974,18740379571077383293370372),(975,128656551936028),(977,2231322579063310909995678104272912),(987,38083524784860919274651664),(988,128657692524572),(990,2398360486598624477200),(992,140200686117008),(999,32040113293503725050454064),(1000,436900846807654432),(1002,1697253593662961614852),(1004,140200551866512),(1010,328789163828871193),(1011,1134996177076527228),(1013,1783494180103602273),(1020,139650460008484),(1021,9445764404414980137129),(1023,68726255026205),(1025,12819243169),(1029,32040260867454665727688722),(1030,204819),(1032,1783494180103561313),(1034,106115691372688),(1037,35737819275305),(1038,423386749323436063),(1040,1783461189653897245),(1042,7121285486199130292377),(1046,8560230603689764896913),(1047,19345137664825822487494672),(1048,106114751766686),(1049,1842025578270933025),(1050,139100771549212),(1051,11879653534),(1052,3726688208735562776580),(1053,69823350775837),(1054,112162938249389),(1056,15369347237),(1057,220701673193193488),(1059,37782769240641387075543076),(1062,29017724844893168734535704),(1065,1783461189653897241),(1066,5152266887761955594441840479379552),(1069,9445881489759491457181),(1070,106114751733918),(1072,1031419433027993733),(1073,1765446791144415257),(1074,38387305887873854989656080),(1075,13422567513),(1076,923333042776555660),(1077,106114550341785),(1078,972881985667440797),(1079,257520848017082000808675057681),(1080,4058752127206357917737),(1081,8634107671771513987225),(1082,335907),(1083,31132127499067310207008772),(1084,3911115109376611991556),(1085,8389492795),(1086,8117409660680814149780),(1087,118761014403205),(1088,37781330218942359797039120),(1089,16980345025),(1090,450580),(1091,2072813),(1092,483364),(1093,1153061159563534462),(1094,77379960349964539169898641),(1096,483348),(1097,53330676531225),(1098,6778404905),(1100,3911115112128210075664),(1101,463904850171019305),(1102,61964458860266003444572284),(1103,9445602263284059578521),(1104,125355198283876),(1105,38387453479840842101538832),(1106,4612122919274195189789),(1107,37783433336942139647148102),(1108,436897546728841236),(1109,14832083052),(1110,4058752127205888016406),(1113,130300651741276),(1114,129757943210021),(1115,13221798050),(1116,95668317429913),(1117,220701672522063888),(1118,15905824890),(1119,13423018073),(1120,37935567306776),(1121,106115154387040),(1123,65288783422205408773849233),(1125,68726792429597),(1126,436900846807425041),(1127,129757741818020),(1128,68726255067165),(1129,698125016612954162),(1131,129757741351061),(1132,31435871632023757810442248),(1133,17181941917),(1134,9408911431621575180353),(1135,1153027620029792413),(1136,9445804950007913652393),(1137,1049448671051579432),(1139,8412440461270913384512),(1140,1157564200911634496),(1142,105563988983872),(1143,129757741654118),(1144,572004985391734809),(1145,127558718398628),(1146,309517049934652090945764892676),(1147,125907571679401),(1148,11544051844),(1149,16980418733),(1150,11879653440),(1151,9445728375619639058601),(1154,1139541012685242555),(1155,15369576612),(1156,96768634470540),(1157,855784545856987238),(1158,218259836313618),(1161,1144042963044647008),(1162,1153027619828457632),(1163,534850550051491080441796223129),(1164,129208187396198),(1166,499959488733487194),(1168,56631627382820),(1169,3691282452),(1170,67074169061402),(1171,8560118005450527997989),(1172,495452590638030889),(1173,8389361723),(1174,1783486482448433198),(1175,1787996129591074853),(1176,68725650989081),(1177,70125113921492577663877265),(1180,1031425481348817032),(1181,20272937941218943932741398577394450453),(1182,8560118009301034098824),(1183,1071965574308085862),(1184,140754602934374),(1185,3246919708542524096529),(1186,30575814025616610845231603439123431497),(1187,1031445275444060308),(1190,140200283332778),(1191,106114751668377),(1193,9445602264932790018144),(1195,16322195845417702990692356),(1197,941364485729673313),(1198,8389353501),(1199,9371810715761507786807),(1200,93469495549991),(1201,628945781908712744723743039585),(1202,102816619552941),(1203,35736275525641),(1204,140754602672230),(1205,70126146975193350909665413),(1206,1148557008569901229),(1207,869299194036560032),(1208,69827377872958),(1209,8389361715),(1214,9445881511201578803369),(1216,572006085306015769),(1217,106114550341728),(1218,70125113998057619821199513),(1219,8523849836),(1220,10872717398),(1221,680100174488068169),(1222,9445723868168767873120),(1223,125901397082149),(1224,1031434826929086567),(1227,129208187396292),(1228,1648386740300103743),(1229,1351730),(1230,9445804952206936744094),(1231,42540468463932275369824750559830622249),(1232,140200685871257),(1233,819752450236145829),(1234,140754468774108),(1235,127558718136453),(1236,53330676506655),(1237,2072749),(1238,43827361269562908573114372),(1239,9445881498006969508009),(1240,572025878998425655),(1242,10470252695),(1243,8389492835),(1244,563009334029361188),(1245,106115422830736),(1246,1143983578275848215),(1247,783714856452989024),(1248,65288783422205408773832849),(1249,4612172464368527310884),(1250,12483518615),(1252,1031419433833488524),(1254,4362559543),(1255,77380661357792577688281184),(1256,495452590436966473),(1257,11073372180),(1258,3246955742287815188500),(1259,436889298781052953),(1260,69823350890537),(1261,35738288889881),(1262,9445881514500180861024),(1263,1783478783115190313),(1264,53330676416541),(1265,140754468831328),(1266,14966800539),(1267,7416419876731041906841),(1268,3579082729849251667993),(1269,565253),(1270,463926292795432998),(1271,391847256133091353),(1272,55529028526100),(1273,129204898570342),(1274,450596),(1275,7969898771131109802080),(1276,68725986533401),(1277,855785096552505513),(1278,31435650374687562276347921),(1281,1144035809843478556),(1282,139646433173529),(1283,391848905669009433),(1284,3691298838),(1285,9371977406678926901374),(1286,9445800448059164459184),(1287,68727664812061),(1288,68725986779165),(1289,2535541388632621036715133051977760),(1290,995381289220677764),(1291,8560118005450527998002),(1292,490951190168395849),(1294,563008784206323785),(1296,3837377653436489867269),(1297,8117346601489669456017),(1298,69827377741886),(1299,436899197540294726),(1300,8389361684),(1301,3800358068347996520473),(1302,8523358263),(1303,6899875012220888047756),(1304,4685909892270431543313),(1305,7121298997547969486944),(1306,9445602264933326987424),(1307,8523849820),(1312,100066430844982),(1313,860244157367992361),(1314,7121303500597303394344),(1319,6778445865),(1320,9445602257235738886297),(1326,1153052360249286801),(1328,56629010030633),(1329,125355868626981),(1332,3247018808627597598759),(1340,65288857168646558186635400),(1341,77378373718300619548393624),(1342,8707655931444424056965),(1345,1153052361323290800),(1346,1026913084218056728),(1347,69827377856604),(1348,140754602787006),(1349,129205368479917),(1351,1153052362330144817),(1352,842274846553735320),(1353,1639370194458206284),(1355,1058441031329284259),(1356,104466155413667),(1357,5719941592802364574673127533150226),(1359,1076417492459208742),(1360,1058471818326024355),(1362,544741980111179018510761607189),(1365,391843407506751513),(1366,26642554900),(1368,423386749323370521),(1371,31435318297265438485389329),(1374,89070643478552),(1375,138549337817212),(1377,7527136376017900625984),(1379,4161200166),(1380,4161200150),(1381,1026913084486492188),(1385,21103969149531002270681780360933687300),(1386,67077390770226),(1387,140200283398314),(1388,26642636804),(1389,7416383839136856023180),(1390,109961364119641),(1392,636372513937346227216120504460),(1393,1144024266716463193),(1399,15705350341),(1400,842273747243442339),(1405,12215083159),(1407,32439284391977),(1410,864726316518416407),(1413,163859),(1414,4685752250338071846933),(1415,481919248948936746),(1417,3579064680812099280904),(1418,3579064689608527872017),(1419,38387305919409498479771664),(1421,463926291654434857),(1423,60453153633449323260231702),(1425,128656552149046),(1429,864780199165861952),(1431,59380540940329),(1434,128656552230976),(1438,15906676860),(1439,831925026319285443900576366608),(1440,15906218108),(1441,139103590645933),(1442,128656552034344),(1445,25993897523213369436422148),(1446,2576168109073645564602134200680478),(1447,141304223744064),(1448,35738087710761),(1450,35738087579673),(1452,141304223744096),(1456,468400752277372933),(1457,53330676531229),(1459,396351403905458196),(1460,1053968221651796116),(1466,139104127287360),(1467,138554170245244),(1468,32439284260889),(1470,35737819144217),(1471,55616971036922052972101768),(1472,3837377657284981891077),(1473,628940037776913478527738871934),(1475,31433584114150981452881941),(1476,67073565040675),(1477,3579064697305511960584),(1478,1157550457016320096),(1479,35736879570961),(1480,3246847647099859902472),(1482,1819489437118480400),(1483,463906499706937385),(1484,5638727773255976118991888419274760),(1485,125356808290333),(1489,2109588495269298967992738181750792),(1492,572025878998425662),(1493,499956736397221924),(1494,436899747295649815),(1496,8707732492637753811089),(1498,572010484828954679),(1499,67077659254834),(1500,563003284097572889),(1501,572024230268117079),(1502,1153027620231028896),(1506,4219248810406530747288944932692101),(1507,216057726263300),(1509,1058448727910678691),(1512,38387305919409498479984711),(1513,69823350890518),(1514,1416248422593385538386968887930174970599284752),(1516,8707854107422362206348),(1517,3173164278886158188548),(1519,53330676473887),(1522,16980418753),(1525,119687235224578136406892576),(1526,8389484645),(1528,463918595274367001),(1529,7099155351487940967603626408411166),(1530,53330676416537),(1531,4685909894469522219088),(1537,69826371108955),(1538,65289263105101471140708485),(1539,1876169),(1542,53330676359185),(1544,125355869667365),(1546,240189082819596848264777154576),(1548,10256632915856673923093),(1551,4612122919274195165209),(1553,1220644),(1554,1351829),(1555,7969822190145161535621),(1558,218261246197764),(1559,55528088870931),(1561,59380608049188),(1564,26642513945),(1567,139104127090728),(1569,3914960668636651497293875316981847),(1571,35738289102889),(1574,3578997148809330630676),(1575,8389402715),(1576,7969862735736215904406),(1578,68726725288027),(1580,1031445275443667077),(1581,8389492787),(1585,15571132580),(1586,3800452665933491150870),(1587,418884799030812742),(1589,47832917008409),(1594,549499084701319205),(1595,463922444571959369),(1596,436900846807162889),(1599,9445602257235738861721),(1600,17181941995),(1603,923333042709495965),(1604,990887036516016261),(1605,17114341551),(1606,11216075287318893994000),(1607,17114833116),(1608,218259836411922),(1609,1134975279509479447),(1610,57181383196708),(1611,26642554905),(1612,237587),(1614,7969822189595405746312),(1615,128658431582413),(1618,65288746528717261757423752),(1619,38387453524891685003911241),(1620,8560081976655388672039),(1622,7416383844085396471847),(1625,69827377766429),(1630,396356901530705925),(1632,1148520721666203800),(1636,391847256401567769),(1641,117269383594356077916061712),(1644,572024229798092847),(1645,3959660569),(1648,8560118009301034123397),(1649,127558718095469),(1652,684603773108674584),(1655,69827377872990),(1657,6778478633),(1659,31435650374687562141933576),(1662,3579082729848782200849),(1663,6862873412388811972632),(1665,842274297670394025),(1666,869297544769233062),(1667,574464631308560197744541761668),(1668,70125077104573321095487640),(1669,756674562896945192),(1671,396351403905458184),(1672,139653681873022),(1677,7969822202239789465736),(1681,128656552181818),(1682,15705145516),(1688,218255809880082),(1689,57181383196713),(1692,68726255525965),(1696,140200686084266),(1697,1153052362061488304),(1701,30829600855720030204215300),(1702,129208187396260),(1705,4649079464410648657936),(1707,14832099453),(1708,2097405),(1709,3579064689608527888401),(1710,69827176415279),(1715,1220667),(1716,69822948237350),(1717,66498447125092136012382340),(1720,2416156697),(1723,923325895078477964),(1724,864791745044725912),(1726,1783485382936789068),(1727,140204712960220),(1728,129757741613093),(1732,140204712665245),(1733,3800425643785031442457),(1734,30239120105491),(1735,8523628603),(1736,94568469176341),(1737,15905841277),(1743,125357748199465),(1748,9297978736455878959163),(1749,57430765657765662059315344),(1752,31435502800738821360656454),(1759,7084405508850257690774),(1768,12483739699),(1774,125907236135076),(1777,129757741424773),(1782,8781713156152967176329),(1784,129757741392036),(1785,5354813653491273922465216791248900),(1788,76166901865131320346353684),(1792,38387896255756103330775116),(1794,1134976933408022623),(1795,2072733),(1796,1004385735937810502),(1798,3691225113),(1803,1004356049123549201),(1805,69825498456095),(1807,9445777926760882086064),(1814,819749694543822873),(1815,468429889805295624),(1819,4612122915974116876317),(1820,7379400247656378327068),(1821,463924643527991334),(1827,102266125131899),(1829,125355869315179),(1831,572013784035156041),(1833,819749701523349529),(1836,2535541388632694724605089060954128),(1838,752158319288533062),(1840,130307497394240),(1842,3837386691973973581859),(1844,396364600662204435),(1848,105559089479705),(1849,90720179519637),(1850,563017030409011237),(1851,8389435451),(1852,15705120965),(1856,15839568073),(1858,1941733),(1861,59380406493220),(1863,14832083066),(1866,9445804950007443751057),(1867,68726658211932),(1870,2211040168855196266694229803286532),(1871,30528587003027625219530777),(1874,8227711776020429873174),(1876,1067479018654507072),(1877,129757741654036),(1879,12483739684),(1880,563009334029361193),(1881,1026875694313054231),(1888,1351735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2470668 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc5c0498c8f0fb9 0x3143e980310f8e 0xc44f787c6818b 0xc444287c68473) (w 0xd26062877701a2 0x1f1c2a5c0930fa5 0x79c3e545a58062 0x1f4c076866717a6)) (q (w 0x1e4c2d280310f8e 0x79e06287770692 0x1f7424b83eb09b9 0x1f4c07683f907e6) (w 0x179c1a4c0310f8e 0x79e0f380c50eee 0x169632088bd0161 0x1f245778d7f0fb6))) (q (q (w 0x8e43e9460f83ce 0xbfc30787dd06e2 0x3143bb81e70f92 0x1a9a0f3c0310f8e) (w 0x1c6211cc24d0dca 0x93674b86510b9a 0x1c6a1b8c19b09dd 0xe1c3e444ef8c82)) (q (w 0x196e24f87d28c1f 0x4a4349c0e31591 0x1aae1d786808253 0x251c10983010ae1) (w 0x123473c88b703d6 0x12341e681f31242 0x46a109c9470fae 0x69432c8bed12ba)))) (q (q (q (w 0xc0623a80948237 0x118c3ee854b13c5 0x118e44380310f8e 0x138c341854b0fb9) (w 0x118e01887c708c6 0x23a2a5c3a9029d 0x1a9c375869d1922 0x282456381790d6e)) (q (w 0xd9418d408f85ee 0x16fe2df8bb68ae3 0xaf2375c99b0ac5 0x120c37542bd8b26) (w 0x1f6c32c89730b92 0x38b2241c4bf08c6 0x6bc0ac828f192e 0x79c06285b50eee))) (q (q (w 0xc40a487cd0906 0x120e32d84630fb6 0x3a0424184d30645 0xfcc15e84dc8647) (w 0x1f7432c87570fa6 0x195451b863d0c7e 0x1f342f380c5097e 0x150c23187db0292)) (q (w 0x129c076810e8293 0x68424687d30192 0x1ddc01887c70646 0x5241ed84830962) (w 0x135c09c848c857b 0x12c41ed82bd0f26 0x4e624180310f8e 0x179c3bb8a2d0691))))) (q (q (q (q (w 0x4e43e680310f8e 0x166413041398292 0x118c3ed81390fae 0x17341b18a128293) (w 0x127c1498b630762 0xbc3bb42bd8352 0x1eb44b48e5302a2 0xd8c3ee811b0bc6)) (q (w 0x1f6c1ac836706ca 0x1f1c09c87d708c6 0x46c42143238062 0x46c1548ac68237) (w 0xeac1d680a5032a 0x4e43eb82bd0646 0x118c3ed80310f8e 0x46e3e981490f9a))) (q (q (w 0x178c2748a250fb9 0xeb40c9824f0a5a 0x132c23a84b1097e 0x9820cac4630fb6) (w 0x1f742f189690b1a 0x132c0ca835906ce 0x1f5c23187db0236 0x1f3401887c70272)) (q (w 0x188208dc7930292 0xc43e3835906ce 0x25f4377824e8293 0xfd20cac4750bc6) (w 0xeac1d682a9014a 0x1f5c5278ac71592 0xaf601887c70272 0xd943eb8a4f1085)))) (q (q (q (w 0x1f1c09c82bd06c6 0x32a418143238062 0x22144fa8c910426 0x65425a805f042a) (w 0x1f5c06287cd0b62 0xea416581391c96 0x1eb4729877701b6 0xd9c3ee8323059e)) (q (w 0x46c01887c7057a 0x135a0cac4630fb6 0x2a40ca84bf0a2e 0xaf408d83a90646) (w 0x263406287cc832b 0x218c2f184d70eee 0x18fc2e687170f9e 0x46c3eb86550cb2))) (q (q (w 0xaf41b387dd06c6 0x6541d881391c96 0xc43e384630fb6 0x93c2c6864a8427) (w 0x1f5c1d385e30292 0xaf41b387dd0272 0x118c0ca83b10326 0x84c25f80310f8e)) (q (w 0x131c26087ce8293 0x392c0ca82130292 0x1f1c23187db0272 0x52632d81398062) (w 0x129c3bb85e31319 0x1f3408d84d70fa6 0x46e0a481390bce 0x2b24512848f0fa5)))))) (q (q (q (q (q (w 0x4e408d87dd06ce 0xc43e384630fb6 0x261c63a83068237 0xc43e382f70273) (w 0x18ec09c41498c76 0x65634e81be8273 0x23e404d81df0d32 0x35ac141813d0132)) (q (w 0x1ddc06880cb0f26 0xf6c3e681e7018a 0x12fc2b183e107ca 0x28dc0f980190f92) (w 0x172406483070b1e 0x5243eb8987110a 0x1f1c17b811b0f96 0x24c35741498062))) (q (q (w 0x1f1c08d87cb0fa6 0x5260a487db0062 0x1f5c3d682870a41 0x1f2c2cc859d0b26) (w 0xb8a0dfc7dd0236 0x349408d87cb0d0e 0x11844a241e789be 0x23f419b869910f2)) (q (w 0xfac3d681e1144e 0xc43e3803f090e 0x1f4c0f9811b0f96 0x34942da81e70427) (w 0x1ddc06284d509be 0x221406880d5019a 0x36243c981bf060e 0x1f1c17b811b0f96)))) (q (q (q (w 0x179c0a487dd0062 0x84c3bb41bf8f9a 0x11b43c980d1019a 0x24ac32a87c90c7a) (w 0x221400c81bf0fb6 0x1f342f38593060e 0x1f7401887c705ee 0x12fc08d87cb0292)) (q (w 0x1a2c0f2867883cf 0x18043e9811b0f96 0x1f340f384d31a4a 0x1dda0f2c1490fba) (w 0x794062851d1b22 0x1f7408d87cb0d16 0x22140df87db0292 0xc43e387cd0bce))) (q (q (w 0x79e25c848c83cb 0x1a2c320860f12d1 0x794747811b0f96 0x5243ee81bf0fb6) (w 0x34428e879283cb 0x79406287770612 0x179c0df87db0d16 0xbdc08d87cb0f9a)) (q (w 0x5243ee80310f8e 0xa9c72387ea818b 0x32c3c98c9108da 0x16c44c2877701a2) (w 0x1f5c7258c1111fa 0x5243ee811b0f96 0x7cc18480c9018a 0xc43e382f7060e))))) (q (q (q (q (w 0xc1c0f980c5120e 0x6fe01887c705ee 0x4bc42e80e30ecd 0x304419b805f193a) (w 0x1ddc18384b503e6 0xbdc44280c901a2 0x1e4c06280310f8e 0x1f740df87db1b12)) (q (w 0x46e08d87cb0292 0xf6c18382ed1b01 0xbdc0df87db0236 0xc606280310f8e) (w 0x31647e85b10c51 0x14bc29a850108ed 0x140c33f411b9306 0xc7403583828293))) (q (q (w 0x1a745e382b503ee 0x36341f6870705ae 0x166c11289291636 0x79626589e8837f) (w 0x19ea0fbc68b12d1 0x86c5044213870e 0xbe432383468507 0x8fc22480d8850f)) (q (w 0x4b4057812e81b3 0x4be0de89be815f 0xdcc1d0885d0c51 0x8aa153c4eb00fe) (w 0xad430842bd8562 0x125c0bd82f485af 0xacc2ec86e7010e 0x1ada0bdc3eb0aea)))) (q (q (q (w 0x1452171c19d0362 0x13b460142ed8976 0xbb617685168647 0x44a1a3c5bf0e2d) (w 0xd260218409014e 0x8621d0c70307a9 0x336c5cd42198d22 0x20e04187a087ab)) (q (w 0xe4442e43f58f2a 0xf0a231c3c50796 0x118c435838f05b6 0x357422742db866e) (w 0xb64484444f84aa 0x27742eb89ce88c7 0xba4018446d8c02 0x120e052811288ef))) (q (q (w 0x123e6ae82550d6d 0x128c3198a691c75 0x29c55b44df87d6 0x13ae279881c814f) (w 0xcdc0ea84c30791 0x148675488ce8a3b 0x2cc296c93d0275 0x350c23e882d011a)) (q (w 0x834018408d8c5e 0x15d64368030841b 0xc2175c2eb128d 0x1a2c2c042098412) (w 0x5cc0b7817e8b03 0x5be27a8379175a 0xc20b9c3eb13f9 0x138c4d2417f9356))))))) (q (q (q (q (q (q (w 0x4960a2812486f3 0x1dfa0a2cc9f084d 0x1e1447b8455143a 0x172401887890eae) (w 0x1dd44658987086e 0x195426289871076 0x138e18b878d0c76 0x18ec66c83691751)) (q (w 0x179e42686708b1f 0x59c43f85270ec5 0x20f414b807b157a 0xd641b0877b0cd2) (w 0x163c27187730bce 0x19544c384bf0b92 0xc5c3c680310c76 0x21942db8cee89c7))) (q (q (w 0xeac1d881b10a16 0x142c3384527898e 0x2dc3b645e78752 0x1ec00781670ec6) (w 0x1dec3348297107a 0xd641b383610ef2 0xc429385e7075a 0x261c3b984bf0b92)) (q (w 0x138c5078c4f0caa 0x241432e45278c76 0x1dcc5b183590cbe 0x1e34271804d11b6) (w 0x138e2718cff0a4e 0x2742293ca5d0061 0xe3429b867b0bea 0x183e1f584848bcf)))) (q (q (q (w 0x161a308c4c71275 0xf0a2c3c2ff06b6 0x140c33e4621902a 0xa340f989328a07) (w 0x138c3be428d8b62 0x196e18186a28c97 0x1b0232ecce90efd 0x19c6009865f8606)) (q (w 0xd5c009853f0d81 0x16541788309017a 0x1972351c2f7044a 0x15ec18381f3120e) (w 0x197617b82250b2a 0x197632e89290f11 0x1bca373c4a71089 0x4040098ba30556))) (q (q (w 0x2d845ed46eb8206 0x3acc45646fb9456 0x4c58a47039252 0x1c1c386869d0d7e) (w 0x8942ca87028e23 0x134c5bb47038cba 0x212426a83788e43 0x21c5ca43798e06)) (q (w 0x1aa438284408e4b 0x2a44ea840b0026 0x2752220c047014a 0x110437587250752) (w 0xaac07482250b2a 0xec0098b908883 0x1c1c386869d0d7e 0xaac074844107da))))) (q (q (q (q (w 0x11062ca82250df6 0x110424d8061117d 0x21c4319853f07d2 0x363445683570af6) (w 0x150c11285950492 0x18632e83790e06 0x8942ca80ed1159 0x1c0c2a1844086f3)) (q (w 0xd5c29f88710c66 0x184256857b1b1a 0x1654456865d06f2 0x31343924441844a) (w 0x1afe15580e90dd6 0x2cf435f859119ed 0x11c11081f30882 0x1bec155871107da))) (q (q (w 0x15ec43880e90a7e 0x16546c688ad06ae 0x1842568703044a 0x95a030c65d06f2) (w 0xf1c16582e914c6 0x1a1c11285951342 0x215c50786a281d3 0x24a403080ff02fe)) (q (w 0x209a12bc3570c66 0x157c40442e99d02 0x7cc59e82e917ca 0x3d401f87eb060e) (w 0x4c698869d0d92 0x3fc44283070606 0x18dc112859500c2 0xd5c29e853f0c66)))) (q (q (q (w 0x2fcc28a401384ae 0x95c38583ec84af 0x11646c80a3008a 0x277c18483030d41) (w 0x2212051c54b16c2 0x1aec36680f5017a 0x8942ca80a3008a 0x3fc1b1836702f2)) (q (w 0x894456857b00c2 0x4c1ab853f0c6e 0x1a9a022c59510e2 0x2d8412d86a118f2) (w 0xea435a8cd28147 0x3bc24880a3059e 0x4c1b18045007e 0x15ec43881790a7e))) (q (q (w 0x8942ca88ad06ae 0x1162ca88708027 0x207c49181f3120d 0x3d405e8929108a) (w 0x15ec1f6870d0d9e 0x18dc03080ff0952 0x22b4009849f06ae 0xc2009c2250b2a)) (q (w 0x4c18b40a39bba 0xba61f5857a81df 0x11d449486db10ad 0x21241748827096e) (w 0x184112859501de 0x2ef2077c1510026 0x4c030881311ce 0x1a8c0a5811686f3)))))) (q (q (q (q (q (w 0x3fc18483630caa 0xde20a5c2f700c2 0x18cc0a588130baa 0xd5c494817906b2) (w 0x11d436d8a0914c2 0x4c0308225096e 0x202422b882886f3 0x52a220c5d50bc6)) (q (w 0x8940228365076e 0xd645de40458b2a 0x20240ea844114c2 0x165411282e9008a) (w 0xc41bc80610026 0x11d42d58630808b 0x22140fd865a8297 0x14fc1bcc2f7060e))) (q (q (w 0x18407f822506ae 0x1160778151008a 0xbaa030c2d90061 0x7cc06485630bb6) (w 0x3be1ed8307110a 0xbdc1bc81f5060d 0xd5e1ad895e85b3 0x1e821bcc831078d)) (q (w 0x254c1dbc77301da 0x130c33f85011062 0x16dc26681228883 0x19044ae86530caa) (w 0x1106220803088af 0x1104407454b8efa 0x17d422b854b01da 0xd646b48aff172e)))) (q (q (q (w 0x89417f831d1136 0x152c4de878e8a97 0x89418e8d69008a 0x7d432f454b85fe) (w 0x157e448888903f6 0x3fc6b48aff08ae 0x15ee07f855e88af 0x89402284570a95)) (q (w 0x23a4261881688af 0x16465ba89e28a97 0x196e42f86911115 0x152c33f850106f1) (w 0xc41ac81d50cb6 0x205c2a585968cb7 0x1142fa865b06ae 0xbfc44d8d69172e))) (q (q (w 0xc21abc457044a 0x324c3c6437986f2 0x196e582877c8a97 0xbfc18e83170a95) (w 0xd5e112845706ae 0x217c075cb4f01d5 0x28441128d69172e 0x1a1c33d445786ae)) (q (w 0x226c1ac80450bea 0xc742a5845705fe 0xd5c50882ff044a 0x89418e8b970cb6) (w 0x23345d1445785fe 0x1a2c407454b8082 0xbfc18e80ed172e 0x170454d465b844a))))) (q (q (q (q (w 0x354c368841d0c92 0xdbc17f854b0d6e 0x21c5ca825a8a97 0x13a42a581ad020a) (w 0x3634256865b0cfe 0x2bfc5cb80450bea 0xdbc1ac831d1ad2 0x8941ab82ff1136)) (q (w 0x157a1b7c4570b2a 0x115c1b7854b844a 0xbfc4de831c86df 0x8946b4836f0f1e) (w 0x1cb4263834686df 0x3b412b851705da 0x115e25a80ee868f 0x216424f803f1052))) (q (q (w 0x22240fe803105b2 0x8941ab82ff1ad2 0x3a22afc36f01fe 0x3a644d835912da) (w 0x3a440985211685 0x215c22b882681d3 0xb6424f803f01d2 0x22240f981fd0062)) (q (w 0x3fc11282ff172e 0xd5c508855f06de 0xfc07f854a807f 0xf94007403f86de) (w 0xd5e60280ae81d3 0x1eca1b7c0250fd1 0xc222bc7e1004a 0x1b1c06b42998532)))) (q (q (q (w 0x152e2c684148a43 0xfb431f81230909 0xc0c384892f0452 0x17343608139051e) (w 0x8040fc82f7093e 0x12a4256854b17da 0x154462a88f48247 0x14dc5f681230cb2)) (q (w 0x12a42a582010b1a 0xacc15a8ac68247 0x9e613c8030851f 0x35da159c3870785) (w 0x182203bc0df00ee 0xb9c018454b8702 0xb96172803085cf 0xc2108c2110061))) (q (q (w 0x82c0184205840a 0x157e2f680308417 0xc22f4c5e90061 0xa8c01845d78bae) (w 0xa6e14d80308547 0xc22f6c5ef0061 0x1e4018407380e6 0x1ee03d803080f3)) (q (w 0xc214fc29f0061 0xb84018429d853a 0x9f613e803085c3 0xc203ac0750061) (w 0x176c0184295852a 0x17762ee80308bb7 0xc213fc27f0061 0xa4401842818502)))))))) (q (q (q (q (q (q (q (w 0x9de13b80308523 0xc213dc27b0061 0x1c4018406f80de 0x17be3b6803080e3) (w 0xc232dc9390061 0x288c018465d92ca 0x1a1e54580308cbf 0xc2351ca2f0061)) (q (w 0x2b8401846bf904a 0x1b3657880308d8f 0xc2368cac30061 0x2ef401846eb9762) (w 0x1c0e42080308df7 0xc2382cc870061 0xe94018470b9392 0x1c465e28030874b))) (q (q (w 0xc2396ca990061 0x2a84018474d9706 0x1d8e48480308ea7 0xc23b3cb410061) (w 0xa5c01840238046 0x1db64348030852f 0xc22d7c5af0061 0x2dfc01845658aca)) (q (w 0x1e0643080308eef 0xc23c9c8730061 0x21f401847a794fa 0x1f1e47b80308f5b) (w 0xc2299c5330061 0x13c018437b86f6 0x1f2644e8030809f 0xc23e5c7fb0061)))) (q (q (q (w 0xdd401847cd952e 0x1f4e644803086eb 0xc2144c2890061 0x167c01845b38b66) (w 0x16262c480308b3f 0xc2218c4310061 0x115401842c38586 0xb06160803088ab)) (q (w 0xc21aac3550061 0x227c01840ad815a 0x1f6e46e80308faf 0xc23eec8fb0061) (w 0x378c018405780ae 0xa8615080308fdf 0xc2273c4e70061 0x55401847fb933a))) (q (q (w 0x47e08f803082ab 0xc216ac2d50061 0x118c018430d861a 0x11b6236803088c7) (w 0xa62018c0ef0061 0x109a077c2bf0576 0x2fc441342bb8a4e 0xafe3f8878d1092)) (q (w 0x353240ec07d0539 0x9fc2e348258b5a 0x22040a787de9057 0xeac1d68dd1014a) (w 0x19ec23683590fb2 0x1f6c2eb862d08f6 0x137c31c47d98c02 0x1e843ca853705ee))))) (q (q (q (q (w 0x2e3c11744df8f36 0x16141d681131a1e 0x12142bb886307fa 0x187425789d10d1a) (w 0x1a743a286c1082a 0xbec0608ad904c2 0x2484187830713d6 0x16345f6853713ea)) (q (w 0x266415e85768183 0x15140528c8c845f 0x8bc130c3ab075a 0x1a7437887450dc6) (w 0x14dc2c682fd15b2 0xff60fe81f90402 0x9862c6853704c1 0x19643298433079d))) (q (q (w 0x1a362c685370aa2 0x9b2416c5bb1249 0x9ec04c426d8a5a 0x11bc5a2452d8b8e) (w 0x20f626984269063 0x114213dc27b0b8d 0x20fe213845188de 0x6261a8818903dd)) (q (w 0x26428085410129 0x245c3b888548a83 0x17a45a2484183aa 0x3c60788570909b) (w 0x15c64088d39079d 0x20463b581d70c49 0x213e1d382f70ebd 0x109a428c90d0ae1)))) (q (q (q (w 0x203442848558d0e 0x24ac308887a90a3 0x218632088891122 0x21b6627886985f2) (w 0x7f427383310f89 0x221418783d50fe6 0x1784235487190b2 0x1b6c4cb8d1102a2)) (q (w 0x12c423a85ab07b6 0x7c03d80e088d7 0x244c688848d0896 0xec440c401f81fe) (w 0x189c31585d50596 0x11d420c801f0746 0x175c688401f8962 0x3a00fc01f0bd2))) (q (q (w 0x1f12070c3a301b2 0x3843f98a4f05ba 0x216400f83dd1cf2 0x98440c401f88d6) (w 0x1bc437185a1045e 0x175c17280ed0e96 0x1f1422e86a10d3a 0x80440681150226)) (q (w 0x24842da81fd03f2 0x103c01c83cd1cf2 0x5442c68537082e 0x21642588475140a) (w 0x7e00f884b08d6 0x162c2d887470f89 0x11ac42c801f07f2 0x221446187f2803f)))))) (q (q (q (q (q (w 0xb760e7816681c3 0x210a056c0ad001d 0x275408a8b670086 0x1ec3b640438556) (w 0x6f4097842704f2 0x39dc403874d0d0e 0x1eac26b824510be 0xd6402180c901a2)) (q (w 0x20a450283b1075a 0x3444384417803e 0x190455288908833 0x1bec403835905f2) (w 0x1eac26b81cf02aa 0x1a5423b885f0832 0x150c20b88190baa 0x264160833c882f))) (q (q (w 0x584038818b102a 0x17541e586fb05ba 0x201c6b381cf08ee 0x62e07f84d702aa) (w 0x260c160c2790535 0x1fcc0f983810df6 0x2244442830f100e 0x11dc0c587ab01a2)) (q (w 0x105c42c8e850baa 0x3c03a829e8317 0xa5c3a6812f04f2 0x161424342dd89ae) (w 0x7cc45d856b059e 0x3a144448a0716aa 0x10661d682ab101a 0x212c20c82dd100d)))) (q (q (q (w 0x10c06480d10f56 0xec416583ad197a 0x2814742818b1032 0x105c42c801f1052) (w 0x62e2378e1e803f 0x224416ec155100d 0x24ac3088888882f 0x106617c887b0c82)) (q (w 0x27e43d5841705ba 0x5f42728b3e882f 0x1a9c38f89df098e 0xb3c64b886d1cb2) (w 0x20641d88893059a 0x17864fc8c4f082e 0x1784308c17f10bd 0x1fca2f0c01f140a))) (q (q (w 0x336c44288070432 0x1eac2f087c501a2 0x22a440c4219848a 0x9143d580d10432) (w 0x318a10cc01f140a 0x2164313c5ad041a 0x217c2f087c510a2 0x18aa00fc01f0432)) (q (w 0x1bac14d847d0ace 0x3a142d783e1104a 0x16b41778533041a 0x20a22b3c7c70433) (w 0x17862ca859d11de 0x23bc0f987e51051 0x89451046db8ad6 0x3aa0dfc59b037e))))) (q (q (q (q (w 0x7c12287ab0342 0x1bae0d08a0281d7 0xcc36d83a3151d 0xcc415b45d38ba6) (w 0x209468842b785de 0x62c4fa81f30db7 0x1c7e2ea82ef0b5a 0xcc2e98c9f1a21)) (q (w 0x1c7c3e2884b17e2 0x174e23588290baa 0x10fc0fa881b0fa9 0x341a38fc81913ea) (w 0x22140f981010506 0x16b44d3833b13ea 0x6ac0cc871f0f8a 0x7c18885d31032))) (q (q (w 0x3a141c0ff08d6 0x168c3a845d3840e 0x20a442583eb0066 0x101c1f483e508d6) (w 0x11ac414859d079a 0x28e10480a28b47 0x28c3a88e850fdd 0x189c3e280470b46)) (q (w 0x3fc2358ae31052 0x1bea141c2830fe6 0x404070446b8702 0xbdc00f83590636) (w 0x64c04f88c30fe6 0x1f4c3a8409f803e 0x1eac73b8807052e 0x2064070c1a10dd6)))) (q (q (q (w 0x217c00f8193013e 0x27e141885901d6 0x38642c819301c1 0x34440381550f55) (w 0x20640fe830f1112 0x216404f87c501c2 0x3ac42f801f0506 0x3866278416813f)) (q (w 0x15c40aa8c910ff1 0x2064075885f101a 0x27c0d187ab035e 0x159c40c4155803e) (w 0x27c0d187ab035e 0x5560aa8859003e 0x20640aa80e10f89 0x3ac42f809f035e))) (q (q (w 0x18f4329401f803e 0x303430b891d1aa6 0x150c62781b516fa 0x19344fc815a813f) (w 0x15ac04f801281c3 0xc7a04fc0e11d0a 0x964035803b0706 0x165411282211756)) (q (w 0x256c315406b8026 0x268c12183e101d7 0x1c3c019855b11de 0x27c0f9806b00fe) (w 0x3a14188824901c2 0xcc232406b803e 0x1fdc46f879a813f 0x84c6e8834681c3))))))) (q (q (q (q (q (q (w 0xab439281ad1ab6 0x3840238a2b1716 0x18a422f85ab03ca 0x89401f85f50c5a) (w 0x1a2c23b809f0026 0x3a1419e806b074e 0xc44124801f01fe 0x3a7c0df406b895a)) (q (w 0xcf415988011ba2 0x1a2c188824901fe 0x27e01f8477003e 0x18bc6a1809b08f9) (w 0x92c5c582ad0e4a 0x9241fc80471456 0x4c04f85f5044a 0x7c34583a7095a))) (q (q (w 0x1a2c2d3409f88ee 0x92419e876e81c3 0x1e720aac68b08ee 0x25020dac79705fe) (w 0x6fe2568c1f09d2 0x6fc3d281ff0369 0x1f041c7809b02aa 0xc4407f80e103ee)) (q (w 0x38603f868b0426 0x1f945bc8aff0e49 0x26c0df879b0f2e 0x6d6466872482ab) (w 0x1e5c3f28b7915fe 0x19fc2748c1f0f36 0xe9c25681550f82 0x160403f868b0426)))) (q (q (q (w 0x55419e885a82ab 0x1a2c23b809f01c2 0xc44124801f01fe 0x1794183406b80d6) (w 0x19544b986590c7a 0x108c32a87b8813f 0x357441740e1897e 0x1afa0aac21709da)) (q (w 0x17a43cf41bf89b6 0x2b4c24741e58bae 0x2b6425687590e2e 0x89c2fd41f78e7a) (w 0x1a744178749011e 0xad42478255010e 0x7dc10b84ed0646 0x1d02047c4ad0eb2))) (q (q (w 0x1e520fbc5d1083e 0x7fe1ac838114c2 0xb644cc85bd1c75 0x1141128a610e8a) (w 0x175423342139a62 0xa0e17284528443 0x1eaa159c64915a9 0x75435f40838106)) (q (w 0xe1c2618470863f 0x1d242fd866c868f 0xdac43280870976 0x21e31d858f146e) (w 0x19342cf87b90cc5 0x8d40414383910e 0x191c1b08344882f 0xd8625d866c868b))))) (q (q (q (q (w 0x1ce43cb83450ee5 0x18341f982050b12 0x8d43d584170f2a 0x1f343cf42058f32) (w 0xe944e68795047e 0x22240f98cf30f4a 0x105e742856a846b 0x1e544fa84659596)) (q (w 0x1e5c13e81f1047e 0x1e641028791046a 0x51648c8144846b 0x3fc6bc44678066) (w 0xbf43ca83d10d82 0xc3c2cd84150cc2 0x8243d2830713ea 0x77c11a81f303d6))) (q (q (w 0x11920f5c2050f22 0x1e7a102c1f30492 0x8d61898d4d0aca 0xc0a189c8350f51) (w 0x11963728c91045a 0x28dc2fd83610db9 0xd8631d858f130e 0xd843d583970685)) (q (w 0xe0c3d48bed10a2 0x32443a2820103f2 0x99c19a8773101a 0x8ec0f9837305ca) (w 0x1cdc3d543618f22 0x1dcc1b08797068a 0x105c13387a5066a 0x1e6411d837305ca)))) (q (q (q (w 0xd86102879103e6 0x7e41a184650ae1 0x1eac3d2835906c6 0x7cc4d88235029e) (w 0x1e6444282050f22 0xc4c4e68796840b 0xd843ca8799040a 0x8d63f7800e840b)) (q (w 0xc1c31a86530b92 0x8140f587dd0f52 0x112c2b8846e86c3 0x441f1807915b2) (w 0x25cc25f800f0f3e 0x167c31a86530b92 0x22243cb81eb060e 0xc4c1b087a5040a))) (q (q (w 0x4610288890f2e 0x319c38a842d1b61 0x17b42ed879e83d7 0xc4e17a87a0840b) (w 0x19c21b0c17f0f51 0x1bca1c1c885044a 0x7d40fd8671171e 0x8940a782f106c6)) (q (w 0xf8e2ca888513ea 0x7be1a889b503dd 0x2ab2232c1991175 0x1a9c24b86cb1832) (w 0x5b40b886d888e3 0x1e8471c84a308e2 0x3a142328e810f36 0xeb41d582cd059e)))))) (q (q (q (q (q (w 0x44313879107c6 0x5e436c416d8f32 0x1e6c3d084a302fa 0x28dc63388a682e3) (w 0x128c0b886d50c76 0x3a043cd87a11c72 0x1e820b8ce850a86 0x1e6c15a82b105d2)) (q (w 0xf8c2ca8e8102e2 0x5b41a087990022 0x3a14313879106c2 0x38e425180a682db) (w 0xec4740879b0f42 0x1654742816d059e 0x1e6400886270f22 0x1e6c71c85f2814f))) (q (q (w 0x158c2ed82ea82db 0x1e840b683db096a 0xc9c3b986c1017a 0x22240f981f503f6) (w 0x4405387971122 0x29e3cc86270f22 0x29e05387030585 0x19bc51284bb1239)) (q (w 0x250a0b8c9870c76 0x7f42f582b590a6 0x1e1c2c786530a9e 0xbf464886f104c2) (w 0xc245f6863507fa 0x1e943cc8885061e 0x5b2174c011014e 0x1dcc0798025005e)))) (q (q (q (w 0x17641b583e905d2 0x1fac36486e304c2 0x324434e83fd0de2 0xbf456581fd0402) (w 0x2fb43ca863505f6 0x16344428309061e 0x29c3d280110a6e 0xc4c20a40f38f32)) (q (w 0x195425d8639060a 0x4429b858d0c7e 0xba607980a70f4a 0x8bc141831109bd) (w 0x1e4413085e303f2 0x1bd43a187ab0182 0x1c5c51b809f0dd2 0x17242e687150e32))) (q (q (w 0x2fb400885370b1a 0xba405387a50f32 0x10cc38a42eb86c2 0xba417585510cb2) (w 0x2fb400885370b1a 0xba605387a506c2 0x2f41fc816d0f41 0x31c2a88c9107a6)) (q (w 0x4429b858d0aa6 0x29c3d28bed01e6 0x5b64978414818f 0x1634063864f0e36) (w 0x34e462785710022 0x1ef2063c0a70f4a 0x1f3c09185170152 0x98416b822f1066))))) (q (q (q (q (w 0x25cc18381fd03f2 0x1bd43a180c7146e 0x34e437287190e2e 0x2fb41748571189e) (w 0x16343cc836101e6 0x29c3d280110a6e 0x84410487548023 0x31e3f78754814f)) (q (w 0x9f44dd82e70535 0x29c00880c701e7 0x31c4368796818f 0x20b437087ea818f) (w 0x190400280bf0406 0x18e2002c01910f6 0x6421b80050e26 0x21ec49582f9189e))) (q (q (w 0x1e5c32088911112 0x31c2a1879108aa 0x17b43cf4005840a 0x4400282a1017f) (w 0x1da2063c0c7014e 0x31c3c880a701e6 0xa8405f8011000a 0x1600880a7000a)) (q (w 0x1e5c444898f10f5 0x29e0028011068e 0xcc2ad891915dd 0x29c3d589870b92) (w 0x17544088084814f 0x260c32e833c810b 0x17540ff86fb03aa 0x2fe00880850f22)))) (q (q (q (w 0x24ec698841d1af9 0x2034257804709f6 0x2244444887b05f2 0xfc3ca83df0ee6) (w 0x1e4405f87970c82 0x52c3cd85930a86 0x1400885d508ee 0x37c2002c0a71d0a)) (q (w 0x3a14002803f841a 0x1fbc3a98754800b 0x157c00885c30f72 0x1c2a053c0050f52) (w 0xb9c50a875504fe 0x170c3dc87ef014e 0x143d480110abe 0x1e6c2f38342800b))) (q (q (w 0x143d28983049e 0x1e7c269838d0d16 0x322c3d08011012e 0x7944cf40978022) (w 0x25c3ca80110d16 0x15ec220831c814f 0xd0c02282250bea 0x1e5400882ff014e)) (q (w 0x9e46a040a7812e 0x1a2c1c383c71306 0x29c3cb40bf8022 0x29e0088477017e) (w 0x1e8471c84b10601 0x260c2fa807f090a 0x143d286650cfe 0x46a05fc0110d16))))))))) (q (q (q (q (q (q (q (q (w 0x12c423a89af11fe 0x38e42c140c78d16 0xedc2538499018e 0x1dcc05f84e90f42) (w 0xbbc04b87950a3a 0x2fe00880a70f22 0xedc2598337118d 0x260c17f831b01c6)) (q (w 0xe1c1c787c10f2e 0x29c3c880bf06b2 0x25e00880970f2a 0x29e008868b1901) (w 0x1ea405387b91105 0x61c37d40a78022 0x1a2c1c3867f0292 0x15c205fc0970022))) (q (q (w 0x22243208653125e 0x29e3cb80a7018f 0x25c00287a5017e 0x43c06586a0817f) (w 0x1edc1be81ad0df2 0x1564146809902d2 0xcb43b983b713de 0x8a4113879105de)) (q (w 0x199c1d382f71252 0x25c24f80110d16 0x86c2428e390c0e 0x17d43d085370aee) (w 0x1e9405f807f0b1a 0xcc40c4410f800a 0x43c3ca8d050666 0x86c0088341070e)))) (q (q (q (w 0x16342fa85370aee 0x143d280bf00fe 0x143d28097014e 0x29e17c8138812f) (w 0x143d280970f56 0x25c04140bf86c2 0x18ec070879e8107 0x1a1c04b87ab06c2)) (q (w 0x2fc3cb80110702 0x112c25c846e81c3 0x2a443cf829517b2 0x1d5445b802703da) (w 0xe043438e730e5a 0x4419980bf0f2e 0x17a403c82a2804f 0x11dc396879f0eaa))) (q (q (w 0x1e5c00883810d0e 0x9240708027017e 0x1dcc0238414804f 0x86c120886b04b2) (w 0x11dc0138d050782 0x2fc3cb83810b36 0x143d281fd0022 0x14013854a800b)) (q (w 0x92400880bf0f2e 0x1604b87ab07ea 0x1e5c008838107e9 0x9e04b87ab017e) (w 0x364c151825f0c55 0x76403480ab016e 0x25bc6828185046e 0x111c19880090d0e))))) (q (q (q (q (w 0x9c04187951186 0x2fc3cb80050f22 0x11dc04b87ab06c2 0x260c37d40058022) (w 0x1fc31740118baa 0x9e2c5858d08f6 0x1fa03cccf30095 0x7c3c740838b1a)) (q (w 0x2ae0e78004812f 0x10e205bcb590b2d 0x12cc3c940bf899a 0x3862da801f0f1e) (w 0x27c39e84bf0996 0x1a9c1d68175017e 0x25742bf88591042 0x27e0d2850d0e6a))) (q (q (w 0x12fc26680e10e79 0x165416b40bf8a1a 0x19540f98633082e 0x27841d580bf013a) (w 0x15fc42c809f059a 0x1974435409f92ba 0x24ac40380bf8d7e 0x27c40c801f0f1e)) (q (w 0x93c259884081c3 0x12fc26585d503aa 0x27c40c833301c2 0x27e124801f0f1e) (w 0x1842070c0331231 0x34ca04fc7f3013e 0xfac0f5410f8b36 0x128c30f85b51256)))) (q (q (q (w 0x212c1f98793100e 0x72425984d70e9a 0x20a4742824510be 0x1e0208dc00501b6) (w 0xa5c3a880750642 0x36c08d886d100e 0x217c74285e1180e 0x325208dc005048a)) (q (w 0x5260fe859b1182 0x1fcc07f811b10b2 0x9dc0f8409f813e 0xa5c3a8411b847a) (w 0x27c04b414b900e 0x5a60688004813f 0x4cc0968059065d 0x15b43b441338dde))) (q (q (w 0x20a425186530b92 0x39dc42c8641004a 0x27c3e2885f0fe6 0x217c73b8859021a) (w 0x5d63f9809f0f8a 0x120c2cd030265 0x12cc0c2418989ae 0x3240ba8807066a)) (q (w 0x5d63f9809f0f8a 0x1d320c2c4d70e99 0x15fc00281c901b6 0x17646338034839f) (w 0x9ac13183eb143a 0x201c21b81cf10b2 0xbec17c84bf0ca6 0xc2451486350c6e)))))) (q (q (q (q (q (w 0x9442f88290946 0x5d43f9809f0f8a 0x5d408687f282eb 0xc520e7c09f0f8a) (w 0x15fc00281c901b6 0xcd40ba81cf10b2 0x217c04f87c50fe6 0x13542264175812e)) (q (w 0xd642ff417582ea 0x1fcc0048096839f 0x1d420ecc09f0f8a 0x36c40380570d9a) (w 0x21642bf80051cee 0x1e3c0bf885f021a 0x27c3e287f3003e 0x309c244804e821b))) (q (q (w 0x1d440e280710cbe 0x13bc40386cd0bde 0x1f140868829066a 0x5fc42f87f3013e) (w 0x7c3c780db02ea 0xac4d3875083cb 0x27c3e287f30b5a 0x7c3c781e510b2)) (q (w 0x56415581768057 0x27845b184cb0c7a 0xac0028a0f0352 0x9424f810d1052) (w 0x1f143f9801f0f1e 0x5d40ec8819013e 0x207200fc17f10be 0x8647428565028e)))) (q (q (q (w 0x9bc13380590b5e 0xc4419b82ef12d6 0xc1c0f985ad11e6 0xae42c801f05ee) (w 0x15943e589630c51 0x16b42d782e51d0a 0x23cc0158507104a 0x216418381f30b5a)) (q (w 0xae326801f05ee 0x27d414b81f30159 0x15fc00284ef100e 0x30c0a5409f803e) (w 0x15c00f857f000a 0x1406d809f1052 0xb7202bc02b0afe 0x71c0d3882909de))) (q (q (w 0x36c02b8819066e 0x1844015857f000a 0x15e46d80048057 0x1204fc0590251) (w 0xac05b40ad852e 0x324349812c821b 0xf241ac801f110a 0x1b6a094c33705de)) (q (w 0x201a0a5c5ad0316 0x15fc4e68005030a 0x5d600f88850192 0x2094489868f1a21) (w 0xc1c0f9817510b2 0x7c17b81291032 0x12cc086885f0056 0xb1413441298056))))) (q (q (q (q (w 0x616103823082ef 0x282c0e088370295 0x70441b85ad030a 0x142bf88590dde) (w 0x43442f81290392 0x174c0a541858056 0x15fc42c818500a6 0x7240e08005106e)) (q (w 0x43442f802b0252 0x17540ba88188253 0xac2bf80050392 0x4a6094810d10be) (w 0x12cc26b882516d1 0x7cc015812910b2 0x221406482f7060e 0x338c234402b803e))) (q (q (w 0x640158005019a 0xbdc183888503e6 0x16b4086885f003e 0x84a015c12910b2) (w 0x167420b83831932 0xc1c0fa81f301fe 0x7c527885905ee 0xc2086c02b0f8a)) (q (w 0xbdc0868829096a 0x1f1400f8a4f10b2 0x2e1c504401f8056 0xae0fa821d1246) (w 0x3ba00fc01f012d 0x1f4c246812f005a 0x15d400780df00ea 0x12016c4d7052e)))) (q (q (q (w 0x132c246803181b6 0xdd44e24097897e 0x71c628816102ce 0x12fc265800501b6) (w 0x1ed452787e281b7 0x14e029873281df 0x9ca086c1c90009 0x357449641298b76)) (q (w 0x5d629b860c8297 0x104a0c2c0930f75 0xd0c00f41c188ea 0x28ca0e4c35906ce) (w 0xf6c05141d98ee2 0x7b6105837a83cb 0x19ca0f8c15b0f65 0x35742fc863305ae))) (q (q (w 0x19ac53041ff87de 0x4e0b7801303fe 0x36fa0b7c1d514a1 0x39c1a441ff8cea) (w 0x27b42cc854702f6 0x1fbc4c440e787d6 0x14fc732417b83ca 0x9e44c182888407)) (q (w 0x81e07f88be840b 0x127c0ea891703b1 0xccc24d8381103e 0x846103877f0012) (w 0xd5c06d80f903b1 0xd6419980090ac6 0x172406481f3161a 0x21ec44888891046))))))) (q (q (q (q (q (q (w 0x1fdc49582f9014e 0x81c3bf849b0422 0x76617b824681b7 0x172462c80f3001d) (w 0x208c51b8987097e 0xbdc183813903e6 0x1f8c24d81d90fee 0x36e103877f01b6)) (q (w 0x1674108c317104d 0x86631d8bba8427 0x876627891d130d 0xf7c3f680931089) (w 0x212404987f0845f 0x8de45e856a8463 0x3ae4d180eb0485 0x1211ec5db0fdd))) (q (q (w 0x2bec095416782ce 0x7be1cb81ee8257 0x12120c49f1089 0x1a2c16d42439c0e) (w 0x1244224245803e 0x25bc63f83590baa 0x243f6833705de 0x5ba024c245038e)) (q (w 0x32cc0b7c2ef0baa 0x1261228049000a 0x44a122c6411001 0x24343ea885312ce) (w 0x2df418480cb01a6 0xd8c17b830703f2 0x178c54442479592 0x1eec1d683590e0a)))) (q (q (q (w 0x7cc12380ed0202 0xbdc5278309060e 0x14a428f867c848f 0xa5c016800f0fa6) (w 0x7f436e402d89ae 0x17bc3f1425983f2 0x70401382470fee 0x163404187db0bc6)) (q (w 0x1c5421985510b32 0x18fc00f82590cb2 0x156473a86330c76 0x20340a18e77060e) (w 0x20c4316402797da 0x1fc15387d90fb6 0x2fb433385e307fa 0x194c0fe85c905ee))) (q (q (w 0xad43c340838c6a 0x20c00f858f144a 0xc1448686dd0976 0x2fb440681fd0402) (w 0x18d4329897305f6 0x44c0738b4a8107 0xec42c680a1082a 0x1f543a2885305a6)) (q (w 0xc3c069880d121a 0x19b41b5820f0b1e 0x34c329858f144a 0x167c6e840e7861e) (w 0x18b4237842708da 0x3042f1807f0fb6 0x1c5425d80e7003e 0x1734041830f01a2))))) (q (q (q (q (w 0xbdc4b986530b92 0x2fb431a863705f6 0xc2401381688107 0x15dc5a640278106) (w 0x19b41b589570976 0x163c4c0866f146e 0x178c2fa801f0c76 0xb942d882830c56)) (q (w 0x7e410081fd094e 0x1724013820708ea 0x20342a485cb0b9a 0x9c25387bb0a9a) (w 0x2434346408383fa 0x194c31a83090196 0x39e30b85fa8183 0xd641cb81070fd1))) (q (q (w 0x190400f83430ffa 0x9c25386530c76 0x7a060c8510182 0xec433682cb0382) (w 0x42c2c680e70976 0x25cc3a283cf0e7a 0x24341878307082a 0x20c2e585cd101a)) (q (w 0x9c25782070182 0xa5c11a402790a2 0x3a142d285330f62 0x7240ff87ae8107) (w 0x3061ac83a70b5e 0x1eec3da83eb0805 0x20c1e680c1007e 0x22ec5c780a91d0a)))) (q (q (q (w 0x1407181790206 0x22fc1d882ab01a2 0xfe1d680ff180e 0x7c26e802d163d) (w 0x22ec5aa836b02fa 0xd6401f81130142 0x141d883ad0556 0x301c45f83f301a2)) (q (w 0x1e1c5d4402d81fe 0x13740f9801f1872 0x106c549403f882e 0x207c2c984fa8183) (w 0x133c32a40e7892a 0x30427e80e7079e 0x39e39f872f0e4e 0x207c081c5930815))) (q (q (w 0x13f4219842d092a 0x194c32c863f079e 0x1cbc429858f01ce 0x66407f88bf004e) (w 0x20c0ef80e881cf 0xfc0738c970d42 0xb40d581090202 0x32c0698c0707e6)) (q (w 0x1a82016c0d1000a 0x173c31f873f1712 0x178c00f403f8eae 0x10ac21785568107) (w 0x214c3c383ac81cf 0x3a62c78b8f192e 0x41e31d81710ca9 0xec406081a1099d)))))) (q (q (q (q (q (w 0x1ad445d87230e76 0x195421b810706d6 0xc32060c63b0ca6 0xc3a084c2e506e6) (w 0x9e44a640b5816a 0xc6415482e28217 0x1bc10582a282e3 0xa8a0e0c08b106e)) (q (w 0x1b6039844b00da 0x327a039c35b0631 0x33443c41c98846 0x3ac20b41ff81aa) (w 0x1fc0198e85023a 0x92401981c90e1e 0x22e403b40eb8622 0xa5c007810b084e))) (q (q (w 0x1f542868789000a 0xd8c2cf8c0d13be 0x27340a7880106ca 0x27d40fe81f503f6) (w 0x276400f407781d6 0x1f2442a407780ee 0x26413c846281d7 0x1d40b287d30302)) (q (w 0x47614b87e7157e 0xa5c55f834d01d5 0x5963e9800e81d7 0x21220c0ce850dcd) (w 0x129c0c0820f804e 0x129c10788448303 0x81c253818102f6 0x41c1b5884282f7)))) (q (q (q (w 0x1a5a083c0e90b1e 0x2d9c12980150142 0xaac18781150086 0x5fc0bd83b113b6) (w 0x4ba0c0c1a101a2 0x228403a87d303da 0x7a107c801052e 0x3a43df820f068a)) (q (w 0x1426b817f10ae 0x2282107c01f0302 0x261c3df85c90f4e 0x5fc14b885701d2) (w 0x188c1d888010596 0x604002820f035e 0x3ac1a7420f803e 0x1a1c06487830f5a))) (q (q (w 0x12b400288051152 0x1bfc1ac8e0701d7 0x7c00281af075a 0x1fc452787c2846b) (w 0x1f4c097865d03da 0x201414b8abf00ea 0x9c11a84d702fe 0xd140c08005041e)) (q (w 0x121c2c1420f803e 0x26bc2a04235904e 0x3dc11a84b108ea 0x26c05081130bc6) (w 0x8ac43187d50762 0x1b24371835b06ba 0x6340fc869d0052 0x32c5aa83271112))))) (q (q (q (q (w 0x9c1d3830901a6 0xd04107817f02f6 0x42c097402985f2 0xa5c55f810b8fa6) (w 0x1426b8029100a 0x9c107817f0302 0x5fc01380ea8053 0x5ee0d783ad06b2)) (q (w 0x187421384850d55 0x124426882b30852 0x95c176811309d2 0x2fac05480a1119a) (w 0x1f54393872f0e8a 0xbe444481f91922 0x2034333817b1352 0xec41d682ab06b2))) (q (q (w 0x9c45480d3035e 0x83c0c08029095a 0x22245c48698804f 0x203432082f9064e) (w 0x215c25688a901a6 0x109a014c17f004e 0xa8c2e2817b8bd2 0x1c420c6c0750532)) (q (w 0x2b5c42a882308f2 0x1efc3f684e50bde 0x6340f9820b13ea 0xa440082971142) (w 0x224c1d883590596 0x60400281af095a 0xa610780270cce 0x135c14b810b1141)))) (q (q (q (w 0x4dc36b872a8217 0x78c1a584bd099e 0x21ec0698699086e 0x224419388891256) (w 0x200432082f916aa 0x215c014880d0216 0x14107817f004e 0x301c10340278302)) (q (w 0x5a45144029804e 0x316a085c4bf09ae 0x32475583090b92 0x42c01384b1128e) (w 0xc3c0f988d6826f 0xc2431a86530b92 0x2a7c11f4169804e 0xa145e585c70436))) (q (q (w 0xf94213858b001e 0x5a4246855d07c2 0x1fdc31b810b004e 0x1f8c18781f31122) (w 0x194c2e48137110a 0x158a085c3090c6a 0x194c2e4810b0902 0xc3c0f983090c6a)) (q (w 0x42e013802d004e 0xb408580430759 0x1192021c029004e 0x18dc2a280430356) (w 0xc3c0f982370b26 0x9c01683090c6a 0x30436a40438216 0xeac0d5819905ae)))))))) (q (q (q (q (q (q (w 0x8dc2c980430762 0x221431a863703e6 0xb41848891061e 0xb601385430216) (w 0x7742bb863d0991 0xd9468782530b0a 0xaac2a188bb020e 0x7cc20b8bf51126)) (q (w 0xa445480d3004e 0x18f40ee4043805a 0x15dc48e866b0ca6 0x233434c851703c2) (w 0x150c02182cf0152 0x7cc20b8bf51126 0x313c45480d3004e 0xb4014880d035e))) (q (q (w 0x14f435087ea8087 0x105c02186330a7e 0x22a4069802703e6 0x10e0168029101a) (w 0x9441bf86b307d9 0x15dc11580e909ca 0x27d444482ab114e 0x194c48e86370df2)) (q (w 0x2fd461c8beb0c6a 0x9c2a18c4f1126 0x1a74371845d0e1a 0x34c021830705f6) (w 0x203401681af1152 0x10e01384670052 0x10c2c58145004d 0x44c10c80f68183)))) (q (q (q (w 0x28448e86c906fe 0xb44329869d0102 0x1be45f5863505f6 0x22244fa83070de2) (w 0xaac01385431872 0x22a40698bf51126 0xa440681af189e 0x10c0608595005a)) (q (w 0x3a14021858b116a 0xa5c0b2402d804e 0x7bc12486988087 0x301c00a82fb0842) (w 0xc2408a88050fe2 0x203466d8e0d061e 0x3440d08425003e 0xa40138543000a))) (q (q (w 0x2c200ac02d02fe 0x33042038805079a 0x2cf442482bf07d6 0x209c02382130052) (w 0x92419f817f005a 0x9c60383a701fe 0x10c0e6811c8103 0x34c2b4404389ae)) (q (w 0x7c42484170102 0x2224448834503e6 0x301c4138043100a 0x5fc40680150a86) (w 0x40a021c027005a 0x2a40508827079a 0x210c20b87c70a66 0x26a419381f30f86))))) (q (q (q (q (w 0x5fc1d682ab1112 0x6bc1d88027005a 0xd6407580290086 0xb402181af075a) (w 0x5600a814302fe 0x7a013c12f0009 0xa041a940298a06 0x10e0048d08805b)) (q (w 0x1f2a027c06f009d 0xbbc2d0408185ca 0x2c613184428143 0x2752060c2090235) (w 0x127c51840e9895e 0x146028813081d7 0x4ca07bc20918c5 0x8240794103866a))) (q (q (w 0x1ce17f807281e7 0x482083c4ad03b5 0xddc30d410b802a 0x45617b83888227) (w 0x7a08dc759091d 0x1a2c00f411d8d06 0x4be1cb801e8243 0x7a098c677003d)) (q (w 0x180400f407f80fe 0x4de303801e8267 0x7a0a2c38d003d 0xe7c00f4165870e) (w 0x6061ce801e82d3 0x7a0c6c38f003d 0xe6c00f41998722 0x6ae1cc801e8343)))) (q (q (q (w 0x7a0d7c60b003d 0x130c00f41db875e 0x7be280801e83bb 0x7a107c67f003d) (w 0x19f400f42138cf6 0x8d633c801e8457 0x141200fc681003d 0x199c03442378cce)) (q (w 0x8fe333850680d3 0x120abc1570009 0x1384002413d827a 0x1ee03d8004848f) (w 0x120e3c1c70009 0x72c00241c5838a 0x37e06f80048397 0x1203ac0750009))) (q (q (w 0x6ec002407180e2 0x6e60dc80048377 0x120e6c1cd0009 0x58400241bd837a) (w 0x57e0af800482c3 0x120b1c1630009 0x50c03e400582ba 0x50e125807e80fb)) (q (w 0x61c41b8a0d1cf1 0x11d412785b10a56 0x17d4307807e82bb 0x18b40a1863084a3) (w 0x84a0a1c4b10a36 0x175c3fd4259826e 0x82e10588ec84bf 0x23b2130c12f0c11)))))) (q (q (q (q (w 0x6c589426384fa 0xf61d08765007a 0x1232135c13d06a5 0x84a139c0310312) (w 0x2b44764277825e 0xfac252840684ff 0xa3606f800e850b 0x1c425f803102cd)) (q (w 0x205c2cd8eb0852b 0x398440942978d5a 0x2cd214bc5c9052e 0xce01981c901c2) (w 0xd4a070c8d11026 0x204a0e4c1630522 0x3fc07080330292 0x1df2019c6ad102e))) (q (q (w 0x181447640e19ce2 0x44444280e30fc2 0x38c068827e81c7 0x7cc2b540e38fde) (w 0x11c07187f51112 0xa5c07088ef1012 0xcc3be8249067e 0xf441548d4a81c3)) (q (w 0x18dc17e8e2f02a6 0xc1c0238a4f10ea 0x7f42cd80330efa 0x7f420a80e11026) (w 0xce07088130b36 0x58a070c07102cd 0x1fc49f40e380e2 0x329440183248293)))) (q (q (w 0x17c3bb826501f2 0x205a0b1c233096a 0x60c74a4233862e 0x160a080048307) (w 0x50619b81c70795 0xcf202bc69100ad 0x9961e183c710d6 0x8aa13fc1450425)) (q (w 0x8dc04a4291828a 0x51440a838b08f6 0x99a14bc5d503aa 0x8d214cc3730476) (w 0x175447042a18106 0x262153c5b108ea 0x1640c6c199031a 0x9b6163806904da)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,6862909458231684333596),(3,6899911046515465175184),(4,106115154387097),(6,9445795941159391469737),(7,1327236),(8,106115624190048),(9,172880724449110320698026233861078580953112),(10,532505),(15,130856783429758),(16,62870636617056572025176197),(17,70125815077915212213698693),(18,100616656592982),(19,95668316930076),(20,1153025968815718497),(21,468404600568045593),(22,129205368479898),(23,905332388095271008),(24,10268876828),(25,105559961894953),(26,162185079373900),(27,13423403111),(30,144296340892041807317337796133443174907929),(31,2535571103425246926796811413897220),(33,8560190076241860485289),(34,60480052191273),(36,8412584585258639269988),(37,102261359853597),(38,2105597),(39,882798445630464133),(40,7416482931522797707397),(41,896309245452165257),(42,468429892825489444),(43,16980123676),(45,65289410679057909309145233),(48,1450142),(49,900803498022609028),(50,9445795944457456451686),(51,900812294652502148),(52,1076488965479981159),(53,58335319938915715913162777),(54,4787193422950786365116701177872485),(55,9731940485),(56,9731940380),(57,35738087776294),(58,9463439388),(59,459420492668264489),(60,102261359714333),(61,13758472220),(62,918813498284212253),(63,16040050790),(64,140752857989289),(65,17248010336),(66,106115422945376),(67,314474552821518699560308301840),(68,8523333691),(70,42540123653067608339101475412367958113),(71,1416263395516071695165968091218131148578373636),(72,1071984266945306726),(73,69825498636343),(74,9445732883617782431840),(75,7969876229490519842909),(76,11678236816),(78,8389361700),(79,455613017476545894949145002039),(80,1062960025931423840),(81,15369535651),(83,69827377799227),(85,106113677393948),(86,12550692892),(87,534850550051423518200377278596),(88,900820541056557159),(90,19793088544772),(91,16979574880),(92,7711626289117695385670),(95,106115422937241),(96,125906363736227),(97,68723839295543),(98,9445804952206466949184),(99,68726255525947),(103,3246811622151735681029),(108,130854165962854),(109,7379566894039280853064),(110,7379521881134630494280),(111,10000310300),(112,990879888885030940),(113,990879889287684124),(115,468429892020183076),(116,328785314934104084),(117,572010484828872721),(119,900819992307343432),(120,391848905400533023),(121,1062975419094360227),(122,84023517550922875531362322),(123,15571132579),(125,855785096552390808),(126,7379517376985113370756),(129,65288746551240207293907040),(131,436879402505281556),(132,828755250437464166),(133,69825498161177),(134,88520954478620),(135,6778552361),(137,69822679752751),(138,1315106070464888866),(139,2398283917707236851741),(141,118479416344720868509450328),(142,17249050750),(143,905324691513966745),(144,17248559230),(145,309516143387879346411172757525),(146,69823350923288),(147,454888853145362448),(148,4021597397293323141124),(149,65288709594693968510222472),(151,105015911309438),(152,131406606360702),(153,16040943742),(155,16040452222),(156,69827377799218),(157,819750800901554279),(158,102815008776220),(159,4021867639112307351570),(160,9445602257235738828828),(161,5192881235150370271288873572089952),(162,106115691372670),(163,100067035111527),(164,891805646093008998),(165,119688342164343195070939230),(166,68725986590749),(167,4362584119),(168,1630311),(169,328785315336847385),(170,2576168106353156497966814537695248),(171,88521089064988),(172,4612122915974922444832),(173,1135012663508934684),(174,633896937086467147992808104032),(175,8117288053044910587932),(176,990879889287708700),(177,60755311661705892692517017),(178,106115691405438),(179,990879888884989980),(180,105015642677374),(181,549474892626935839),(182,14647264293610287046728),(183,106114214731872),(184,970574309649219773277464305697),(185,257522661590278888780783230993),(186,891813342875525219),(187,72241877803954047448023176),(189,1941738),(191,253),(192,105015642808446),(193,9445804932963335544934),(194,756674562896617512),(196,14831845404),(197,9445777926760680521824),(198,106115691053182),(202,2576002208181169067004581118083076),(204,106115691176062),(207,3246811620502199779345),(208,105015911112830),(210,35736879603729),(211,7416419872882147139732),(213,105015911243902),(215,131407411535998),(217,463924094242054217),(218,29319919509892569751732254),(219,1053963821054165046),(220,88521357598748),(221,106113677910044),(222,88521357131804),(223,869297544701878374),(224,129753714663557),(225,200663959322640),(226,88520954880028),(227,106113677860892),(228,66497930683823062074474524),(229,106113677795356),(230,88520417607708),(231,828762948092346431),(233,633883637795498110115835592856),(234,106113677860960),(235,106113677795424),(236,8523309111),(237,131407411134566),(238,141300197212256),(242,15369576611),(243,8117468220120018092129),(244,486445941138989076),(245,2150192938532899585548998687637532),(246,842269348928258181),(247,122606217838688),(248,1135012670488444956),(251,558506284291932236),(255,3911115109376612081685),(257,468430990793285667),(258,633883637795516127813014061152),(259,13422501913),(260,15369281699),(261,864784048261972032),(262,15369314469),(263,1153052361390276734),(264,109959485063240),(265,140753461821566),(266,980486293957030776054835716128),(267,69825498669118),(268,572025879535558743),(270,4686036005705254445149),(272,990902431893364832),(277,140752388079742),(279,77379665039912727982407777),(280,1135007170179334241),(281,105561438552128),(282,140753462083710),(283,14966571135),(284,30829305676288553679716361),(285,100616656707686),(286,15772459141),(287,1157563655585259617),(288,125351037247577),(289,2072604),(290,1026922978011471972),(291,14832738332),(293,1049464070926041191),(294,15053106181177403474010),(295,1153042464376094816),(296,1076429586952806473),(298,436900847076179985),(299,866596112242148767599620784158),(300,140750240473214),(302,1783452393560875033),(303,1153052362262839454),(304,6899911046515397738599),(305,864793944269029440),(306,77378373754332715639226536),(309,855786744947400732),(310,325348827401290810495617364372725725077607),(313,972885281919991836),(314,68726255485005),(315,1153052359041409150),(316,12550791339),(317,130857723322543),(318,12550758563),(319,1153052359444062334),(320,15772115115),(321,1153051260469190752),(322,31435871731112847029248008),(323,69822948237338),(324,9445602264933192695960),(325,905316444572622988),(326,10872856604),(327,7449534511),(328,1153043563351040126),(329,68726725287965),(330,720660062750351388),(331,7969862739586251432032),(332,6789226074625289781350),(333,129754184630436),(334,1062946280492531852),(335,129754184630412),(336,130856782905440),(337,129754184581260),(338,7121298997547969658976),(339,1071967225186164832),(343,69822948196399),(347,58337423065901253399879700),(348,869299193029853337),(349,140753462182033),(350,10846969271807239315490),(352,1062952328209227940),(353,15369273493),(362,6789226074075533967496),(363,468430992672546863),(364,387339807275401240),(368,12953460905),(370,1450153),(371,12953460881),(376,56628540153878),(378,56631157776457),(385,30239120072723),(395,2072672),(399,869297544701878368),(401,69826371133531),(426,1532067),(431,869299193969451110),(438,1783460091014864912),(439,92919000907830),(440,3579082731499055996953),(441,15637749862),(444,1153027620230922398),(445,842269348928454796),(449,31435871586980064485670936),(465,16040943718),(466,15369609379),(477,16040452198),(487,217711691915340),(488,468429893161000965),(489,3911115109379162546180),(490,125356808052761),(492,360328107062009881),(495,140750441865369),(499,125357748953229),(502,179226167279687),(504,179227241136199),(505,1638599),(507,869299193969369241),(509,106115422937258),(511,220698374591201296),(514,120960775135268),(520,534852968530387177594783252633),(522,57181383229476),(524,37782510936663866170638357),(527,222658218901580),(531,1917132),(536,8560081976655321563238),(543,30239321432069),(545,109962437927015),(548,1071967224515027046),(551,21103969149529793234168197089434599454),(552,1153040265621274720),(553,9445795925764081000544),(555,7084238822330750910504),(556,10182760370069404033028),(557,4056937535863762914958918949142660),(563,1876070),(565,1153027620029784224),(567,14027432032),(570,14027399264),(571,1581233),(573,14026940512),(574,941364485729419361),(575,1134996176808091772),(577,3246847647099994120200),(578,60480052568134),(581,328785314934136857),(585,14610114065645263110173),(590,1220658),(592,4685909894469454659609),(597,436889297707253777),(600,14564270176),(601,14563876960),(603,119310501748832),(617,14832738400),(620,7010555477762724118630),(625,83571407069208),(627,9445602263284059603040),(629,436897548205547551),(631,563005485268672571),(639,12913288357382577635358),(646,26642554909),(652,122610379268192),(656,15089562766279528562692),(657,122609573568608),(658,141302076940384),(659,140753461944465),(661,9445732885817342951520),(662,1071986469458133136),(663,9445732885817342558304),(664,9445732885816805687392),(665,15369535657),(666,9445723876418527690848),(674,468430992672432175),(677,7121285486749557260391),(684,55528692850693),(688,140754468470848),(690,127558718431396),(695,69825901404219),(696,217711691735137),(707,562985691509088296),(708,102815679930470),(712,1153060605713449024),(719,15772115046),(724,6789226070776260657254),(729,1153052362329628774),(735,7449960498),(746,17248559200),(747,1941739),(750,16980484331),(751,54172004114181457039098139679637438498),(756,1941709),(760,8523358267),(766,1648386740300103726),(769,828762947690102886),(774,108863933456486),(780,1071984266005733478),(784,9445602261634725052560),(786,1153027620029792416),(805,105563317854232),(811,4612172464368527310916),(813,125906430795912),(814,12550856879),(816,6778806313),(820,684629060869128216),(834,574464024742419781414476505113),(835,15772139707),(836,7969862727489610219665),(839,9445723876418326364256),(842,2072769),(844,3689528979070252105732),(845,4575269962973801185308),(846,216056316706820),(847,269902968935805864379392008262),(848,218255339962372),(849,842269898684260492),(850,220459195646028),(851,217706389553168),(852,224852409729028),(855,16980123744),(856,3252489),(859,215507366297616),(860,3219733),(861,220455168622608),(862,33549683922831348083081220),(863,869297544701935769),(864,1254504710997364850692),(865,3219821),(866,3252501),(867,77682191642742459376820364),(869,3252503),(870,102816619503779),(871,3350807),(872,918839889650606144),(873,6752301057431114416230),(879,3219749),(882,3252519),(884,3350823),(886,4685738737340166479893),(887,95668317397088),(889,16624427273292065200537604),(893,140750441922720),(894,3350847),(896,4021858630813608386630),(897,1876133),(900,3252551),(906,3911142140323983622172),(907,216061149134924),(908,224307486343244),(909,563017030409396297),(910,572010483352526877),(912,1135035763789889632),(914,288257317273845776),(918,12752216227),(922,217711691792413),(926,217710416576588),(935,92369849450536),(937,129207985635491),(939,490950640211279948),(940,4686022487209253994527),(941,106115086336028),(942,16980476000),(943,100059853537308),(944,819744746271850524),(945,11812552844),(946,3911115109377417396240),(947,1941628),(949,106115691405456),(952,12953460894),(960,125904685727877),(961,1135035763789889564),(965,855784545856987280),(969,1053968221651796121),(974,18740379571077383293370372),(977,2231322579063310909995678104272912),(988,128657692524572),(990,2398360486598624477200),(995,15369576617),(999,32040113293503725050454064),(1000,436900846807654432),(1003,1153027620029792409),(1010,328789163828871193),(1015,15839568005),(1021,1153052362329948318),(1023,68726255026205),(1029,32040260867454665727688722),(1034,106115691372688),(1042,129207985578148),(1045,130857723322531),(1052,3726688208735562776580),(1053,69823350775837),(1054,15705284704),(1055,1153050161964122208),(1057,220701673193193488),(1059,37782769240641387075543076),(1062,130307832741928),(1063,106115086311452),(1066,13691764923),(1070,106114751733918),(1072,37782510936663866774724636),(1075,13422567513),(1076,4612122917073225850908),(1077,106114550341785),(1078,563003283695018012),(1079,257520848017082000808675057681),(1082,335907),(1083,31132127499067310207008772),(1084,3911115109376611991556),(1085,8389492795),(1090,450580),(1092,483364),(1094,77379960349964539169898641),(1096,483348),(1098,6778404905),(1100,3911115112128210075664),(1101,463904850171019305),(1104,125355198283876),(1105,38387453479840842101538832),(1106,4612122919274195189789),(1107,37783433336942139647148102),(1109,14832083052),(1113,130300651741276),(1115,13221798050),(1119,13423018073),(1121,106115154387040),(1126,436900846807425041),(1127,129757741818020),(1128,68726255067165),(1129,698125016612954162),(1137,1049448671051579432),(1139,8412440461270913384512),(1142,105563988983872),(1144,572004985391734809),(1150,11879653440),(1157,855784545856987238),(1162,1153027619828457632),(1163,534850550051491080441796223129),(1166,499959488733487194),(1168,56631627382820),(1169,3691282452),(1171,8560118005450527997989),(1173,8389361723),(1175,1787996129591074853),(1176,68725650989081),(1182,8560118009301034098824),(1183,1071965574308085862),(1191,106114751668377),(1198,8389353501),(1200,93469495549991),(1208,69827377872958),(1209,8389361715),(1217,106114550341728),(1219,8523849836),(1221,680100174488068169),(1224,1031434826929086567),(1228,1648386740300103743),(1238,43827361269562908573114372),(1240,572025878998425655),(1243,8389492835),(1244,563009334029361188),(1248,65288783422205408773832849),(1249,4612172464368527310884),(1256,495452590436966473),(1257,11073372180),(1259,436889298781052953),(1263,1783478783115190313),(1264,53330676416541),(1265,140754468831328),(1266,14966800539),(1267,7416419876731041906841),(1270,463926292795432998),(1271,391847256133091353),(1272,55529028526100),(1273,129204898570342),(1274,450596),(1275,7969898771131109802080),(1276,68725986533401),(1277,855785096552505513),(1278,31435650374687562276347921),(1284,3691298838),(1287,68727664812061),(1288,68725986779165),(1291,8560118005450527998002),(1292,490951190168395849),(1296,3837377653436489867269),(1298,69827377741886),(1299,436899197540294726),(1300,8389361684),(1301,3800358068347996520473),(1302,8523358263),(1305,7121298997547969486944),(1306,9445602264933326987424),(1307,8523849820),(1312,100066430844982),(1313,860244157367992361),(1314,7121303500597303394344),(1319,6778445865),(1328,56629010030633),(1332,3247018808627597598759),(1340,65288857168646558186635400),(1341,77378373718300619548393624),(1345,1153052361323290800),(1346,1026913084218056728),(1347,69827377856604),(1352,842274846553735320),(1365,391843407506751513),(1366,26642554900),(1368,423386749323370521),(1374,89070643478552),(1375,138549337817212),(1379,4161200166),(1380,4161200150),(1385,21103969149531002270681780360933687300),(1388,26642636804),(1389,7416383839136856023180),(1390,109961364119641),(1399,15705350341),(1407,32439284391977),(1413,163859),(1415,481919248948936746),(1419,38387305919409498479771664),(1425,128656552149046),(1429,864780199165861952),(1431,59380540940329),(1434,128656552230976),(1442,128656552034344),(1448,35738087710761),(1452,141304223744096),(1457,53330676531229),(1466,139104127287360),(1467,138554170245244),(1468,32439284260889),(1472,3837377657284981891077),(1478,1157550457016320096),(1484,5638727773255976118991888419274760),(1492,572025878998425662),(1498,572010484828954679),(1500,563003284097572889),(1501,572024230268117079),(1507,216057726263300),(1512,38387305919409498479984711),(1514,1416248422593385538386968887930174970599284752),(1516,8707854107422362206348),(1519,53330676473887),(1525,119687235224578136406892576),(1526,8389484645),(1531,4685909894469522219088),(1539,1876169),(1542,53330676359185),(1546,240189082819596848264777154576),(1553,1220644),(1554,1351829),(1558,218261246197764),(1559,55528088870931),(1561,59380608049188),(1567,139104127090728),(1569,3914960668636651497293875316981847),(1571,35738289102889),(1575,8389402715),(1578,68726725288027),(1580,1031445275443667077),(1586,3800452665933491150870),(1587,418884799030812742),(1589,47832917008409),(1595,463922444571959369),(1608,218259836411922),(1610,57181383196708),(1612,237587),(1614,7969822189595405746312),(1619,38387453524891685003911241),(1622,7416383844085396471847),(1625,69827377766429),(1630,396356901530705925),(1636,391847256401567769),(1645,3959660569),(1648,8560118009301034123397),(1655,69827377872990),(1657,6778478633),(1662,3579082729848782200849),(1665,842274297670394025),(1669,756674562896945192),(1671,396351403905458184),(1677,7969822202239789465736),(1681,128656552181818),(1688,218255809880082),(1705,4649079464410648657936),(1707,14832099453),(1708,2097405),(1710,69827176415279),(1720,2416156697),(1733,3800425643785031442457),(1734,30239120105491),(1735,8523628603),(1743,125357748199465),(1748,9297978736455878959163),(1749,57430765657765662059315344),(1768,12483739699),(1782,8781713156152967176329),(1785,5354813653491273922465216791248900),(1788,76166901865131320346353684),(1792,38387896255756103330775116),(1794,1134976933408022623),(1796,1004385735937810502),(1798,3691225113),(1803,1004356049123549201),(1805,69825498456095),(1819,4612122915974116876317),(1821,463924643527991334),(1831,572013784035156041),(1838,752158319288533062),(1844,396364600662204435),(1851,8389435451),(1852,15705120965),(1861,59380406493220),(1863,14832083066),(1867,68726658211932),(1870,2211040168855196266694229803286532),(1874,8227711776020429873174),(1879,12483739684),(1888,1351735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2470668 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xace3e180450fe1 0x109a15ac0450ef1 0x33243d842bf8bae 0xafa163c7af0f76) (w 0x60410942bf888a 0xb4601987b2859f 0xafc31485250c55 0x17540ea83ca85a7)) (q (w 0x8dc09842db8ee2 0x25615f80950c5a 0x201409682ff0939 0xf2416d8385031e) (w 0x7542ea833705de 0x12cc18b80090fe2 0x63e1f38166825b 0x109a11bc72d157d))) (q (q (w 0x17743ae42dd8502 0x228c5ea890a85c7 0x1efc1ac836901d6 0x20ec5b189e10fa2) (w 0x1fb4278849f0352 0x90c4228e1b0126 0x3ac1b4812685d3 0x6a41d88e1b16c6)) (q (w 0x9441d87ba81d7 0x1c743f442eb81d6 0xba412180eb05d6 0x3ac00a84e281d7) (w 0x63c13940eb862e 0x3c40898842831f 0x29436987f105ee 0x17c1d683ab0596)))) (q (q (q (w 0x1e342cc88271092 0x166c3e1858d002a 0xd9c48587f08227 0x1f0c08982e986b2) (w 0x543c6859b0b1a 0xbae31b83d08227 0x8ec00380590da5 0x1e1d582cb066a)) (q (w 0x16605a83d10829 0x540fe86611076 0xbd427c884285db 0x7cc0b1847e8603) (w 0xc044138415034e 0x29400385370a8a 0x20141d683ab0326 0x1f0c19a80250be2))) (q (q (w 0x44c51687f105da 0x262003c0150f1a 0x11fc55f8c9d00a2 0x17c0f982d50d9a) (w 0xcd44138415096a 0xbd433589d080a3 0xba429b815100a2 0xbb43e18025000e)) (q (w 0x20140898a2d0fe2 0x215c00a878d0be2 0x1dac11b400781d6 0xd3a028c07100ea) (w 0x7741e440eb84f2 0x4841094113828a 0x4841e4416380fe 0x1ee40b3423785e6))))) (q (q (q (q (w 0x1a1c0568abf01be 0xa8a174c071028a 0x1bc222843d0042 0x1be00a880e8043) (w 0x215c176c0c30fd9 0xc166d488048603 0x8d2186c1330425 0x2334421431380fe)) (q (w 0x7a18ac4a90762 0xc6619a83251c12 0x17d418c8a690fe1 0x27b41f5821b090a) (w 0x1c3e183591092 0x1e3218cc4a90a86 0x58a18cc319002a 0x127c5fb4163831a))) (q (q (w 0xc763ac844e8637 0x1c345e386cf01e9 0x7bc11540f58e0e 0xc962cf88008643) (w 0x1d5a193c3590425 0x9c421b834b097a 0x24ac17c887b0c82 0x167c2eb88010b8e)) (q (w 0x262138c3a30b6a 0x7bc196c4270a4e 0x20c1388235059e 0xcbe038809884e3) (w 0x5840b3865d027a 0x1efc41d8031021a 0x355c40083591216 0x1e2413885f11752)))) (q (q (q (w 0x6ac1964271802a 0x20042cf82130342 0x1fb44d880c30106 0xffc1d540c384e2) (w 0x1162138cc47158e 0x543de811513c2 0x1ae444289f50032 0x2f7c1b186b70dbe)) (q (w 0x2f41788076822b 0x22144fa89df1a62 0x13a412088cc80ef 0xcb603f801f0483) (w 0xfb21a0c13d06a1 0x127c113857d01ea 0x145c34c86330952 0x5426580cd0caa))) (q (q (w 0xd0444289f50032 0x7c2fa81370132 0xec4054832d0482 0xd6408a809b0362) (w 0x28b403b85871002 0xeb4052827080ef 0x1de5ef80770756 0xe4c04c8295146d)) (q (w 0xa7a052c395025e 0x109c450828100ea 0x45608e8d5881eb 0x4760b380751141) (w 0xd02075c1ab01d5 0x4bc19442278342 0xa560e580988483 0x6ec0e587710c41)))))) (q (q (q (q (q (w 0x1ec0b34329922a 0x11403f407b848e 0xd0e109832d8bea 0x148c31643458242) (w 0x129c5584347878e 0x14c415f862c8693 0x74417983ca869b 0xd3e09083de83a3)) (q (w 0x6321a8ca111001 0x4c429841d183a2 0x25604a853486af 0x1dc216ec2dd07f5) (w 0x22821a0c3c70682 0x59c1adc0df06aa 0xd8603a800e86bb 0x624018816706aa))) (q (q (w 0xda600a8789021a 0xd021aec07106b9 0x2ac0c4835d0ed6 0x234c07143419026) (w 0x215c32082f9031a 0x5821b5c35902fe 0x12cc018852f13ca 0x31ac42243758312)) (q (w 0xd041ac83750f12 0x63a1bac8130156 0x63e0c484b30062 0x2054038849d02cd) (w 0x62417c83750fda 0x204c05583411002 0xd0640980ab0df6 0xbb21bac0ad0239)))) (q (q (q (w 0xc41ba88010622 0x543c4810d0312 0xbb60bf88570682 0x1c40598a7902bd) (w 0x64408681810132 0x14d417687ed0be2 0x12cc1ba88010a5e 0x1e2408681890062)) (q (w 0x109a059c341002a 0x200405985f1061a 0x9cc29a843b06ea 0x4340c484b30062) (w 0x2ce1a080150f12 0x1daa0afc13d0391 0x37c450419186ba 0x1754409411d823a))) (q (q (w 0xcc41e041c98166 0xda40e442ed85c2 0xcd44e0878a8683 0x17c45c680b286bb) (w 0x2ce0e483411002 0xf140e4c1990ee1 0x109c09e802c8683 0xf1c08e82470ee2)) (q (w 0x3ac04c402d9026 0x4f60e581bb023b 0x204c0b2872d005a 0x1904747836a86d3) (w 0x5fc42b88131002 0xda61b488130df6 0x2ca094c1e30251 0x72c0c681bb0052))))) (q (q (q (q (w 0x204c090881306d2 0x1dc413e826a8053 0xb640983c7005a 0x1c414088b3053d) (w 0xecc25f8247084e 0x189401681910ed6 0xa4409817f10ae 0x204c11780b2805b)) (q (w 0x4a41a541918052 0xabc4c38161026a 0x12fc06480cb01a6 0x1e241838a370612) (w 0xb440082f90322 0x5fc42b80290c76 0x7b435188a0805b 0xf0c1a981571522))) (q (q (w 0x1dc40e3876b04f2 0xb40e581bb0132 0x10643df402d9026 0x1bb43f683290662) (w 0xbe41838309189e 0x5fc42b802d1002 0xb601488130166 0x109c2eb835501e9)) (q (w 0xd6c409807b08ee 0xd4c0ab876281a7 0x72c0dd809904f2 0x204c06983b9077e) (w 0x28dc42b40d3805a 0x21843df40f582fe 0xa1c3f6881505da 0x59c0b08071026a)))) (q (q (q (w 0x3d426084bf05f2 0x204c01480d31002 0x12740bf88570166 0x3d6069880105f2) (w 0x21145da80fb0fd9 0x71c40983b9077a 0xb4069880101ea 0xa601488130166)) (q (w 0x472016c12f0d0d 0x171a069c1c50372 0xa0407ac1330bae 0x1e24018807b084e) (w 0x1e240698029002a 0xc0207dc029002a 0x21b43df412982fe 0x5fc42b8129066a))) (q (q (w 0xa400a87890166 0x1d5a09ac0fb1002 0xa6443d88231432 0x1efc26382e5034e) (w 0x21b432a8c4f03e6 0x543c480311112 0x4d40bf88570c82 0x2cc07d88010252)) (q (w 0xb520c8c8450052 0x7cc3df8dab0232 0x5fc42b888910da 0x3ec40081290302) (w 0x7140dc80990166 0xa400a87890322 0x87432a4029826a 0x211407dc63b0432))))))) (q (q (q (q (q (q (w 0x2cc0bf88570052 0x4cc0c682128053 0x632059c42708f6 0x2ca04fc359013e) (w 0x2ce0ee85350d1e 0xd7208cca2d1025 0xc425981030302 0x262c1204103821a)) (q (w 0xd8c35084928253 0x640fa80cd06ca 0x1fb44fa8885029e 0x4d640987bf0052) (w 0x5fc42b807f0185 0x28641f5869e8187 0x257406188450946 0x208c6cf850d0e6a))) (q (q (w 0x6460bf88570052 0x4cc0f78e790821 0x4bc13b822b026e 0x1a9a0d3c475096e) (w 0xbe4320816b16a2 0x14340a881a71002 0x543c480c3034a 0x5fc42b8029171a)) (q (w 0x1efc40981350322 0x109c1258324826b 0x12fc54182d31256 0x77419684770166) (w 0x12cc09a83a711ce 0x1fb43df817f10ae 0x1fb40148e0d0f12 0x5ae2eb817a8167)))) (q (q (q (w 0x6460ee84770c5a 0x1fb4059832d08ea 0x28ca059c1350f7e 0x64c37d41a78666) (w 0xa4068882301d2 0x4cc4c1883e8373 0x12c423a8191026e 0x11dc0d387890372)) (q (w 0x4d4059814503ba 0xd640a740b38f7e 0x1fc17a8844826b 0x4d4115821309d2) (w 0x5744fb41359046 0x4d4141805f057e 0x543c484b30166 0x1a240c64135971a))) (q (q (w 0xcdc47384b30792 0xa406480d10f12 0x221440981dd0166 0x4d440980b305de) (w 0x91445341358fda 0x30c05883eb0252 0x208c251895d066a 0xa400a8789004a)) (q (w 0x2cc09a817f10ae 0xb8427383d48163 0x1e2401481dd0662 0x2c4061c8130012) (w 0x2282058c1350166 0x5441ee807f0892 0x17c25b802f13ee 0x4d405980150f12))))) (q (q (q (q (w 0x27ec4c140b18162 0xa42094c1450662 0x2c4061415d83de 0x25c2058c0b3026a) (w 0x257448e86fb06b2 0x1e242ea88e7146e 0x18ec01486531c1a 0x4641d3817f10ae)) (q (w 0x222059c0b10fda 0x200423b8a3306b2 0x204c0598333063e 0xa405887bf1076) (w 0x20041c081b88187 0x34418482f90baa 0x204c05980c30f12 0xa405887bf1076))) (q (q (w 0x25c450c81ce8233 0x13144c3891d0eae 0x9419a8a37099a 0x215c01480150f12) (w 0x208c05980b102fe 0x64c65e41358232 0xe04124869905da 0xbe417d8801061e)) (q (w 0x3441038c990612 0x4d440980090f12 0x2cc01488230232 0xa441d88128233) (w 0x247433641358162 0x13a44c38931098a 0x175431d8d570a56 0x1e242588475026a)))) (q (q (q (w 0xa405887bf0186 0x2c608c817f10ae 0x8ec2d480f90655 0xcd402f802f02a2) (w 0x2cc40980150f12 0xa2061c0b10232 0x30c004878907aa 0x74a07cc0b30162)) (q (w 0x175415382a5058a 0xcc407c838105de 0x46405880c30012 0x11840ff40b18166) (w 0x21d451485170c7a 0x208c2548a0f189e 0x2c401481a90996 0x2262059c17f10ae))) (q (q (w 0x195428b863d085e 0xa4c24f8c0d189e 0x2114061c1a90996 0x1efc40980b307f2) (w 0x5fc42b80290162 0x3e60cb84fe8167 0x5941e3819302b1 0x200423b863d03fe)) (q (w 0x313c32a8a2910ea 0x132c41184a91422 0xa43df81210162 0x466059817f10ae) (w 0x4d6090818302c5 0x11dc09a832714c1 0x2cc3df8121065a 0x1f5c1a841198232)))))) (q (q (q (q (q (w 0x4643f683330242 0x2c401489f90f12 0x32cc059817f10ae 0x5fc42b80290162) (w 0xc1c01f86588167 0x18d431e80d508c2 0x326432a8a290a2e 0xfe0d484cb0952)) (q (w 0x1fb206ac1ab04b1 0x2c40bf885700ee 0x13ac42140779026 0xec45b180a90556) (w 0x1dc012849f0a2e 0x204c00a81a90f12 0x215c01480b10996 0x1de059824902fe))) (q (q (w 0x2c44fc80490f11 0x5fc42b80290166 0x12606a80988053 0x59a014c02900ed) (w 0x1de11380eb065e 0x63a058c2270131 0x6240868083049e 0x3ae74588088167)) (q (w 0x97c3fd85e91669 0x6f40e68099026e 0x624041824f08ea 0x11ec0f780488233) (w 0x12604185350a5e 0x117c1ec83eb0625 0x1240a1806f0a62 0x73408e40498106)))) (q (q (q (w 0x1fd41658049037a 0x3ac2e488890fca 0x7f40c481191012 0x126059877d0052) (w 0x162075c3170f19 0x166c0fe80150cc2 0x3aa09ac02900b3 0x4d40244143802a)) (q (w 0x2cc00a87748093 0xb3a024c0490f66 0x18404a4135835e 0x84c37781ef0a32) (w 0x293c3f081350542 0x134c2598b350266 0xf342aa40618106 0x14dc0fe859b091a))) (q (q (w 0x7f461184b300c2 0x1846b8877c80c3 0xa402481fd05a2 0x7bc28c825e80c3) (w 0x4d609982350266 0x1fea0b1c25f0575 0x234401441838ece 0x9d20cbc0490323)) (q (w 0x293c01441af899a 0x6f6444804a8373 0x93a0e2c08304ee 0x94437788270e42) (w 0x20c18b8133026e 0x1fc442481c5039f 0x12418b81fd0372 0x50a0cbc029032e))))) (q (q (q (q (w 0x17042fe414391a2 0x58e23d81628373 0x84c0c081690132 0xa40a1804882d3) (w 0x278a030c061032e 0x2fb439e4143987e 0x27d40668c9112ba 0x2c2a0c0c885035e)) (q (w 0x25745f6887903fe 0x6bc3ff81f90402 0x1260148049032f 0x1243e18b590285) (w 0x1fc2d9404980c2 0x50e11d814880c3 0x1d4027837b0161 0xf3447680df009f))) (q (q (w 0x2b44e1865703e6 0x82a058c87b0fea 0x39dc3fa41af815a 0x83c752893e83a7) (w 0x2aac07683590436 0x1f820f1c2f713de 0xfcc12881e302d2 0x4644048207101e)) (q (w 0x124059877d0106 0x46601481970052 0x46440b8b590b21 0x5a610d83028233) (w 0x114a08ec2270239 0x18ba0f6c2e50ece 0x50a0fac07f06e6 0x59a06ec3f301ba)))) (q (q (q (w 0x6040594143839a 0x20c10941818052 0x26423d8182839b 0x20c0e681ab0342) (w 0x17f40dc8b0e8307 0x52429b822913a2 0x201418280730436 0x334354874b0306)) (q (w 0x27d40fc82010612 0xc4442483f304a2 0x20c0f6882705ee 0x12401481810166) (w 0x65c05940738232 0x33435e40b38052 0xa644488e3b13a2 0x7140f981f90402))) (q (q (w 0xfcc13b81750096 0x20c0f681cf104e 0xcd4012810305ca 0xa412480b30fe2) (w 0x50a024c04900e6 0x1dec334811d00e2 0x1e340cb8e770312 0x46400a80290092)) (q (w 0xccc1944049862e 0x1ce23b8a7a8097 0x14d40b0840d0255 0x12cc018818f04e6) (w 0x62402480ab03ba 0xa240e483ca8167 0x2ac0ee80b3067a 0x5743b840b38092)))))))) (q (q (q (q (q (q (q (w 0x4664c183c68207 0x2ca081c1030225 0x11ec04a40b38622 0x50e0b280788257) (w 0x50c0aec1dd0685 0x2ce01480b30092 0x7740cc812b0319 0xc345a2412b83aa)) (q (w 0x4ac02481dd08a2 0x1dd40ea84b308ee 0xd1a059c0490166 0x84a0a1c20f02d6) (w 0x4aa0b0cb7703b6 0x33cc3ef412b8966 0xde20bac165028a 0x7540ee818183de))) (q (q (w 0x68609981b68307 0x60c107852f0522 0x5d40ea81dd0966 0xf1a0bac0490052) (w 0x51437d41838156 0x9fa0d5c04903ba 0x6ac4c181b7826e 0x1240ee81750ef2)) (q (w 0x75408141758166 0x7743d787750666 0x2ce059804902ea 0x40e27483490ff9) (w 0x2bfc3928b810f39 0x166c08182ff16f2 0x11ec1a6410386b2 0x7741d38103065a)))) (q (q (q (w 0x26c0cc877102ca 0x2c8a081c18d03ae 0x11ec098852704be 0xd340d0853082eb) (w 0x75c081847b02ea 0x7740cc818d0ee2 0x2c8a081c0290092 0x4dc3fd825f0bd2)) (q (w 0xf1c4c1852302ba 0x8ac0ee81ef0ee2 0x40e02481dd0206 0x6020aec1dd04fd) (w 0x5720bac1dd028a 0x40c0ba8983026e 0x40c14880490166 0x40e059804903ba))) (q (q (w 0x11ec293825f1689 0x7bc0ee818d0262 0x1fec12f884c82bb 0x7744c18523026e) (w 0x7740ae83c703de 0xb1a0aec04908ee 0x1241ac8165028a 0x83c09b811882eb)) (q (w 0x40c23b815d02ea 0x2ce059804903ba 0x58a081c1dd0455 0x1240cc818d03ba) (w 0x4cc41e41198262 0x46423d834d0a62 0x6640c6885d03ae 0x466059804903ba))))) (q (q (q (q (w 0x40e42e81ef0205 0x12419b81dd0511 0x260c09b81428263 0x12417781dd0262) (w 0xa92098c0b30232 0x774177813104b2 0x4c608c80b30092 0xcc409481030225)) (q (w 0x2cc02481190262 0x2ce17081828093 0x205c081c1970051 0x234402c411383e2) (w 0x1c6426585208233 0x313c17e89730036 0x173444a830f192a 0x166c0fe89b90b96))) (q (q (w 0x44c08c80288037 0x45c27588488233 0x6a44f08b63059a 0x105425483d1016a) (w 0xa40fe859b0cc2 0x46608981190092 0x1a1c069807b1689 0x472094c031025e)) (q (w 0x130431e87650136 0x194c1b18365098e 0x472097c14f0cb2 0xc425a80d300b6) (w 0x173467e876480b7 0x18f4327836306ca 0x12a40a7812f0c7e 0x1ec402d87b50e36)))) (q (q (q (w 0x16e3d783390b0e 0x16c06381290f61 0x1f0c0148775032e 0x16e08980490232) (w 0x16c02489f903e1 0x205a089c05b002a 0x44c02d8119802a 0x44e00a87b280b7)) (q (w 0x16a03bc0d300ed 0xc403b405b822a 0x205c06387f481a7 0x2cd436880f48253) (w 0x22da07ac0d3048e 0x16c44f38097127a 0x4a204bc4b500be 0x205c0cb877d01ea))) (q (q (w 0x1d40a3845a81eb 0x4be151829b00e2 0x172408e81c1001d 0x2c64fc80ad0162) (w 0x99c10d8aab101d 0x4ba098c37305ee 0x30cc0f9813102d6 0x3fc3f083f913f2)) (q (w 0x4c6327871a825f 0x2c4098833b025d 0x11cc036412f81fe 0xb408e8b350bd2) (w 0x2c425f8131025e 0x17408e406d93f2 0x10a4016842680bb 0x249c1e9833b0163)))))) (q (q (q (q (q (w 0x315432b89c3003a 0x3a5c404805d0b62 0xcec105826e803b 0x1c41238bd8825f) (w 0xb408e8b351cf2 0x23f400e85c9025e 0x202402e85b1015a 0x1c42f48bd8803b)) (q (w 0xb408e8b351cf2 0xcec17b8a16825f 0x7425f812f0fc2 0x1b440485b100ba) (w 0x764fc80ff11fa 0x4bc19d81af04dd 0x91c213405d80ba 0x167c404805d00db))) (q (q (w 0x742c5858d0b32 0x3fc40b89f90252 0x12401488fd01ea 0xea40b8401d80b6) (w 0x8b44e884fe80bb 0xc0c1558999062a 0x80406b814f00ba 0xbdc3e78bdf136e)) (q (w 0x1c5c4dc888503f2 0x1cc439e86e50d8a 0x315420f87490d4a 0xeb4155837e81eb) (w 0x125428584f30762 0x3d406b80bd06de 0x1cf438c86c50dfa 0x315443d84a90492)))) (q (q (q (w 0xc244dc8201098e 0x19645f686530c6a 0x13c55e40bd8526 0x26dc0f98551079a) (w 0x1dec05686691372 0x13e05e829310f6 0x2f7c13883630ec9 0x1c408e40bd989e)) (q (w 0xfac14c40d78546 0x35c3ef8335004a 0xb9412486b11be6 0x7cc2a780bd0ae2) (w 0x25cc319830707a2 0x172c2e4892b0caa 0x4c42548cfd0b9a 0x5f442140bd809e))) (q (q (w 0x229467e82ab01eb 0x132c0d489e116c6 0x92405e812f8952 0x1dec0f980d6817b) (w 0x4bc2e484ef108e 0x92402780bd0b9a 0xf4c2a8404f85ca 0x131c26086330c7a)) (q (w 0x26e432c86530402 0x2a40918516817b 0xd8c3de805d045a 0x53c3e786e50606) (w 0x313c2b887170d82 0xc1c0fc82011452 0x17342e5824912e6 0xcd408f405d817a))))) (q (q (q (q (w 0x35c091c7df0fee 0x25cc18381f300ba 0x2f42e482e51256 0x193c0b6857080bb) (w 0x13c0cb80bd00ba 0x190406b877a80bb 0x10540f98571125e 0x2f402e81970b92)) (q (w 0x9a2027c2e5009e 0xc0c10d814900a6 0x14e360807f0c32 0x7cc10081f9110a) (w 0x48a02ec2e513ea 0x18d418381f300ee 0x21ec32c8653097e 0x1f7a02ec03100ba))) (q (q (w 0x25c06e40bd81a6 0x25cc25f80bd066a 0x15344fa83071112 0x16342c582e500ba) (w 0x1534183405d8b32 0x174265829312e6 0x32440b4826680bb 0x15c444289f503e6)) (q (w 0x25e17283110676 0x162c04b80910ef1 0x13c02e858d00fe 0x7402d80490052) (w 0x8040fc8052809f 0xdcc18489f503e6 0x32b2029c2f70f1a 0x1b04413830300be)))) (q (q (q (w 0x7cc10081f90632 0x14c4fa8885029e 0x14e172878d0492 0xd8c0938e17003d) (w 0xec40788b6306b2 0x6a417b8849093e 0x1760848abe803f 0x17f200fc07f003d)) (q (w 0x9a410d85770b7e 0x209c3a2805f0b62 0x3341b183190d42 0x53c0f9820103f2) (w 0x92417b89f5110a 0x7c2c685370f1a 0x17200fc2e500a6 0x14e19a807f01b2))) (q (q (w 0xab40d8819d1085 0xc644e883ad0756 0x7cc08f405d8a6e 0x163402e8827082a) (w 0x1fc419a802500a6 0xa4027878d003e 0x7402d82490092 0x145a00ec01d002a)) (q (w 0x45400e401f897e 0x9600a8778803b 0x21ac11b83f70131 0xf22027c333028a) (w 0x253c1e2405385be 0xa5202dc1d10786 0x3541e3822b030e 0x63202ec12102ca))))))) (q (q (q (q (q (q (w 0x1a5400e407f8396 0xf0c03f83ca8123 0x25e0dd829480ff 0x634002c0710009) (w 0x2f600e81650332 0x632069c2e10281 0x3a7206bc359135a 0x33c4eb863705f6)) (q (w 0x33e61781e90616 0xcdc15c809f0fe1 0x298204fc1c70012 0x11dc06cc3c706b2) (w 0x12e02587f1038e 0xc40e3807b02c1 0x1f0c0e3804b017a 0x24400e8031013e))) (q (q (w 0x312025c01d0242 0x212204fc3a70ece 0x27c413803703c6 0x6ec04c84ad026e) (w 0x156406b82890396 0x1fc19887f105ee 0x18201bc2e10f1a 0x59a030c7c30ece)) (q (w 0x12b40648101003e 0xa401b8060803f 0x2443e1804b0092 0x4142044037803a) (w 0x1cbc383825707e2 0x3b40728c910d3a 0xac411c404b83f2 0x4445048ac90956)))) (q (q (q (w 0x156449181070096 0x72025c4ad05ee 0xba201bc0370242 0xbe4402811d0396) (w 0x7f452787f1060e 0xa4048801d006e 0x1e3419b805a806f 0x7404881210f86)) (q (w 0xcc46fc87f080b7 0x3443e182e10786 0x16c1ea81650242 0x24401b801d0092) (w 0xccc2a581be80b7 0x1e3403c8a4f0fe2 0x34406740618492 0x7f403084ad0346))) (q (q (w 0x24401b805b0b36 0xde00e80490052 0x16e03f81c70681 0x16c03f82e10ee9) (w 0x2b6c07740618242 0x6343d8807109de 0x48423b83c702ca 0xb9c08e4091838e)) (q (w 0xcdc1998090813f 0x12401b801d0052 0x32444886688123 0x4f403d8854819f) (w 0x33c063877b02ca 0xdc00e80290122 0x4f41e040918092 0x24403040d782ca))))) (q (q (q (q (w 0x4dc3144061803a 0xdc08180608123 0xf1c01880bc80c3 0x740e384770242) (w 0x3760b28344817b 0xa401b88d10179 0x19a40b340bd80c2 0x1c40e5800f0042)) (q (w 0x2b408e885505ce 0x65c0a288890ef6 0x7405e8a85067a 0x18401480370492) (w 0x16e090805a8043 0x48403fc47700fd 0x1dec04f80d6817b 0x5340fe888900b6))) (q (q (w 0xa4030802103fa 0x8601b801d0092 0x72c02dc1b70131 0x48423b83c70376) (w 0x7c0254061828a 0x1fdc0fa859908be 0x2b242ac828b10ee 0x1f7c6e8809b00e2)) (q (w 0x5940a2818d0f62 0x11dc09083c706b2 0x97c02e8d22803f 0x11dc090862d0bd2) (w 0x72c0dd8099026e 0x83c274851508be 0x72c1da8099026e 0x31c00f81930376)))) (q (q (q (w 0xf1a00fc4ad0242 0x12e23b81450242 0x6ec0e583bd00b5 0x7c124833d0096) (w 0x55c1a9401f81fe 0xa400f801c8097 0x2f402480370042 0x27e4024401d803a)) (q (w 0x76010801d006e 0x2b4c350814b0645 0xa429c853b1072 0x10fc0ca401f803a) (w 0x25a010c2f70056 0x261c00e40379a06 0x16e085878c8093 0x115a02eca4f0fe1))) (q (q (w 0x62412740979c9e 0x28204fc5d50156 0x19ac24c40a18ece 0x3b41f589d113de) (w 0x81c17b85371092 0x1e343f8801d104e 0x1362063c029062e 0x86c4028011040a)) (q (w 0x27bc55588f106b2 0xbdc05080c71092 0x743c688c30fe2 0x4b418b85d508ee) (w 0x7400382330f86 0x1dac3fe40a1862e 0x31ac274853108f6 0x2ac0ec8359144a)))))) (q (q (q (q (q (w 0x175470681890166 0x65c3af40c7803a 0xe9c06388c30052 0x19a4070876a818f) (w 0x62405980ab0ef6 0x740148197014e 0x31e05085d5018e 0x31c2ea810301a5)) (q (w 0x540e940c78142 0x35e00e864b0052 0xeec1c982790591 0xa406b8197004e) (w 0x3961f9860c804f 0x31dc27b8c2d0e79 0x17dc0f58a870b9a 0x65c4e883d107d6))) (q (q (w 0x163403780151012 0x81c31d80290a6e 0x284072801d0c96 0x362c3f040e5818e) (w 0x3be1038809101e 0x2aac10d8ce1001d 0xdcc17287e105ee 0x7432580d70b12)) (q (w 0x941b3868481e3 0x192c19d806f01e2 0x3c61b983f3003a 0x74325801501dd) (w 0x31c05080e501e2 0x13dc01a82bc81cb 0x25c42bb866d03c2 0x172c2e6862b0bea)))) (q (q (q (w 0xf3449085510b92 0x14dc2c68151081e 0xd600e863b0052 0x40c0c4802311d9) (w 0xd411d80d70b12 0x12c423a82e5101e 0x31c07283110b62 0x31c32580150142)) (q (w 0xbdc09c4023803a 0x1f8401ac029003a 0x35c00a864a81af 0x28400e80c70046) (w 0x31e086818e8047 0x28406bc029032e 0x397413440e58046 0x14dc2c6892103e6))) (q (q (w 0x3bc218800e81df 0x27dc1f483cd07ba 0x3942d8805f005e 0xa417280230966) (w 0x29c52281828047 0x740118029032e 0xbe2ea84770142 0xcf405384e70f61)) (q (w 0x1754017801d0052 0x44c01180a108ee 0x28ca017c0230eea 0x35c017405f852e) (w 0x40c04f40d78142 0x8c3d980d70142 0x2943438b4481cb 0x4343d787b107ae))))) (q (q (q (q (w 0x65c516812504e6 0x12c4050801d0052 0x8c01780ff01ae 0xd840b3402381ca) (w 0x59c03a88ec805f 0x29606f8abe8143 0x109a06bc05102cd 0x3be17180e580f6)) (q (w 0x1d82078cb750eb9 0x27c41858a4105f2 0xa40fe80c901be 0x21604283d48203) (w 0x35c42488f11009 0x1d7c055810101de 0x7419e80850312 0x8c0758249074e))) (q (q (w 0xaa456c825c81af 0x1f940a980e907a2 0xa42cd81fd0c6e 0x3be01481fd0616) (w 0x2054080c5d50305 0x624055816700e2 0xb2c07780c901a2 0x7f406b82110fca)) (q (w 0x35e07580290046 0x8c124833d0109 0x1974008408581d6 0x2140de81058702) (w 0x27c014802303fa 0x17541e5408581ae 0x35e23b80ab067a 0x8c042824911a2)))) (q (q (q (w 0xe0408041078052 0x59c03888148203 0x3bc2ea80c90306 0x2ac01181010fee) (w 0x1dea084c18908ee 0x11dc08381090202 0x21446881fd1112 0x234404f80290046)) (q (w 0x2160118029010a 0xc5c011805d0051 0xccc48b82da80bb 0x12cc011824900ba) (w 0x17a02ec08503aa 0x1942fa82b30666 0x11d415f8b770c5a 0x1754228805d0442))) (q (q (w 0x8c124831708ee 0x17604281d50966 0x17602e81910045 0x31a02fc76b0df5) (w 0x21402e81890442 0x1c40b80f100bb 0x40c032c05d003a 0x202c27b82f4810b)) (q (w 0x27b414285f7043e 0x166c00e853713a2 0x43a04fc0470052 0x8c0c481fd080a) (w 0x282063c0850052 0xcfc0c48603004e 0x203c617809f010a 0x1f9416580ef0192))))))))) (q (q (q (q (q (q (q (q (w 0x12c440481530436 0x194124864b018e 0x8c02e81fd003a 0x120c01040278052) (w 0x1f94013875f01da 0x12c44078809008e 0x7f461780c70936 0x8c014859b0c96)) (q (w 0x8602e8085003a 0xf340fe89210065 0xa401084b304e6 0x164042805d0046) (w 0x860148023010a 0x1dc2011c5f50ff5 0xe2c002402782be 0x1623b83c1102a))) (q (q (w 0x262017c4bf005d 0x3940dd81cb0cba 0x29c3bd83810d0e 0x1e34067801d0052) (w 0x24c01a88488067 0x74010875b006b 0x1202ec05700b3 0x71c19986bf0062)) (q (w 0x174019805d000b 0x12c14f403380ae 0x1dc43b5809904f2 0x23a025c1bb0396) (w 0x18ec5438e970b9a 0xa400e8021014e 0xe0401b82ec80bb 0x32407040378662)))) (q (q (q (w 0xd7c15b88150772 0x8425683310652 0x84685801c80cb 0xa42e58e01010b) (w 0x131c260801d0c76 0x1944c3809f8042 0x740198059097e 0x27cc1238d228143)) (q (w 0xc72063c03700ca 0x216010801d010a 0x1d3a067c2eb0ab1 0xa8c14d807504fa) (w 0x38417e89d281c3 0x1664067805d0196 0x11dc06387b1010a 0x194474b85c90b9a))) (q (q (w 0x1641d380a70142 0xcc31d84ad0052 0x1cf2042c01d0042 0xa42e5813102da) (w 0x131c260801d0c76 0x18ec32980a18042 0x31e014801d0b1a 0x14dc00183d10bbd)) (q (w 0xdc62187fc8007 0x11dc05384ad0662 0x84019863b018e 0x382072c029003a) (w 0x2b64065830b03e6 0x46c278800300ba 0x1cf438b86e90e12 0x3a5c23b84ad049a))))) (q (q (q (q (w 0x31c32885cd0b92 0x29c3d8863b074e 0x7401080330b1a 0x9540aa40038052) (w 0x1d64072800309da 0xa404280a7018e 0x12b402c8311074e 0x7431d80330042)) (q (w 0x401d8b988007 0x2e0468781b48003 0x842cd84ad0076 0x284619403b8052) (w 0x216014859b03fa 0x1d945c082a91441 0x21bc02e85cd02aa 0x2143288e970eb2))) (q (q (w 0x166c0fe8c2f1112 0x16418883a70006 0xcc01084ad0052 0x192001c01d0c76) (w 0xdc40284bf0ade 0xc02c801d0f86 0x212202ec0330052 0x2014323805d1886)) (q (w 0x1f0c1708331006e 0xcc0018059095a 0xa7a01bc01d0042 0x59c01380a504fa) (w 0x7a028c0510096 0x7417c8d8f0ab2 0x7e0148c2f0042 0x7c402876700a1)))) (q (q (q (w 0x12fc322821706b2 0xdc0fe859b00aa 0x7401080330006 0x4616405d8052) (w 0x19b45dd84f50a16 0x190c36585530b6e 0x134434d87270a72 0x7f42cd8055095a)) (q (w 0x6014801d0042 0xec31c8ad90e7d 0x357429b8b2f0ba2 0x1914276821700ba) (w 0xe9c02a8001083a 0x7401080330622 0x16401b81fd0b36 0x46a000c0290006))) (q (q (w 0x84256801d1c0a 0x18d444a403b8e2e 0x363c40240558052 0x16dc337835900a2) (w 0x14e43c185530b92 0x402a803b0b6a 0xcc001801d03fa 0xee01480370b36)) (q (w 0x74073831b1091 0x146014859b0042 0x19141b8801f02a9 0xc441d380510076) (w 0x740fe800110de 0xcc0018059095a 0x8401480370b36 0x1a9c06786a0803f)))))) (q (q (q (q (q (w 0x2eec111821f0f46 0x1d640fb85f70aee 0x30bc010801d00aa 0xee0148b2f0a6e) (w 0x13b42e886c30235 0x10d401d841d0c8a 0x21bc00f8b2f1242 0xdc2cd81fd0002)) (q (w 0x7401484ad0006 0x602b80330042 0xe00e8007102d 0x17d410c89f50fd1) (w 0x74010823f0b66 0x6143d740078006 0x8400e854d000e 0x28da003c0290b92))) (q (q (w 0x74003801f8142 0xa003c0010006 0x1c019c0010092 0x1c00a815a800f) (w 0xc014801b0002 0x1e0108001000e 0x17d42428bd119dd 0x740108809018a)) (q (w 0xa42e685cb0b92 0x7e00f801c806f 0xc01480070b1a 0x1e12180330002) (w 0xc00e8219101d 0x16cc2fa80010042 0x840f8801d047e 0x1d4131403b8002)))) (q (q (q (w 0xc2c0f982a30536 0xa404782fd0196 0x42e48021003a 0x12404b864a8093) (w 0x4a401b80a107a2 0x18ec11f8311014e 0x56c2e685cb003a 0x14dc01081f105ca)) (q (w 0x4001803b0b1a 0xde01480070b92 0x28dc04d878b013d 0x745d48359010e) (w 0x5400d85cd0b96 0x7c2c680290042 0xa401b80150c96 0x40018007003a))) (q (q (w 0x16a000c2430066 0x7401080079966 0x8200dc17f0002 0x1fc200fc01d006a) (w 0x8400e801f1966 0x1e200fc17f0002 0x465987c3017e 0xa40048021003a)) (q (w 0xa402683de8053 0xa00dc01f0036 0x7400080211966 0x150c000c01b02fe) (w 0x6e60380008007 0x200ec7030001 0x2234000401f88ce 0xa61ed80008043))))) (q (q (q (q (w 0x2019c5ad0001 0x157400040358ac6 0xee1f28000806f 0x238a024c0030b9d) (w 0x196c00040518006 0x15e001875680ab 0x202cc3a50001 0x2bbc000405b8ea6)) (q (w 0x196467800080bb 0x203ac7810001 0x316400040798f26 0x21e3e38000810b) (w 0x2047c5330001 0xc45340818102 0x27e0518000812f 0x2050c2c30001))) (q (q (w 0xc34c40a39322 0x29e001891c814b 0x205fc2090001 0x159400040c581ee) (w 0x33e3f78000818f 0x2070c20d0001 0x79400040c18182 0x39e0c5800081cb)) (q (w 0x2076c8250001 0x3cc000400d801a 0x611e800081df 0xfa078c00301f5) (w 0xc01e403f8006 0xf605f800e8007 0x101a05fc4a901b5 0x79a06dc59d008e)))) (q (q (q (w 0xd206fc03b01be 0xbcc04a401d803a 0xd604585d508f6 0x22e000817b019d) (w 0x21468d80fd015d 0x17c01a86fa812b 0x1dac01340358baa 0x1754039402785ce)) (q (w 0x1c436380e280bf 0x189401383c10ed6 0x1ce045800e804f 0xe04343408b813e) (w 0xdf204fcb450f62 0x1bdc12d82150bee 0x1a743508041035a 0x363414781790de6))) (q (q (w 0x8940228a6105e2 0x7c2ca843f0056 0x262020c77b0f62 0x14a048c7710122) (w 0x514199804f0242 0x394146848c809f 0xa601484b10312 0x14e3c28cdb0ff9)) (q (w 0x1c40a3806304d1 0x384151803b0536 0xbbc00d816b011e 0x33e01980af803e) (w 0x33a01bc0e1006d 0x3b041334007800e 0xae41ac8ac70436 0x71c19b83a70ebe))))))) (q (q (q (q (q (q (w 0x1e00382ef0066 0x1c071ccb30461 0x15cc3808b16800f 0x2a1c3da85f90bee) (w 0x25c45638a250136 0xd643b584bf14c2 0x110c02583c1004e 0x5ac020801f0036)) (q (w 0x6c56e83a703b2 0xcf41d3875f08ee 0x19ac4668a2a804f 0x298417882250de6) (w 0x1f0c015843f0bf2 0x209c3f8878d0566 0x6c2218add004e 0x275c3e14027803e))) (q (q (w 0xae65988270f1a 0x9e00380270036 0x1065a280010e9d 0x3bc020802f0025) (w 0x1ec00d8443074e 0x7640b587fd003e 0xe9c3af80bf0126 0x6c01881c701fe)) (q (w 0x38c01380070462 0x1a46f640078d2a 0x5ac076803b00c6 0x7c070808f00aa) (w 0xcc401982ef0086 0x4e003801b0012 0x222400c80cb0149 0x77c07787b11122)))) (q (q (q (w 0x91c495809e804f 0x37c3a7402f897e 0x1f0c3ba8027005e 0x16c21340278036) (w 0x11dc06f800f00b2 0x1184001402f8036 0x16d451385f90336 0xa1465384a10636)) (q (w 0x21243c1804707d6 0x12fc00d8a37104e 0xb743bd4003803e 0x12fc001878d1256) (w 0x5ac013802f048e 0x4c00d844315ba 0x6c015801f000e 0x393c42440038026))) (q (q (w 0x6c0028cb3104e 0x1a540038003003e 0x1663b801e8007 0x1ac3da8051015d) (w 0x209c3bf87e313f2 0x33c19e40078036 0x9e0018013817a 0x5ac015c033006d)) (q (w 0x1f0c4fc8774805f 0x284406e877a8083 0x1044eb878d0ef2 0xc0038027005e) (w 0x9e0018061000f 0x20401080c708f9 0x6c198803301c2 0x27e43bf402182d6))))) (q (q (q (q (w 0x2c41e74043904e 0x284432a850d0ef6 0x1044eb878d0996 0x1c02181210042) (w 0x1e00d80270006 0xf24046813304d9 0x6c19b803305de 0xf2010c01f0242)) (q (w 0x63403882a300ea 0x5ac23b83c70332 0x21aa013c1c70242 0xbbc010808d026e) (w 0x48400d83370066 0xb041324021803e 0xa3c2fe403d82ca 0x7c69880450e8a))) (q (q (w 0xf43ef87b10083 0x33431e830703e6 0x2844514865512e6 0xdb201ec0030996) (w 0x226c28682d902e6 0xbdc11280dd100a 0x209c3f887c30952 0x5ac23b8443007a)) (q (w 0x3fc00d81210042 0x7c0018007004e 0x1a540018007069e 0x2cc40a80ae8007) (w 0x20423d803301a6 0x3b413640078baa 0xe0404487b08043 0x1c0c1805f06b2)))) (q (q (q (w 0x11dc00185d50156 0xa74005807c800f 0xcc40a382c50276 0x102c01c805504d2) (w 0x39c1e6845f08f6 0x23c04080e10c52 0x11dc0b585d50066 0x1f0c005c593003e)) (q (w 0x7c18b801b104e 0x207c00587ba804f 0x7c00380030036 0xf22005c01b117e) (w 0x2419b86290042 0x7543dd803301c2 0x17540b584770016 0x1a2004c01f0006))) (q (q (w 0xec076806302ee 0x384314847b003e 0x6c019808f0102 0x11dc0b580030baa) (w 0x131426680568017 0x1ed451b89871432 0x22fc00380270016 0x7c001801b0012)) (q (w 0x1dfc66d87f6800f 0x24ac63380968017 0x18ec25980350f62 0xfac251844303aa) (w 0x7c00d816f0f6a 0x1c357816f0f86 0x207a003c0030012 0x2243ef40098036)))))) (q (q (q (q (q (w 0xad2010c01f14c2 0x28dc4c3848b014e 0x60c1e3895d0326 0x11dc273802106b2) (w 0xc19e801f0baa 0x2600480070492 0x2054337847b0045 0x5ac2ea83590716)) (q (w 0x8402981828043 0x18ec2ea8477020a 0x60a004c0090006 0x8e2ea84770042) (w 0x92431d800301ae 0x67c3534027800e 0xb5c28684f90922 0x16e44b8866d0efe))) (q (q (w 0x15c04b80a71432 0x261c32a895d086e 0x1c2ca863b004e 0x7c00d8009117e) (w 0x64c235805e8013 0x34466d80e9100a 0x1abc07585d50492 0x2ec03a8066804f)) (q (w 0xe2c40a847b00e2 0x9c055818300be 0x84412485d508ee 0x1c00480030036) (w 0x213c521875e8013 0x175423b80230306 0x8e31d801f074e 0x28dc25f84b300f1)))) (q (q (q (w 0x13344c380570b6a 0xc011895d146e 0x7a011c009000e 0x191c010402781b2) (w 0x1fc418f81a7100a 0x175435781d5004e 0x1c004802308ee 0xc8404840078006)) (q (w 0xcc040847b031a 0x1eba004c16b03ba 0x243ba80131c1a 0x42009c003000e) (w 0x336c3d8801181aa 0x1dd400981450306 0x1c0ee84770012 0xafc1ab40098006))) (q (q (w 0x63423d800d0c5e 0x14a006c2ef03ba 0x104112853d1c76 0x344066877f0ef2) (w 0x139c6e88eaf0612 0x6c0ee807f08ee 0x24124833d003e 0x12004c003000e)) (q (w 0x184004400589d2 0x7740084013800e 0x141484011828a 0x774008800b00a6) (w 0x24009801b117e 0x28d2002c003000e 0x7740198337001a 0x20ac3a7400983aa))))) (q (q (q (q (w 0x11445a281330002 0x7540ee816b0966 0x9ec21340018012 0x1fec23d846f0132) (w 0x17d410781ef02d6 0x2c8a004c01f008a 0x7bc23d846f0a5a 0x2e0b5820f0c5a)) (q (w 0x3625981a10a5d 0x3427482f50fd1 0x243f184770016 0x6c0ea81dd0002) (w 0x1dc40954001803e 0x1400380010332 0x75402740018006 0xc00380050002))) (q (q (w 0x400a88088003 0x1600081188007 0x1bc14283cd0115 0xc2c987b3008e) (w 0x54000801f0036 0x43258007805e 0x2e1e6801c8013 0xc03783eb01b6)) (q (w 0x5ac3be801b040e 0xbc000801f0f66 0x3600085608007 0x1ca008c1330541) (w 0x540014013815a 0x761c1801e802b 0x1dea010c261003d 0x74012802110d2)))) (q (q (q (w 0xcfc2ca8c4f10ea 0x2400a802f0eea 0x86000801f0006 0x202002c0050f19) (w 0x1c52011c08f0172 0x24ac50c843718ce 0x9600f83eb10f6 0x1e1401280130ef5)) (q (w 0xa445f80150efe 0x8612180050042 0x21c3ba80c30f09 0xc5dc803f0efe) (w 0x5fc00240038042 0x1c0439a40038006 0x1dd404b850d079e 0x1e141f5802312ba))) (q (q (w 0x20c45f877f0b26 0x8400180090036 0x1200ac01f002a 0x240018015016e) (w 0x38ec1118d528007 0x25c319863d13a2 0x1600f83eb0b26 0x26000802f0f65)) (q (w 0x560b5802b0f75 0x6c02880370f69 0x80c360402182d6 0xc2418380191cd2) (w 0xfac51380970c6a 0x7c00a80210b26 0x3d44524015800e 0xec428b80a90556)))))))) (q (q (q (q (q (w 0x5426581a916c6 0x6c43340158012 0x127c051881e8033 0x1eec00f80030952) (w 0x3e200ac015093e 0x1c040ac851107d6 0x313c1e7872f08c2 0x32cc507850d0cb2)) (q (w 0x19340ad88090996 0x86000801f0b2a 0x8e016806d00ed 0x207c078886d0fee) (w 0xc2ca801d0fc6 0x21d471b801f000e 0x1ff2012c01b0042 0x1ff2009c5f10026))) (q (q (w 0x743f488690046 0x165443a8c4f0026 0xc00a801b0042 0xbd2009c01f000e) (w 0x3c400f800509e6 0x4c1f589fd144e 0x7c00a80250b2a 0x5f40e18048800b)) (q (w 0x564319863d05ae 0xeb40d28293114a 0x9400281a9141e 0x542ca801b0042) (w 0x28a2002c019003e 0x1401884cb0192 0xbc3e140058006 0x205c026800c8027)))) (q (q (q (w 0x4a006c001000a 0x2d2009c17f000a 0x1004204801704a6 0x5e435d4015800e) (w 0x142426884990e52 0x7ec3604017944e 0x305455688891cd2 0x118400b851317d6)) (q (w 0xec41d682cd002a 0x12a443a801d181a 0x7c00383eb0b2a 0x100428781b2800f) (w 0x1c005801f07d6 0x90c41384a91092 0x7c0098595000a 0x5e46328848800f))) (q (q (w 0x14413811702fa 0x219c0bf801f0352 0x6a41d883ad059a 0x1400d8767000e) (w 0x252002c00d0026 0x1e00180050966 0x4431d84f7012d 0x123402e82f509d2)) (q (w 0x7c1f580050966 0x20c09a400b8006 0x134c51b8b35001b 0x2024407800b097e) (w 0x205c00485950036 0xc5c00f8001000a 0x9f44b04011800a 0x224431b87f50af2))))) (q (q (q (w 0x202440783eb0612 0x32400485950036 0x7c0088c251656 0xc1a004c0030002) (w 0x33450c8701027e 0x22ac514897312ba 0x1400584bf0312 0x1eec00f83eb0946)) (q (w 0xbc3e184430f6a 0x1418b801f0036 0x419c80068017 0x184c30a85348003) (w 0x304062882b0dde 0xc2eb80050966 0x1234007805d0002 0x2c12484b3010a))) (q (w 0x600180050036 0x12fc04e81f300c9 0x345bb4003857e 0x62426980031076) (w 0x2c00280090002 0x282000c005062e 0x4064830f03e6 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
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
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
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
  have u90 := (R u26 Z1288 26)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470668 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4059,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u26 Z884 26),(R Z1839 u164 164),(R u120 Z2834 120)⟩,⟨(R u7 Z304 7),Z1058,(R u106 (R u105 Z2145 105) 106),(R (R Z3263 u123 123) u125 125)⟩,⟨Z547,(R u57 Z1250 57),Z2418,Z3632⟩,⟨(R u71 Z733 71),Z1580,(R (R Z2642 u113 113) u123 123),Z3949⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4107,(R u65 Z64 65),(R u65 Z64 65)⟩,Z922,(R u101 Z1889 101),(R u120 Z2902 120)⟩,⟨(R u7 Z340 7),(R Z1127 u94 94),Z2230,Z3322⟩,⟨Z582,Z1373,Z2469,Z3696⟩,⟨Z770,Z1600,Z2676,(R Z3972 u107 107)⟩⟩,⟨⟨⟨Z158,Z4131,Z158,Z158⟩,Z961,(R u101 Z1937 101),(R u57 Z3112 57)⟩,⟨(R u1 Z395 1),(R u71 Z1171 71),Z2332,Z3412⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z1447,(R Z2511 u33 33),Z3816⟩,⟨Z791,(R Z1653 u94 94),(R u37 Z2716 37),Z3994⟩⟩,⟨⟨Z188,Z1004,Z2022,(R (R Z3208 u94 94) u125 125)⟩,⟨(R (R Z487 u73 73) u90 90),Z1219,(R u106 Z2373 106),Z3491⟩,⟨(R Z701 u94 94),Z1557,(R (R Z2591 u113 113) u122 122),Z3916⟩,⟨(R u1 Z814 1),(R u106 Z1755 106),(R u120 Z2791 120),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4067,(R u65 Z19 65),(R u65 Z19 65)⟩,Z897,(R Z1843 u164 164),Z2843⟩,⟨(R u71 Z319 71),(R Z1072 u69 69),(R u106 Z2154 106),(R u120 Z3298 120)⟩,⟨Z557,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2437,Z3645⟩,⟨(R u71 Z742 71),Z1584,(R (R Z2646 u113 113) u123 123),Z3954⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4113,(R u65 Z68 65),(R u65 Z68 65)⟩,Z935,Z1905,(R u120 Z2907 120)⟩,⟨(R u7 Z344 7),(R u7 Z1135 7),(R u60 Z2240 60),Z3327⟩,⟨Z593,(R (R Z1390 u89 89) u123 123),Z2480,Z3746⟩,⟨Z774,Z1614,Z2683,Z3978⟩⟩,⟨⟨⟨(R Z162 u3 3),(R Z4145 u107 107),(R Z162 u3 3),(R Z162 u3 3)⟩,Z970,(R u101 Z1941 101),(R u57 Z3123 57)⟩,⟨Z440,Z1177,Z2344,Z3424⟩,⟨Z659,(R (R Z1471 u30 30) u157 157),Z2548,Z3824⟩,⟨Z797,Z1657,Z2753,(R Z4001 u22 22)⟩⟩,⟨⟨Z247,Z1019,(R Z2035 u56 56),Z3226⟩,⟨Z499,(R u120 Z1223 120),Z2382,Z3506⟩,⟨Z705,Z1562,Z2600,Z3926⟩,⟨(R Z833 u145 145),Z1765,(R u120 Z2795 120),(R Z4042 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4072,Z35,Z35⟩,Z909,Z1866,(R u120 Z2887 120)⟩,⟨(R u71 Z327 71),Z1105,Z2188,(R u120 Z3305 120)⟩,⟨(R (R Z570 u28 28) u140 140),Z1341,(R (R Z2456 u64 64) u176 176),Z3663⟩,⟨(R u71 Z751 71),Z1589,Z2651,Z3960⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4119,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z944,(R u37 Z1909 37),(R u120 Z2911 120)⟩,⟨(R u71 Z366 71),(R u7 Z1146 7),(R u106 Z2260 106),Z3353⟩,⟨Z597,Z1425,Z2485,Z3754⟩,⟨Z778,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u120 Z2692 120),Z3983⟩⟩,⟨⟨⟨Z180,Z4151,Z180,Z180⟩,Z976,(R u37 (R u7 Z1971 7) 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u26 Z452 26),(R (R Z1205 u22 22) u56 56),(R Z2354 u42 42),Z3443⟩,⟨(R (R Z676 u30 30) u142 142),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z2562 u58 58) u178 178),Z3868⟩,⟨Z801,Z1728,(R (R Z2777 u22 22) u56 56),(R Z4007 u22 22)⟩⟩,⟨⟨Z287,Z1023,Z2052,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z512,(R u120 Z1227 120),Z2388,Z3547⟩,⟨(R u7 Z714 7),Z1566,Z2610,Z3938⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z1791 u3 3) u33 33),Z2799,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4078,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z916 u90 90),Z1870,(R u120 Z2895 120)⟩,⟨(R u71 (R Z333 u69 69) 71),(R Z1123 u94 94),(R (R Z2195 u59 59) u171 171),Z3317⟩,⟨Z577,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2463,Z3670⟩,⟨Z764,Z1594,(R u60 Z2661 60),Z3965⟩⟩,⟨⟨⟨Z141,Z4123,Z141,Z141⟩,Z950,(R u37 Z1915 37),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨(R u71 Z370 71),(R u71 Z1161 71),(R (R Z2274 u107 107) u124 124),Z3385⟩,⟨(R Z623 u5 5),(R (R Z1442 u90 90) u124 124),(R u57 Z2493 57),Z3769⟩,⟨Z785,Z1642,(R u37 Z2706 37),Z3989⟩⟩,⟨⟨⟨Z184,Z4157,Z184,Z184⟩,(R (R Z994 u28 28) u148 148),(R u101 (R u71 Z1997 71) 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z477,(R u120 Z1212 120),Z2369,Z3469⟩,⟨Z682,Z1553,Z2579,(R Z3902 u22 22)⟩,⟨Z806,Z1750,Z2784,(R Z4012 u22 22)⟩⟩,⟨⟨Z292,Z1051,(R u120 Z2056 120),(R (R Z3258 u123 123) u125 125)⟩,⟨Z525,(R u57 (R u26 Z1242 26) 57),Z2401,Z3609⟩,⟨(R u7 Z722 7),Z1572,(R (R Z2618 u59 59) u179 179),Z3943⟩,⟨(R u26 Z873 26),Z1818,Z2824,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4060,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z887 u22 22),(R Z1840 u164 164),(R u120 Z2837 120)⟩,⟨(R u7 Z305 7),Z1064,(R u106 (R u105 Z2148 105) 106),(R u120 Z3292 120)⟩,⟨Z548,(R u57 Z1251 57),(R (R Z2430 u107 107) u109 109),Z3635⟩,⟨(R u71 Z736 71),Z1581,(R Z2643 u113 113),Z3950⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4108,(R u65 Z65 65),(R u65 Z65 65)⟩,Z924,(R u101 Z1892 101),(R u120 Z2903 120)⟩,⟨(R u7 Z341 7),(R Z1128 u94 94),(R u60 Z2231 60),Z3323⟩,⟨Z587,Z1384,Z2470,Z3742⟩,⟨Z771,Z1603,Z2677,Z3973⟩⟩,⟨⟨⟨Z159,(R Z4140 u107 107),Z159,Z159⟩,Z964,(R u101 Z1938 101),(R u57 Z3116 57)⟩,⟨(R u1 Z398 1),(R u71 Z1172 71),Z2333,Z3413⟩,⟨Z652,(R (R Z1468 u30 30) u157 157),Z2541,Z3820⟩,⟨Z794,(R Z1654 u94 94),(R u101 Z2729 101),Z3997⟩⟩,⟨⟨Z189,Z1009,Z2026,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨Z493,Z1220,(R u106 Z2374 106),Z3500⟩,⟨(R Z702 u94 94),Z1558,(R (R Z2592 u113 113) u122 122),Z3919⟩,⟨(R u1 Z817 1),(R u106 Z1756 106),(R u120 Z2792 120),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4068,(R u65 Z22 65),(R u65 Z22 65)⟩,Z902,(R Z1844 u164 164),Z2847⟩,⟨(R u71 Z320 71),(R Z1073 u69 69),(R u106 Z2161 106),(R u120 Z3299 120)⟩,⟨Z559,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2439,Z3647⟩,⟨(R u71 Z745 71),Z1585,Z2647,Z3955⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4116 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z938 u3 3),(R u37 Z1906 37),(R u120 Z2908 120)⟩,⟨(R u71 Z362 71),(R u7 Z1137 7),Z2241,Z3328⟩,⟨Z594,(R (R Z1391 u89 89) u123 123),Z2482,Z3749⟩,⟨Z775,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u120 Z2685 120),Z3979⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z4146 u107 107),(R Z164 u3 3),(R Z164 u3 3)⟩,Z971,Z1957,(R u57 Z3124 57)⟩,⟨(R u26 Z443 26),Z1182,Z2345,Z3425⟩,⟨Z665,(R (R Z1472 u30 30) u157 157),Z2551,Z3825⟩,⟨Z798,(R Z1658 u94 94),Z2758,(R Z4002 u22 22)⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z1020,(R u120 Z2049 120),Z3231⟩,⟨Z500,(R u120 Z1224 120),Z2383,Z3519⟩,⟨(R u7 Z707 7),Z1563,Z2604,Z3928⟩,⟨(R u65 Z840 65),Z1773,Z2796,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4073,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z912 u90 90),Z1867,(R u120 Z2890 120)⟩,⟨(R u71 Z328 71),Z1106,(R (R (R Z2191 u41 41) u59 59) u171 171),Z3306⟩,⟨(R (R Z571 u28 28) u140 140),Z1352,(R (R Z2458 u64 64) u176 176),Z3665⟩,⟨Z758,Z1590,(R u60 Z2655 60),(R Z3961 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4120,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z945,(R u37 Z1910 37),(R u57 Z2923 57)⟩,⟨(R u71 Z367 71),(R u7 Z1148 7),(R u106 Z2262 106),Z3372⟩,⟨Z598,Z1426,Z2486,Z3756⟩,⟨Z779,Z1637,(R Z2697 u124 124),Z3984⟩⟩,⟨⟨⟨Z181,Z4152,Z181,Z181⟩,Z982,(R u37 (R u7 Z1973 7) 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u26 Z454 26),(R (R Z1206 u22 22) u56 56),(R u106 Z2366 106),Z3445⟩,⟨(R (R Z678 u30 30) u142 142),(R (R Z1497 u94 94) u125 125),(R (R Z2563 u58 58) u178 178),Z3896⟩,⟨Z802,(R (R Z1734 u33 33) u42 42),(R u120 Z2780 120),(R (R Z4009 u22 22) u107 107)⟩⟩,⟨⟨Z289,(R (R Z1046 u5 5) u22 22),(R u120 Z2053 120),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z514 u3 3),(R u120 Z1228 120),Z2389,Z3550⟩,⟨(R u7 Z716 7),Z1568,Z2613,Z3939⟩,⟨Z864,(R (R Z1813 u97 97) u107 107),Z2804,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4103,(R u1 Z44 1),(R u1 Z44 1)⟩,Z917,(R u37 Z1875 37),(R u120 Z2896 120)⟩,⟨Z334,(R Z1124 u94 94),Z2223,Z3318⟩,⟨Z579,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2466,Z3689⟩,⟨Z765,Z1595,(R u60 Z2662 60),Z3968⟩⟩,⟨⟨⟨Z155,Z4128,Z155,Z155⟩,Z952,(R u101 Z1932 101),(R u57 Z3106 57)⟩,⟨Z386,(R u71 Z1163 71),(R u37 Z2278 37),Z3386⟩,⟨(R Z625 u5 5),(R (R Z1443 u90 90) u124 124),(R u57 Z2497 57),Z3810⟩,⟨Z787,Z1649,(R u37 Z2710 37),(R Z3991 u107 107)⟩⟩,⟨⟨⟨Z185,Z4160,Z185,Z185⟩,(R (R Z995 u28 28) u148 148),(R u101 (R u71 Z1999 71) 101),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u106 Z479 106),Z1213,Z2370,Z3471⟩,⟨Z693,Z1554,(R (R Z2588 u113 113) u122 122),Z3906⟩,⟨Z808,(R u106 Z1752 106),Z2786,(R Z4015 u22 22)⟩⟩,⟨⟨Z293,Z1053,(R u120 Z2057 120),(R (R Z3259 u123 123) u125 125)⟩,⟨(R (R Z541 u73 73) u107 107),(R u57 (R u26 Z1244 26) 57),Z2404,Z3610⟩,⟨(R u7 Z723 7),Z1574,(R (R Z2619 u59 59) u179 179),Z3944⟩,⟨(R u26 Z878 26),Z1819,(R Z2829 u56 56),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4063,(R u1 Z15 1),(R u1 Z15 1)⟩,Z891,(R Z1841 u164 164),(R u120 Z2839 120)⟩,⟨(R u7 Z314 7),Z1067,(R u106 (R u105 Z2150 105) 106),Z3293⟩,⟨Z551,(R u26 Z1296 26),(R (R Z2434 u107 107) u109 109),Z3641⟩,⟨(R u71 Z739 71),Z1582,(R (R Z2644 u113 113) u123 123),(R Z3952 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4109,(R u65 Z66 65),(R u65 Z66 65)⟩,Z926,(R u101 Z1896 101),(R u120 Z2904 120)⟩,⟨(R u7 Z342 7),Z1129,Z2232,Z3324⟩,⟨Z591,(R Z1388 u89 89),Z2475,Z3743⟩,⟨Z772,Z1604,(R u120 Z2679 120),Z3974⟩⟩,⟨⟨⟨Z160,(R Z4141 u107 107),Z160,Z160⟩,Z966,(R u101 Z1939 101),(R u57 Z3117 57)⟩,⟨(R u1 Z401 1),(R u71 Z1174 71),Z2339,Z3415⟩,⟨Z653,(R (R Z1469 u30 30) u157 157),Z2542,Z3821⟩,⟨Z795,(R Z1655 u94 94),(R u101 Z2736 101),Z3998⟩⟩,⟨⟨Z190,Z1017,Z2029,(R (R Z3210 u94 94) u122 122)⟩,⟨Z496,(R u120 Z1221 120),Z2375,Z3501⟩,⟨(R Z703 u94 94),Z1559,(R Z2593 u122 122),Z3920⟩,⟨(R u1 Z821 1),(R u106 Z1758 106),(R u120 Z2793 120),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4069,(R u65 Z26 65),(R u65 Z26 65)⟩,Z903,Z1857,Z2858⟩,⟨(R u71 Z321 71),(R Z1075 u69 69),(R (R u106 Z2169 106) u122 122),Z3300⟩,⟨(R (R Z567 u28 28) u140 140),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2442,Z3651⟩,⟨(R u71 Z746 71),Z1586,(R u60 Z2649 60),Z3958⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4117 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z940 u3 3),(R u37 Z1907 37),(R u120 Z2909 120)⟩,⟨(R u71 Z364 71),(R u7 Z1139 7),(R u60 Z2242 60),Z3351⟩,⟨Z595,(R Z1392 u123 123),Z2483,Z3752⟩,⟨Z776,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u120 Z2686 120),(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z178,Z4147,Z178,Z178⟩,Z973,Z1958,Z3158⟩,⟨(R u26 Z446 26),Z1187,Z2349,Z3427⟩,⟨(R (R Z673 u30 30) u142 142),Z1487,Z2554,Z3854⟩,⟨Z799,Z1712,Z2770,(R Z4005 u22 22)⟩⟩,⟨⟨Z284,Z1021,Z2050,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z503,Z1225,Z2385,Z3524⟩,⟨(R u7 Z710 7),Z1564,Z2606,Z3930⟩,⟨(R u65 Z843 65),(R (R Z1787 u3 3) u33 33),Z2797,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4074,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z914 u90 90),Z1868,(R u120 Z2891 120)⟩,⟨(R u71 Z331 71),Z1109,(R (R (R Z2193 u41 41) u59 59) u171 171),(R u120 Z3310 120)⟩,⟨(R (R Z572 u28 28) u140 140),Z1353,(R (R Z2460 u64 64) u176 176),Z3666⟩,⟨Z761,Z1591,(R u60 Z2656 60),Z3963⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4121,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z947,(R u37 Z1911 37),(R u57 Z2925 57)⟩,⟨(R u71 Z368 71),(R u7 Z1149 7),(R u106 Z2264 106),Z3382⟩,⟨Z599,Z1428,Z2487,Z3757⟩,⟨Z780,Z1638,Z2700,Z3987⟩⟩,⟨⟨⟨Z182,Z4153,Z182,Z182⟩,(R (R Z991 u28 28) u148 148),(R u37 (R u7 Z1974 7) 37),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u26 Z457 26),Z1209,(R u106 Z2367 106),Z3446⟩,⟨Z679,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z2565 u58 58) u178 178),Z3898⟩,⟨Z803,(R (R Z1737 u33 33) u42 42),(R u120 Z2781 120),(R Z4010 u22 22)⟩⟩,⟨⟨Z290,(R (R Z1047 u5 5) u22 22),(R u120 Z2054 120),Z3247⟩,⟨(R Z515 u3 3),Z1229,Z2392,Z3551⟩,⟨(R u7 Z719 7),Z1569,(R (R Z2615 u59 59) u179 179),Z3940⟩,⟨(R u26 Z866 26),(R Z1814 u97 97),Z2806,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4104,(R u1 Z45 1),(R u1 Z45 1)⟩,Z919,(R u37 Z1885 37),(R u120 Z2897 120)⟩,⟨(R u7 Z337 7),Z1125,Z2228,Z3319⟩,⟨Z580,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2467,Z3690⟩,⟨Z768,Z1597,(R u60 Z2667 60),Z3969⟩⟩,⟨⟨⟨Z156,Z4129,Z156,Z156⟩,Z954,(R u101 Z1933 101),(R u57 Z3110 57)⟩,⟨(R u1 Z389 1),(R u71 Z1167 71),(R u37 Z2285 37),Z3388⟩,⟨Z628,(R (R Z1444 u90 90) u124 124),(R u57 Z2499 57),Z3811⟩,⟨Z788,Z1651,(R u37 Z2712 37),Z3992⟩⟩,⟨⟨⟨Z186,Z4161,Z186,Z186⟩,(R (R Z996 u28 28) u148 148),(R u101 (R u71 Z2000 71) 101),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨(R u106 Z481 106),(R u120 Z1215 120),Z2371,Z3488⟩,⟨(R Z699 u94 94),Z1555,(R (R Z2589 u113 113) u122 122),Z3908⟩,⟨Z809,(R u106 Z1753 106),Z2788,(R Z4016 u22 22)⟩⟩,⟨⟨(R Z295 u69 69),Z1054,Z2059,(R (R Z3260 u123 123) u125 125)⟩,⟨(R (R Z545 u73 73) u107 107),(R u57 (R u26 Z1245 26) 57),Z2406,Z3612⟩,⟨(R u7 Z725 7),Z1577,(R (R Z2620 u59 59) u179 179),Z3945⟩,⟨(R u26 Z879 26),Z1822,(R Z2830 u56 56),(R Z4057 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4064,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z894,(R Z1842 u164 164),(R u120 Z2841 120)⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z1070 u69 69),(R u106 (R u105 Z2152 105) 106),Z3294⟩,⟨Z553,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2435,Z3644⟩,⟨(R u71 Z740 71),Z1583,(R Z2645 u123 123),Z3953⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4112,(R u65 Z67 65),(R u65 Z67 65)⟩,Z932,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),(R u120 Z2906 120)⟩,⟨(R u7 Z343 7),(R u7 Z1132 7),(R u60 Z2233 60),Z3325⟩,⟨Z592,(R (R Z1389 u89 89) u123 123),Z2479,Z3745⟩,⟨Z773,Z1606,(R u120 Z2680 120),Z3975⟩⟩,⟨⟨⟨Z161,(R Z4142 u107 107),Z161,Z161⟩,Z969,(R u101 Z1940 101),(R u57 Z3118 57)⟩,⟨(R (R Z410 u41 41) u137 137),(R u71 Z1175 71),Z2343,Z3420⟩,⟨Z656,(R (R Z1470 u30 30) u157 157),Z2547,Z3823⟩,⟨Z796,(R Z1656 u94 94),(R (R Z2748 u113 113) u125 125),(R Z4000 u22 22)⟩⟩,⟨⟨Z191,Z1018,(R Z2034 u56 56),Z3211⟩,⟨Z497,Z1222,(R Z2379 u109 109),Z3505⟩,⟨(R Z704 u94 94),Z1560,Z2594,(R Z3924 u107 107)⟩,⟨(R u1 Z823 1),(R Z1761 u97 97),(R u120 Z2794 120),Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R Z4071 u107 107),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z906,Z1865,(R u120 Z2886 120)⟩,⟨(R u71 Z322 71),Z1103,Z2177,(R u120 Z3304 120)⟩,⟨(R (R Z569 u28 28) u140 140),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2444,Z3661⟩,⟨(R u71 Z748 71),Z1588,Z2650,Z3959⟩⟩,⟨⟨⟨Z87,Z4118,Z87,Z87⟩,(R Z943 u3 3),(R u37 Z1908 37),(R u120 Z2910 120)⟩,⟨(R u71 Z365 71),(R u7 Z1145 7),(R u60 Z2243 60),Z3352⟩,⟨Z596,(R (R Z1393 u89 89) u123 123),Z2484,Z3753⟩,⟨Z777,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2689,Z3982⟩⟩,⟨⟨⟨Z179,Z4148,Z179,Z179⟩,Z974,(R u37 (R u7 Z1962 7) 37),Z3166⟩,⟨Z451,Z1199,(R Z2351 u42 42),Z3430⟩,⟨(R (R Z675 u30 30) u142 142),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2560,Z3866⟩,⟨Z800,Z1724,(R (R Z2776 u22 22) u56 56),(R Z4006 u22 22)⟩⟩,⟨⟨Z285,Z1022,(R u120 Z2051 120),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z509,(R u120 Z1226 120),Z2386,Z3545⟩,⟨(R u7 Z713 7),Z1565,Z2607,Z3936⟩,⟨(R u65 Z849 65),(R (R Z1788 u3 3) u33 33),Z2798,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4077,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z915 u90 90),Z1869,(R u120 Z2893 120)⟩,⟨(R u71 Z332 71),Z1121,(R (R (R Z2194 u41 41) u59 59) u171 171),(R Z3313 u124 124)⟩,⟨Z575,Z1358,(R (R Z2461 u64 64) u176 176),Z3668⟩,⟨Z762,Z1592,Z2657,Z3964⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4122,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z948,(R u37 Z1913 37),(R u57 Z2927 57)⟩,⟨(R u71 Z369 71),(R u71 Z1158 71),Z2267,Z3384⟩,⟨(R Z621 u5 5),Z1437,(R u57 Z2490 57),Z3767⟩,⟨Z782,Z1641,(R u37 Z2703 37),Z3988⟩⟩,⟨⟨⟨Z183,Z4156,Z183,Z183⟩,(R (R Z992 u28 28) u148 148),(R u101 (R u71 Z1988 71) 101),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R Z462 u42 42),Z1210,(R u106 Z2368 106),Z3449⟩,⟨Z680,(R (R Z1499 u89 89) u125 125),(R (R Z2567 u58 58) u178 178),Z3900⟩,⟨Z804,(R u106 Z1749 106),(R u120 Z2783 120),(R Z4011 u22 22)⟩⟩,⟨⟨Z291,Z1050,Z2055,Z3257⟩,⟨(R Z519 u3 3),(R u57 (R u26 Z1239 26) 57),Z2394,Z3608⟩,⟨(R u7 Z720 7),Z1571,(R (R Z2616 u59 59) u179 179),(R Z3941 u22 22)⟩,⟨Z868,(R (R Z1817 u97 97) u107 107),Z2817,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z4106 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,Z921,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 Z2900 120)⟩,⟨(R u7 Z339 7),(R Z1126 u94 94),(R u60 Z2229 60),Z3321⟩,⟨Z581,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2468,Z3691⟩,⟨Z769,Z1598,(R u120 Z2674 120),Z3970⟩⟩,⟨⟨⟨Z157,Z4130,Z157,Z157⟩,Z958,(R u101 Z1934 101),(R u57 Z3111 57)⟩,⟨(R u1 Z392 1),(R u71 Z1169 71),Z2329,Z3390⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R (R Z1446 u90 90) u124 124),(R u57 Z2503 57),Z3813⟩,⟨Z790,Z1652,(R u37 Z2714 37),Z3993⟩⟩,⟨⟨⟨Z187,Z4167,Z187,Z187⟩,Z1000,Z2011,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨(R u106 Z484 106),(R u120 Z1217 120),(R u106 Z2372 106),Z3489⟩,⟨Z700,Z1556,(R Z2590 u113 113),Z3910⟩,⟨Z811,Z1754,(R u120 Z2790 120),Z4034⟩⟩,⟨⟨(R Z296 u69 69),Z1056,(R u106 (R u105 Z2144 105) 106),(R Z3262 u123 123)⟩,⟨Z546,(R u57 Z1248 57),Z2408,Z3613⟩,⟨(R Z728 u143 143),Z1579,(R (R Z2641 u113 113) u123 123),Z3948⟩,⟨Z880,Z1825,(R u120 Z2833 120),Z4058⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
