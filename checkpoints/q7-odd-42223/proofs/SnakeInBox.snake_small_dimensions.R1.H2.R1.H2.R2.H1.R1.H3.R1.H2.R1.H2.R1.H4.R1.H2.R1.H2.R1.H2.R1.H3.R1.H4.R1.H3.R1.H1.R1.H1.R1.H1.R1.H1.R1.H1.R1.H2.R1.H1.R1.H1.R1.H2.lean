import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2475727 : Store4 := (node (node (node (node (node (lf 155653) (lf 1324087980348203042) (lf 1712335) (lf 3195149)) (node (lf 1433759) (lf 12819226791) (lf 6241869851) (lf 3285391)) (node (lf 100615985504407) (lf 35738356211743) (lf 1013431976714698912) (lf 13087637548)) (node (lf 35736342749213) (lf 117111747289221) (lf 15906676941) (lf 13422362691))) (node (node (lf 4630683653) (lf 1044931881714614408) (lf 5839167571) (lf 3244321)) (node (lf 11879456905) (lf 106114751766673) (lf 12839366271999406604316) (lf 1105999)) (node (lf 87971199107208) (lf 140200686117051) (lf 129757943210148) (lf 13422362676)) (node (lf 106113677910173) (lf 44535120453701) (lf 16040943847) (lf 17047249022))) (node (node (lf 1188963496839159812) (lf 1417261) (lf 14497259716) (lf 3350935)) (node (lf 10335994003) (lf 29140480991253) (lf 139103053717661) (lf 13087473688)) (node (lf 102815008776339) (lf 4362584096) (lf 1908841) (lf 13893025846)) (node (lf 8265006124671624773776) (lf 12175328519692063703106) (lf 2089213) (lf 15436734566))) (node (node (lf 9887797112474236461060) (lf 3288719403) (lf 123709622509781) (lf 3277139)) (node (lf 83417800140907063963435012) (lf 12752183462) (lf 123710025195735) (lf 13087506460)) (node (lf 4228112411) (lf 1630403) (lf 7315742763) (lf 125356808634426)) (node (lf 29140078338053) (lf 7315628109) (lf 140203706269886) (lf 125359358771296)))) (node (node (node (lf 1597573) (lf 15503515811) (lf 1712209) (lf 3244303)) (node (lf 3288473613) (lf 35737416622125) (lf 1810651) (lf 3187075)) (node (lf 118209782145171) (lf 34638576148527) (lf 7181475939) (lf 116559775957036)) (node (lf 35736342732825) (lf 8412634141899923931268) (lf 15906480301) (lf 14228676692))) (node (node (lf 13221568645) (lf 1400875) (lf 5839151123) (lf 3211559)) (node (lf 14027202705) (lf 1581233) (lf 123709890977949) (lf 15033491552)) (node (lf 972865490711134344) (lf 140200686117039) (lf 61029942616135) (lf 14362001460)) (node (lf 123708011454623) (lf 468414498119122952) (lf 16040911023) (lf 123158724870216))) (node (node (lf 110510650499205) (lf 59926672416805) (lf 52232641470487) (lf 3227975)) (node (lf 46731190509587) (lf 29140413874196) (lf 53332690034775) (lf 116558433779736)) (node (lf 51129505521685) (lf 106115624206496) (lf 7047258185) (lf 126456051843126)) (node (lf 2885984291) (lf 1925325) (lf 2089195) (lf 17047347326))) (node (node (lf 95118293049477) (lf 3154468903) (lf 123709622509721) (lf 3195229)) (node (lf 47830433718291) (lf 104465886920854) (lf 140202699612375) (lf 116558702215196)) (node (lf 6375858207) (lf 46734143692805) (lf 16040960235) (lf 12885450816)) (node (lf 10773132750418740527108) (lf 14832771277) (lf 3227907) (lf 126459138850916)))) (node (node (node (lf 1597603) (lf 127005875298467) (lf 12396644407632502292496) (lf 3178773)) (node (lf 5435957257) (lf 11879702701) (lf 1810525) (lf 11543830572)) (node (lf 18143619751945) (lf 69823216705567) (lf 1876069) (lf 126455380754476)) (node (lf 53330676293661) (lf 12027664488512367419458) (lf 139104127393965) (lf 15033983072))) (node (node (lf 882795696314450053) (lf 10994736874783114616866) (lf 46734814781461) (lf 3326247)) (node (lf 1812111379) (lf 3959857203) (lf 123709890928845) (lf 17046757502)) (node (lf 32437539397651) (lf 140200551866551) (lf 495453140528414758) (lf 2064436)) (node (lf 106113677893777) (lf 8560262142083443769540) (lf 130857723297968) (lf 139651399532616))) (node (node (lf 10268844169) (lf 486415151055273996) (lf 47834259308566) (lf 3195211)) (node (lf 46731190542357) (lf 30239992635415) (lf 53332690001951) (lf 16912678936)) (node (lf 414348759850450956) (lf 106115624206496) (lf 1908967) (lf 12482797626)) (node (lf 11208532131) (lf 1925315) (lf 1794235) (lf 126458065109076))) (node (node (lf 253969) (lf 7449468967) (lf 119311307448473) (lf 3211615)) (node (lf 47832446984211) (lf 32438948806682) (lf 53332555735073) (lf 126454307012636)) (node (lf 12819112095) (lf 97926090784102505085681668) (lf 59930565189677) (lf 13893107776)) (node (lf 11611185285) (lf 13758931085) (lf 3293443) (lf 17047715966)))) (node (node (node (lf 2483101701) (lf 11879637129) (lf 123709085524113) (lf 3277079)) (node (lf 2951695242168969035784) (lf 12953460911) (lf 53332555767885) (lf 12886007872)) (node (lf 17593863946248) (lf 96114251522628260181950494) (lf 468429893160960036) (lf 12482723892)) (node (lf 53330676293649) (lf 7896134315035445444742) (lf 69826438324271) (lf 15436636262))) (node (node (lf 1630343) (lf 129205167038635) (lf 46734747664404) (lf 3244337)) (node (lf 3422740499) (lf 3691405347) (lf 123709890863261) (lf 100065759117336)) (node (lf 10404369013426501148690) (lf 9371806279240076607646) (lf 130857454854310) (lf 12214362166)) (node (lf 123705863905425) (lf 8560262142083443769480) (lf 811091) (lf 15033172047))) (node (node (lf 7379382255801213173892) (lf 1062946280693907596) (lf 122060287959190) (lf 3178833)) (node (lf 29139004465157) (lf 30239925518358) (lf 69825364418591) (lf 100066027552796)) (node (lf 120957017759884) (lf 581699) (lf 15638241481) (lf 13893058618)) (node (lf 1351717) (lf 6241787981) (lf 8523726942) (lf 125358687682646))) (node (node (lf 1302673) (lf 12819243183) (lf 1008925627771322520) (lf 3342687)) (node (lf 10256777044239291965458) (lf 35738356244527) (lf 53332488618016) (lf 100067101294636)) (node (lf 12819095703) (lf 125908377215173) (lf 15906726061) (lf 125357211287616)) (node (lf 1368103) (lf 663631) (lf 3211529) (lf 1368103))))) (node (node (node (node (lf 1161964990027153412) (lf 1324114368627269666) (lf 1695943) (lf 3244301)) (node (lf 927837191354318982) (lf 16040583343) (lf 6376087635) (lf 3309935)) (node (lf 118208171548823) (lf 69823350956087) (lf 1013431976446263456) (lf 109962706092076)) (node (lf 35736342749209) (lf 125908377182341) (lf 15906676909) (lf 13423370312))) (node (node (lf 4630814725) (lf 127554490237064) (lf 6107603027) (lf 3277089)) (node (lf 14026940553) (lf 12953460909) (lf 12839352759550854397980) (lf 1695879)) (node (lf 972865490711134344) (lf 106115691372719) (lf 127558718357668) (lf 647220)) (node (lf 123705863954589) (lf 40136939708425) (lf 17114718443) (lf 13422420040))) (node (node (lf 1188989885118226436) (lf 26941055131685) (lf 14765695172) (lf 3178821)) (node (lf 29138736029715) (lf 3557179428) (lf 139103053652125) (lf 109961363914776)) (node (lf 981886983952629915) (lf 35738289045536) (lf 7047274597) (lf 116560447045686)) (node (lf 8265006124671624741008) (lf 1695949) (lf 2072811) (lf 2064463))) (node (node (lf 86321394720901) (lf 3288719399) (lf 119311441764553) (lf 3293523)) (node (lf 83418980732527781374738436) (lf 12752183446) (lf 140202833862875) (lf 109961632350236)) (node (lf 6375596059) (lf 1613893) (lf 7449960547) (lf 126456320278586)) (node (lf 55528894341157) (lf 7315496973) (lf 3162371) (lf 126458870415456)))) (node (node (node (lf 1204359) (lf 12282355879) (lf 53331750395977) (lf 3260687)) (node (lf 5435957261) (lf 35737416605713) (lf 14832853147) (lf 3219847)) (node (lf 118209782210711) (lf 34638576148511) (lf 6778806307) (lf 117659287601196)) (node (lf 53328528777241) (lf 8412670172895966150788) (lf 139104127590605) (lf 14362001475))) (node (node (lf 11074117765) (lf 32438747504683) (lf 6107586579) (lf 3227943)) (node (lf 7674638256168252833928) (lf 1450129) (lf 139103053766869) (lf 15301927012)) (node (lf 118757994471560) (lf 140200686117023) (lf 61029808365639) (lf 15033172020)) (node (lf 88521223381137) (lf 468418346611163144) (lf 17114718383) (lf 125357748158536))) (node (node (lf 10268778629) (lf 216197523944275980) (lf 47834326425623) (lf 3260743)) (node (lf 46732801122323) (lf 3557064724) (lf 69825498701915) (lf 123155503644696)) (node (lf 144131132739452940) (lf 12953567408) (lf 15638257893) (lf 16912924726)) (node (lf 2886000675) (lf 1794255) (lf 2089179) (lf 117661971955796))) (node (node (lf 112711552966797) (lf 4228243499) (lf 119311441666201) (lf 3244381)) (node (lf 30238650343447) (lf 1531963) (lf 9371954918371161129118) (lf 117658213859356)) (node (lf 3468267126628559306774) (lf 55530236715013) (lf 1941739) (lf 13087801408)) (node (lf 10773348923200854310916) (lf 15906513101) (lf 3252619) (lf 16913301604)))) (node (node (node (lf 873787397950718084) (lf 8486322024707295297670) (lf 14027432137) (lf 3277077)) (node (lf 3288604689) (lf 106114751783085) (lf 53332555817045) (lf 1105972)) (node (lf 144128933447761928) (lf 69823216672815) (lf 59930162274341) (lf 16912842796)) (node (lf 35736342700049) (lf 12027736546106405347394) (lf 9298226494919463764140) (lf 15301640259))) (node (node (lf 1122439) (lf 10994736881380318601250) (lf 51132995510293) (lf 3195179)) (node (lf 3422724115) (lf 3557187619) (lf 139103322218709) (lf 85772107743256)) (node (lf 50031738724379) (lf 140200551833775) (lf 468430992672604198) (lf 17046683700)) (node (lf 123705863938193) (lf 7969930299079227113608) (lf 130857723101360) (lf 14227767375))) (node (node (lf 110511187435657) (lf 792728653582860428) (lf 51682885550102) (lf 3244363)) (node (lf 29138736029701) (lf 34638307581975) (lf 69825498701855) (lf 139648178307096)) (node (lf 87971467575436) (lf 12953452704) (lf 15638257865) (lf 13087752250)) (node (lf 11476967587) (lf 1053962173398220994) (lf 16980476124) (lf 16913170516))) (node (node (lf 385055) (lf 7449600047) (lf 123709622395033) (lf 3244383)) (node (lf 47832447049751) (lf 279255615845777434) (lf 53332622934096) (lf 16912711708)) (node (lf 14966595743) (lf 97926681079912863791333380) (lf 59930162339885) (lf 116561118134336)) (node (lf 15369347237) (lf 15906611405) (lf 3326211) (lf 15369347237)))) (node (node (node (lf 4630585349) (lf 15637733513) (lf 14027399313) (lf 3244315)) (node (lf 10805715085) (lf 12953460909) (lf 53332555767837) (lf 1105987)) (node (lf 17593863929864) (lf 106115691405495) (lf 486444291670442020) (lf 12885426228)) (node (lf 87045020344130017658339344) (lf 8486430125394151096454) (lf 69826438291503) (lf 2064451))) (node (node (lf 1122313) (lf 102816082649251) (lf 50583239688212) (lf 3260721)) (node (lf 5570224147) (lf 3691405331) (lf 139103322218653) (lf 102264782405656)) (node (lf 87421711769747) (lf 1581121) (lf 1071984270166769830) (lf 13087719478)) (node (lf 123708011454617) (lf 8560262142083443753096) (lf 811059) (lf 15301640271))) (node (node (lf 24740957921293) (lf 1062944631225090188) (lf 118761685827734) (lf 3211601)) (node (lf 46731190509573) (lf 34088551759894) (lf 105784551419033653416149022) (lf 102265050841116)) (node (lf 2214846487) (lf 680003) (lf 1908937) (lf 116560715481146)) (node (lf 29140078338083) (lf 7315529805) (lf 8523726910) (lf 126458199326806))) (node (node (lf 1433745) (lf 11745452199) (lf 1794139) (lf 3162479)) (node (lf 87421443301523) (lf 35738356244511) (lf 123710025212121) (lf 102266124582956)) (node (lf 14966579351) (lf 117111478853765) (lf 139104127639781) (lf 126456722931776)) (node (lf 30239724199971) (lf 647239) (lf 3227913) (lf 30239724199971))))) (node (node (node (node (lf 1106053) (lf 11745419427) (lf 1827023) (lf 3162383)) (node (lf 1187857) (lf 8781505959783715651750) (lf 6376087579) (lf 3342703)) (node (lf 118209782161559) (lf 69823350956079) (lf 1013430876934635680) (lf 11543371820)) (node (lf 53328528793625) (lf 8412670172896167502018) (lf 16980484301) (lf 1597519))) (node (node (lf 2508919334607006007301) (lf 127555161342088) (lf 5704933395) (lf 3178789)) (node (lf 11879587985) (lf 11879686289) (lf 123709890978005) (lf 14228185172)) (node (lf 118757994471574) (lf 106115691372703) (lf 1062977070777794724) (lf 1695796)) (node (lf 106113677910169) (lf 44535120437257) (lf 16040943791) (lf 116561655005256))) (node (node (lf 84122371432581) (lf 59926672416811) (lf 120960776315076) (lf 3227973)) (node (lf 46730922074131) (lf 3557179412) (lf 9298167940976811344076) (lf 10201194520)) (node (lf 1286173) (lf 35738289045536) (lf 57731273498697) (lf 123157516910646)) (node (lf 1335331) (lf 1679555) (lf 2072795) (lf 2064591))) (node (node (lf 95118293082253) (lf 4228259887) (lf 119311441764505) (lf 3342675)) (node (lf 1237015) (lf 12282282134) (lf 140202833862871) (lf 10469629980)) (node (lf 4228112407) (lf 55530505183301) (lf 7449960491) (lf 16912957498)) (node (lf 55528357404677) (lf 3984911095072614285324) (lf 3187075) (lf 16913268832)))) (node (node (node (lf 1335431) (lf 15503581351) (lf 53331750363153) (lf 3293455)) (node (lf 2214731785) (lf 1369121227842879504) (lf 14967070875) (lf 10201653272)) (node (lf 6715326495144419672198) (lf 69823216705591) (lf 7181492323) (lf 123156845821996)) (node (lf 35736342732817) (lf 1630279) (lf 139104127590573) (lf 14362894422))) (node (node (lf 13221601413) (lf 32438613270563) (lf 102157552558725185994768402) (lf 3260711)) (node (lf 1204243) (lf 12953460881) (lf 121510733455517) (lf 15436144742)) (node (lf 1269787) (lf 105015911309487) (lf 61029808136231) (lf 15301640244)) (node (lf 106113677893785) (lf 468418346611146760) (lf 9372022478413690945710) (lf 126457259802696))) (node (node (lf 110511187370117) (lf 486415151055323172) (lf 51682885648454) (lf 3342663)) (node (lf 15944596496389) (lf 1499191) (lf 53332690034719) (lf 125354526933016)) (node (lf 414348759850500116) (lf 12953567392) (lf 15638257893) (lf 139650191573046)) (node (lf 3422871587) (lf 1925327) (lf 2089147) (lf 123159530176596))) (node (node (lf 918820095555379332) (lf 7449468971) (lf 123709622493385) (lf 3277149)) (node (lf 47830836387863) (lf 34088820293674) (lf 1843297) (lf 123155772080156)) (node (lf 10805829787) (lf 55531042086981) (lf 16040943787) (lf 109964048269376)) (node (lf 11611185315) (lf 14832738501) (lf 3260675) (lf 16913317990)))) (node (node (node (lf 1089541) (lf 11208532105) (lf 15101206733) (lf 3211543)) (node (lf 5436088337) (lf 12953460911) (lf 53332555816989) (lf 12214919222)) (node (lf 17593863946260) (lf 69823216672799) (lf 486445941139456068) (lf 139649520484396)) (node (lf 53328528744465) (lf 12027736550504854511682) (lf 1957999) (lf 15302418532))) (node (node (lf 1237127) (lf 102816082665643) (lf 50583239802948) (lf 3309867)) (node (lf 5570207763) (lf 3557187603) (lf 123709890928797) (lf 94568200896536)) (node (lf 10404368998033204142098) (lf 140200551833759) (lf 495453140528185382) (lf 102266795671606)) (node (lf 123708011454621) (lf 8560226109437932765320) (lf 130857454665904) (lf 14228774996))) (node (node (lf 13490069641) (lf 1062946280693907620) (lf 122060287959238) (lf 3260747)) (node (lf 46730922074117) (lf 34088551858214) (lf 69825364451415) (lf 94568469331996)) (node (lf 120957017759898) (lf 1597507) (lf 15638241481) (lf 109963645616186)) (node (lf 11476983971) (lf 1679437) (lf 2089087) (lf 139652204838996))) (node (node (lf 1216014783430770704) (lf 11879702699) (lf 1008925627905638600) (lf 3277151)) (node (lf 10256632915856673923090) (lf 1564735) (lf 53332622934048) (lf 139648446742556)) (node (lf 12819095707) (lf 117111747322053) (lf 15906726117) (lf 117660629778496)) (node (lf 15369281669) (lf 14832738445) (lf 3350935) (lf 15369281669)))) (node (node (node (lf 2483134469) (lf 96768164659336) (lf 15101206673) (lf 3277083)) (node (lf 14026940557) (lf 11879686289) (lf 53332555702301) (lf 1597575)) (node (lf 119307817394327) (lf 106115691405487) (lf 486445941139210276) (lf 548916)) (node (lf 87046200935750735069642768) (lf 8486466157489704943750) (lf 13503516619794991923246) (lf 2064579))) (node (node (lf 40133852209157) (lf 1053944579064430763) (lf 120960776315076) (lf 3309873)) (node (lf 5570256915) (lf 3959840803) (lf 139103053717709) (lf 105563317338136)) (node (lf 102814874558611) (lf 35738356162593) (lf 127558852591782) (lf 109963377180726)) (node (lf 123708011454609) (lf 876611) (lf 679987) (lf 15302516836))) (node (node (lf 24740957888517) (lf 1062946280693858444) (lf 999917878962077846) (lf 3342673)) (node (lf 46732801187861) (lf 105015642742935) (lf 105785658228184424664121374) (lf 105563585773596)) (node (lf 4228128799) (lf 811075) (lf 1925227) (lf 117660227125306)) (node (lf 55528357404707) (lf 6241755205) (lf 8523595838) (lf 16913186902))) (node (node (lf 1302663) (lf 12819226795) (lf 6376104027) (lf 3211631)) (node (lf 100615582834835) (lf 69823350956091) (lf 1013431976714764496) (lf 105564659515436)) (node (lf 14966841503) (lf 125907571875973) (lf 139104127639725) (lf 16913006656)) (node (lf 56628540137507) (lf 778319) (lf 3326217) (lf 56628540137507))))) (node (node (node (node (lf 1204357) (lf 12282290339) (lf 1958095) (lf 3211535)) (node (lf 2214731789) (lf 1450033) (lf 14967087323) (lf 3252619)) (node (lf 100615985488019) (lf 69823350956063) (lf 6913040483) (lf 13892943916)) (node (lf 53330676293663) (lf 7822338331541218279556) (lf 16980484269) (lf 14227767363))) (node (node (lf 11074084997) (lf 127555161325704) (lf 6107619411) (lf 3309861)) (node (lf 14027071633) (lf 12953460881) (lf 139103322218715) (lf 14362402902)) (node (lf 118757524684936) (lf 140200686117047) (lf 1892455) (lf 14227767348)) (node (lf 123705863954585) (lf 468418346611163204) (lf 17114718439) (lf 117661166649416))) (node (node (lf 9731907717) (lf 26941055082509) (lf 1761367) (lf 3211591)) (node (lf 29139004465171) (lf 29140413874196) (lf 1826911) (lf 13892780056)) (node (lf 18143888236565) (lf 4362469408) (lf 7047274569) (lf 125356540198966)) (node (lf 2617548835) (lf 1794253) (lf 2072763) (lf 17046683727))) (node (node (lf 112711552868493) (lf 7449485359) (lf 123709622509769) (lf 3178845)) (node (lf 30238247673875) (lf 104465886920854) (lf 140202833862815) (lf 13892812828)) (node (lf 6375596055) (lf 55531042054213) (lf 495455339820105770) (lf 139650460008506)) (node (lf 55528894275589) (lf 14027432133) (lf 3195139) (lf 139653010145376)))) (node (node (node (lf 1597587) (lf 15503646887) (lf 12396576851988690042896) (lf 3326223)) (node (lf 3288473609) (lf 1369129474381430800) (lf 1794203) (lf 10470088732)) (node (lf 1253401) (lf 69823216705583) (lf 6913024035) (lf 125355869110316)) (node (lf 53328528777233) (lf 56630687899719) (lf 130307497500845) (lf 15033172035))) (node (node (lf 13221798021) (lf 58827831877675) (lf 1744981) (lf 3309863)) (node (lf 1543675923) (lf 3691421747) (lf 139103053766813) (lf 2064519)) (node (lf 32437673631771) (lf 105015911309471) (lf 495453140528414790) (lf 15435874356)) (node (lf 123705863938201) (lf 128107668906183) (lf 130857723298000) (lf 16913072200))) (node (node (lf 13490004101) (lf 486415151055323148) (lf 51682885648406) (lf 3162443)) (node (lf 29139004497941) (lf 34638307680279) (lf 69825498701911) (lf 126454038577176)) (node (lf 414348759850500108) (lf 106115624206496) (lf 15638257865) (lf 105565599039546)) (node (lf 3422904355) (lf 1794243) (lf 1925307) (lf 125358553464916))) (node (node (lf 918828892453707908) (lf 4228243495) (lf 123709622493337) (lf 3162463)) (node (lf 47832447000599) (lf 34088820293658) (lf 53332690051105) (lf 125354795368476)) (node (lf 10805829783) (lf 55531042021381) (lf 1941613) (lf 12885549120)) (node (lf 15369281699) (lf 15906480325) (lf 3285391) (lf 139653412798566)))) (node (node (node (lf 1409359877) (lf 15637733541) (lf 15101206729) (lf 3227927)) (node (lf 5436219409) (lf 1450159) (lf 51133398294557) (lf 12483354682)) (node (lf 13745371906056) (lf 96111964126363120197550110) (lf 486445941139456036) (lf 12214255668)) (node (lf 53330676293657) (lf 127008023060679) (lf 69826438324327) (lf 15435874371))) (node (node (lf 1368199) (lf 102815948431523) (lf 50583239802900) (lf 3178801)) (node (lf 1812127763) (lf 3959873587) (lf 139103322218701) (lf 10200973336)) (node (lf 10404369013426501156891) (lf 9371810785588751483038) (lf 130857454854342) (lf 105565330604086)) (node (lf 106113677861009) (lf 8560262138234951729288) (lf 129757943038128) (lf 14362001487))) (node (node (lf 13490135177) (lf 8707655931444491223180) (lf 999917878962077846) (lf 3342667)) (node (lf 46732801155093) (lf 34088551858198) (lf 52232909938719) (lf 10469408796)) (node (lf 120956816408716) (lf 565315) (lf 1908965) (lf 12482895930)) (node (lf 93469629776035) (lf 5436448837) (lf 69826438225983) (lf 123159664394326))) (node (node (lf 1187975) (lf 11879702695) (lf 1008925627905540248) (lf 3318163)) (node (lf 10256777031044749778962) (lf 35738356244535) (lf 53332622835744) (lf 11543150636)) (node (lf 14966579355) (lf 125907840344261) (lf 16980484331) (lf 123158187999296)) (node (lf 1026915284114751620) (lf 15906480269) (lf 3178761) (lf 1026915284114751620)))) (node (node (node (lf 2483200005) (lf 127555161342116) (lf 8265082710607389065360) (lf 3178785)) (node (lf 10805715081) (lf 1450157) (lf 51132995575837) (lf 13422878792)) (node (lf 119307280507017) (lf 106115691405471) (lf 129757943210180) (lf 1597492)) (node (lf 88521357631641) (lf 1646665) (lf 13503584176538449985582) (lf 17046683715))) (node (node (lf 40133852274697) (lf 1053944579064422562) (lf 14765719765) (lf 3277119)) (node (lf 3025491222364862709779) (lf 3959840787) (lf 121510330736797) (lf 10201096216)) (node (lf 120407060603027) (lf 4362584112) (lf 130857387475110) (lf 12214460470)) (node (lf 8264866511433774596240) (lf 876635) (lf 6577340466) (lf 15435874383))) (node (node (lf 42334217805837) (lf 1433647) (lf 122060220711062) (lf 3227987)) (node (lf 46732801122309) (lf 104465886920854) (lf 105785658223678075989245982) (lf 10469531676)) (node (lf 6375612447) (lf 1614019) (lf 7449976939) (lf 123157785346106)) (node (lf 55528894275619) (lf 7315497029) (lf 69826371108926) (lf 139652339056726))) (node (node (lf 1433735) (lf 16040452267) (lf 6241869907) (lf 3244399)) (node (lf 118207768879251) (lf 35738356211759) (lf 1013431976714764448) (lf 11543273516)) (node (lf 1318945) (lf 125908377247941) (lf 16980484325) (lf 139650862661696)) (node (lf 56628540203047) (lf 909391) (lf 3178765) (lf 56628540203047))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13d23f9c3790879 0xb5a3fac4950992 0x1344180844f0b7a 0x130c1e947f781e6) (w 0xf4400947f9895e 0x1544107822487a3 0x17242e583d28ff7 0x181434486368ffb)) (q (w 0x16c23ffc075051a 0x17d42f94801853e 0xaac2da45f38006 0x1a1c3294803883a) (w 0x201600183c10bd2 0xabc163480786da 0x12ac25e83d29013 0x203615782c49017))) (q (q (w 0xb0a407c2870441 0x17ac2f448118562 0x1cf22f5c0030bd3 0xac415787550662) (w 0x179c34586069027 0xd0240ac00300ea 0x28c2db48178322 0x20662ab82ab044e)) (q (w 0x8fa40dc1970681 0x74e12e825903a6 0x89240ec2b10589 0xd3a40fc2ab00a2) (w 0x75410948218546 0x20960f182c29047 0x1eaa413c1d90585 0x17d430748298aae)))) (q (q (q (w 0x183e32685f580ea 0x13d2415c1b90105 0x153429c482d899e 0x20c60c884f4905f) (w 0x10fa419c303067d 0x1a2c32848358966 0x20de03a83c10c0e 0x18b241cc30d0bb9)) (q (w 0xaa42da462d8d02 0x20f623881269077 0x4a241fc2a90b61 0x1a5c00948418376) (w 0x1ed404148438ea6 0x150c28c48458d4a 0x105c1dc48478a0e 0x1e263c480129093))) (q (q (w 0x10ea319c68b0c65 0xaa437e484b8936 0x108421c484d853e 0xedc1f3838a909f) (w 0xa5404148518772 0xa54105822490a7 0x215e0b8808290ab 0x81c16f485984f2)) (q (w 0xc7e18f808290b7 0x1f5a42ec2af05a9 0xd841db485f909e 0x218e009886186be) (w 0x1de2432c20705c9 0xe5c22d4867908e 0x192e340864a90d3 0x1f32435c55b0e41))))) (q (q (q (q (w 0x217e239846b10be 0xb8a436c20f0445 0x161c2db486f866a 0x15fc2904871853e) (w 0x21d60f7822290e7 0x21de14f81f3044d 0x20a43cc2970449 0xc6c171487b8416)) (q (w 0x8940e8822690fb 0xca4195808283a3 0x22062ad81d090ff 0x220e20b84730a09) (w 0xf4a442c4bb035e 0x22262e188878b8a 0x92c12885610465 0x82c19682de8467))) (q (q (w 0x158619882e284a3 0x1772445c2910105 0xc7418f488d899e 0xc7e238885e863b) (w 0x1fc242fc32f05c5 0x48a447c5c70b9a 0x130421f4891835e 0x5e00b82ca9127)) (q (w 0xf0244ac5530ef5 0x4f406046518ca2 0x22661cb845e912f 0x176244dc2810449) (w 0x6ec1a9489d8b2e 0x228618682d6913f 0x228e2d582970b69 0x229616285bd0871)))) (q (q (q (w 0x229e1d48091074d 0x13aa454c421089d 0x14520bbc177091a 0xd12455c55f0ac6) (w 0x221a456c08f011a 0x221e2e985770b0a 0xe62457c2b10591 0x179a458c39d0aa6)) (q (w 0x141c28b48b38d16 0x179432783c0916b 0x193e15688528bcb 0x14e2429c55b0b6d) (w 0xeda45bc5a7041e 0x147a026c04d06f6 0xa5c04148b98aea 0x22f60bf83409177))) (q (q (w 0x16ba45fc4e108a9 0x40c22c48c18aee 0x7d41c185229187 0x178c3448610918b) (w 0x20a071c00301c6 0x7d41114611814a 0x182c340863e918f 0xc6603a83190c7f)) (q (w 0x23260db82a706a1 0x2222465c0d70595 0xb92444c88707da 0x69c41548cd820a) (w 0xfbc01483869057 0x7d411185210a46 0x39408a48cf918a 0x9ec0ea823e91a3)))))) (q (q (q (q (q (w 0x8fe035825c83ab 0x17be1e085ef0ca9 0x16da32ac20705c1 0xfdc0ac48d38552) (w 0xd1a1fbc1ad0ba6 0x35c16348d582fe 0x236608282e291af 0x1d9c46dc0dd1039)) (q (w 0x1ccc37a85c70b82 0x35c21c48dd8b82 0x23862a6852091bf 0x17043d087c9110d) (w 0x1f242e188dd0ff2 0xb823fcc5c10f42 0xd9c21d48dd85ea 0x23961b3884e91c7))) (q (q (w 0x239e28c85b90871 0x23a606e849b11c5 0x1452475c1970229 0x108421a48ed8a0e) (w 0x23c60c4834091df 0xb92329c6530781 0x108421b48f38212 0x23de0c8834691eb)) (q (w 0xadc47cc2f705a9 0x1964344860491f7 0x49a47ec40f00ea 0x78c40848ff820a) (w 0x240e283852e9203 0x1fe43ea880b110d 0x17043e485c30f42 0x181e30380749017)))) (q (q (q (w 0x20a443c18b09f1 0x14ca149c2a10526 0x3bc16b42a1871e 0x241e2de8436920b) (w 0xd9c4764909858e 0x3ac07388149217 0x243e15782c2921b 0x1436286850f1009)) (q (w 0xba2488c0d70235 0xbdc1a0491385ea 0xb8c1408856922b 0x10341d5485785ca) (w 0x2466231843e922f 0x224a48dc0cf0589 0xabc16c491d88c6 0xf0632b83c0923f))) (q (q (w 0x37432bc9070589 0x24861fa806c920f 0x14da491c29b0695 0x1a1c2fd49258b4e) (w 0x45e07381168bf7 0x892493c0e508a1 0x1a1c322492980ae 0x1a242f180028c8b)) (q (w 0x109c264844c9257 0x24be16e8224925b 0xaac498c0550449 0x24d611b81d69267) (w 0x116249bc1f50a41 0x1ff249cc0e5098e 0x20a3a9c5cd0ea6 0xaa41a847fd8d2e))))) (q (q (q (q (w 0x231e02788c69277 0x114249ec5550a3d 0x10042da493f8842 0x15d42904941880e) (w 0xb124a2c5571287 0x37447a494781ba 0x10841c7845091eb 0x252e15383529293)) (q (w 0x253619983350105 0x253e1af83610761 0x254619283230105 0x20a243c48708a9) (w 0x15a41e9495382f2 0x25562da85b707e6 0x4924abc20b05c1 0x40443d4959820a))) (q (q (w 0x146243dc2e305c2 0x2032218c5b90862 0x5fc1a7495b81ba 0xe2e1af838a92bb) (w 0x25524afc1f1044d 0x133c3ae494f929e 0x9724aac75f0ece 0x1a0430549618ade)) (q (w 0x18fe31f80748c17 0x11724b1c0e50249 0x1e419c445d872e 0x16542d8433980f6) (w 0x160c0f9852492cb 0x1814344861e92cf 0x66e03a819b12d3 0x25ae27983a10899)))) (q (q (q (w 0x10d24b4c96900e9 0x135441b496d8862 0x258c16b496f89b2 0x25ce028812092e3) (w 0xb7a4bac5830a49 0x16ca4bbc035006e 0x4aa4bcc3e907e6 0x1d643fe497b80ae)) (q (w 0x25f64bb80828ffb 0x17aa4bfc10508ad 0xfd412c4981802a 0x42c171498387e6) (w 0x18ec34086228217 0xc2f4861a8c47 0x222a09ac1350bd3 0x119c27e42a5854a))) (q (q (w 0x1892233c4e5082e 0xc0f585e30d12 0x18ee08482e28bc7 0x2162445c5bb0a2d) (w 0x165429840a5814a 0x179e2f3800290b3 0xc5a4c2c0d71039 0x22cc30a43178c7e)) (q (w 0x182c03a463f8006 0x113a459c6190c17 0x14da4c3c42101de 0x139427f4989872e) (w 0x1d8c2a387549317 0x263e1938350931b 0x5da20cc4190105 0xd841cd4177880a))))))) (q (q (q (q (q (q (w 0x16b620385ac8737 0xe721ccc3610731 0xd7c1c4439d86c2 0xe161af83848713) (w 0x84a202c40509d5 0x9ec4114213806e 0x43601a810c84f7 0x16220fc401083d)) (q (w 0xd7c1c340598066 0x10461fc8410870f 0x13721b8c35706e1 0xff426d44dd87fa) (w 0x137e1fe84de89b7 0xdca275c3ff0b39 0xfe4207437386ae 0x16761ff859e881f))) (q (q (w 0x21da216c35b0859 0xadc450459f8aae 0x21de1b088b09047 0x132450c5431169) (w 0x156c499404d88e2 0xfde26183f69163 0x2222428c86110a1 0xd74286486186be)) (q (w 0x222600488ce8a1b 0xa467c941129d 0x17c400145ed8bda 0x17c630480748007) (w 0x1d2302c60500e9 0x198421640758c1a 0x1836332842c8c13 0x10b232fc65f0859)))) (q (q (q (w 0x1a24337442d8cc6 0x198e344867a8cc3 0x1802302c6890c09 0x1a2c33446018d16) (w 0x179e34585e68ccb 0x1922328c68b0ca1 0x1a1c30b46498d0e 0x18ae343862a8c2f)) (q (w 0x17b232fc6870cbd 0x19dc00145ed8d02 0x1d633b80748007 0x17f2216c6770859) (w 0x190431845fd8c82 0xd7e1af80128c63 0x4a1e2c3c50025 0xd84009435586aa))) (q (q (w 0xf3e1e7801286c3 0x4a320c7850025 0x1c0400946698f06 0x19de3d080128cdf) (w 0x4a33dc7950025 0x1e6400946818dc2 0x1a263c680128d0f 0x4a345c71f0025)) (q (w 0x1cec00946e18ed6 0x1b0636080128e03 0x4a38fc79d0025 0x3c1e940138f22) (w 0x2600483d2801f 0xf4a008c01107a5 0xd641c843d38d3a 0xe4e1ac83928723))))) (q (q (q (q (w 0xe421cac3590729 0xfec1c9439187f6 0xe561fd83948727 0xe621cdc4030735) (w 0x100c1ce43998806 0x9ee01b827a873b 0xd821aac69b06a9 0x1a8432043618072)) (q (w 0xf4e35183d28c83 0x19a234ec40310ed 0x1a4433746698d3e 0x19de35886768cdf) (w 0x1a0233dc6ab0cf5 0x1ab434346818d1e 0x1a2635386888d0f 0x1a2a347c6a50f11))) (q (q (w 0x1a64370468b8d26 0x1a8e34a87008d3f 0x1c7a352c68d0d81 0x1aa400946c18d5e) (w 0x1b86007869e8027 0x1a3a380c35f0885 0xabc16b471f801e 0x3ec0a080c08e77)) (q (w 0xacc15a85ea81f7 0x14c20d80aa8ed7 0x1e0e2e7801080a7 0x48412880510105) (w 0x75a3c2c0fd01f6 0x1e2611b81ed040e 0x1e3614e829112f9 0x1e4639d80e50245)))) (q (q (q (w 0x1e560fc896305b1 0x1e663c787b91029 0x183e1fd860f0729 0x1c7a115c22b1029) (w 0x3c340471f8022 0x3c421479d8022 0x17142c887a18022 0x1a9243bc5d30b86)) (q (w 0x19ba499c011001e 0x224a7c00f0022 0x174c2e185c50b22 0xc31a823092c7) (w 0x21da31ac5650463 0x1a0c275487792c6 0xb124bec56500ea 0x1d6443b499181ae))) (q (q (w 0x258c00886e090ef 0x174c2c8857d0ee2 0x2434f46e18b8a 0x1a2a4b1c011001e) (w 0x264e008800f0012 0x174c2bb85850b8a 0x109421b49958e4a 0x2666007867a932f)) (q (w 0x16144a7c009129d 0x39c05f499b8e0e 0x134c41b40bf884a 0x161c2e9499d8996) (w 0x1e8600487a0933f 0xe4a4d0c5070a65 0x26724d1c5f10c92 0xf024d2c40d0816)))))) (q (q (q (q (q (w 0x17cc4d3c4930932 0x2400786a29353 0x264a351c7410022 0xbf444649938e4a) (w 0x162c2bd89929357 0xc1418385f08af7 0x26b626980f88b17 0x258a3cec0090f39)) (q (w 0xc9414949638ee2 0x23c24d7c353069a 0x2438f49b185fa 0x26ce18885dc8e3f) (w 0x26d62118493086d 0x17724dbc3250c9d 0x165429c49b985fa 0x26ce26989b29377))) (q (q (w 0x26f61ad835d0b7d 0x26fe1ff83fd0bb1 0x17724e0c0b70269 0x27024e1c15d02be) (w 0x18fc07c49c1890a 0x271e26780f8938b 0x2726211847d086d 0x272e0c181670229)) (q (w 0x27360c182fb0681 0x273e1ad83570871 0x12824e8c5e70c51 0x1084427843707ba) (w 0x182c333867509b6 0x10e2250c9c90c0a 0x13da1eec43707ba 0x10ea26dc3f907fa)))) (q (q (q (w 0x1ce2333c3d907ae 0xbba33ac9bd056e 0x1714499484f8562 0x452499c6c70b86) (w 0x27260c289bd82ca 0x274e18a83130c0d 0x1bf24eac197068d 0x17144c946e18dc2)) (q (w 0x15fc38749d78b86 0x44004899893b3 0x26662bf87bd0b0a 0x258a4edc5c30b8a) (w 0x24ca4eec5c30b8a 0x17142e186c70012 0x1c7e3da871e8d8f 0x44004800f0d81))) (q (q (w 0xc2c16b47b58f8a 0x277e03480309267 0x93412583e300c1 0x27860c985f087c7) (w 0x26de1a989b70699 0x278e1ad83570869 0x27961fc83fd09e5 0x176a2ccc5990bb5)) (q (w 0x84429c49e7861a 0x142c2f549e98a9e 0x16e429949eb8ca6 0xadc075893293db) (w 0x27be28485149267 0xafc4f8c4250b7d 0x56c0b384f493e7 0x27de212843893eb))))) (q (q (q (q (w 0xc2618583090be1 0x16fa185c30d1119 0x16e421a45638ac6 0xa8c1a949f98a2a) (w 0x27f626785d893f7 0x11524ffc3030bb9 0xaec2f34a0189ca 0x3a440a4a038572)) (q (w 0x135c2f84a0581da 0x41422d4a078ca6 0x109c21488049413 0x11041f6843e9417) (w 0x14142738418941b 0x105c1dd441989fe 0x28463248652941f 0xc0c16b4a138722))) (q (q (w 0xaac45d4a15855e 0x285e0f382c69177 0xd0250cc17f0255 0x28761808a1b830e) (w 0x1e82439c55710e5 0x218428f4a1f897a 0x62c08a4a218afe 0x1d642558a1e9447)) (q (w 0x28962e985c3143f 0x289443b857d143d 0x289e0d8894a943f 0x15dc2c285c50f41) (w 0x13ca512c759144a 0x21dc37d4a29899e 0x28b61c7852e9457 0x1492517c2af1321)))) (q (q (q (w 0x10fa518c3630afe 0x16e42974a338956 0x28de210844c946b 0x17fe30285ff00c1) (w 0x14d251cc0af01e9 0x15744024a3b83f2 0x28fe1838836947b 0x29c1d94a41860a)) (q (w 0x291644582c29487 0x179c3b580c30589 0x20da523c6070be2 0x482524c4d10992) (w 0x6641a34a4b82fe 0xbfc0cc8836949b 0x293e19f8347143a 0x1d4a4aec2f512b9))) (q (q (w 0x3542f34753941a 0xe3c22940d5818a 0x294e2cb883694a3 0x295632981c70bd5) (w 0xed252bc1c70585 0x156c2da4a5980aa 0x24404684f694b7 0x29760d68352811b)) (q (w 0x25962b3855b12c9 0x297e2c181f30a41 0x8fa530c1a10105 0x168429c423f853e) (w 0x29962d0898894c7 0x2392530c1b114c1 0x78c1464a6781ba 0x29ae0ef85ea94d3)))))))) (q (q (q (q (q (q (q (w 0x29b616185bb0a31 0x179c537c0c70589 0x29c60ef81e70ed6 0x1d6a539c5bb128d) (w 0x29ce3b28a73144a 0x229253ac057044d 0x29e606e8a7786ce 0x11a453c88350eb5)) (q (w 0x29f610782e094f7 0x20d253fc2af0e6a 0x2a063ad883588de 0x1aec53d875d14ce) (w 0x23dc3af83470312 0x97c2f84a678eca 0x1440c0818d0ffa 0xb9410e83410202))) (q (q (w 0x83c3ab8a7f05ea 0x244a12fc2af0e6a 0x62408a834101ca 0x1cd4107825f0d76) (w 0x1d4416282af0ed6 0xe642a8892484bf 0xb643b380f7088e 0x29f439a83030602)) (q (w 0x99410182f50d2e 0x83c10f4a7b8ec6 0x98c42e85510e6a 0xd040c0818d0c0e) (w 0x179c317861914f6 0x33c16080030bda 0x299c143825f018e 0x1d543a887570ec6)))) (q (q (q (w 0x97e0f381df03b2 0x299e13382630a61 0x17c42f5876b14dd 0xd040c0818d14ce) (w 0x544240813894f7 0x1c40c680890296 0x186c31c8a690903 0x79c16282b50ed6)) (q (w 0x299c5344a8394ce 0x1102542ca730a92 0xd8c1c7875d08ca 0x25c04783ad0756) (w 0xc35d863d150a 0x1d4454180c7019e 0x79c0ef854914e6 0x17c2541ca790eb6))) (q (q (w 0xcfc0c0818d05fe 0x31c2f54a85868e 0x2a161578a85058a 0x9cc100862b0be1) (w 0x1d741c7852f0a66 0x11bc54287351412 0x6040c4818d0d76 0x1d443ab8347067e)) (q (w 0x1d6c54188f70ebe 0x97c293839b14f2 0x29cc34b81df03ce 0x1d9212fc7550a92) (w 0x29e623784450966 0x33c1b1875b0d76 0x1d7c165851901ba 0x1d542a48a7311ee))))) (q (q (q (q (w 0x5a42f84a8384be 0x99427c84f5012e 0x2a142488442950b 0x29e43af81910682) (w 0x17ac3ad86bb0eae 0x37406780d906c6 0xb2c28c82b3056a 0x152453987510586)) (q (w 0x97e541825f0eaa 0x146428b83df06e1 0x40445d4a79885e 0x83c02b82e5044a) (w 0x29e42a085430ec6 0x1cd449586bb0c86 0xacc15a80cf01b2 0x1d4416182cb055e))) (q (q (w 0xe7c53987590d2e 0x2940954a7984be 0x29fc39a820f044a 0x29fe3ac8697055e) (w 0x2a0e095816f024d 0x291a543c1010251 0x33c4e4811b011e 0x89a4e4c2650322)) (q (w 0x2a261a382870ab6 0x272435d80570322 0x1d5c0c88341068e 0x77c0ec825f0ea2) (w 0x1e524e4ca7903ce 0x156c11088a31056 0x6341a38287082e 0x1d9c06385eb0be2)))) (q (q (q (w 0xc0418182ff058a 0x1a5c3a88757055e 0x2a223cac0570eb2 0x20ac09548a3831a) (w 0x2a263ac86970416 0xa443c6882b150d 0x1e5439a8a89043a 0x11b43ac869705ea)) (q (w 0x29ec19f478d80ae 0x291c0b281128f2b 0x186c2fc84810086 0xad43b58a670bce) (w 0x33c0c482c5068e 0x1d7c3ca878d0d76 0x1d443ab85431392 0x76412f839f14e6))) (q (q (w 0x78c37d81e703be 0xec089448194f2 0x83c174822101ca 0x154c0ec82af0e6a) (w 0xa1c17a80cf04be 0x1d8c0c48341068e 0x33c1628a790902 0x1e3445e87908227)) (q (w 0x1cd40f186fb08e2 0x44c35d805710da 0x12043b1825f0aa6 0x29e40ef81e703b2) (w 0xc0c3a987668f1b 0x21b439a87590682 0x15c3c6875f0322 0x154c08986bb08e2)))))) (q (q (q (q (q (w 0x29e40ec84810ec6 0x126c483411384be 0x11cc53f82c48903 0x1d6c06e84810ebe) (w 0x97c02b85530226 0x83c46882e88ea7 0xabc1a0873505ea 0x1d4c35d8189058a)) (q (w 0xba6089875b01ba 0x21ec03d81b90831 0x11cc451858b0ece 0x1d6434b875700ae) (w 0x23c021441985ea 0x1aec0c4811b068e 0x17e448384910832 0x1dac3ca87350bce))) (q (q (w 0x77c0f382af056a 0x1d5c16582c503b2 0x97c1cf8a730ea2 0x12043af854301ba) (w 0x44c3ad82e90ec6 0x24ac32183708227 0xba6264896a84bf 0x28f220cc4910ba5)) (q (w 0x1e84212842306da 0x12dc25384370876 0x1d643a887570922 0x1bec50f875b10ee) (w 0xb2c0f181df03ce 0xa6c44f44c9819e 0xb2c06e8a808537 0x1d3c14d86fb03c6)))) (q (q (q (w 0x132435d429b8226 0x1cd214dc7650536 0x89c3fd81d9121e 0x4e2264c2a900ae) (w 0x5bc0df45e98bd2 0x15c4a8835105ce 0xaa410787fb1162 0x246c26486ba8ea7)) (q (w 0x1d8c3a98735055e 0x15042a485430eaa 0x1d3c0a287590d2e 0x1d6a264c29b0226) (w 0x78c06e86fb143e 0x1d9415782c3058a 0x414232845a8ea7 0xe6c174875d0f1b))) (q (q (w 0x97c2f5839f0ca6 0x16f415982b501b2 0xb0c16583df0ae2 0x1d5c0f188a1108e) (w 0x241c3ad86970ea2 0xa6c3af87530e6a 0x3f441e42e98a4e 0xba450f86fa8eaf)) (q (w 0xba6483875b0eca 0x2544041810105cd 0x83c3fd82a7052a 0x1d4c39a82e90ec6) (w 0x1a5c3ac81130e9e 0x1444a88a7c85cf 0x1cd4174876305ce 0x1d3c3ac86970ea6))))) (q (q (q (q (w 0x12142f441138226 0xacc15a81e713ea 0xb2c08a814d09ea 0x1aec067818b1236) (w 0xa6c3af87510226 0x5360f18a2a8227 0x110a173c7650922 0xb9c28c82e986c6)) (q (w 0x126c3ad84910b76 0x132414d875f0226 0xa6c0a682c28537 0x44e3b281130922) (w 0x16fa0a6c50913d5 0x132c27a429b8c12 0xabc41242e7892a 0x10e42dc85148993))) (q (q (w 0x171c2e887b48bd3 0x18460b686108d2f 0x14f2373c6e70f39 0x1d4e0fa81ef06c2) (w 0x1e4606e80cf0d91 0x1e5610f80a10445 0xebe29c83af0a7d 0xbb40e482611029)) (q (w 0x89a3cec199067a 0x134c2ee405580aa 0x227e4e9860710ef 0x14ea451c31b0695) (w 0x7d411348d18b2a 0x176a4e4c04f12d7 0x17aa4f5c3050b36 0xdf41da4a1f83b6)))) (q (q (q (w 0x27b42284a3d809e 0xa74023895e93db 0x82c19982e094e7 0xd401b82e494f3) (w 0x10fc1f6838894f7 0x5f422f4a7f8882 0xb940bc82e09503 0xd941b588049513)) (q (w 0x2a3620683ac9517 0xa862a285070541 0x13da547c13d02ad 0x66427c4a91881a) (w 0x42422f4a93881a 0x2a5e1178566952b 0x29824d0c5451341 0x29861a5834d052a))) (q (q (w 0xb8254cc4c30ba5 0x88a54dc20b065a 0x20a54ec79500b2 0x2152085c9510216) (w 0xe6254fc07b00b2 0x9c10f43998072 0x21541058295153e 0x2a7e24888e2852b)) (q (w 0x2542550c54d0a79 0x24f2513ca61144e 0x1564463493d86f2 0x133c2658a12918f) (w 0x298618d82e09427 0x2a82551c2a700a9 0x28d42284aa1841e 0x141c2a28516946b))))))) (q (q (q (q (q (q (w 0x440078676954b 0x79c28c4aa78f92 0x12c40084aa986d6 0x3bc5114aab894a) (w 0x15141b38518955b 0x11cc5074aaf8a0e 0x1f240048aa6941f 0xbe40cc85f0954f)) (q (w 0xe6a558c33f068e 0xe41ce439b8072 0x1a7601c869c873b 0x1e8234bc5cf0d2d) (w 0x1c1c4a747598eb2 0x253e2c389d88f43 0x266a4ecc54f14c9 0x15644e4499b8b0e))) (q (q (w 0x28f62ac8a3c9393 0x2fa485c5451215 0xac448d40bf8576 0x8fe2c4823e9237) (w 0x22223a9c54d0ea5 0x29ec42b4889918e 0x231e1ad8a0a90af 0x297a12fc35704bd)) (q (w 0xff45094a0b8a96 0x26761fe899c9427 0x281a4b7c3fd12dd 0xff45244a0787fa) (w 0x26961fe89a49493 0x2a1252fc3571515 0xff42504a6589b6 0x100c203853a8943)))) (q (q (q (w 0x2fe06280be8807 0x1e12509c3591425 0x15e43da47858016 0x7e44dd45798b12) (w 0x2a1650686969377 0x67249ac1ed1269 0x15d43da496992d2 0x186407c4a8b8b02)) (q (w 0x2844a94ab38c16 0xcc1a9834d04f2 0x12bc2e186a284f3 0x1a8a4a9c5d31532) (w 0x254c2c285770b8a 0x94e11a825292a7 0x21fa55ac2a906a5 0x2ade1a9834d055a))) (q (q (w 0x176255cc0750d05 0x174a55dc5dd04e6 0x78c1654abd8aee 0x17a61b385e8957f) (w 0x7843b54ac18a92 0x254e4a9874a9587 0x2b162da83eb0b61 0x1a8a563c0d90ed5)) (q (w 0xb52564c4ab097a 0x15f40084acb861a 0x1ac3c14acd8b22 0xabc48247838ba2) (w 0x24d61048934959f 0x32c31fc63f1471 0x7b412d4ad181be 0x15e211bc2370f06))))) (q (q (q (q (w 0x8de2e88237159a 0x96e4f180cb0bcd 0xb523c1c9390bb9 0x13941cc49398b76) (w 0x1886310819c959b 0x2b4e5448a9b0105 0x100a565c2b71595 0xaa44a044038aa2)) (q (w 0x78c28b4ad58aae 0x15bc28385430e4a 0x2b660ec88a095af 0x100c56bcad70f81) (w 0x100e1e583cd1332 0x1944144828b0c0d 0x1c1c20187c495b7 0xabc18182d48807))) (q (q (w 0x2b7e17b833e95bb 0x20ca570c2fd067d 0x83c4a08741050e 0x78c45087c10aa2) (w 0x14442c9880b0e4a 0x1c1c2b783cd0786 0x1ef44cc8a8a8e4b 0x100c1e583cd0e4a)) (q (w 0x1ef42a88ad68807 0x1dc41548ad50b6a 0x1c1c20084070806 0x15e62c385788807) (w 0x14ca201c4030796 0xaa42d9444b8896 0x100c20084070ee2 0x1c960cc85f48e0f)))) (q (q (q (w 0x162c3a0c28b1499 0xd04058879c8ee3 0xbf4177801f067e 0xac44d98811103a) (w 0x1f0604b88368f7b 0x205a475c0d711d5 0xbdc40b49418606 0x2b5625d85d2949b)) (q (w 0x1f2457085c70eb1 0xf2c1e683c30b82 0x100c20385b3050e 0xf0e38387c50802) (w 0x181a1e5c0fd05c9 0x39422940d581aa 0x100656382ca879b 0x2052201c1ad0691))) (q (q (w 0xe3c2264407838e 0x30c06985f28e0f 0x7e407282de8eb3 0x1f261b388de8f8b) (w 0x1b9a563c2fd0681 0x2b5e26084ab097a 0x1bcc25f84ad0f69 0xf6427b4ae18fa6)) (q (w 0x160c38943d989ea 0x39443e494f929e 0x28c054822495c7 0x1d4c4448a9c95cb) (w 0xf0c04148898a9a 0xc761e1831c8107 0x2182415c3c31055 0xf0c32748618786)))))) (q (q (q (q (q (w 0x215e1e188568c9f 0x21ea152c3c30549 0xf0c43f487b8786 0x25361e1894c90ff) (w 0x2542052c3c30149 0xf0c00849518786 0xa4e1e182928023 0x3a3c2c3c30f09)) (q (w 0xf0c004400f8786 0x26be1e189ae8013 0x22ea4dbc3c3136d 0xf0c51048bb8786) (w 0x289e1e18a269443 0x1842085c3c30215 0xf0c11b46118786 0x2a761e18aaa846f))) (q (q (w 0x9e2555c3c3156d 0xf0c56942798786 0x2ade0cb81188787 0x244a569c5c10fa5) (w 0x994523491383f2 0x2ba60b2811895cf 0x2bae3e684bb0dd1 0x2bb601a803908b5)) (q (w 0xd7a577c0110cd1 0x163c2924af186f6 0x24343458f86fe 0xd7a579c00f0022) (w 0xf4c57ac00f0022 0x13ca57bc38306fe 0x440094af9881e 0x1a2257dc00f0012)))) (q (q (q (w 0x2bf6004800f0022 0x24007836108a9 0x2a762588461153a 0x55c0b7809b0385) (w 0x2bdc291415582aa 0x2c06105808295ff 0x2b5e2178ad715c1 0x1b62581c4bd15f5)) (q (w 0x169c29d495392a6 0x129454e453b8aa2 0x14fc34e8538953b 0x14e62a885388d3b) (w 0x2c160ec8287043d 0x234229cc5a70a71 0x49a468c1f9071a 0x83c1724b078096))) (q (q (w 0x1e760c3879c9613 0x21d2585c0450255 0x253443d4875840e 0x84429e4b0d94f6) (w 0x2c4605485b0961f 0x19ea589c8bb0ff5 0x2c56004800f0022 0x20a58bc0b101c5)) (q (w 0x29ac2f84b198356 0x1e8e3c087a30f56 0x4ac08180510105 0x3c3524b1b824a) (w 0x2c7e2328892963b 0xd024efc04b13bd 0x8340414b2185ea 0x20062a888009647))))) (q (q (q (q (w 0xa6220802914fd 0x2c960db81a50105 0x2c9e22f85c50809 0x11021f6c3ed0989) (w 0x6ac09144c58706 0x4458e4045808a 0x2ca625e8b1d8012 0x102595c0b10f39)) (q (w 0x20a596c3a9114e 0x200c2f082811186 0x13942d385510a72 0x15c09348c388d2) (w 0x11943c6839b165f 0xbc1da4b31820a 0x5dc54a4027804e 0x215a0bbc1090182))) (q (q (w 0x3f444b4b338356 0x2cde08e8b32966b 0x1e7606580df0f39 0x2ce6544811f1625) (w 0x2cee10785510a79 0x10d259ec18709e9 0x25b4471436986d2 0x2074421496d86ce)) (q (w 0x1f744d58764967f 0x2d0e17e88169683 0x2d1637589ab0db5 0x1bca200c4010585) (w 0xad407a4b478902 0x2d2e446878a9693 0x28da4d1c3fb1345 0x2e41624b4d899e)))) (q (q (q (w 0x286a51cca3901ea 0x24c4b44b4f860e 0xad45374b51867e 0x6040c685f094df) (w 0x63e0c78a9096a7 0x83c1728a7b1671 0x2c5e00f8b169523 0x2ce610788dd1119)) (q (w 0x133c45480e505c9 0x1d825abc72716ab 0x23741a04b598226 0x1ca25adc19111bb) (w 0x12c5254b5d9356 0x2ce43ba4a4b8682 0x23d624d88f496bf 0x2d861a081910de5))) (q (q (w 0x1a3a34ec2830d39 0x2d8e340868b0902 0x182a5b2c5851325 0x177c1a0859b0332) (w 0xa2c1a34b67969e 0x185c3b88b6696d3 0x1dc65a78a390c32 0x1ca437584810f95)) (q (w 0x1bc41c786e296cf 0x20443ce833e96d7 0x11323cec81d158e 0xd641ad878b099e) (w 0x66e04a819a96db 0x20a5b7c4ef0681 0xa0409080511502 0x29ec17182e5166e))))))))) (q (q (q (q (q (q (q (q (w 0x26e43b14281820a 0x91612285169503 0x10bc23a839b0501 0x1cbc24086f096e3) (w 0x2dd645e812096e7 0x5dc5b88a4b16c5 0x81c17a8a910736 0x11d408282e305ca)) (q (w 0x165c4ce4a4b885e 0x4825b1c5db13d6 0xbd44464b37966e 0x2d9c5bbc2e316e3) (w 0x11ac02b842f166e 0x25dc58082de966f 0x2cde59b8a4a9603 0x1a225bcc1ab0241))) (q (q (w 0x14c0e882270056 0x2dee02b855b1176 0x26e43ae4b7d9152 0x2df404188a91536) (w 0x2a6c5bd808296fb 0xac43ce4b7b899e 0x1ca45bd875d05fa 0x2db45be83fd099e)) (q (w 0x40423580e5023a 0x292c59b803501fa 0x292e0cf8b188f3b 0x1445bc4b198242) (w 0x2de61c783a8966f 0xcc02588650e01 0x2c045b8875c96f7 0x4840bf819f158e)))) (q (q (q (w 0x1c625bdcb3716f6 0xbd42ee4b5d96ba 0x2dec060813b1602 0x11d42608b370b8e) (w 0x2dee548839b0502 0x2df61a082f511b1 0x2dfe23286e90322 0xcbc42d888d0d11)) (q (w 0xcc02580510106 0x20c25c0cb7504a2 0x2e0e38086810922 0x24b40c783d9147d) (w 0x27f42cb859b111a 0x1b5c394838f0322 0x28fe38e87230e42 0xb9c2ec85970781))) (q (q (w 0xf6426d86eb0bea 0x103c07a8a50970b 0x17d42c5865d0c2e 0xd041838305170a) (w 0x136c04284f707b2 0x1e1407d817f0106 0xb34087800b015a 0x294c4fe40f596da)) (q (w 0xf643aa875d081a 0xbf418284db09ee 0x205c5a7819105ce 0x2dfc5b685c7168a) (w 0xb8a07dc79d16f6 0x171c5404a5385ea 0xcfa07dca9101f6 0xbf41778ac71656))))) (q (q (q (q (w 0x2552595c01f0562 0x1ca43c585c70f7a 0x131c548839b08be 0x3ee07d84cf07fa) (w 0x94442f8b371089 0x25c44e8836968b 0xf645a7889d860a 0xb9c1a3834109ee)) (q (w 0x1d6c5a286e90322 0x1ecc3c384cf1356 0x11ac23887cb0fa2 0x3ee3ce8a9101f6) (w 0xbf43aa8a510eb9 0x1ef25a2ca810bba 0xff426787290f16 0x2e124aacb4512aa))) (q (q (w 0x63c5a78341060a 0x2d163d386eb0322 0xd1c27b83d90f81 0x27ac0c883070b2e) (w 0xfec5b585dd0bb2 0x2d142278453084e 0x287c14647c196da 0xb14161863d01b2)) (q (w 0x16f4182858b00ea 0x113c5a78341031e 0x1bc40c88a6f068e 0x1e5c3df87ad0fb6) (w 0x26023cbc7c10e5e 0x81c29886890a1e 0x10040ec821d03f2 0x171c4aa47c18f16)))) (q (q (q (w 0x21ec01580529303 0x22ec11381d10d1e 0x133c2ee82f50ab6 0x47c4c084710f96) (w 0x41407e8101023a 0x2a4407d80e5006a 0xa045bf40538f3a 0x2cdc42f8b0081f7)) (q (w 0xcbc35780828503 0x217e59b82510502 0x13dc1a380970b15 0x12c090817f09b6) (w 0xbd442d89771706 0xe3c3d749779702 0x28e430b89769303 0x43c51f80f5169e))) (q (q (w 0x1e5c3f68251059a 0x1f7242fcb4110be 0x11d442f8977899e 0x1e74548839b01f6) (w 0x11c43e940fb80a6 0x1f744c08452947f 0x4144bb8b6b8fda 0x14c51f80fb01ca)) (q (w 0x20a029c79d1522 0x2cdc1288281065e 0xa060cf808281f7 0x17723cec04b1631) (w 0x244c299497794a6 0x244e22685b90bba 0x1db251fc8a90ee9 0x28fc3b9847114a2)))))) (q (q (q (q (q (w 0x25dc07281050eea 0x25de0298a910ef6 0x414235839b08bd 0x25dc26384cf0eea) (w 0x2df2029ca9100a6 0x4c025812102fe 0x11ac1cd886502ee 0xbb40e48b1692ef)) (q (w 0xac440882ef103a 0x51407d875f05fa 0x10bc354878f021e 0x179c3148200947f) (w 0xacc4f5853314a3 0xb2c16180d90b76 0xcbc42d4a5394de 0x175c51d82de962f))) (q (q (w 0x71c3cc4a3b85ea 0x14342998a671633 0xeac1d483d70046 0x5fc0c681210076) (w 0x294c51d8341067e 0x29bc48984d509b2 0x151c1c78a3f0dda 0x1ee416687a908ea)) (q (w 0xa0251fc7d70f1e 0x165c2984281966e 0x89c32981f90a82 0x16ec3b581d905be) (w 0x125c17a82870046 0xc7c16282cb07ba 0x3744838341068e 0x1d7c12882810dda)))) (q (q (q (w 0x484210817f158e 0x28fc23880570f9a 0x1f5c354878f0f72 0x8721eec7e312ee) (w 0x14cc0fc88bb104e 0xe3c22885bd0b72 0x1cac35487a90a8e 0x141c53349778fae)) (q (w 0x24c4e489690fc2 0x1ee41a0833f050e 0x2dee45d89c8947f 0x14c415982b514a1) (w 0x2dec3f085070b7e 0x5451f83050bae 0x28fe0a286a90f1e 0xcfc049828912d1))) (q (q (w 0x22ec10e4b7d8682 0x2df417a865496ff 0x28fc00987890e1a 0x1ddc3dc82cd021e) (w 0x2dec0094a3f828a 0x15042a187e110ea 0x2d425c0ca3f0d52 0x1d7c17e8ac713d6)) (q (w 0x1ee408781451702 0x2240a54b518eee 0x186c5a98139068e 0x8c4f585eb0f32) (w 0xb14165831f0566 0x1bb406e8a6f103a 0x22a426a84d916a2 0x25dc23887cd0842))))) (q (q (q (q (w 0x3f4080811f0fae 0x1cac1ee80e5020a 0x1e3c3dc8a910fc6 0x872029c0530eee) (w 0x2c8458040898416 0x484040817f063f 0x2cdc33b804b0f3a 0x41443286b102ee)) (q (w 0x1f9c39984810dea 0x119423587d50736 0x5fc0cf831e82ef 0x21ea18fcb370242) (w 0x89c16e80270836 0x40402b88bb044a 0xf76358855b004f 0xbd419f82871101))) (q (q (w 0x3f41ee86770caa 0xf763bf8057063e 0x22060f682a50439 0x120423a83dd0de9) (w 0x2a440bb839d085e 0xf76029877f0fce 0x143407181c70a65 0x10a4057845092ef)) (q (w 0xf5c011897716a3 0xea41d58811103a 0xc7c07d803b0ece 0x1f1c3cf810f028a) (w 0x18fa07dc38f0d62 0x113422880d909a2 0x16ec2dc850f058a 0xbd416f81f90a66)))) (q (q (q (w 0x1bd40c88a6f0682 0x1e7c166810f01f6 0x3ee1c7892d0a8e 0x7e441386b116fd) (w 0x11442de85b90a66 0x151c0728101023e 0x1f5423887b1071e 0x11c43d880fb0fde)) (q (w 0x1f7c3f783dd0faa 0x1dfc3f38a9102ee 0x14e029873300a6 0x1e4c3dd8b2b1039) (w 0x1fd444e411f8ec2 0x2d3c1a084f707b2 0x5de0c884cf068e 0xacc18fc3df04bd))) (q (q (w 0x49404f885687bb 0xec204fc105024e 0x1ef231fc3790aaa 0x1b5c36d86df0dca) (w 0x1fd65b987d08dcb 0x1d721e6c3cd1225 0x209e3db878b0f7a 0x26ac37d877112a9)) (q (w 0x209c26789fd07fe 0x2d7441384cf1502 0x2824166810f0b8e 0xe1a3b8c0530736) (w 0x167c11f89750096 0x1dc444981f30aae 0xe3c1e6423f80a6 0x133c44ec5470ee3))))))) (q (q (q (q (q (q (w 0x1f643f487ab1227 0x14c1cd8a09047e 0x25de07e8126847f 0x21d44318a8316f5) (w 0x2a4602b89770ab2 0x1e4c3de85c70ec1 0x8fc548872d0f76 0x162a11fca7b00a6)) (q (w 0x21402880fd0f82 0xbd42eb887b05c6 0x29bc1438341168a 0x1bac2a388f70322) (w 0x1e9c3ed87b70f16 0x3945bb47b78e52 0x28243db84cf0f2e 0x1ede53d80530736))) (q (q (w 0x27a3e0c1051079 0x29c42b483d80a6 0xdf443180fd0252 0x156443a83b9076e) (w 0x5dc3ec4b2b80ae 0x1fa43dd87930dde 0x1edc41e839d1656 0x8fe53d8053047e)) (q (w 0x2a043aa898d0ee1 0x171c41384cf1356 0xe3c26783cc8ee3 0x1cbc39087290a86) (w 0x14c1cd8a090ee2 0x171c4134771847e 0x22a407281268f6f 0x133c4d585c70eb6)))) (q (q (q (w 0x1a2a4c6c0570f6e 0x81c10580e50f3a 0x1c9c2678b551152 0x15c4bb898d0e52) (w 0x29ec029809f1126 0x150c299498d8ee2 0x28241c687f50a0e 0xb940fc823f0f82)) (q (w 0x414029877100ae 0x5fc59047c1931a 0x2c860948a8185c6 0x5dc37488a901ca) (w 0x150c1e68b6d07f6 0x1fd65b384cf0fea 0x21429885d71709 0xbd4170887b03f2))) (q (q (w 0x64447b834114ce 0x2d165b686eb169e 0x9c5aac1d110c5 0x3d4080855b1176) (w 0x5dc3728a9b1642 0x2d1426783cd07f6 0x150c283805716da 0xecc07e8af0804f)) (q (w 0xbd4204865505c6 0x133c0c8834109ee 0x15c01387db0de2 0x1f043fa8a7b073a) (w 0x8fc3b88057131a 0x156c1dc402780a6 0x24dc1c3851e81eb 0x8fe019812682ef))))) (q (q (q (q (w 0x2d521d9c04b14fd 0x15c2ad88bb009a 0x1cb424086ee8dcb 0x2c1c1b047718f9e) (w 0x41450488f310ca 0x14458947c1841e 0x83c41383c31512 0x2d5c39447f59672)) (q (w 0x1f04449820f0fea 0x1fd6029802714f6 0x2ce41078b5b0dd5 0x21b2413c0530f82) (w 0x1536107854d0ea6 0x9e3fa8827004d 0x39445488930ee5 0x22743b68057024e))) (q (q (w 0x4043724753899e 0x1dcc372cb2f01fa 0x22743b6869911ea 0x1dd43a986dd099e) (w 0x14c3bd883d073a 0x1f045af47538e36 0x9e02980270ea6 0x1d4e3988b470fa5)) (q (w 0x2d023facb330249 0x4ac0d580831536 0x25520d5c7f50202 0x14402b80831536) (w 0x1fd407281010356 0x9c41e805314f6 0xf6404288fc8357 0x4ac0bf81c109ee)))) (q (q (q (w 0x1e5c229839f07f6 0xc1c09380e50202 0x1f742678b61060a 0x217c0728b6a87b3) (w 0x1f7426783d900ae 0x14c41e81ab0ea6 0x2ce43ee41ab804e 0x9c02981ab0f82)) (q (w 0x2cba013c0270efa 0x227445487a901ca 0x25430b86208357 0xec1d583411472) (w 0x11440728a3b024e 0x43c3d48547071e 0x13642108145059a 0x1ddc39587cd0356))) (q (q (w 0x1d7a1ecc053004e 0x4ac51f817f158e 0x15c093810112ee 0x1f82310c5430eee) (w 0x13641ec86211522 0x1aa43e684210356 0x9c3eb87e30e56 0x14c4498053013e)) (q (w 0x150c14581ea8357 0xd1c1a085310b16 0x18bc5a985970402 0xc3b586250782) (w 0x10e4011892b0be6 0x16ec2de82b313d6 0xb14165849f092e 0xf6653780dd120e)))))) (q (q (q (q (q (w 0x188651d88bd0251 0x28d42eb8a190681 0xe3c2a3862101ca 0x165c52a4621913a) (w 0x8c286852f0a66 0xec1d483ab07ae 0x227452984d50c42 0x29bc1668547071e)) (q (w 0x135437287a889ab 0x1f3404f87d7073a 0x1ee402982cd07b2 0x1f8c3bb86a90f1e) (w 0x9c39581ab0dda 0x19520d5c0270fca 0x40400980830d3a 0x12c02882e501fa))) (q (q (w 0x23721ecc20f0d52 0xf6410787771432 0x14c01381ab0f82 0x6ae3fc87f0804f) (w 0xf6601387d5004e 0x135615982b501c5 0x143600f81c701c5 0x1fc2310c1e314d9)) (q (w 0x9c02983d91126 0x71c2f58a648d3b 0xb0c299849101b2 0x16f42dc843f058a) (w 0x1e7c07d80e508a2 0xe3c53788f7085e 0x1ccc0c885470682 0x1ec41cd878d0fbe)))) (q (q (q (w 0x29c07a40fb8fde 0x15c0958a830382 0x1f9c07d809f073a 0x14c1ec869d0dea) (w 0x2372029c0270efe 0x1bd40c88053041e 0x9c3bf87e70d3a 0x29fc0178440804f)) (q (w 0xc0c17e873480a7 0xb5c0578436814f 0x278c2f38a03084a 0xc424583ec81eb) (w 0x3ee034815902a6 0x176c138862b0405 0x142428589390ca6 0x25b428c83e10926))) (q (q (w 0xe9a0a9c3670a3a 0x407b41c1934a 0x181c2f880f50c2e 0x382000ca9313ea) (w 0x225a070c5ed0c26 0x66c27940f581fe 0x171c3be419b89ea 0x54e423815287b3)) (q (w 0xf8628585091351 0x110a1f6c02d0711 0x170c2e2848b95ee 0x1a760c387248c27) (w 0x2c0a354c5c70ebd 0x165429f46e58956 0x1c9616d81f90bb6 0xb5c50185bd06d1))))) (q (q (q (q (w 0xda654980010c0e 0xe5c22e80e50e49 0x14642af8a5e88bb 0xae415d888b0bb6) (w 0xbc1db47258b76 0xa2c1a2475390a2 0x25c3ff47978332 0x1fd613385da8f83)) (q (w 0x177a413c5771335 0x20f642e8b4d11a2 0x115a428c5770e3d 0x32c4cb44578206) (w 0x108421280f690bf 0x225e26789fe9117 0xb0a45ec7830e75 0x96c468c76b03b6))) (q (q (w 0x177212dc65701be 0x17c4303825b09de 0xcfc1a082890516 0x1d04303425b969e) (w 0x171c39a47418bce 0x1cfe39f87390f7a 0x237601387170e6e 0xa0447ec29104a5)) (q (w 0x15240a9411d823a 0xa062e386fa82a7 0x1bf438286ff0f7a 0xcfc0fc880e8e0b) (w 0xc0c48781d915ba 0x243c0fc8b04901f 0x155c1818add067e 0x18543c985e6926f)))) (q (q (q (w 0x243c07b81db03c6 0x61c06f80cb142a 0xc0c1578341058a 0x24de223810f126e) (w 0x11d402b855b101d 0xf643a7480f926e 0x186407b89b3126f 0x37c06581db0bda)) (q (w 0x1da408782c50586 0x24e6157873b088e 0xc344aac5c70e9d 0x1dea4c6c93912ef) (w 0x21742ef883d0a5a 0xc3449b483d899e 0x265e5a68559107a 0x177c41e852d1129))) (q (q (w 0x284241ec4cf10ba 0x211c28d83930ae2 0x12642498433029a 0x37c41e83130336) (w 0x265c3bc81e3058e 0x2d3445480f301e2 0x1dd41cf84cf11ea 0x1dbc3b4898d08ea)) (q (w 0xabc0878705101e 0x784071419b91ba 0x205c48780af03b6 0x1c2418182c5142a) (w 0x43c0cd87730f0e 0x14820cdc8dd055e 0x16340f983938aae 0x17c445689168a37)))))))) (q (q (q (q (q (q (q (w 0x192c0fd81fd072a 0x185430c86170bce 0x134c4ff41fb81ee 0x1d520fdc30303f6) (w 0xff42ef458d8b8e 0x189c0f5461787fe 0x185c0fd80030a92 0x47a0f5c1c70606)) (q (w 0xe9a0fdc1e70b8e 0x278c2a4834109e2 0xd661ac83570f26 0x47c11b89df0cf5) (w 0x10e41b183670ee2 0x7ac05680cb084a 0xc0c120810f06b2 0x47e0ec8add142a))) (q (q (w 0x47c3c087bd0b19 0x146c30b890f03f6 0x111c46e83030336 0x225c3db411f88d6) (w 0x47e08f88dd03d7 0xd9c4b683e10a31 0x32c28d87790a92 0x1da43b782c701be)) (q (w 0x1cc038889e83f7 0x17b42f3861901ee 0xf8606589f686b3 0xf841ac882312a9) (w 0x1de41b381df03ce 0x11ac3b681fb0a36 0x1dbc157810f088e 0x25dc41e44f18ed2)))) (q (q (q (w 0x13c423a8775169a 0x47e0cd88dd023e 0x1ef40cdc5c70eb5 0x1dcc3c384758f66) (w 0x3d4345411f823e 0x13c60fa81ef0e32 0x208c2c6c5c70e31 0x8b427780008c4f)) (q (w 0xbb44ff83410512 0x13c437b82b715be 0x185c223810f0e42 0x9c42ed40018606) (w 0x182e30c860b09df 0x192e30b80af01ee 0x192c21b860b1115 0x17142bd460b8c2e))) (q (q (w 0x631380010726 0x41c9c8170dad 0x152439240018606 0x293a2bdc7210e5a) (w 0x145445584990492 0x15ec2a4836906ce 0x1c7437b87210e5a 0x132c15c85bb0c2e)) (q (w 0x176c13885dd09a6 0x43c18182db05ae 0x1094057843885b7 0x54c0ee81e506b2) (w 0x1bdc390872d06ce 0x43c16d86170e3a 0x600084470606 0xb6e46e811f08d6))))) (q (q (q (q (w 0xb6c21cc8970e51 0x17d216dc8dd023e 0x26944d383ad115a 0x71c13888ab06d2) (w 0x2b2c4d989ff0bb6 0x15241b383030c2e 0x1cb41b381530b1a 0x185c16d810f0a36)) (q (w 0x1c7422388dd0606 0x10e4235811f0e42 0x47c38d88dd023e 0x285a08fc11f0e4e) (w 0x25c27c415381be 0x22f216dc199068a 0x7ac46e8303023e 0x32c16241eb91ba))) (q (q (w 0xa2445980f686d3 0x3de19f8a1d0516 0xd1427c82670f81 0x189e2698b3c8af7) (w 0x13c42de8a310869 0x156407b882305ae 0xe4c37b8723021e 0x13c600084470606)) (q (w 0x10dc21a836f01c1 0xb5a070c5bd0572 0x1cb215cc2d50c16 0xae415d80e109e2) (w 0x205c38e810f0c4e 0x111c18186f70f2e 0x131c22e872e89e3 0x1c7418185dd16c6)))) (q (q (q (w 0x182e28385be88bb 0x4278849908b9 0x618186f70f2e 0xc0c16d86270571) (w 0x3840c8857a8573 0x1cb415c82bb0bb6 0x1c7418186270a36 0x1772070c2410e46)) (q (w 0x1ca400080e116de 0x47c08781eb112e 0x1dd2000c8dd0606 0x21a43b640e19272) (w 0x71c0fe81fb0ef6 0xda41ac41eb855e 0x1dbc28d877902a6 0x7ac37e82af0ed2))) (q (q (w 0x43c3ba80e10dfa 0x223439d80e510ba 0x7ae2a4896c81c3 0x3820fdc5431205) (w 0x446e811f12ee 0x94a000c0010e36 0x67c1a28083050e 0x11409180e182fe)) (q (w 0x1402581f100d2 0xb120cfc2370d1e 0x67c38480f7015e 0x205c07286e901ea) (w 0xabc3de875b142a 0x1ecc3c3810f0e4e 0x1dcc44b87cb0606 0x646e811f0002)))))) (q (q (q (q (q (w 0x1b0207bc1f101f5 0x1d9207ac0f5046e 0x47e3cd87c30f7a 0x1e6c3e1825b0e25) (w 0x3dc07a419f8606 0x3de379819f023e 0x3da129c8970fb9 0x12c03481f1023a)) (q (w 0x94c08f80f5000a 0x1d2c39886f3033e 0xc0c1a040f78efa 0x25044ad871a823b) (w 0x1cc207bc0f70e96 0x38407d419f833e 0x12c03481f1008a 0x285435780f501ca))) (q (q (w 0x1cc41818b61023e 0x1d2c129874b033e 0x4013877d01ee 0x1cfa000c0010fa6) (w 0x29c42004045804e 0x1432070c6070be2 0x205c07ac90f015e 0xb145a58add142a)) (q (w 0x43c2328303055e 0x3de0228001085e 0x98c0e3801f1029 0x243c05786df0332) (w 0x2d3c40b8341067e 0xb1456e8a150c2e 0x224c07dc2af0606 0x11607b80450002)))) (q (q (q (w 0x119401384390e2d 0x44498001008a 0x11438b83030726 0x3d450a4045804e) (w 0xabc162879b15ba 0x3ea07ac42f021e 0x1143a580f5028a 0x1143988001004e)) (q (w 0x3d62f9860c808b 0x12ac25e85c312c5 0x1140008465087e 0x3de2a488aa8003) (w 0x114000888d0ee9 0x114013873712ee 0x25a2000c0450efa 0x98c049815b01ba))) (q (q (w 0x2b7419f8341058a 0xc0c3dc810f0e76 0x1d1415787cd0eee 0x439580270002) (w 0x98c0498b18808b 0xcfc1a0890f003e 0x2b7407880f3058a 0xc0c23287d70e76)) (q (w 0x3643cc40fb855e 0x71c13181810126 0xcfc1a082c5015e 0xc0c487873b15ba) (w 0x11208fc6ed055e 0x11407d811f1126 0x401387450eee 0x25a2022c0010e56))))) (q (q (q (q (w 0xd0404982671386 0x402287e481f7 0x24c13184068003 0x11619f834110ba) (w 0x1fe208fc1db0e81 0x7c022419f8002 0x1cec3fb890f01e2 0x1e7c23282c50fbe)) (q (w 0x1f9c44982af0f8e 0x94e2e3876681e3 0x1dfc078825b85ee 0x67c3ea80270e9a) (w 0x205c3f340f18002 0x1dfc07886f504b6 0x1ccc01380010e9a 0x600087f10002))) (q (q (w 0x7c39d80af0089 0x17442e7848a804f 0x287456d8a4e808b 0x1e1c46f86be81e3) (w 0x17720cfc35b06ae 0x271c046425b8996 0x17e430a804300e2 0x1f2446f836f0bce)) (q (w 0xae62de82b3056a 0xe8c27b8b4d1359 0x18543218373074a 0x237c00d85e71256) (w 0xb6e2de82b3056a 0x1ef41a2c5c70d75 0x35c0cf89e506b3 0x1ef40cd80010cae)))) (q (q (q (w 0xda6000819f13ca 0xd6600086c506b1 0x23ac18182b905b5 0x65c488881b1322) (w 0xb6e24c83590573 0xd660478019148d 0x67c1b482db08e9 0x261435442db8002)) (q (w 0x416d86cb0f9a 0xae424c865685b7 0x1f9436880d70f36 0xb6c3e982db0002) (w 0x264456188ca8573 0x1dac32f85be85b7 0xe4e046811886d3 0x201a203c36f0ed5))) (q (q (w 0x17f432e443983be 0x199c1d2840f0086 0x10ec27c811b0122 0x1af44c28936881f) (w 0xae422ec0010ee6 0x11d62c889628573 0x2be2137c26f0a61 0x122e2fa899d0cba)) (q (w 0x13c615c80010d6d 0x130c286c5850ba5 0xd0417e858c8a37 0x1cac278857b832e) (w 0x6c20744f18572 0x183624d884b0236 0x2dfa325c5c71455 0x9fc0e946579512))))))) (q (q (q (q (q (q (w 0x9fe4c183f512f2 0x13c615c84f10e61 0x13c232ec5830b6d 0x13c62ea833b085e) (w 0x30232fc02d070d 0x176a0aac13d02aa 0x181a33dcacb1376 0x99c3ff47058326)) (q (w 0xe3c2eb85348e4b 0x28d229ac89d0a8e 0x151c1c7873f8bae 0x10843834741913a) (w 0x1d9e2ad88488e9b 0x25c3b8c08f0755 0x1e66234809e8f2f 0x16fc49f84d91691))) (q (q (w 0xf3621082cd079a 0x1ede2ab857f0a3d 0xacc30c862d0401 0x16fc1e689a113d6) (w 0x141c1c78421059a 0x1866028812a879b 0x22ec41581030251 0x11cc111822704ee)) (q (w 0x1d9a13bc55b00ae 0x154041462d873a 0x30202ac55b1176 0x87a083c1070276) (w 0x156c45d80550416 0x79401e80248277 0x56c013402580ba 0x1762e7800e807b)))) (q (q (q (w 0x14523e0c0230ed5 0x80a3e4c35706ba 0x27823ebc2ed0396 0x57c4b448078306) (w 0x2a3c035805c901f 0x174c25b86c6902b 0x1714373483d8b0e 0x2457748498b86)) (q (w 0x60c382488b801e 0x1d043e285348e0b 0x203401e890e8a6b 0xb5a01eca150682) (w 0x1f0416247419406 0xad416247c58802 0x87244ac0cb1127 0xfc41f6489780a2))) (q (q (w 0x227e2bf8a8a87db 0x1b92456c511129d 0x6dc4b944b38966 0x220600688808dcb) (w 0xf0a3cec0050f39 0xd740a643c394f6 0x195e53d8656829b 0x1f12012c36b0049)) (q (w 0x279424547c586ae 0xfa41f585d28917 0x96066802487d3 0x203a066c1e1023d) (w 0x47e1a0833f0126 0x17721f5c46912b1 0x1f5c565416382c6 0x125c09c47d7856e))))) (q (q (q (q (w 0x162c02d814b02a2 0x3440c482db0c36 0x1a1202dc307112a 0x15943eb84eb0c62) (w 0x2b2c17685db04e2 0x15c1d94139856e 0x12fc256805c85b7 0x1b1a0aac15500bb)) (q (w 0x161c56a43b38b0a 0x1f5e2eb852e8c37 0x15c46c8a7d0c59 0x9dc1ce462d88e6) (w 0x11cc02b876710da 0x1d9e017835e84ef 0x20c028892f0251 0xcbc19688bb1056))) (q (q (w 0x20ae0d38a86901f 0x21b62ad88bb03a1 0x208a459c3ed0889 0x160428f47838f06) (w 0x181432c841091bb 0x23ae1f6844291bf 0x1c7a47ac5810a49 0x170c25949038b0a)) (q (w 0x7fc0fe890c925f 0x1eb249bc2d505ae 0x24e62a1854914fa 0x29f43ee83cd0fd9) (w 0x24e43d7873111b2 0x22721e6c6d105ea 0x1f44283838f0fae 0x24e446c8a7d0f96)))) (q (q (q (w 0xbd41e686c90f4a 0xf363f583030e96 0xc0c3a582f50c59 0x1b221e6c3cd0da2) (w 0x175419d800109e2 0x1ad21e6c3cd0faf 0xb2c0f1855b10e2 0x1e4453b86c3082e)) (q (w 0xf3417e83449283 0x25ce2e383cc929f 0x78c2a4836714d9 0x267c44286fb0eaa) (w 0x1c6408986db0976 0x1f5c4a789730ec2 0x1be24a7c3cd05fa 0xb2c0f1855b10e2))) (q (q (w 0x37453b873d082e 0xd1c1c7879692e7 0x29f43e5818d0fa2 0x24e43d288d901c2) (w 0x18b43c387b30d92 0x1f3c18283070fae 0xc0c3a186c90e4e 0x2b523cbc94f05ea)) (q (w 0x1ba42e88abd1206 0x253c3ad879715d6 0x1f5c27682fd079a 0x2c00286a4879b) (w 0x18b42ad880e8f2f 0x29dc3d786af08e6 0x44a407c73101ba 0x1fac407873111b6)))))) (q (q (q (q (q (w 0x672407c6d10fae 0x176a311c28d0c46 0x13b430b833f01f6 0x3ee40783cd0fae) (w 0x203e4858249155d 0xd0246dc9410fad 0x1ad4481cb7d1386 0x236c35984bb133e)) (q (w 0x13b436286cd0d6e 0x236e07d83cd0fae 0x18dc0ce80730519 0x79c0f1892b0c3e) (w 0xd04536809303be 0x21642d84073867e 0x165441385b2833b 0x140c25384c70bbe))) (q (q (w 0xd04143817f1106 0x177e20b8473067e 0xd9c472814911dd 0x237c06d86668293) (w 0x183c2fd83a7165a 0x1524407828916a6 0x187e0c0818d06ce 0x5fc0a483eb0e51)) (q (w 0xbc0fb46378682 0x21c44158a0f10da 0x105c2ad805704ee 0x1a4c31b872108e6) (w 0x9de30b890283ef 0x1b5c25d899f0dee 0xb2a0fbc4ed03ee 0x186c381463781ba)))) (q (q (q (w 0x99c3d146678dc6 0x6340c085df0bb6 0x225453b81e703c6 0x37431b833f0682) (w 0x78c37f80728f47 0x1b7c039480f94da 0xf84276880f0c36 0x1772039c54906ce)) (q (w 0x185c2768289023e 0x177c333480f867e 0x7dc3d18073101e 0x236c07d83cd0fae) (w 0x2d4c56187fe83ef 0x6340c085db04ce 0x18dc162833f0682 0x1eec3c9872d01ba))) (q (q (w 0x18de0fb85df879a 0x56c45483eb0fb1 0x1c3c5be834102be 0x1bbc0d784bb133e) (w 0x236c0fb87bb0c6e 0xf343eb84ed01f6 0xcfc121824481f7 0x4e417685070a86)) (q (w 0x20f435d86b5056e 0x57e3eb86d10b8e 0x1ae20fbc3b30ba5 0x25cc38b415f82be) (w 0x1cc38b42458e96 0x1b643a588850e7a 0x3ec0af87d7048a 0xf43984073879a))))) (q (q (q (q (w 0xece3cd8617048b 0x6340c087f50ffd 0x185c0c6c33f0682 0x270c133862287d7) (w 0xeca311c0930bb6 0x187a1d9c073079a 0x233a0a4c3410292 0xa1c0bf8883094e)) (q (w 0x52230fc33f0682 0x1c820a4c33f0c2e 0x11cc30f463792b6 0x52431b855b082e) (w 0x3ec0af87d709da 0xfac1d98073079a 0x203c3eb4073879a 0xd0207dc073079a))) (q (q (w 0x13b407d833f0c46 0x1ce03983cd0fae 0x3ee36b861b0ded 0x1c3a0a4c0730bbd) (w 0x1fac25d899f04ee 0x13b403981490dde 0x2d4a039c3cd0fae 0xcfc1a084010512)) (q (w 0x1e1c3d9872703c6 0x1ecc0c641498f9e 0x52603983cd0292 0x240a0afc0730fa5) (w 0x1ecc1e687d709da 0x1c220c6c0730292 0x57c25d818d133e 0x1cc0a486e90fae)))) (q (w 0x5261bb88f480e7 0x57e06f81e10595 0x1adc2e388110d75 0x1b44039887303b2) (w 0x1ebc29a87ec831b 0x23643168a7d0fba 0x1f5c18182f50e96 0x277831a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139653010686105),(1,1823994135250616324),(4,128657491853445),(7,128657491853459),(8,128657491853475),(9,1008895386771816544),(11,29139474128901),(18,3726571090403085459461),(19,1582191376817348175994155404869653),(20,1026939476592099465),(30,38386272762113288682528821),(34,125908847075515),(38,8560248627436069265541),(41,1026939476592099493),(42,905319193620234374),(44,900803498022609028),(45,172877567025483330987928986518455973027865),(46,995412628187881619),(57,1026937271796375576),(58,1824000733125787664),(65,95668115996806),(68,824255500577439880),(70,53332622319625),(79,118761685704857),(82,105015240040582),(83,837769594772398143),(95,382836206641291283),(102,16118471640268921975052724639839272978),(106,1724197954905493782593444966998032),(112,250087464424338234599222255632),(113,207993875130472238561800372228),(120,2150175605558407404426254113759277),(122,222855202075917003447540531204),(123,499958389288804420),(125,1139534404272881692),(131,100615985537171),(133,7932969247040181764230),(134,819742003801809042),(137,837725059920863261),(139,247711724743057416),(142,69823350890528),(143,237713202408993703785947955224),(154,222849155601905811259270512644),(156,572013231930302519),(157,905324141422559366),(164,1044961021390299300),(166,30529029805962833669799940),(169,454910295165779973),(170,67707705076188577382203539),(175,46732801318917),(177,69823149367323),(187,8707908163812768448712),(198,954846692409614360),(199,436900845800628241),(205,139102448681018),(206,71335183439204038474481702),(207,116558433640501),(213,17046683733),(224,21103644626024374687107802692175020078),(232,127555161317512),(233,71335257271255916770336908),(234,128655344099495),(245,454914145604149284),(251,139102986108952),(253,60480052568134),(265,1035927981531652258),(277,12961311744027297408778765592864882692),(280,262463237301822896466661883908),(281,737829794609565677363315097612),(283,102815948365981),(287,118757524684935),(290,76167012460033419413798967),(296,102816619552918),(297,139654956302394),(301,69825498669118),(303,25390246441303525124358148),(311,4058752127208773902383),(315,9298113846093967515672),(316,106113610735753),(317,126456052408487),(319,71335257428897847452237997),(320,139099764113452),(329,869292046472691846),(330,8560190076241860485272),(333,120896197928672615643627538),(336,463926292795432998),(338,97318390186118),(348,9371954912322101698613),(365,1026939476591714441),(371,572010485097168925),(372,14765695045),(388,14610172621787475927056),(389,572010484828954679),(395,193137991266184148706750873616),(396,311984466277949306299178270736),(398,869299743993495686),(399,32946327961800136819097604),(412,1144019321196298385),(418,139098421936152),(426,89070240825411),(428,12961311729173225973867794364218155017),(431,887298196832829572),(432,109412279795844),(436,8052359276101417252489429602418692),(440,11953868503918762827780),(441,11953940561512800755716),(450,1026937276964864197),(451,954875284611965060),(452,1026932878649892996),(453,1026937276964839556),(456,179226167279687),(457,3579091706258489786385),(458,179227241136199),(460,14362935495),(461,15436677319),(462,15436792007),(471,1071983719471456422),(480,15053020595190753755202),(481,102816619479184),(482,923326993851793540),(485,100616455266451),(487,986377388634980484),(488,1058434982672908420),(489,128657491853447),(492,12886433856),(494,269896318663066731269622743044),(496,46733808017427),(497,663550369827195340507324743684),(500,16980254925),(502,125357748953229),(507,1139523418619879577),(512,1787965339506868253),(513,869299193499590809),(514,1144037465621479582),(515,119989614221898740826284083),(519,29319845709387882234544132),(520,1513262256791060496),(524,16980475997),(527,1008921229187940496),(534,14942268070955837972498),(536,3837377677628765667349),(540,144296506903552030783294527351347000524804),(549,31435871780660140518457367),(555,8191327264457341788313),(558,9371954912322101182517),(563,1148541614803312841),(570,76473302901278406086074432),(576,53332018634781),(579,995415928669397190),(581,21103644608691702278857179956028620816),(592,237713202667162534831567568912),(601,1139539363417989216),(610,125908578640005),(612,55529028624429),(618,207993875831552098353417461764),(621,6510207008),(622,12913288357932669026334),(623,12913288357382577635358),(629,1648378493627318318),(631,69823149498407),(632,123153825833025),(646,16980345037),(653,16980222109),(668,17114652838),(669,140203236311206),(678,1040457420286083208),(688,140200283398294),(689,61030076661810),(700,15906586797),(701,9334624511780385619993),(709,14610393306415957008400),(710,16979017780),(711,8560320691627646886052),(716,69826169520175),(718,1648386740300103726),(719,15369347208),(726,1144045712696983726),(753,30225580658762185879732228),(754,14352044320389790793794),(755,1769950939722170372),(756,3984965149813551734804),(757,1787965338231652356),(758,1805979736741134340),(759,14794766178158820032578),(760,1783468336479453200),(761,1842008533760098308),(762,1842015131635269648),(765,3252489),(766,3350793),(767,193141617416327579002919297028),(768,3219725),(770,1751943139087859728),(771,1765453937969971216),(772,14757800630218742456338),(773,56631627497522),(774,3579051173862111911956),(775,3763523139640452431888),(776,797232802361991302),(777,139103590645973),(779,8523472958),(780,118757994471569),(781,139103321825437),(784,468429891147571245),(787,572010485164548127),(789,3252519),(792,3350823),(793,3219755),(794,274842637694676699215653126148),(797,118210252169363),(799,8449581680390435315910),(800,89070240825423),(802,3252549),(804,3252551),(805,139102985338924),(807,106114751643782),(808,14499618272979467206722),(809,14610298737421724516418),(810,12752183459),(811,100616455356552),(814,1044961021591421101),(815,954875284611965069),(816,3187039),(817,3187055),(818,3219805),(820,900808995714924616),(823,774708206148550700),(826,12214362171),(827,1144003375592931454),(829,8560329651538304131127),(832,729668911339962396),(835,1035916984536039526),(836,963859390498111574),(837,89070240825396),(839,954852191243370580),(843,1671355),(846,15089873544343584096289),(847,864780198695960640),(849,1053962173263822902),(850,729666712316706840),(852,139103254085690),(864,138549337931908),(867,139101912367128),(880,1139531664889217068),(882,106113140965521),(883,1053962173263609884),(896,8117526748223073468548),(898,14462598670296438546457),(899,463922444504809545),(911,1053962173800874068),(914,4095528492075443273744),(925,34088551882774),(927,314468205850253739165141688342),(928,14499438113599665651716),(934,463922444504834121),(937,574473094970082794893888233608),(939,7859218299540953260168),(940,15089733919009159716885),(947,887299847174111366),(949,1787965339506991108),(952,3837283095438648811537),(961,7969961783585560551479),(962,842273746370896019),(964,102816619536547),(966,968391031162069145),(968,954846687443263509),(970,127554490237073),(971,89070643503128),(972,123709488029849),(974,783712657094131845),(976,1053962173263740972),(986,138554170360012),(987,16980418756),(990,38386973792431835131109429),(992,14647025579187113451557),(994,1787966988774252564),(996,59380608049219),(1003,1008922873286893592),(1017,1031445275444158665),(1018,69823149514799),(1019,436896996973273119),(1020,16979574869),(1021,127005875372168),(1022,837765198806908986),(1023,2877912777172151681040),(1024,130857723289773),(1025,130857454805137),(1026,262470492037476332791580999684),(1027,14610172622886114959385),(1028,30240126828564),(1029,2072702),(1030,3691421716),(1032,3959857188),(1033,9408740302525538148403),(1034,8117549279966917795987),(1035,53330676531229),(1036,129757741351057),(1037,53330676531225),(1038,3959857172),(1039,127554490146961),(1040,106115624181920),(1041,69822948237334),(1042,55528894382125),(1043,139104127500332),(1044,128106527227976),(1046,572010485164728352),(1047,130857387729062),(1048,436900847075991581),(1049,69823350890544),(1050,139103322153113),(1051,262470492037476332792386404368),(1052,69825297080375),(1053,130857454665921),(1055,130857723297985),(1056,8302007716801951219848),(1057,837758600931737658),(1058,954858789118541908),(1059,56631627382820),(1060,139101912399900),(1061,436895897662758932),(1062,11878793260),(1063,34088820318234),(1064,9335119974269716103252),(1065,129756332368048),(1066,1044941228704391304),(1067,100616119697552),(1069,104465886896278),(1070,34088551882790),(1071,50583239565331),(1072,2072773),(1073,574469467638996418572978274436),(1074,12282257558),(1075,8412580045369423429668),(1076,1040450275608436886),(1077,15636955188),(1079,140200014766230),(1080,139103791874221),(1081,16980418724),(1082,1044961019913592968),(1083,69825498431519),(1084,127555094233224),(1085,855784544783171718),(1086,106115422937238),(1087,1148524020670529670),(1088,779214005940240520),(1091,436899746758762521),(1092,8523427196330784784530),(1093,1053962173263970376),(1094,69825498636350),(1095,1532030),(1096,8302007697010741919880),(1097,3556933651),(1098,5704687635),(1099,792724804889419921),(1100,1040453574143320214),(1101,1044940128723001480),(1102,6752080344761529720905),(1103,15906676954),(1104,59380540940324),(1105,106115422937264),(1106,46733808017428),(1107,468414498119122961),(1108,51682885672982),(1109,499958389490360388),(1110,15906676780),(1111,32439150084116),(1112,13490241681),(1113,8412706208291128672397),(1114,486445941273698340),(1115,140203303690423),(1116,129208187396292),(1117,11879563398),(1118,7969961783585560518709),(1119,1013430327178879174),(1120,1139541563380924624),(1121,9408879932815281692806),(1122,127558718496901),(1123,32039744327098153717481476),(1124,106115624018065),(1125,46732801245209),(1126,118209782268057),(1128,14647012061240868757508),(1129,129757943038145),(1130,10805059632),(1131,382835108740366361),(1132,118210252169369),(1134,127558718431428),(1135,29017208394613596604317712),(1136,129757876101284),(1137,454914145604149268),(1139,3837377677627759034388),(1140,3726679198787327926301),(1141,1026941675615355021),(1142,486445941273698372),(1143,50583374045252),(1144,35738288889881),(1145,118209782268051),(1147,53330676416541),(1148,292766415063498790),(1149,35738087776294),(1150,842269349196890252),(1151,972895729294188680),(1152,55529297059885),(1154,391847256133091353),(1155,50583239565341),(1156,414377898519330836),(1157,486445391383535689),(1158,1582191373794443236556237485244420),(1159,3691421732),(1160,382835107532316680),(1161,6752080344761731047497),(1162,35738087776288),(1163,3837359656632313847816),(1164,120960709206217),(1165,32439150026777),(1166,1139528917520556189),(1167,30240126844950),(1168,995381289220677764),(1169,12953567405),(1170,140203303690438),(1171,83018967040070),(1172,1044945626281066649),(1173,1751936541212688388),(1174,53332421566534),(1175,139103053717600),(1176,1044945626281066641),(1177,32439284260889),(1178,127006143783075),(1179,2089281327771814240621441486815236),(1181,12953567392),(1182,129757741752521),(1183,47834460635158),(1185,129208187396260),(1186,15772459172),(1187,46732801359901),(1188,463918596079820822),(1189,12953321617),(1190,1148522920622030982),(1192,869299743725060230),(1193,12214255644),(1194,139101106339898),(1195,12752183471),(1196,972895729294246041),(1197,46732935602205),(1198,106114683756577),(1199,1044931882184147077),(1200,792728653180010605),(1201,1053962173263904832),(1202,71334039741073667773972522),(1203,127558718357677),(1204,237708063293524588113074257936),(1205,1044961019443609733),(1206,3837377681477190885412),(1207,314468810017979606455774724112),(1208,7969714099899706302514),(1210,1044961020786090148),(1213,118760745992345),(1214,33551454981403058934890512),(1215,8191327264457341984921),(1216,1135017064173068359),(1218,46733204037657),(1219,423386199433338905),(1220,1071984270166909129),(1221,9408852908468806017184),(1223,1148524020133920928),(1224,46732801359897),(1225,128657491853364),(1226,16980344884),(1228,1139541013557887076),(1231,16980345005),(1232,463926291855884326),(1233,3763460089245669244944),(1234,314468810091802614296880889902),(1235,123314344747336099095494722),(1237,572010484829003835),(1239,869295345007591558),(1240,571992890763616281),(1241,69825498406943),(1242,53332421550100),(1243,106115154313350),(1244,69825297129531),(1246,283744370790965268),(1247,1040463),(1248,235228555994759614008261795844),(1249,8523096095),(1250,212945636025510547506212257796),(1252,125907571703941),(1253,427877700808679444),(1254,35738087579673),(1255,5704802324),(1256,1328598176239861764),(1257,14462819353826146312208),(1258,53330676416537),(1259,16980213812),(1260,129208120172745),(1261,16980484196),(1262,139101912694848),(1265,6174711875),(1267,69826370822199),(1268,1071983718397567139),(1270,3837386685926659637270),(1271,486447590608248900),(1272,53881774424083),(1273,53881774497811),(1276,3984965149814021595204),(1277,12953428128),(1278,69826371133527),(1280,1148541614534877382),(1281,1769950941131726852),(1282,1764762774112797123438590556241924),(1283,980480551153514194351503556624),(1285,15504023725),(1286,14497259725),(1289,38387305919409498479984711),(1291,454892702778163205),(1293,53330676531231),(1294,53330676473887),(1295,119988322805685196995837956),(1296,16980443365),(1297,436865108451442708),(1298,139102516625466),(1299,106115154288774),(1300,572010485164728400),(1302,4058752127208774099017),(1303,46732935602201),(1305,139102919524565),(1306,4058752127208035762198),(1307,51682885673030),(1310,1031438677367636101),(1312,2576128490155799620174094575067152),(1313,65289410742128095838478472),(1314,486445941139087396),(1315,1582191373189980326751671811178500),(1316,262472608284899501994368417808),(1317,783714856385847430),(1318,436884901942714397),(1320,19949268479188367631859716),(1323,29140413898787),(1324,8560226109437932765329),(1325,130855843995824),(1326,106114684526745),(1327,262473817026211141840735059986),(1328,106115422937254),(1329,129208187412646),(1330,14610258206123582955552),(1331,468430992672432175),(1332,91882088771732427979923472),(1333,119989614136321549866778628),(1334,468429891147571236),(1335,3557007379),(1337,127554959843461),(1338,1044945626281050265),(1339,454910296507981844),(1340,17114259631),(1341,1499271),(1342,15503704247),(1344,100616119697473),(1345,118757927362696),(1346,14497259707),(1348,12282282143),(1350,3837359656632179630088),(1353,436899746289295377),(1354,999917328065290387),(1355,4058770143806306607149),(1356,139104060285085),(1357,12550856879),(1358,8634089658472852021461),(1359,995351048690933780),(1360,127008962560183),(1361,1044945627421900945),(1362,486445391383437348),(1363,1144042962843959422),(1364,3837377684774920298501),(1365,140200685863046),(1366,3579060193705750372372),(1367,463926292661215268),(1368,119687235161515096971542558),(1369,212949262803023434589264822288),(1370,1581216),(1371,436884899660742664),(1372,1652863947285708816),(1373,8523595823),(1375,55528894341140),(1376,486444290798067732),(1378,130857454641328),(1379,69823350923296),(1380,9335106465120168362038),(1381,69822948237350),(1382,1148541615004516551),(1383,391847256133115929),(1384,1724168240718031729039991730528277),(1385,17114497108),(1387,128657693253660),(1388,90716957892709),(1391,35738087776304),(1392,1135035763789561884),(1393,106115422937111),(1394,127557375934609),(1395,12961311753933235796061965935391670276),(1396,283744370790965256),(1397,9335047913369357680668),(1398,14497276039),(1401,1053968771273293926),(1402,8634058123378244501636),(1403,1053968221517553861),(1405,1053965472738410592),(1406,1053962173935091798),(1407,8634121187518332969124),(1408,855784545118765200),(1412,15503646870),(1413,972865490711093381),(1414,140200014717072),(1415,1044962120432017571),(1416,1071986469257224337),(1417,1040432129840840838),(1418,1053967671761666148),(1419,842273746572271766),(1421,7969961809430661243014),(1422,1053962173263577112),(1423,1139528917520195737),(1425,1040423333747884166),(1426,869290396399902854),(1427,76776124606954776946786454),(1428,76473192162267170082062360),(1429,69218973071709751813021830),(1430,79792941346134117385961476),(1432,1035946126090887321),(1434,842273746169569427),(1435,86321931665553),(1437,15503769783),(1439,6862918458832794853396),(1441,572010483352559645),(1447,69825498456095),(1448,47833453600787),(1449,14610172622886114959389),(1452,1026922973514604573),(1458,1139541013557887028),(1460,35737148063761),(1462,117656267792451),(1464,105011884073047),(1466,689133215487107134),(1468,3837386685926861209608),(1470,237708063994631475549702422552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475727,get4 s2475727 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475727 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56c45487990fb9 0x1f0c2768969023e 0x1f1445243b38682 0x2d4c39883cd81ba) (w 0xd0414582890766 0x9dc0c687d7067e 0x9143a5418d8f86 0x1e6c3e18277031a)) (q (w 0x176c4e18724831b 0x1f0c19f83410126 0x28820c6c277031a 0x21843db42458aaa) (w 0x6341d9c07304ef 0xfae1f8865e831b 0x75a29ac9cb0e49 0x14d42ee4205840a))) (q (q (w 0x12842ee45358bb6 0x18e41e687228943 0xc14047828d0ffe 0xd041a3811b060e) (w 0x16a146c18901a2 0x273c0c48341137e 0x201c5b4405b81a2 0x8b417643cd8b16)) (q (w 0x16c38c422d857a 0x16e2e389b1051a 0x7640f188730ec1 0x1c6430d88cb0df6) (w 0x8b406a428d8db6 0x3ec04982670942 0xcfc1a085db0e3a 0xbf44c289cd0c2e)))) (q (q (q (w 0x13b42e3805b051a 0x53428c405b89e2 0x3ee3e088ca81ab 0x201c1a3808f1221) (w 0xacc01180fb148e 0x35c4658991114a 0x16c3e187310f36 0xa36183830501f7)) (q (w 0x3ec06b82890a69 0xd0404981830e62 0x16c3e1828d067e 0x93400e806080b7) (w 0x5744de401d849e 0x3ee2e6876480c3 0x12e43f2428d8b82 0x108c21b44a18de6))) (q (q (w 0x1cc402d87f8886f 0x13c617b874a8973 0x1d2a29ac80d0e95 0x207414645df945e) (w 0x16c0d584b901ae 0x6ae19882e080b7 0x29da25cc16709b9 0x15dc4cc461f81ae)) (q (w 0xabc15887348c47 0x11c0f880308c5b 0x124c21980d4808f 0x54c20740d58932) (w 0x18de0f38a6a8867 0x2a9232fc4611401 0x71c2f1466783c6 0x1c8e072873a8db3))))) (q (q (q (q (w 0x14ea392c1ef043d 0x2bdc46e453b841e 0x1e8e067880c8f33 0x156c0f9837912e9) (w 0x1f16230898a8f83 0x1f4a3ebc5810b6d 0x2c8c29c480f80b6 0x13f40b7839b083a)) (q (w 0x172454e87c508ce 0x139422c8aed0cbe 0xa2419f446788c2 0x197e0c98b688a73) (w 0x1f161ff8ab90b39 0x14ca0aec15d15d1 0x2415c38f0a8e 0x89a41ec1b9164a))) (q (q (w 0xd411f48598aae 0x37c06a896c847f 0xd9c2a488e70196 0x3562a888b68197) (w 0x220232ec5570cb9 0x1cfc2294861840e 0xbb413685da8e7f 0x170415c430f861e)) (q (w 0x22c44a6486d9016 0x12ac594488185c2 0xc440b182ee9107 0x22162e386d08623) (w 0x1afc36287bd0d76 0x114a454c6b70d96 0x35c40448b1899e 0x11d62be8474916f)))) (q (q (q (w 0x4622bec0cf1559 0x1e0a467c03f032a 0x18bc1014783861a 0x237600f8a4691b7) (w 0x24007835f0879 0x1bea21ec3d30022 0x2bd2472c6d51236 0xb0a1bac37b06ea)) (q (w 0x71c31a48f58c5a 0x2b2c17685db015e 0xc3c00f830d1046 0x7240588230815f) (w 0xbb417785db0aca 0x8aa118c30f003e 0xbbc176812f0262 0xd2c0db831c825f))) (q (q (w 0x3fc22d422b86a6 0x240e15885be81ff 0xfc601683f10715 0x115445f84e90001) (w 0x15c23288fe89d3 0x15c2a98222917f 0x224e06188928aa7 0x1fb201ec3030079)) (q (w 0x23fe17e87630b8e 0xacc16583590235 0xb141a38307060a 0xd660c480cf11e2) (w 0x24462ba85810011 0x2c3249cc06902b1 0x2c324a0c0fd166e 0x1a1a44bc207112e)))))) (q (q (q (q (q (w 0x6343e846878f3a 0x221e24d8886929f 0x16624b4c2a90695 0x18142f284df0626) (w 0xf5c1b986430cc2 0xe9404880eb0036 0x212c4da84f5110e 0x126c068811b022a)) (q (w 0x17142e18af28123 0x4e6186813886e7 0x1d8a1ebc169089d 0x202c3f645998b8e) (w 0x23c00c8ae68c0b 0x46c1a0834702ca 0xacc1658197022a 0x78c3f44165858a))) (q (q (w 0x23fc40d46438e22 0x18142ea80010d9e 0x1d22330c33b09da 0x27f418687db0f1a) (w 0x33c3e886cf0bb6 0xac430282c501ba 0x171c2d887630b2a 0xe6c39787ed0afe)) (q (w 0x19843bd82a9073e 0x20743b146058aae 0x1cbc06787ed0b8e 0x764161872e9097) (w 0x212c3678057044e 0x1554330877b0552 0xd42443c6050f5a 0x215418d88ff964a)))) (q (q (q (w 0xabc15887490ec6 0x212c3678057110e 0x1eb42aa872f0d5a 0x19843bd82a90c0a) (w 0xac417846058fd2 0x212e232843e85e3 0x1fb42bf8a9906e5 0x15fe3f486050de2)) (q (w 0x25aa302c2070e49 0x254420147258096 0x1dec15486ad00a2 0xaa420147e98cc2) (w 0x1b92443c6610ef6 0x894443895105ba 0x1dec15486ad0fd2 0x219434346e58cc2))) (q (q (w 0x1f6c2638105152a 0xbd4191888d0bba 0x1b942ad839b0806 0xaa40d6898f0fde) (w 0x932343c6610ef6 0xa3c0f1855f045e 0x1a1431e871109d6 0x27f42fa80751246)) (q (w 0x1efc15889b3061e 0x1cbc2bf86610ef6 0xa3e4518762849b 0x1f6c267818f049a) (w 0x1cbc47487d11662 0x1bc4330877b0552 0x63e2bf87ad0d0e 0x23fa126c8c91619))))) (q (q (q (q (w 0xaa402b855b10aa 0x63c35686610ef6 0x19843bd824d0fde 0xc444be85da831f) (w 0xbd43df82ed061e 0xac43568951010a 0x1fbc18d87630e5e 0x19843bd818f064e)) (q (w 0x9363568a26831f 0xaa4397891b051d 0x63c36786610ef6 0x19843bd824d0de2) (w 0x13044cf8710831f 0x35c37887d1104a 0x1cbc2bf82c5019e 0x21fc09c87ee849b))) (q (q (w 0xd2c1a98763036e 0x93436786ad0456 0xabc330877b0552 0x1fb40c787490e5e) (w 0x936156831c831f 0x37c45280230595 0xab61fb8372851f 0x190a1b9c2fd0461)) (q (w 0x1bc40ec861b10e6 0x63c3f1891b1022 0x1fb42cc872f0d9e 0x217c0f3843887ef) (w 0x10de484843b086e 0x63c3f18835129d 0x1fba21cc3f7021e 0x10e63f684390b82)))) (q (q (q (w 0x936115824d0699 0xb1406e82ad0de1 0x1fb412687630562 0x1dec0dd872f0d5a) (w 0x1f8c23787d10872 0x492126c3f7031e 0x6ec126812b04f2 0x1dec0c787e307ee)) (q (w 0x16c0c6418f8872 0x1a52126c68f031b 0x34c50b427994f6 0xfde2e086ae855b) (w 0x173c358830b1085 0x34002800b0b92 0x28341e9443984f2 0x261c3fe88450ba2))) (q (q (w 0x1f403b84cf0616 0x1a9c21c827900fe 0xc2e01c803508b6 0x1e5c185880b0d5d) (w 0x140058013047e 0x14b416c423f801a 0x113c1d785bd031e 0x27f426788b10b2a)) (q (w 0x3bc01b83f70d62 0x6541c9430b84f2 0xebe1fb86768727 0x8fc223830b08ed) (w 0x1400580130f2e 0xaa410e4013801a 0xd42e08b26847f 0x4c353807d0072))))))) (q (q (q (q (q (q (w 0x173433b40138d5e 0x4c2e080008073 0xcc11f40138d5e 0xb0c0ec8013006e) (w 0x4e13c8693055e 0x5fc0dd89150d3d 0x246c346846f0246 0x3400280350016)) (q (w 0x9e434980130066 0xcc01a8890806f 0x1a0425a843e8247 0x344218037047f) (w 0xde00980050016 0x1a9c0778823075d 0x4c23784610f2e 0x14005800d04f2))) (q (q (w 0x140058843006e 0x4843464037801a 0xcc01a830b945e 0xdc34782790d26) (w 0x6d4006800b000a 0x56c1a043af8026 0x2074013873b02b7 0x1a6c35082f71022)) (q (w 0x2c42182790d26 0x1a021e9c00d000a 0xf4c34c83af12b6 0x1400580370d1e) (w 0xde13c8693001a 0x2114346846f1081 0xcc01a80dd019e 0x1de03f807d00ee)))) (q (q (q (w 0x8fa03ec46f0245 0x34002800b00ee 0xbd40da882080ff 0x1fc23086a7159e) (w 0x1dc340807d0f2e 0xb14002800b0d32 0x1a4c0068013055e 0x114355407d84f2)) (q (w 0x12d403e8691104a 0xabc16280770d02 0x34009869304f2 0xdc34c80050016) (w 0x1f4185868e80fb 0xb1403b8681036a 0x3400280350016 0x1a4c15780130066))) (q (q (w 0xe2009c69904f2 0x34002800b007a 0x9e4349869b0d42 0xd2a002c013006e) (w 0x152c0c7400b85ea 0x4e3fd818e801b 0x16b2019c5270735 0x149c1ce40358a4e)) (q (w 0xe62d3818e806f 0x63a01ec537031d 0x14fc0c740778a7a 0x1fe293821280fb) (w 0x63a091c52704f5 0x15440c742138a9e 0x83e107818e847f 0x63a13cc5a1031d))))) (q (q (q (q (w 0xe5c0c7427b8b52 0x846108818e8617 0x63a104c209031d 0x21a40c7420d841a) (w 0xe6e492818e872f 0x63a1cec9e9031d 0x298c0c743af91c2 0xfde4ec818e87a7)) (q (w 0x63a21cc989031d 0x24d40c745279416 0x14f644c818e8a6f 0x63a29fc889031d) (w 0x2c3c0c7454b9612 0x1546461818e8a9f 0x63a2bfcb13031d 0x20bc0c745999002))) (q (q (w 0x15362a6818e8b43 0x63a2d3cb3b031d 0x29f40c745a99542 0x186e33d818e8b5b) (w 0x63a29dc53b031d 0x154c0c740d581aa 0x156c20d8a58831f 0x33c56b87008837)) (q (w 0x2cfa2a9c00507a2 0x16c34785530b8e 0x10f22a9c68b0d3e 0x10f6276846f0966) (w 0x154e19d85530d81 0xf3c1e8843d0499 0x1a942ea8001078a 0x936002833b0aa6)))) (q (q (q (w 0x115221ec0cf1445 0x270c27a463d88c6 0xbe429c464389a6 0x76c16289cd11ba) (w 0x14e632f82b10586 0x197e26089db0ba5 0x20a327c0050c9d 0x1418e4083800a)) (q (w 0xa9600282a4863b 0x21fa330c00510f5 0x144a64677800a 0x29600280a48cf7) (w 0xf12343c00512a1 0x141e843c5800a 0x1a36002886287a3 0xd7a1e7c005079d))) (q (q (w 0x14149435f800a 0x1a4600289ae8527 0x22ea349c005136d 0x145134695800a) (w 0x42e002810a8d33 0x2aaa308c0050c21 0x142a8469b800a 0x15fe002857e8aa3)) (q (w 0x2c92350c0051635 0x1438046a7800a 0x1ab60028b2a8d57 0x15209dc0050275) (w 0x141154055800a 0x1abe00287668457 0x292a358c0051101 0x141ba46cf800a)))))) (q (q (q (q (q (w 0x16002883c86eb 0x245a102c23b0409 0x37c0a6423b807e 0x3bc411414d87c2) (w 0x9e0ad802687c3 0x1e740adc1010105 0x63e107818e8dcb 0x2974376895b0f99)) (q (w 0xc8c35346f18552 0xc8e15486930696 0x1b2e36586f10e8a 0xd9c28989650f51) (w 0x10dc21d82290a12 0x267c2c3849104aa 0x21cc3f081e30e1a 0x1e3c3dc880903b2))) (q (q (w 0x5bc1a742298552 0x8a221bc10d02f2 0x246c3af422981ae 0x1d1434c86ed1146) (w 0x1f343f282a90452 0x106448442298d96 0x1f94114886c8a27 0xbec0c083408453)) (q (w 0x1b2e2e387e48303 0x445485390d51 0x1e3c3dc85c10fce 0x2072354c70d0676) (w 0xac440882fd0462 0x1e3c365875f0ddb 0x1aa42e087e70482 0x24bc4cf46a98fca)))) (q (q (q (w 0x22fc019878c8d97 0x80c07389d08de3 0x1f92380cacb1046 0x110a365c2290d96) (w 0x4ba388c5c30966 0x9e42d8412f845a 0x1cbe11f82a90aee 0xaa42db8847047d)) (q (w 0xfbc1f387e103c6 0xd8c2e18afb15ee 0x8a438687770e22 0x8a636586a90fca) (w 0x8a2259c4b3087d 0x8a639587e50b8a 0x3fa1cbc463072d 0xde422044638616))) (q (q (w 0x1b2e139859c8d53 0x14ec2bf80570731 0x1b3e36781208e1b 0x19da115c2a90455) (w 0x1a6e34d834b036e 0x95a30cc1b70c31 0x156c53a41d583aa 0x1cae07e85608e23)) (q (w 0x243c162802705ad 0x5bc1714027855e 0x445486d28e8b 0x34c4688a468e93) (w 0xd1c14584db02ca 0x70c0ac475f832e 0x13040e9807b0102 0x2b1c32541c380d6))))) (q (q (q (q (w 0x13041148749032e 0x171c3a841d38572 0x9941e6875f0573 0x74c5a7881b068e) (w 0x1d240cb84db158e 0x14e412941d38452 0x1e7c114819709b6 0x70a129c74903a6)) (q (w 0x17145538347050e 0x1c542e385870b86 0x40e987d504a6 0x1d2402d8229032e) (w 0x12fc1c0844283a7 0x16c3e982538d2e 0x1f4c0aa82370aa6 0x2b1c3b2871300b6))) (q (q (w 0x1d243f88229032e 0xf320aac1d30002 0xd1c13283818ebe 0x1e6c0aa8b4f1036) (w 0x65c26d81d30fe2 0xd620aac2290e92 0xe020e9c6f30f36 0x206c1328b4f09b6)) (q (w 0x1b6a1c0c197068e 0x74c56383590b8e 0x1d240cb84db02aa 0x23c55941d38452) (w 0x10f406784470236 0xc0c0e986df16da 0x206c1a3889304ca 0x1d240cb84db169e)))) (q (q (q (w 0x5920e9c1550452 0x74c37a879f019e 0x1d240cb84db02aa 0x18443b41558452) (w 0x23455d831683a7 0x74c4e284cf111a 0xb2c40682b30032 0x33c0c582c50236)) (q (w 0x74e449843d1236 0x5543be82b112a9 0xf360aa83d8862f 0x5640ab82910c21) (w 0x277423a806b0386 0x78c37e85c30b8a 0x1b7426086130ef2 0x11743b7876903a6))) (q (q (w 0x1dfc18b82c30efa 0x411481550d7a 0xc3430d4001879a 0xfec1ff852e82ab) (w 0xc5e15489288387 0x1f0a1e6c80b0f85 0x70a1ecc5571442 0x70e1ec87bb0a86)) (q (w 0x70c28382770f75 0xf6602d87b28387 0x1f0a1fdc4710d51 0x257426d41c38386) (w 0x175400082a90c2e 0x2bda000c4ed079a 0x17821e6c7b70b8a 0xffe01c839b159a)))))))) (q (q (q (q (q (q (q (w 0x154423383d90d89 0xf641cc839a87b3 0x200c1ff86770ede 0x8fc4df87c70072) (w 0x4114839f0386 0x1de18580768003 0x4400780090c81 0xf6613c88c08387)) (q (w 0x8a21ffc46d0451 0x11bc11441b5836a 0x119e27d822888bb 0x8a2236c4bb0451) (w 0x6bc11441b38366 0x11be25a8228835f 0x8a223ac4b70451 0x105411444b18962))) (q (q (w 0x12d62728228882b 0x8a225bc4e30451 0x105c11444bb89ce 0x107620e8228882f) (w 0x8a2239c4730451 0x1184114446988d2 0x6ee0dd822888c3 0x8a2252c4a50451)) (q (w 0x12a411444a7894e 0x136e27082288953 0x8a20d4c1a90451 0x68c11441a7834e) (w 0x6f60de82288347 0x8a20dcc1b90451 0x13f411444e18a0a 0x139627f822889c7)))) (q (q (q (w 0x8a2273c5010451 0x13b420242298a06 0x107e276841e880b 0x6fa23bc4ed08ed) (w 0x13b423c41bf89da 0x13b64978aea88f3 0x1227dc55712cd 0x11ac231400580f6)) (q (w 0x13f60b8874488c7 0x12ca18bc55b062d 0xf1c3cc44b387fe 0x600080ca89ff) (w 0x16d2048c18b0121 0x32e041864f04f6 0x138c2708173037a 0x70c23a850c8a03))) (q (q (w 0x1432281c5c30b8a 0x17140e184f30922 0x140c1fe83f90b86 0xedc1f380088387) (w 0x82403b43b78772 0x82625a897e80ef 0x174a1fcc4170b6d 0x70c3e143fd88ea)) (q (w 0xfdc1ba83b08387 0x105c1ff84db0616 0x1ad402d86fc8a07 0x16ec168882a8a0b) (w 0xf362e183cc85a3 0x3c00880090499 0x12f4221455192c6 0x17142e180090c23))))) (q (q (q (q (w 0x185e0de86868c27 0xe622d0c20f0b41 0x186e2d4820f11e6 0x243218cc1c30631) (w 0x70c2f846418386 0x194e0e186528be3 0x181a03ac1c300e9 0x70c2fa46078386)) (q (w 0xf060e183c08beb 0x17ba328c1c30ca1 0x70c2f245ef8386 0x19de0e188368bcb) (w 0x162a354c1c313a5 0x70c184458b8386 0x1b160e18a048613 0x17fa36fc1c3118d))) (q (q (w 0x70c52345ff8386 0x1d160e189a68deb 0x2ac23a4c1c314bd 0x70c3de47518386) (w 0x1a760e1869c8ebf 0x3c23b1c1c316f9 0x70c3ff40f18386 0x3360e180cc8ecf)) (q (w 0x47a070c1c301c1 0x70c403411f8386 0x1c160e187048edf 0x24da3bbc1c31481) (w 0x70c46f477b8386 0x1e360e188048eff 0x14e20b2c1c302c9 0x70c04845398386)))) (q (q (q (w 0xd660e183588123 0x4ba0a6c1c30299 0x70c013412f8386 0x70e0e181d2804f) (w 0x194a0e9c18d0e4d 0x84c28146458c8a 0x1fca281c30b0c7a 0x250c57f463d894a)) (q (w 0x6f40d480ca8f1f 0x10123cbc4170197 0x11d42a84799891a 0x144586479f894e) (w 0xfe23d6c2270f53 0x9f404143f98ab6 0x1ece20e822884fb 0x16c23dbc4170771))) (q (q (w 0x161442847b98ab6 0x1f4c2e285d30f77 0x1ba43e984af0f7b 0x6f404147bf9236) (w 0xa942d947c38352 0x9f60b8827c854b 0x16ce12e82550136 0x286a3e3c29f10a5)) (q (w 0x6a432742fb85f6 0x1e320d4c34b069a 0x1a6a1a6c1310266 0xdac28c469b8552) (w 0x185c0d447cd83ca 0x20c425a46178d26 0x2143bd47d1898e 0x1eec1fe871e8fb7)))))) (q (q (q (q (q (w 0x1f863e985c30b8a 0x1c7a3f1c6870695 0x16ba3f2c4a708ea 0x20a28fc51f07ce) (w 0xa7c3d647e78366 0x179c0ed85570e12 0x1e1c07086070f9e 0x21458640e183b2)) (q (w 0xbe43ea874301c2 0x7c0c082fd05ee 0x207406387911022 0x51c17740e18e4e) (w 0xac440e80e10682 0x1b22070c75b0e4e 0x1d0c17a86610a72 0xaac3848adf067e))) (q (q (w 0x1c9c3c38287053e 0x168c56387d48cc3 0xf9c1d6871f0222 0x19742d883630812) (w 0x1c243df858309f6 0x1e942ab87870a72 0x44639382b1058a 0xc443af87630461)) (q (w 0x9a1f3c2b105fa 0x1eb43a1876385ee 0x44436483e70faa 0x151c162881103b2) (w 0x1c9c15887870f4a 0x1d0a088c6610aae 0x8843d681f910ba 0x15c2ab872703b2)))) (q (q (q (w 0xf9e39388110d92 0x21d40fa89410d1d 0xf9c17b87430f5a 0x1b2402b85570dd2) (w 0x82c07e86ce87cf 0x21d439282250d1e 0x1b3c01387428d9f 0x15c1f387d505fa)) (q (w 0x155c39387870d92 0xf9e08886e90cc2 0x1b3e39387870a71 0x2b4c3c8c75f0fa9) (w 0x1b3c384858307f2 0x1e1c330811107ce 0xdcc3ea41118e4e 0xb14408890115a6))) (q (q (w 0xac43c381110f9e 0x38607087270eb6 0x5da088c5471459 0x1eec1ec8073082e) (w 0x129c3f2823f1236 0x1f543de84ed08ea 0xdce3e987270b82 0xf9e39387870ec5)) (q (w 0x1e441f380d50e85 0xdce393878706e6 0xf9e2a580fd0a99 0x7243b7801f0bd5) (w 0x204440e889304c2 0xac4176833f0682 0x1d6c07083728393 0x98640587f081c3))))) (q (q (q (q (w 0x8e01180210595 0x3f459b81070105 0x10c40ee878c820f 0x10ec211842501b6) (w 0x9c43e24373886a 0x8fc10783d289db 0x125c24f83c087a7 0x7c06484350be6)) (q (w 0x14744f785b90a16 0x15241b385150bd2 0x125e10688788193 0xeea24fc0050105) (w 0x1f122a6c55b082e 0x229c0b382711156 0x1d3449f82a10a5e 0x160e1c7850706ce))) (q (q (w 0x42e34389570215 0xe1a0bbc55702ed 0x83c5304387882a 0x198618180268bd3) (w 0x13da367c09509e5 0x4aa043c0870116 0x1c6a045c05708e2 0x1d3638c86b70456)) (q (w 0x1d8e4468303061a 0x44c3b7c2770ec1 0x1d3c15484030db6 0xbd43b185c70d76) (w 0x100e446830d0606 0x16fa295c52b13f9 0x14ac226444b8896 0xb62226c4cf0b72)))) (q (q (q (w 0xb3c227444b8896 0x14b44fe42cf8b7a 0x3bc167845305b2 0x100e44684cf0806) (w 0x27f4227c59500f9 0xb3c16c81f90806 0x3bc229838d111a 0x128c27a4403899e)) (q (w 0x16e636784f48a57 0xd1411589690e9d 0xbd4181830d0806 0xc0c1868955111a) (w 0x100e3988345911a 0x112a367c3a109e5 0x268c22685290a5a 0x133c1678313062a))) (q (q (w 0x133c077839308a6 0x2b842ae84ea859f 0x14b41cf8477087e 0x1d434189fd059e) (w 0xe4c48f84530fa6 0x1b4407789870afa 0xc4c18a84cf088e 0xb3e2018345111a)) (q (w 0xd143be82f51275 0x87a1c9c88d0606 0x76414c823f041a 0x20ac16988b08897) (w 0x113438887af071e 0xb0c0ec82990896 0xb3c20182af0d4e 0xd1444683030efa))))))) (q (q (q (q (q (q (w 0x6ec55a42998726 0xe4e239897a859f 0x1174201c92f087d 0x113649784448897) (w 0x11de1ff841709c1 0x138614582890be1 0x632275c1b90105 0x13843a84529885e)) (q (w 0x204417d81db0bd6 0x10bc1d987f88ea3 0x69c04143b380b6 0xe9a3c8c1b90ec7) (w 0x7221edc3df07b6 0x18418c47ad85fa 0x1ef61c789ec8633 0x1efe02b84730251))) (q (q (w 0x28d23eac5570e59 0x8f2276c9ed09da 0x40416f832f1286 0x181413a8695053e) (w 0x75e10381ef03ae 0x86634a82191511 0x87c11ec20b0105 0xb8c028821902ea)) (q (w 0x75c33480fd0182 0x213c3aa42198096 0x4b40ba8083065a 0x85416f82f50182) (w 0x19a407e87210432 0x8560eb804b00a2 0x20c3aa872b0009 0x8940ec820b1022)))) (q (q (q (w 0x4840b68695044e 0x3f42a082150182 0x151c2a187ab0e42 0x40446a81208433) (w 0x19a439282870d2a 0x1eac0eb82150432 0x15042a385430eda 0x1e7437142198646)) (q (w 0x1a5414b88f70202 0x75c3348725050e 0x1eba13ac3230eda 0x1c0c48087550b8e) (w 0x14a43d842df853e 0x2cc1ef856104be 0x22843aa80230566 0x2afc48086210586))) (q (q (w 0x12c4af452983c6 0x81c0f6821e8dc7 0x14a438186e30cd2 0x9d43d5810105be) (w 0x9d6191876d0432 0x7644088a9b0ea9 0x1a54041820b043e 0xd8c226427584ea)) (q (w 0x1cc423845d0f5e 0x8543d58b0d0f62 0x82c10f822503b2 0x1db408786950106) (w 0x1ec216fc2750646 0x85422e8073161a 0x4040d38121024a 0x1db4087827505be))))) (q (q (q (q (w 0x15bc0ce42158646 0x7d43d585071142 0x8940ec866903f2 0x144155822703a2) (w 0x6763908219042a 0x85617088130585 0xf7c12f82b50585 0x2284423842f0042)) (q (w 0x8543d88073157e 0x43c0e281ed0e06 0x97e0ec83230eda 0x43c03986130f5d) (w 0x1ec213ac3230eda 0x19a43578275042a 0x20a40ec821704be 0x856390819d0aae))) (q (q (w 0x97e2ea880b0f5d 0x1e042e386ed0ea9 0x228405983dc84eb 0x78c55f88250c42) (w 0x9d613a87ae85bf 0x1ec4039842f05be 0x864087801504be 0x1c840ce88290aae)) (q (w 0xb7a12fc3230eda 0x2afc423842f0042 0x2c3216fc1e300e6 0x9d21eec8970556) (w 0x19a41ee87b105be 0x155c390821504be 0x864087819d1052 0x2220cec3230eda)))) (q (q (q (w 0x2a0409040898522 0x5041288082842b 0x97e17e884e8283 0x1d543c280050281) (w 0xc8c3b685d504be 0x4b607e80c1025a 0xb8c02882f516e9 0x3f409687b1161a)) (q (w 0x674191876d0e42 0x14407e8214825b 0x9d615985e2842b 0x85610a8b0d04c1) (w 0x178a0a0c1410181 0xa4641582a10a1e 0x874095820b09d5 0x1a541ee86890096))) (q (q (w 0x17343ae42df88ba 0x9943b343df8562 0x6043a888f7102e 0x1e2c042807905be) (w 0x17343ae80c701b2 0x3743e582c303b2 0x175410a8b0d058a 0x11a4104418187be)) (q (w 0x82424080e08413 0x60437881050ac2 0x6343e541818066 0x97c0a3881c8413) (w 0x1440414147958e 0x1427e8b0084bf 0x12c12642df8ac2 0x216c16f87850242)))))) (q (q (q (q (q (w 0x1f7c40b87dd05ea 0x2c5c344424d8ac2 0x2cd459b879d0106 0x93437542df84a2) (w 0x936191877505be 0x49c09280510ec5 0x936128824d08ba 0x9463ee85c70eb9)) (q (w 0xc8c3ba87df028e 0xf7e2ab872485bf 0x94216fc2df0e51 0x1ca43c5845d0ebe) (w 0x1f7c087851100e6 0x47a128c3230eea 0xbf43af85dd061e 0x2a143ae411f8562))) (q (q (w 0x1cc394878b023e 0x1dd43ef810f0a22 0x94612882df0646 0x1e52226c5571189) (w 0x7bc10280830aae 0x4042268689040e 0x47c3ae8b35049a 0x1ca412887d90412)) (q (w 0x43c3ef82df0dd6 0x81619187750f16 0x2a64e480a91479 0x7d402582ab10b1) (w 0x82458682048413 0x93610a86888413 0x175419187750412 0x1ea432b4209840a)))) (q (q (q (w 0x814104820703de 0x94640887288413 0x1ac420d8037041d 0x1c3216fc205161a) (w 0x11361028b0d00f2 0x2afc1618aaf09a9 0x1dd43c5810f0302 0x1f643d382050646)) (q (w 0x76439484d58412 0x1e400a8695044e 0xaac0e844eb80a2 0x13f61028b0d00a2) (w 0x2504060848f0285 0x1e434480fd0e56 0x13f42758205161a 0x11341028b0d0e16))) (q (q (w 0x2184539824c889b 0x2c3403c8051089a 0x1754191877505be 0x2504102424d840a) (w 0xc403186e485bf 0x8540c086890dd6 0x81c10d82170e52 0x175419187750416)) (q (w 0x78c26a4063840a 0x156c00a87290437 0x93410487d9047e 0x764128875c889b) (w 0x123e10283dd0356 0xf2c247844d0d11 0x93411f855b00c6 0xf760f683dc80c7))))) (q (q (q (q (w 0x22403480470dc9 0x6043d486890dd6 0x17541918775042a 0x8141ee8729040a) (w 0x7c41e58688808f 0x1c2c1ee8047042e 0x93411f855b00c6 0x258428a4047840a)) (q (w 0x4c38882190a0e 0xd8c10487d9053e 0x8143d48047005a 0x11c357835f0e16) (w 0xfbc03381d480c7 0x1d5c1c540678792 0x9420c0c0070712 0x60403381d583b2))) (q (q (w 0x2c343ae8051053a 0x1c2c031872b0796 0x18e0238209040a 0x6041e381430181) (w 0xb7c586886f00a2 0x82410280fd0e56 0x1abc09d4181808e 0x2c3403c80470302)) (q (w 0x86c3ec4215840a 0x18c10a87290412 0x6041af8015041e 0x1abc32b4063808e) (w 0x81403183cb0f52 0x75432b4047808e 0x81c3d481ab0eba 0x1b5a023c205008e)))) (q (q (q (w 0x15840a14063966e 0x2a540ba848d0f32 0x11a408281070182 0x19c1c24107813e) (w 0x7640f180310dfa 0x1d3c15887790592 0x1404d856107be 0x233446c8857014a)) (q (w 0x1c6c06e846b0242 0x12c09384650ee6 0x1e7436e8323020a 0x215a018c323020a) (w 0x12c090803100f6 0xcc0834031820a 0x27c105820f08d6 0xc434f88f30c76))) (q (q (w 0x11c08288650646 0x19e46c80468063 0x26e02881b90251 0x1efc0be803312fd) (w 0x83c04d88570106 0x41423488cd0416 0x11a04fc067008e 0xd0401840a592b2)) (q (w 0x294033817f05ea 0xbd45ba8030814b 0x1cca094c04b00ce 0x634082845f0fa2) (w 0x120402380a508ca 0xc604f849b0062 0x4a602381050251 0x10143408b370cf5))))))))) (q (q (q (q (q (q (q (q (w 0x4a434783cf0062 0x294232809f10ca 0x11c082845f02fa 0x82c083403180ce) (w 0x11c018806711e6 0xc4019854a8063 0x11c08280a508d6 0x1ccc4d587188063)) (q (w 0x143c240478062 0x3040ba8083066e 0xcbc24f8120800b 0x82c34580470096) (w 0xc8c00282e5040e 0x1cc2002c2e50416 0xb8c00285d51016 0x1cc53c8732800b))) (q (q (w 0x25242d44047821e 0x19e22383990e42 0x7d4054823d0445 0xf9c43a80370d16) (w 0x111c03380570ab2 0x40407e80e50062 0x404023808280cf 0x11e002872700ce)) (q (w 0x1c340ce85450b05 0x40407e84470d62 0x1401880670e5a 0xbc02a409f8e66) (w 0x150c2c187210836 0x404223870d006e 0x19c03987330e5a 0x43c00287270062)))) (q (q (q (w 0x1954345804700f6 0x27a017c00501fa 0x19c039802f05ba 0xbe3938005021e) (w 0x13b410e855f15b1 0x1344586808500a2 0xe3c0fc8a3508a6 0x1c8438686950542)) (q (w 0x1408080e5088e 0xc42a085d50e5a 0x81c57240478ab6 0x11c402683b90d16) (w 0xaac112406780a2 0x19c39082a103f2 0x1407e8447006e 0x1443968031005e))) (q (q (w 0x404223870d005f 0x2c340238031000a 0x82c34a8224808f 0x1a2c489854e80cf) (w 0x15c02583990e42 0x19e018844700ce 0x27e2d6891310d5 0x19c4d58719065a)) (q (w 0x1ccc002810101fa 0x27a033c031008e 0x1ccc26785dd05ea 0x15fa023c031008e) (w 0x20c0288047005e 0xbe002810100ce 0x1a540eb87250d15 0x7bc3ca8b0c808f))))) (q (q (q (q (w 0xbc2ab804680cf 0x1600280fd0202 0xf2c34587d500cd 0x1f5a017c7330a22) (w 0x19e28887d50d2a 0x167c033806f0155 0x18c0a2841d0d2a 0x21bc58680510372)) (q (w 0xbc103868b01fa 0x74a017c0050e66 0x18e002809b08ba 0x19e02b84730f6d) (w 0x6bc0d384a50285 0x304092843f0282 0x75c34581d308ba 0x18c28880050faa))) (q (q (w 0x1f54023402f805e 0x144401780fd0202 0x4040d38120805f 0x144400287d5008e) (w 0xbe017804b000e 0x1422e84030e61 0x1cc5868732808f 0x18e017810f008e)) (q (w 0x1c841c789270241 0xdc05583f10836 0x111c3868695083a 0x1ccc01887270842) (w 0xbc087804700e6 0x18c0dc805100f2 0x5b40604005800a 0x11e1cc807c805f)))) (q (q (q (w 0x2c2a031c29f0e21 0x1be238837b1486 0x24c2033c55b00cd 0x1e619286870c9e) (w 0x1da04dc7c306a1 0x18443d040778426 0x27e2e185c506ea 0x1d7c052c5c10e29)) (q (w 0xbf405240ab8dfe 0x1bec37e86ff0392 0x1ad2082c7130dee 0x1bf437d80ab0896) (w 0x1b6414840ab8dee 0x1c4c08280aa820f 0x225406f81068157 0xe642d482c3103a))) (q (q (w 0x1bec15886ff0e06 0x141401884470dee 0x37e38780ab0e12 0x19bc10580a90dc9) (w 0x1b540ec89410446 0x1ab423984811022 0x15641f38875006e 0x1bec38780df00ae)) (q (w 0x1bf437b818d0e2a 0x1c242828031088e 0x182c0c740a98156 0xac421082c303b2) (w 0x37e28280310dee 0xe642a485830a75 0x111c05480df0e06 0x63428287150062)))))) (q (q (q (q (q (w 0x1bf437d80ab0e12 0xad4011831e8153 0xb0c5368a450566 0x29441598a568047) (w 0x171c38940ab9126 0x9c410040a98152 0xcfa06fc52f0a66 0x4162ce827304ce)) (q (w 0x171c34c88e50d69 0x2a638980a90646 0x1e6107821300f1 0xd4a054c0a90ded) (w 0xaec4f841298376 0x50e13d82848283 0xe620bac0af1021 0x8fc2f0839b096a))) (q (q (w 0x209c2e941818072 0x1c541a2845d1466 0x2a437c87130b82 0x1c4a0cec84b0e16) (w 0x208c05241a784ee 0x6ae05486f901de 0xe9c01f852d0c1d 0x152407b89a5075a)) (q (w 0x1e0c23082e904e2 0x1c5456589e71072 0x24cc0d5870b0b82 0x1ad40d3870f0dfe) (w 0x192c05486f9033a 0x69e391812081ef 0x74e0548adf0df1 0x1c0a039c05b00e5)))) (q (q (q (w 0x170c38480f70966 0x170c3d041d58766 0x7560ea84a708ea 0x71c14788950bc5) (w 0x1bfc28886f70586 0x81605486f9056e 0xd0431b80930be1 0xadc44a82c3143a)) (q (w 0x81438786f705ee 0x1bfc38482d504c6 0x7540e982f7056e 0x6720e9c0a90df2) (w 0x3dc381419d8982 0x1c2a102c4c1123a 0x67435a82050356 0x75452686d503a6))) (q (q (w 0xa0438980a90df2 0x8400d811a833b 0x134c0b5401b86e2 0xb5a010c0eb02c6) (w 0xffc31e40eb8602 0x5ae230843e82c7 0x1ad20cec19d0e25 0x2bc06786fb0456)) (q (w 0x1bf437f84c10daa 0x2a437c82af033a 0xb0c40680f70e26 0x2a437c82af0e06) (w 0x27c38940f78e26 0x1e5c23b409f81ee 0x27c05240f7925e 0x21343dc409f8e26))))) (q (q (q (q (w 0x27e04f86f6814b 0x6ae23981bb0255 0x174c0e9c5c5104d 0x61418a802083ab) (w 0x1b5452e86b48043 0x1c24426895b145e 0x2a437c86f7013e 0x24a204fc19d0dfa)) (q (w 0x209c54c40a9841a 0x10cc048419d878e 0x62c24d80d7055e 0x81654f85d28123) (w 0x872104c5c70edd 0x58409a4215841a 0xefc11782f105da 0x78409a42178562))) (q (q (w 0x26cc16180b7090a 0x208c177822d0bba 0xdd422140b7855e 0x11a09ac5c30b8a) (w 0x107a023c211073a 0x105c1c342119622 0x68e0d187e68437 0x876177822d0699)) (q (w 0x15241b389e306e5 0x1c72111c5730ae2 0x141c1ab851903c6 0x9241a3423d8a92) (w 0x141c2a485150a32 0x946139826e849b 0x10d421284230f19 0x9be40586d084c7)))) (q (q (q (w 0x181c140c251067d 0x1ada142c199030e 0x2c7c394429d8062 0xaae36b87270e62) (w 0xaac35c883304dd 0x124c21a426f853a 0x9bc1c7892c853b 0x19442f3842b053a)) (q (w 0x9340c88197050a 0x9242b88573047a 0x14540f181e503ba 0x8f628385490a32) (w 0x128c1a18a930eed 0x19f4336869d0b3a 0x93632885ef0782 0x1fdc1a381990bfd))) (q (q (w 0x158c05c8450850b 0x7741428a510852 0x15c42b288a1049e 0xd941b38357049a) (w 0x9c4496823d06d6 0xa84283838f0a5e 0x59c383424f8a92 0x18bc214807508a2)) (q (w 0x14bc13880df14a2 0x10a42b14075871e 0x3c430385e71406 0x9c449680750fee) (w 0x14aa078c38f0a5e 0xf04524866d0d3a 0x71c45085710bde 0xd5c127828b01e2))))))) (q (q (q (q (q (q (w 0x8f41b5836506ce 0xe3c2978271125a 0x93e2a482a10a0e 0x167425186270ced) (w 0x93433e866d0516 0xd02126c6510bde 0xe8427b828582d2 0xaae0c38a1d01be)) (q (w 0x664206808d0131 0x137c30380870516 0x21e31486710556 0x280c3a080bb0ac5) (w 0x13cc19e83a101be 0x19e431584df09ea 0x179c2cb85f50be2 0x13d2046ca9306ae))) (q (q (w 0x740468187050a 0x180433284a31526 0xdac45081dd010e 0x9342b28597049e) (w 0x8f41ab836706ca 0x9342b885490a0e 0x8f41ab836506ce 0x61c0cc8606803b)) (q (w 0x13dc1d080de810f 0x13da046c1690602 0x2a4c206809988fa 0x19fc2c5859c849b) (w 0x16fc0e689a0850b 0x13d427b847f0742 0x152428384cd011a 0x26840e680de811b)))) (q (q (q (w 0x13dc23f83a10b7e 0x1f142eb830309ea 0x141c142862b011a 0x2362a4824d077e) (w 0x1b3a06fc23d0682 0x72c2df89a108fe 0x141c119824b039e 0x72c0f1826e8397)) (q (w 0x132c2ee833d05fa 0x21c3e285ff0c66 0x37c0c38199032e 0xdac1b3801d077e) (w 0x7611e8365049e 0x72e0e68a030401 0x73e241847f09e5 0x228412189d504dd))) (q (q (w 0x19442b885670cce 0xdac0e585bf039e 0x7429783a10a62 0xd5c1b38365049e) (w 0x8ce2a48507047a 0x22841218ab704dd 0x15c42b38abf0487 0x10b432880b50176)) (q (w 0x159a0e7c507039e 0x90e28385710486 0x17c204cc09909f1 0xf0404c81870332) (w 0x179c15a80b90486 0x18c40e785bf039a 0xd5c119862f0c56 0x93c1b5836506ce))))) (q (q (q (q (w 0x14bc1d183a10a62 0x152411e8507003a 0x287414586068173 0x7741008087068e) (w 0x19b42f785711142 0x21c27c80990946 0x14c41d080b90c52 0x141c2a4801d0a5e)) (q (w 0x8f41b2836706ae 0xa242838280803b 0x14ba00ec549003a 0x23dc00e40b98742) (w 0x13dc2eb84de839b 0xa8429883a101be 0x740c8823d1342 0xa2c14485f50cf2))) (q (q (w 0x37e2838549039a 0x158c05a80bd0295 0x137c27b83a10a5e 0x8042f580f10606) (w 0x15c445081dd048e 0x17d433c83650cee 0x740c880df0396 0xa2c2f8862b0c0e)) (q (w 0xd5c1b581cd0512 0x2f62838549047a 0x141c04c808d0171 0x158c328408d8a92) (w 0x52c31480b3016a 0x774123820114a2 0x194433e86ca8167 0x14bc05988a10ae2)))) (q (q (q (w 0x58427b83a11342 0x2f45a78a1d02d2 0xd941ab8507011a 0x6442a4823d06d6) (w 0x205c0e68289003a 0x15243e6401d803a 0x15c42b98650811b 0x2e623084548167)) (q (w 0x2f6217818d0b05 0x167426b83070bb9 0x22843bf85710166 0xe3c28385490a5e) (w 0x198c32d83570512 0x741b284110cb2 0x281c213870681bf 0xd5c2fc85fb0166))) (q (q (w 0x19da078c57106ca 0x1c1c229842701da 0x135c05940ed871e 0x25bc08287c50cfa) (w 0x15c4078804101da 0x152429788a10756 0xd5c144838f0a0e 0x211c06f836b06ca)) (q (w 0x10407484508167 0x1c1a020c5fb0bd6 0xe3c36f8041140e 0x17c2020c36506ae) (w 0x114c21485eb01e6 0x17c206fc38f0e0e 0x11242f582d70602 0x1142074c5bd0852)))))) (q (q (q (q (q (w 0x37c074856305a2 0x1d41c7852f0082 0x152428383570542 0x59c3a0865a8083) (w 0x1dfc06f841102d2 0xd9403a80410756 0x1524150838f06ae 0x77412485150a0e)) (q (w 0x152414480b303ca 0x462020c01d0a0e 0x1d601f83ab012a 0x1f3c3f5865f0ddd) (w 0x2ce0678abe812b 0x122a06fc91b16b1 0x2d92074c5b91576 0xa8c04f40ed8aee))) (q (q (w 0x186c107853e81e3 0x52e348809e820b 0x181a0b0c975013d 0xbb20b3cabb0b72) (w 0x8a20e5c2b7061a 0x11b437341cd8f22 0x11d425041cf8f6a 0x74403f41cf839e)) (q (w 0x2b9403d80a300ff 0x1ee2da8ac5083e 0xd82051c1f3013d 0x7460088009001e) (w 0xa8c2c385b30695 0x8a625481ce83e7 0x47a0e6c4170399 0x1aec35b811f828e)))) (q (q (q (w 0x10e20a3c6bf110a 0x160428f42338426 0xe3c0fd400d801a 0x740f18022847b) (w 0x11d4363401d8a86 0x84c065424383ee 0x1e42d640cb882e 0x51c2e086d280f3)) (q (w 0x4bc11882c28493 0x1a1c04282c501b2 0x1a641a586b305ea 0x1aec35f82b10552) (w 0x1af42e086d30b8e 0x1af2097c6b70492 0x9fc4cf4249828e 0x170c125c5910546))) (q (q (w 0x1b1a126c5c70d8e 0x88c4f7424f8a36 0x9be2a4836706e6 0x1e341b780db0875) (w 0x8b40998131045e 0x1afc24d82ef0396 0xf5413b86cd0486 0x1704369830d0d8e)) (q (w 0x1acc09786b9056e 0x27c2e386bb049e 0x220c0fb40db849a 0x36e2e180db0d92) (w 0x1cda099c9fb013d 0x13434641f78062 0xc2c02b821300ee 0x9cc42e404d88c6))))) (q (q (q (q (w 0x8d404f422f84e2 0x2040d286a0846b 0x2de18680b6834b 0x242126c4651179) (w 0x1f6c18e40918532 0x31408b424f85ea 0x45e14f809e818b 0x27a0f6c1ed013d)) (q (w 0x162404f41f183e2 0x97612e809e84e3 0x27a12ac255013d 0x96404f406b80d6) (w 0x95e12b809e84b3 0x164a034c069013d 0x8e404f42418482 0x196032809e8473))) (q (q (w 0x27a139c871013d 0x1e2404f42818b3e 0xa4e149809e850b 0x27a14fc821013d) (w 0x15e404f42a39246 0x8de11b809e8557 0x27a15dc527013d 0x1f0404f42c98b1e)) (q (w 0xb5e27d809e85a3 0x27a16ec8fd013d 0x24e404f42df8cba 0xbc62cc809e85cb) (w 0x27a17ec537013d 0x205404f43158b66 0xcb63e3809e863f 0x27a152c2a5013d)))) (q (q (q (w 0x18c04f427f84fe 0x226044809e80c7 0x27a197c6e3013d 0x92c04f41f383e6) (w 0x92e2e8831e813f 0x3c00485530d49 0x24c534431f8022 0x141c19f834114ce)) (q (w 0x2d430443378a86 0x1fe03f8224816b 0x3aa112c80f0da1 0xabc4a940eb81e6) (w 0xcf6252843e81e7 0x15b412a434388c2 0xd3620a87d6868b 0x24821b7c279107d))) (q (q (w 0x9f418a825903e2 0xa8c34d83530672 0x1b5c48081d303aa 0xc5615486db0646) (w 0x17142e181bf039d 0xd4c1a5833902e2 0x170437783150552 0x174c2c2884882e3)) (q (w 0x7cc0a5417182e2 0xac446b81d903c6 0xc5435981710dae 0x9dc2e386ef0db6) (w 0xecc37941718de6 0xbb20b8c1710dba 0xbdc16a820304d2 0x105415241bf8562)))))))) (q (q (q (q (q (q (q (w 0x1dc231868c83e7 0x47a03bc21300ae 0x22b41d7411f8f5a 0x212456b850c8407) (w 0x1bcc0b886e90b86 0x9a63e1829e82e3 0x56a0dac1b502e1 0x1e44095812500a2)) (q (w 0x56e2378170824b 0x69a152c2f50b59 0x1da0d3c31d00a2 0x6bc0b842d588d6) (w 0xc56191874a835f 0xc2c03b84e9076d 0x11ac02b855b07ee 0x126c11180c880ef))) (q (q (w 0x17602e824a8193 0x1d2a111c1f105b9 0x92e39881e3121e 0x1dca114c1450451) (w 0x78c4c940e181c2 0x26640e9856f116a 0x16424b430b8b0a 0xd4c06587c3037a)) (q (w 0xc2c065c23f0552 0xc2e2c28009059e 0x1f9458a80d111c5 0x9dc24881cf125e) (w 0xaa41fc888b0ba6 0xaa418581290486 0x144a094c30b07fa 0x15c428b41cf81ae)))) (q (q (q (w 0xaa41fc430b8a12 0x15dc1e481768673 0x4a62e1812882ef 0x1eac20a81771115) (w 0x150c31183390b6e 0xaa409485410a8e 0xdc62a4888a82ef 0x16dc13b8415162a)) (q (w 0xaa409485410672 0x32a1b9c1770e5e 0xd842a4866900ce 0x26640088009001e) (w 0x5dc39783730b0a 0xdc44cc40cb8252 0x1cbc07b85d30b0a 0x32c49781290a82))) (q (q (w 0x188c19c87aa8197 0x9dc06585470a86 0x11b40ea40cb8252 0x15443cf850c81ef) (w 0x170413080cb0b86 0x4a611f85b68197 0x17aa065c5c50195 0x9615f82bd004a)) (q (w 0x33c0bbc15b02d5 0x8d611a8268857b 0x1cf215fc2bd0589 0x5d440e43718216) (w 0xdce256817082eb 0x5c21bac0cb0f5d 0x12bc0b842298452 0x1f7414c874a86f7))))) (q (q (q (q (w 0xe1e2b88a96870b 0xcf20acc15902e1 0x8442d7433d88ba 0xe2634d82608423) (w 0x982026c4710099 0x23c3b3438b896a 0x46c03082650737 0x7421cec8f1068e)) (q (w 0x155431f88b909fe 0x58c1ff8379082e 0xe862a383ac82c7 0x66c19d82eb01c1) (w 0x8fc19740e18fa6 0x287c270419b822e 0x95e09182568747 0xe9e07083b30e61))) (q (q (w 0x18c210898108a1 0xb340188ad101aa 0x6fa06ac79b0da2 0x3543a582f7066e) (w 0x18dc00186390c5e 0x1e6c0ec805b03be 0x250439286c081ab 0x7140e388f90e96)) (q (w 0x3543f585e30aae 0x1b443cd8751022e 0x12040b8805b0766 0x225417d88110562) (w 0x634130881d051e 0xecc07040d581c2 0xa3e4478764837f 0x6fc06a80e1031a)))) (q (q (q (w 0x9ac1f140d5874e 0xd1c19f8199010e 0x1dac2f3860309c2 0x194a043c2c30566) (w 0x26d416388e7080e 0x225450f82c2837f 0xf2427f415f82be 0x364063878c84d7)) (q (w 0x5b41118082866f 0x1b04034815705ca 0x5b611b822500ba 0x2afc08d80610735) (w 0x62406788f104ca 0xd62030c189068e 0xc62112c0610f26 0x14e41458289055e))) (q (q (w 0x33c1a388f1058a 0x1e4c11283198312 0x33c1ce406180c2 0x68a030c0610312) (w 0x1a603482e50446 0x8dc02e82530d81 0x5c402d80e10eca 0x68c260864a8347)) (q (w 0x16c0708197158e 0x5c20d1c26102e2 0x3de03081a301ee 0x8dc02e80690d81) (w 0x68c23780f70eca 0x1840b8805b01c2 0x3de3cd87ac80d3 0x170c2e2819d0aa1)))))) (q (q (q (q (q (w 0xcec130806901ee 0x602034c06102e2 0x3de3cd87af0522 0x3e407b83ff087d) (w 0x1bd41a3808f0232 0xbdc17c82010e0a 0x72430a862905ea 0x273440881df0bce)) (q (w 0x1e6c16280d30186 0x1704030817108de 0xac402d80e100d2 0x30e03485c101f6) (w 0x128c1ea85c9063d 0x19ac53280970132 0x20440ef86370dea 0x16c087828d05f6))) (q (q (w 0xd1c1a082651126 0x1e6c0b280d3032e 0x18406185cb0b82 0x1a42e087eb00d2) (w 0x30e3c9853900d3 0x30c3b085c70fd5 0x15241d286208187 0x5a42fb804309ee)) (q (w 0x184043892b02ba 0xd041a3828b03c6 0x2afc06981971126 0x1a406188250566) (w 0x21c15c879a810f 0x21e03480c31202 0xa2427086c507ad 0x162c44740f78516)))) (q (q (q (w 0x1d9407b83470326 0x1dac15985bd1202 0x21c065879b104a 0x1a40618abf01a6) (w 0xd040c184e081ef 0x20943b580f7067e 0x34c04380cb0f36 0x3de03480c3157e)) (q (w 0x211c2a485030f5d 0x118422283630a32 0x11bc0f180f70fba 0x1840b8805b01c2) (w 0x20942dd80870196 0x982030c0690186 0xf340704069896e 0x174355408780b6))) (q (q (w 0x18202ec23705ca 0xd6418c4087810e 0x30e043879b02e2 0xb1408d801904e9) (w 0x62406188930596 0x1842888171019e 0x5b200cc0870f36 0x11bc087805d0366)) (q (w 0x41a02ec05b01c2 0x7643ee820301a6 0xac4408881d057e 0x58c3d7805d0eca) (w 0x1e6c02d80e10a22 0x18404388930032 0x1ebc1b183a080bb 0xb4416b8097011e))))) (q (q (q (q (w 0xbec0ec87670406 0x99402d80e11022 0xd1c03080870682 0x68c146805d032e) (w 0x17600c814500ba 0xe0429c828d04c1 0x23e02e80870f36 0xdfc34b85390ec9)) (q (w 0x174043879b00c2 0x110a02ec05b01c2 0x16c070808f08de 0x18d200cc05d0032) (w 0x111c1cc405d84da 0x1df2030c0310b52 0x3843b940878196 0x25e0c680e0811f))) (q (q (w 0x522039c07301c1 0xc8c14a40c38aaa 0x3de08b82de81a7 0x75a07cc23f092d) (w 0xf2404f40fb8aae 0xbe0b7802e813f 0xa72024c04900dd 0x11cc0e6406f8846)) (q (w 0x1061458040820f 0x70a082c0610209 0xf2413f41198032 0x57618987f48293) (w 0x85a0b1c9e304c5 0x190c0b34165877a 0x5a62e4826082cf 0x9820b6c5cb04c1)))) (q (q (q (w 0xe4130416f8662 0x6062d182608073 0x9820c1c5ab04c1 0xc84130418d864e) (w 0x65e19a82608327 0x9820cec33304c1 0xcac13041a38652 0x70e25d82608367)) (q (w 0xd20e4c5e104c1 0x175420240358baa 0x4f609e8170839b 0x5c209fc13f02e1) (w 0x12fc0b841d78986 0x1ae03581708403 0x5c2101c4c102e1 0x6c40b841ad835a))) (q (q (w 0x19603281708363 0x5c20d0c1a102e1 0x55c0b842178952 0x1b60a2806c82af) (w 0x5162ca823d0071 0x258a0b8c69514b5 0x7c434f422586f6 0x75c11241ed83da)) (q (w 0x116c0bd81cc83e3 0x7360ad844482f7 0x14f2112c373087d 0xda11bc4c701ca) (w 0xe403e423d88d6 0xbcc4e085dc84a7 0x764078825c84c3 0xfd40eb81eb04de))))))) (q (q (q (q (q (w 0x7ae1ea85d30922 0x264c390872d01da 0x174a076c71d0e4e 0x161447481d783ae) (w 0xfa409442638196 0x27420f412981e2 0x78c0e9827304ba 0x8fc154800103b2)) (q (w 0x75a04ec0cb04c6 0x2c54131c419120e 0x27613b809d0c46 0x1d0c132c323025d) (w 0x1e1c06584c90232 0x1f3c3dd81d70252 0x9dc076809d0e3e 0x1e942c28262813b))) (q (q (w 0x9dc076809d1116 0x3b611f88d2813b 0xd4a04ec72f0139 0x171404e4129835a) (w 0x98e1548128813b 0x9dc51289010129 0x23d2136c42f0b8e 0x36a137c22b0646)) (q (w 0x144413785c701be 0x1f62136c26d03c6 0x1d1c14c830d049a 0x1b3411583230ec2) (w 0x27413b87930232 0x27421780950196 0x25604e826d04ee 0x2b22126c5c71449)))) (q (q (q (w 0x46458e832302ea 0x3c00482b106aa 0x2b5c2558a250022 0x171c0ea85c3013e) (w 0x25604e80cb012a 0x127402f836507c9 0x12f44eb405f8ae6 0x27404a809f932a)) (q (w 0xa642d386a2812b 0xd3a04ec0cb15fa 0x10dc22f817d02e6 0x106c15482d50106) (w 0x274119827b0b4e 0xf441b0835f078a 0x1614076409d812a 0x220b9c41301db))) (q (q (w 0x3b610983d901da 0x3b420985c30011 0x4204ec095013a 0x3b604a85c302e6) (w 0x2542e18173001d 0x2562e280ed013a 0x74401e409d9016 0x258a01ec16d02d2)) (q (w 0x105c41d40ed863e 0x68c04141738ab6 0x1fc028817d8366 0x1ed20d1c283006a) (w 0x241c3e941b38196 0x8ce24884a5042e 0x90205cc38b0171 0xaac06583f30ad6))))) (q (q (q (w 0xd9c4fc426d894a 0x1ebc3f587d30a92 0x15bc24880cb04da 0x227c119873084db) (w 0x432119c26d0196 0x7240bc80ed031a 0xe2c22a845f08d2 0x3b2086c00f03a2)) (q (w 0x11cc05081c902fa 0xd7c1d883b508ce 0x744008800f0b6a 0xfcc2ba85551222) (w 0x3b2050c233082e 0x16d41d880f108e6 0x241af81d1082e 0x9042ad8011001e))) (w 0x32c050823307e6 0x4c4890ad6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3726679198787327926308),(1,1823994135250616324),(2,100615582130228),(4,1071987018274160736),(5,12953452607),(6,130857253314662),(7,128657491853459),(9,100617126215782),(11,29139474128901),(12,4362510361),(13,97926090784102505085403161),(14,31133566534274938283925549),(16,572010482681241625),(17,3837377677078271795236),(18,8052366698602980249047719064346649),(19,297273313695555637),(20,1026939476592099465),(23,10805829779),(24,12282175574),(25,13423403111),(26,1076488965479981159),(27,14362927207),(28,16040050790),(30,1071984268354240614),(32,31133566489232894696235053),(34,125908847075515),(35,1071974371340607590),(36,7859218307787290452101),(38,968391031363149926),(41,1026939476592099493),(42,110512596877470),(44,900803498022609028),(45,5704785945),(46,33550126662705714645057540),(47,30528955973949992600969245),(48,1031434278112796774),(49,110511925698604),(50,79724055724060),(51,110514207400032),(52,122610244370528),(53,112709404557340),(54,918813498284212253),(55,53332421550148),(57,125358553686081),(58,3837251568588969656337),(59,968384433689403494),(60,110513872101478),(61,71939646457140629971198049),(62,130855172620390),(63,8560109002102114680935),(65,11678236816),(67,12885688384),(68,824254950083199020),(69,117111478550681),(70,454917443333496837),(71,14228652116),(72,314466089565856004928021176345),(74,139101173964902),(75,14228119617),(76,53332421509152),(77,869299193499730016),(78,16980123750),(79,16980287540),(81,15369281580),(82,1071986467175661612),(83,837769594772398143),(84,8560194570495101968486),(85,19949268510717413649752068),(87,314456719431473757373736460309),(89,454892702442692633),(90,14757800630218742456341),(91,314466088864848204929666752540),(92,968391031161602144),(94,31435871794170939535073345),(95,382836206641291283),(97,125907840344228),(98,382836206574133256),(100,30528955996465791244804125),(101,2072672),(102,1967557159286397832119031714529298),(105,1044945077666242735),(106,14227873857),(109,139101174169624),(111,1026922973178863641),(112,14227767361),(113,207993875130472238561800372228),(116,2576128492272010172373146402308126),(117,391848905400533023),(120,12953460780),(121,100059115315228),(122,222855202075917003447540531204),(123,15369633836),(124,11745165414),(125,125906363637913),(127,972895730300821651),(130,125907504652390),(131,999909629873037408),(133,118210453495952),(134,71939720325199861923168352),(136,495452590436966473),(137,837725059920863261),(139,1450028),(140,4685909880173521772569),(142,69823350890528),(143,571993440922329141),(145,100067035111527),(146,972878136504164448),(148,106114684493852),(150,900820541056540744),(151,139100503080984),(153,12953321516),(154,139102986608841),(156,69825833951287),(157,110513200857246),(158,102814740275228),(159,120406926319644),(160,53881774465043),(161,7010555477762724118630),(162,1076429586952806473),(163,83571407069208),(164,8707858611020982779948),(165,106115154313260),(166,250093812170479058623748546581),(169,454910295165779973),(170,1044904939383906359),(171,120956614967324),(172,120957017620508),(173,121510329843740),(174,69822679752751),(175,14647097636781151371309),(176,1044961020786016300),(177,32039928803544990019239940),(178,264937002018468247098760511492),(179,1765480879427928156),(180,1925246),(181,120960709206112),(182,1794174),(183,105015911309438),(184,130855843995806),(185,130855374168160),(186,38385830008724824099536940),(187,118211794960412),(189,67405658196827444154982497),(190,106115691053182),(192,16040943742),(193,16040452222),(198,106115691372670),(199,905324141422518374),(201,106115691405438),(203,105015642677374),(205,84121565839404),(206,105015642808446),(207,116558433640501),(208,106113677910044),(209,4848075321335953630440586065682535),(210,972895729965326489),(211,477902588271846328278706479157),(212,12953567328),(213,905329638242320480),(214,106113677860892),(215,88520954478620),(216,106113677795356),(217,128657491853408),(218,106113677393948),(220,88520954880096),(221,106113677860960),(222,106113677795424),(223,17614380564842122612760806739702743060),(224,21103644626024374687107802692175020078),(225,122606217838688),(228,130856783429758),(229,69822948237354),(230,972894630654509084),(231,9335115397541893799961),(233,16980484140),(234,16980344876),(235,139104060284956),(245,626468994065794002700305244226),(246,864781847962845228),(248,9335106465118758109212),(249,8781713141308351840300),(251,864775246866546742),(253,60480052568134),(256,121510330736668),(257,139103053717532),(258,9335115406340134608916),(260,16979361850),(262,11745419366),(263,12282290278),(264,8781713156154846675041),(265,15638012006),(266,792729752691605606),(267,121510732496924),(268,900820541056557159),(269,954878033189175392),(270,2150123604822612128386583495942148),(273,842269346982043692),(274,120411020501020),(276,128657692295196),(277,12953542809),(278,34088820252707),(279,61026586763311),(280,314456719542172236214503251989),(281,130306960588896),(282,7121298999196900917292),(283,968384427649130519),(284,129205167022124),(285,3837359656632313913361),(286,977391633413906535),(287,1908838),(289,139098422247448),(290,16980418761),(292,105563317854232),(293,138550679740461),(294,16980287546),(295,3914978003120861800617744380665860),(296,468430992672546863),(297,108862792253542),(298,1062946280492531756),(299,584362711161498060632718368812),(300,1062946280492335148),(301,69825498669118),(302,1062946280089681964),(303,95668116070537),(304,172874409784457452459507422964691411066884),(305,12953264156),(306,139101174423576),(308,869299193364873260),(309,127558718496973),(312,15906480172),(315,2072805),(316,16040943718),(318,105014837387408),(320,15369044012),(322,102816619454508),(327,16912465978),(329,106114751643692),(332,69825498636343),(333,120896197928672615643627538),(335,106115624075308),(336,463926292795432998),(337,12953567276),(338,12281757759),(341,15906586668),(342,454892702778204165),(348,16979091514),(349,15368765484),(350,7933059271195852218389),(356,8560320691627646812204),(359,12953264224),(362,968384431071985766),(363,15369535532),(365,1026939476591714441),(366,842269348592713772),(371,572010485097168925),(372,14765695045),(376,130857722232876),(382,102815276777516),(388,1783460091014864912),(389,481942341511651364),(391,69822948196399),(392,69822948196383),(394,138551418363958),(395,110513871962265),(398,106115691405456),(401,12953510041),(406,129756332367916),(407,1044931880841945132),(411,262470491963644313353643597845),(412,129755862540384),(414,120410818682976),(417,120410953392224),(418,8818606645949653876780),(422,1044961021390094432),(431,108312768168068),(436,8052359276101417252489429602418692),(439,1062978720246538342),(440,7933000777733117640758),(441,121510733455388),(442,13422559304),(450,1135024766056390753),(451,4058765636908144353325),(452,12953264254),(453,122609975935072),(456,179226167279687),(457,110511657263200),(458,179227241136199),(459,968391031363125350),(460,14362935495),(465,1338799982066192440911641782140932),(471,129757741351014),(481,102816619479184),(485,100616455266451),(489,15772082278),(493,490949539156009030),(496,572004985391734809),(501,116561655931021),(502,125357748953229),(507,129207046316134),(508,129755862401120),(509,125908377215129),(511,119311307448416),(512,1787965339506868253),(519,29319845709387882234544132),(522,14027432032),(523,14027399264),(524,16980475997),(526,14026940512),(527,941364485729419361),(536,3837377677628765667349),(542,436878302859436054),(551,108862792130662),(555,8191327264457341788313),(558,119311307055200),(560,119311441764448),(564,119311441272928),(569,119310501748832),(571,990909029500059744),(572,977397680794959969),(576,53332018634781),(579,995415928669397190),(594,121510733455456),(600,121510330736736),(604,12913288357932669026327),(610,125908578640005),(612,55529028624429),(621,122610245099616),(622,12913288357932669026334),(625,999920078052524128),(626,999920078052130912),(627,999920077515260000),(631,69823149498407),(632,1135007166018084923),(640,70125815077932806009831520),(649,9335115397541893799956),(666,138550679347220),(677,12282151014),(678,972888033585070176),(680,9335106463470297022591),(701,9334624511780385619993),(702,3579060193707361017881),(703,100615918256230),(705,38085000704554443385512009),(710,16979017780),(718,1648386740300103726),(720,130857253134438),(723,13289054310),(726,12752183398),(751,1135007167360180249),(754,1751958535203815490),(755,1769950939722170372),(756,106115422937190),(757,1787965338231652356),(758,1805979736741134340),(759,1806001730732261442),(760,217706389553168),(761,1842008533760098308),(766,3350793),(770,1044961019913699491),(772,14757800630218742456338),(773,56631627497522),(774,3579051173862111911956),(779,12953509984),(780,118760209064081),(783,454910296507981849),(790,102266795630643),(795,14647169694375189192722),(800,163424709612943488351884935172),(801,69825498677279),(802,1463728159052103746),(804,3252551),(807,12953460894),(809,1783483732595408962),(816,571993440922296373),(826,12214362171),(835,106115691372688),(837,89070240825396),(838,70125667436400930001584260),(841,12953510048),(843,1671355),(851,106114550341785),(852,1765480877145907216),(853,990909026882699396),(864,138549337931908),(867,139101912367128),(869,1648386740300103743),(880,1139531664889217068),(890,163424105150033683786210869252),(896,2576118579381229348582729999130628),(899,463922444504809545),(904,110512731095193),(911,1053962173800874068),(925,34088551882774),(927,38387232159450402956763158),(930,15053020599040051159106),(932,32040260867454665727688722),(934,35188264828952),(936,240180317295729885812147503108),(937,574473094970082794893888233608),(939,7859218299540953260168),(940,15089733919009159716885),(947,220701673461628944),(952,3837283095438648811537),(957,255035597656455968619560566788),(966,32039854976030798694727684),(967,1044961022262812836),(968,95668317397088),(977,30240126771225),(985,999917875270656096),(986,138554170360012),(990,3837386685926860963862),(993,106114550341728),(996,59380608049219),(1008,14227865684),(1009,106115154444432),(1028,30240126828564),(1029,2072702),(1030,3691421716),(1032,3959857188),(1035,53330676531229),(1036,129757741351057),(1038,3959857172),(1039,127554490146961),(1041,69822948237334),(1042,55528894382125),(1046,572010485164728352),(1052,69825297080375),(1059,56631627382820),(1061,120960709206169),(1062,11878793260),(1070,34088551882790),(1075,8412580045369423429668),(1086,106115422937238),(1095,1532030),(1097,3556974611),(1098,5704687635),(1101,1044940128723001480),(1102,6752080344761529720905),(1103,15906676954),(1104,59380540940324),(1110,15906676780),(1111,32439150084116),(1113,8412706208291128672397),(1115,382836208453320729),(1125,46732801245209),(1127,436889297707253777),(1131,382835108740366361),(1133,1819510327638024226),(1137,454914145604149268),(1140,3726679198787327926301),(1141,1026941675615355021),(1142,486445941273698372),(1143,50583374045252),(1146,102266795630628),(1147,53330676416541),(1149,35738087776294),(1152,55529297059885),(1153,53881573171253),(1154,391847256133091353),(1155,50583239565341),(1157,486445391383535689),(1159,3691421732),(1160,130307497607301),(1161,6752080344761731047497),(1164,120960709206217),(1165,32439150026777),(1167,30240126844950),(1173,1751936541212688388),(1181,12953567392),(1182,129757741752521),(1183,47834460635158),(1185,129208187396260),(1186,15772459172),(1187,46732801359901),(1189,12953321617),(1193,12214255644),(1194,139101106339898),(1197,46732935602205),(1204,1581246),(1208,7969714099899706302514),(1218,46733204037657),(1224,46732801359897),(1237,572010484829003835),(1241,69825498406943),(1242,53332421550100),(1244,69825297129531),(1250,212945636025510547506212257796),(1259,16980213812),(1261,16980484196),(1265,6174711875),(1267,69826370822199),(1271,486447590608248900),(1273,53881774497811),(1276,3984965149814021595204),(1289,38387305919409498479984711),(1294,53330676473887),(1296,16980443365),(1300,572010485164728400),(1306,4058752127208035762198),(1307,51682885673030),(1314,486445941139087396),(1328,106115422937254),(1331,468430992672432175),(1334,468429891147571236),(1335,3557007379),(1339,454910296507981844),(1345,118757927362696),(1350,3837359656632179630088),(1357,12550856879),(1361,1044945627421900945),(1364,3837377684774920298501),(1367,463926292661215268),(1376,486444290798067732),(1378,130857454641328),(1379,69823350923296),(1381,69822948237350),(1383,391847256133115929),(1387,128657693253660),(1392,1135035763789561884),(1393,106115422937111),(1403,1053968221517553861),(1418,1053967671761666148),(1430,79792941346134117385961476),(1441,572010483352559645),(1448,47833453600787),(1464,105011884073047),(1468,3837386685926861209608)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475727 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x242b483f30365 0x16c07040098912 0x241c3984011828e 0x129424880cb0fa6) (w 0x3e43c840a1842e 0x5ca070c0570116 0xfcc05087b50ad2 0x23b2076c2330196)) (q (w 0xeec1b180e10a86 0x156c1ff841700ae 0x1fac076877d00e6 0x15bc00480a1113e) (w 0x17aa070c2330196 0x17c40a781510162 0xc14183828b048e 0xd041a381dd03ca))) (q (q (w 0x4743a540b19142 0x9240c480b107a6 0x1df4039815b01c2 0x1ed415587eb01da) (w 0x24050879b113e 0x1244065856f07e6 0x6a058c5b10143 0x6e42388a10ae6)) (q (w 0x80a070c3ed02b1 0x1ca2053c0a7102e 0x24643ae878b023e 0x47a053c0a70532) (w 0x29c38b87350e72 0x44c101843e814f 0xc400284cf1372 0x29e0398471014e)))) (q (q (q (w 0x1e4c396811f0ec1 0x15ea053c5c7014e 0x32c05381470032 0x170c25e8550814f) (w 0xcec0e985d30b8a 0x23d442385a681db 0xe64039844306c6 0x6412482031096)) (q (w 0x1cc19d80ed03c6 0x644563811281db 0x3b62e380cb01da 0x3b43c9811f0411) (w 0x38607081cc81db 0x80c425857b028d 0x3e45a1858c81f3 0x26ac2c640f98196))) (q (q (w 0x3b406580f90e52 0x47a053c073014e 0x1d9a076c7310f36 0xabc075815d0992) (w 0xa1c04980130e96 0x1f7402b8341067e 0x1b442a487af00ee 0x1cc42a1833b0032)) (q (w 0xc0c2d6874a81f3 0x150c07c811d85ea 0xf0c028801281f3 0x4e19f8287041e) (w 0x10444e84d90ecd 0x10404587ae8083 0x24c009850714ce 0x1d941a0833f02fe))))) (q (q (q (q (w 0x19843a5803101da 0x64368879b01f2 0x12404140138e62 0x22414286c11506) (w 0x15c0ec81e30eae 0x10bc3d7802308e2 0x22742eb81108083 0x47428380370082)) (q (w 0x1d2c01884470026 0x3b43b280f90cc2 0x1fac39880190da2 0x4e03980a70f36) (w 0xa84088859b0155 0x6c41a440418a0e 0xa9c072809b087a 0xc6c085887d1536))) (q (q (w 0x185a024c3230da2 0x77c4e286f5119e 0xac418783110586 0x1043ee80490eca) (w 0xb3419186d11126 0x2aa4009877d0f36 0xa6a020c7eb0a0e 0xabc28382bd04b6)) (q (w 0x22cc0ac4049888e 0x1460ad8461036a 0x65420680990535 0x111c02486a900a2) (w 0x33c1578507073e 0x3bc03a86a88093 0x1243ee8905071e 0x1e6c44985ed0bce)))) (q (q (q (w 0x2aa43e980130efa 0xb0c0ef880d0a0e 0xb3a024c7eb055e 0xfb422040758532) (w 0x18640d2808305ba 0x1b4403a87dd08ca 0x76405787650092 0xabc40688250586)) (q (w 0x1df43cd80410e96 0x1f4c1cf87eb0026 0x20c01482148083 0x3c42328619034a) (w 0xa403a87dc8053 0xabc41282c303b2 0x4c3be83230e96 0xc46d40298fd6))) (q (q (w 0xab40ef8313123e 0xabc487890501de 0xa9411840499126 0xac416282c31202) (w 0x1243a585e90eca 0x4c3be879b0fba 0x10401486d10fd6 0x1bd2024c39f0fa6)) (q (w 0x217203ac30f0622 0x8435486f509de 0x1d43b285e90e96 0xb1406780510476) (w 0xe542f380130efa 0x224c0ef85f30c9a 0xe7c3e980290da2 0x111c3cd87eb03ce)))))) (q (q (q (q (q (w 0x1d2a010c0410092 0xac415787650bd2 0xa401082c28053 0x86009877d0082) (w 0x2bc17a81a70ec9 0x6b43a580f10692 0x374160832303c6 0xd9c53b86d114da)) (q (w 0x1df43cd80210c3e 0x1b42010c7eb0026 0x10607889910e22 0x1d92024c7110f5d) (w 0x1d617a831d0462 0x141c29982990721 0x15409d820d0e96 0x1d2a02ac1f90f5e))) (q (q (w 0xd2417a832510ba 0x87c0fc80550342 0x3c40ec87af0ab6 0x19403a405583c6) (w 0x56c0da81590692 0x1f4c078879b00aa 0x1ebc0ec82c50082 0x33c3ac864d03c6)) (q (w 0x1e6c16280490da2 0x78c07881df03b2 0x46402a40418efa 0x193436883490f86) (w 0xc8c530831b0416 0xad43b2874b0be6 0x3c402082b1055e 0x1e6c0f181e703be)))) (q (q (q (w 0xc5436840418efa 0xb0c01188cb055e 0x4c3be80210082 0x7e418b40218fd6) (w 0x11ac09380e5123e 0x15c0d582990fba 0x1a9a020c3230e96 0x2b8c3b240498152)) (q (w 0xc8c368891b087a 0x1d61c881fa80ab 0x17a044c4f10ec9 0xc0c447405f8816) (w 0x24e018874b0112 0x17c447b840d0ee1 0x2aa4406863701c6 0x11443988429121e))) (q (q (w 0x1d2c18082d303fa 0xa841c781f905c2 0x1e6c08780930b06 0x944288801305ea) (w 0x1cc2049c5430a0e 0x24c36880998032 0x11a40e184568127 0x29e01c803c8137)) (q (w 0x1b2054c64301d1 0xae12c82550056 0x32c2bb823f0421 0x4c13c83c90efa) (w 0xf4c39b406d87ee 0x1dd43be80cb0532 0xb82036c01300da 0x5bc17140ab833a))))) (q (q (q (q (w 0x3a60de894a81c7 0x1f8a076c1b10105 0x52c0d081b10526 0xe456280a681f3) (w 0x42e07782d8814f 0x56202ec05d04c1 0x1cb208ec20100d6 0x75c065849b120e)) (q (w 0x174a08fc5c5162a 0x1f3c2e28b15097a 0x47e4ed85c3023e 0xc0406380d90745) (w 0x49e013880d121e 0x38208fc11f0fd5 0x24ea070c15b08ba 0x29a0a3c1b50326))) (q (q (w 0x28d2053c2a9047e 0x3bc482838f0d96 0x3940fc87bc829f 0x38e0b780e305c2) (w 0x25a2083c1c3020d 0x5bc1704151831a 0x179431281e882bb 0x27bc00f850b029a)) (q (w 0x1524560851d0a2a 0x11dc070401f86ce 0x722070c15b035e 0x90c368414d833a) (w 0x206040810682df 0x138a083c1830299 0x2600482ab00d2 0xaac086810303e5)))) (q (q (q (w 0x11a41c5816d08b2 0x15942ce410382d2 0x2ae10580aa821b 0xaaa03ec20f00f9) (w 0x51405e82f102da 0xfe205ec7af0a92 0x45c23984170012 0x23c3ee80bd0013)) (q (w 0x2f6047805b02de 0x26a0a6c1b90f65 0x60c01c80830066 0xe2c0048103029a) (w 0x47c04380bd08d2 0x21c047805b02de 0x2f626487308137 0x1e4420b818302e1))) (q (q (w 0x11cc02b83931506 0x5141cc807c829b 0x15fa03ec39f155e 0x15c0338081006e) (w 0x140f1807d0f5e 0x47c043824b0fba 0x111c018824a800b 0x26c047811f000a)) (q (w 0x21c047805b02de 0xde07080058196 0x7fc088810d05d9 0x23ec0fc82530a0e) (w 0x1a1444787650112 0x79c16280c70be6 0x1f741cc890f03be 0x1ebc3cd82af059a))))))) (q (q (q (q (q (q (w 0x40c019803880b7 0xdc004805b0172 0x14043811f0e62 0xde264811e8013) (w 0x2608f80bd0011 0x1d2c22e80ab0249 0x2643688009000a 0xd3a002c0cb010e)) (q (w 0x3a40be4009836a 0x44c38c405b800a 0x16c0d4800480cf 0x16e4808764800b) (w 0x174a004c0f10011 0x1dc3ba407d83e2 0x20602586c080ef 0x26e3be80d50009))) (q (q (w 0x1e6c013888f0111 0x1b02044c731059a 0x11c107819b0796 0x11e01884470072) (w 0x99c0cc81870ecd 0x24c0888341067e 0x76403140938a0e 0x150c04987af0046)) (q (w 0x1d2c0188731008e 0x1b4404d842f0112 0x2643be8005023e 0xdb44fc40478efa) (w 0xf2c0f6818e80c7 0x202c0234089841e 0x27e424c801e808f 0x1db200fc36700de)))) (q (q (q (w 0x5743b2406f80ee 0x2f43a5820f1022 0x1cc421781e3003a 0x15bc0e7401d81aa) (w 0x202c00e40779142 0x160238005023e 0xed200ec89b00fd 0x8a023c3bb047a)) (q (w 0x202c3be40238902 0x14c1134005800a 0x27c393405385b6 0x1cc4480828e80ff) (w 0x5f2049c11f1016 0x2661a583530362 0x26e15b83090ef5 0x126541864f0091))) (q (q (w 0x4aa05ec1a101d9 0x12602b82130092 0x39407783970fb9 0x3860788128818f) (w 0x24c00280f10131 0x3a602a874a8133 0x10a005c00b159d 0xe24368404380e2)) (q (w 0xa8a038c0051016 0x1403880df0326 0x202c04c87310126 0x202421885be800b) (w 0x47c2a18507055e 0x7dc20c8a2880e3 0x15c023840900e2 0x2abc1b1876d0ab6))))) (q (q (q (q (w 0x78c450856f10ce 0x11e00280cb023e 0x1cdc48981350ed9 0x80c42587750532) (w 0x1df40658047011e 0x47a023c0050026 0x11c19180f3104a 0x15fc080854a808f)) (q (w 0x2dc42d6407180ae 0x4c01b873703ee 0x1043d74093800a 0x106002811f0002) (w 0x1f4c045846500a5 0xaa411f87dd0082 0xc8c04a89530532 0x47c0f18093035a))) (q (q (w 0x1df2020c047000a 0x4c02080cb04c6 0x1dc3634041800a 0x35c0df404783ae) (w 0x15c40cf80470da2 0x10bc450856f0ae6 0x1d6a023c54303c6 0x80c16185c70562)) (q (w 0x22842b780210ba6 0x10400281e3008e 0x24ea023c11f0a86 0x211c3b2836b049e) (w 0x56c23b87af1202 0x78c15788d70fa6 0x14e0da80cb0f36 0x1df4029861712a5)))) (q (q (q (w 0x47c02380cb02de 0x10602080050026 0x47c3be890112a9 0x16a023c0050026) (w 0x11c04a89530bd2 0x104002811f006e 0x10630b874a806f 0x7ea023c24d0d91)) (q (w 0x10242ca84f31426 0x10642ad85b70b62 0xc2c2b785730e42 0x150c06588a1155e) (w 0xaa4002811f013a 0x191c2cb807480a7 0x1c740a085e70f1a 0x27404f87270a0e))) (q (q (w 0xa6408f80130e36 0x16e00287310196 0xefc26584930151 0x27c393871d00b6) (w 0x16e00287310196 0x18e24c857300c5 0x15bc2b8841902c5 0x7940ee83671216)) (q (w 0x1a4c0d0813a80eb 0x1d4390805b0e2e 0x14c0ec81dd03ca 0x150c04f872700c6) (w 0x1cc408f80cb013a 0xdc00280130e36 0x47c2a18092806f 0x132c24a816680b7)))))) (q (q (q (q (q (w 0x36432980638bce 0xb2c200830b0566 0x8c02f8a6f0586 0x47c0f1876900b6) (w 0x8e0028013006e 0x1ebc3e984710091 0x47c2a18549012a 0x18c19b4049800a)) (q (w 0xad41ab857301b2 0x29b41858a450566 0x78c02488250596 0x8c0028481023e) (w 0x4641244023806e 0x46436840498ed2 0x2044023405b8f36 0x1204011805b0166))) (q (q (w 0x1401b811f03c6 0x1c843a481c08047 0x7e42968131062e 0x96c177822d0aca) (w 0xc3c565883913ce 0x1d3418682b70396 0x2742a1871d006e 0x47c009871b0e62)) (q (w 0x11e0118005021e 0x1c6c02383230e2d 0x11e01180050026 0x14c00d85730c89) (w 0x150c38e88a10616 0x4c38d8731013a 0x103a00dc11f000a 0x1fc0c5849b01a2)))) (q (q (q (w 0xdc02386b703ca 0x14e08f80230e62 0x19c18682b70439 0x6c2b9808d0b8e) (w 0x1c7402988a10616 0x1adc0c582e70a0e 0x2742a18037008e 0x14009871b0e62)) (q (w 0xd42029c11f0046 0x81c343868b005e 0x87c551813b009e 0x6c2ad81d9044e) (w 0x4c38d82a90e42 0x2ec08a401b800a 0x942df8609016a 0x9628386530bde))) (q (q (w 0x244c0128597070d 0x19c00d80c900be 0xb9c283871d0b8e 0x1c6c398809d0316) (w 0x1c5c08f80050026 0xdc02386b700a6 0xb3c043401b8046 0x6c011c0050026)) (q (w 0x5bc059811e804b 0x9601280370036 0x94017c0cb0e61 0x4dc05f401b8036) (w 0x962f7878d0c3a 0xde41c82371045 0x11e068818b0c19 0x4cc0db827d0055))))) (q (q (q (q (w 0x8ac0a480e10546 0x1d4c110402b83aa 0x7ec298838d03f2 0x156c23580a50b2a) (w 0x1db43ba81d300ae 0x14039801b0efa 0x13e08f85430a0e 0xd2a029c22b0ea9)) (q (w 0x14c02b855b003a 0x14e166801b109a 0x208c4d981fd00b9 0x279c186867513e6) (w 0x13c029895b1596 0x6c039884d0a0e 0x140a982cd0532 0x1eba027c2af023e))) (q (q (w 0x2740cd87dd05aa 0x1cc00d804f00de 0xd12027c0050532 0x14e2e981f103b2) (w 0x74c0488077014a 0x47c3be876d0492 0x1b4202ec0050036 0x18e4c8805f81b6)) (q (w 0x1f202ec2af00ba 0x92403681d30122 0x18c002801b0efa 0x2134027819f00ba) (w 0xabc002801b00e6 0x238c057874e809f 0x95424881f10472 0x6c3be87690ba6)))) (q (q (q (w 0x40ec88e9055e 0x384000c11f000a 0x17608f88e90036 0x152400d87c9003d) (w 0x187c02f401f823e 0x7c2b7800100ba 0x1cc426811f009e 0x1762000c01b000a)) (q (w 0x74c26780a50b2a 0x6c3be876d03ee 0x156c00e404f800a 0x1cf404a82a300ae) (w 0x1402783230e96 0x14c289404f8036 0x74c06b8047014a 0x143be876d0492))) (q (q (w 0x254a029c01b109a 0x17c023805d81f2 0x1cc426804f00a6 0x11e000801b000a) (w 0x1df40fb841911dd 0x14c191895280a7 0x23a41b3801f0ade 0x35c102401f823e)) (q (w 0x47c3be824903a6 0x7c02e801b000a 0x6c000804711d2 0x6002811f00e6) (w 0x1cc400fc1d30055 0x7fc38b402b8e36 0x61432486930be2 0x13e41c8817f032a)))))))) (q (q (q (q (q (q (q (w 0x10240fd85311452 0x1c84052832d0b2a 0x124428385430d6e 0x47c0e981d5012a) (w 0x1c6c39880050036 0xae00d884d0056 0x12444f181eb13ad 0x47c00d81d303aa)) (q (w 0x4015871b0e62 0x7a000c00500e6 0x1a4c3a1401f81e2 0x1d6c27c89e702fe) (w 0xcb42e385950812 0x74c0028073014a 0x23c00d81d50922 0x121c0bd84548057))) (q (q (w 0x1d0c0bf814a808f 0x11c3e58299105a 0x7c015803308f2 0x23c0ea80950922) (w 0x1400d80010fa6 0x136c00587dc8003 0xce405082ab09c6 0x1cc4078841707fe)) (q (w 0x32c30b874b0036 0x954050816a8017 0x202412781d9046a 0x6c07880cf01be) (w 0x144157811f055a 0x24142eb84528057 0x1f74077838f0222 0xabc3cd85070056)))) (q (q (q (w 0x1b443a580050f5e 0xae08f80cb0e62 0x14606583430f69 0x14e25884150a01) (w 0xd0c02882ab06dd 0x8fc00d846100a6 0x9a411a814280a3 0xf8417a81f90eca)) (q (w 0x1443ee89050216 0x1d2c157800b0056 0x3c400286d10c2e 0xb3c065801b0e62) (w 0x2e0028013010e 0x21a015c11d0d2d 0x146005800500e6 0x8c0b786170bbd))) (q (q (w 0x8e01780510196 0x2e011800b0fc1 0x2a011c06b0d2d 0x14e21780518002) (w 0x56447582030269 0x4aa02ec203035a 0x6b4394846505b6 0x119417a897080bf)) (q (w 0x17c15787dd053e 0x2c0d689530532 0x1b4402880050036 0x2c02e800080bf) (w 0x80c0ea405d80be 0x17c02e86c900c7 0xc8c02ec01b00a6 0x17602e82650da2))))) (q (q (q (q (w 0x17e17e82230d55 0x20a033c0530fa5 0x6840d8813d00be 0x8e011802b02ae) (w 0x2b5a015c55f0ca5 0x8e00d80230b9e 0x145c1b483db0055 0x152428581c7071a)) (q (w 0x131c3d7870108be 0x96c11780e501ce 0x2b2c4118839006e 0x8c3b2830d13ce) (w 0xab414c87dd00a6 0x1cc4002800b055e 0x17408f80670e96 0xae2a180208047))) (q (q (w 0x47c39880050046 0x8c00d80f88047 0x6c03180008047 0x1e6c000c0230016) (w 0x43c3801b00c6 0x4c3be400180a6 0x1b82011c001000a 0x1401182030026)) (q (w 0x14c000808f0036 0xe6422785d88003 0x8e0448447099e 0x1c9c01bc09f0e61) (w 0x1aa442e405d80a6 0x8843d781f9007e 0x182c01d823f018e 0x15f407a81d90236)))) (q (q (q (w 0x77c2f3805305ce 0x47c15782ad058e 0x62c002811501ce 0x3c400080cf0016) (w 0x14e368801b0e96 0x17e00085c701bd 0x14c06d805d00a6 0x2c002804900ba)) (q (w 0x2a024c05d0002 0x6000800500b6 0x124000805f025d 0x82000c05100ba) (w 0x47c02687af0a92 0x2c14c87dd000a 0x1408f802b000a 0x6c0ba40218e96))) (q (q (w 0x82015c005055e 0xdc000801b003e 0x171c015874e803f 0xdc00f87370efa) (w 0x7c1918000803f 0x7dc10780228043 0xb3400580050036 0x8e0108001003e)) (q (w 0x7dc489884d009d 0x7c16680210046 0x400580050036 0x4c002400180a2) (w 0x1e6c48182b8800b 0x438e835d06b6 0x1615d8001800a 0x412005c1550ec9)))))) (q (q (q (q (q (w 0x1682009c00100f2 0x200dc0010072 0x1564000401f9032 0x8e1bc80008043) (w 0x2015c3770001 0x22b400040378aae 0x13629280008093 0x2027c5210001)) (q (w 0xdfc00040518706 0x1761be800080a7 0x202fc1f50001 0x148c000406783de) (w 0x1b62ba800080d7 0x2037c2810001 0x9dc000407382c2 0x1de510800080eb))) (q (q (w 0x203cc89f0001 0x2bdc000407d927a 0x20e262800080ff 0x2043c9430001) (w 0x3dc000408985ae 0x11602280008117 0x2046c9110001 0x18140004091875e)) (q (w 0x25612280008127 0x204cc3fb0001 0x3ec000409d8f1e 0x2961648000813f) (w 0x2006c00d0001 0xd3400040a38146 0x2be4a280008153 0x2030c0610001)))) (q (q (q (w 0x30c00040b384d6 0x55434b87648003 0x2d63a5823f0166 0x2d205dc0190ef9) (w 0x3401e40bf80ea 0x30e01c823f001b 0x1cc400c80a70ef9 0x2fe03a80bf0da2)) (q (w 0x110a063c0130491 0x4c3be40c980a2 0x31c39880bf0032 0x2fa00cc075017e) (w 0x18200cc0190036 0x6605a80190132 0xe411f80b30079 0x24200cc0750032))) (q (q (w 0xfac12e401b8146 0x1744005403d80e6 0x1c5a005c23f0e96 0x2da039c7190272) (w 0x1e6c3a587650902 0x1ce00c80730fa6 0x6e00582ab0035 0x35c40481d90121)) (q (w 0x1f4c368874b0e62 0x7e440f40918032 0x24ec17a831d10ba 0x12040d6823f0167) (w 0x643e9874b0e62 0x6e00d80730122 0x6a039c3630099 0x1df2005c00b00f2))))) (q (q (q (q (w 0x24600c801b81aa 0x2c05ac0970ef9 0x8fc03b400b8032 0x29c03a800a80ef) (w 0xae015804c8017 0x2e03a800b0121 0x1902048c9910da1 0x1cec2ed8085045e)) (q (w 0x76c49d82f5063a 0x35c0da880903c2 0x1e6c0b7874b010b 0x1400c87310fa6) (w 0x1600582cf0016 0x29e38b81550e31 0x29c3e985df02dd 0x1411f80190016))) (q (q (w 0x6405a800b059e 0x1401c800c800b 0xa44a34005847e 0x25c00287d30efa) (w 0xf2002c0190e62 0x14061400d8092 0x4c002c00b0196 0x30c00c80110efa)) (q (w 0x4603880608017 0x2a009c4b9127d 0x1603b80050022 0x1f2005c0230885) (w 0x2e005837300f2 0x28c01082710055 0x2e00587d28023 0x312008c0110d2d)))) (q (q (q (w 0x1e3401285fd0086 0x1aa00cc4990e8a 0x78400c843b06c6 0xbac40489b503b6) (w 0x1ed200cc55d01ae 0x1cc43a580190002 0x841cf879b0da2 0x22dc3a540018ba2)) (q (w 0x40ec86d10e62 0x24ea000c0110016 0x4618d8a9b017a 0x26143b240018002) (w 0x2c36887310033 0xaa400e40018002 0x1401080571276 0x60008323035a))) (q (q (w 0x1a401a82831275 0x28403c806d09ce 0x1420b833902e6 0x3a2000c001036a) (w 0x1b4439880010f46 0x1f4c06e85348017 0xc8c39880010132 0x102005c00b003b)) (q (w 0x2c36880cf101a 0x25400e87310002 0x48c02c82208003 0x974028825500ca) (w 0x402480890146 0x2b82005c0050552 0x2dc3b280450b9e 0x254c3cd80370016))))))) (q (q (q (q (q (q (w 0x76398805b0e62 0xe142328047087d 0x7400280010066 0x28c01b800c803b) (w 0x1f4a006c00101e2 0x30200ec075003a 0xd7c084800f027e 0x2b84064844300a6)) (q (w 0xac416181d9015e 0x24c00887650fba 0xdc15487af1226 0x1400e80010e62) (w 0x74191873100b6 0x32007c0750fa6 0x3cc4c8401d885e 0x1cc424086d10043))) (q (q (w 0x643684023801e 0x3c398805b0022 0xfac12b40118046 0x28c0448049043e) (w 0x1400080370552 0x3c0088323085e 0x1d9401b80b28033 0x1d2c24081ad016e)) (q (w 0x6419187310f36 0x3e03a8011001e 0xdc005c00b0019 0x7c052841e801b) (w 0x401b80a30116 0x4600e87d30092 0x2b8401f82e91519 0x76c2f580af0136)))) (q (q (q (w 0x243c44981d903c2 0x1e6c2a3888f0eca 0x1d2c00287d30da2 0x400887af001e) (w 0x1cc407980910e62 0x1b443d1874a8023 0x4600887310033 0xaa41a880d30179)) (q (w 0x3c0c68001006e 0x154398401d8022 0x68a008c011003a 0xaa41a8807b0302) (w 0x760028001006e 0x7403d81830d4d 0x1400080370552 0x441918011001e))) (q (q (w 0x784457400f80ea 0x1a1c005401181b2 0x107401b80e10012 0x2bc0d140098116) (w 0x76033809c8017 0x2200fc00f005d 0x10741b84009801e 0x1b0c067808b101a)) (q (w 0xec03740238002 0x22c1b18409075a 0x8c012c5470112 0x260028009001e) (w 0x400480250f4d 0xd42004c005003e 0x28c19185b10016 0x3c400481bb006e))))) (q (q (q (q (w 0x26002800f0092 0x1d9430b808512a5 0x1b443e980d7103a 0x7c0bb80cb033e) (w 0x62004c009001e 0x3c30b800f0196 0x32c3ee801f0012 0x2600782cf001e)) (q (w 0xe3c157873f1209 0xdd43a580ef0a8e 0x430b873102de 0x24002800f0196) (w 0x1c7a004c00f059e 0x2e05c816902da 0x53a00cc00f028d 0x1f740b280030d06))) (q (q (w 0x224c00581e103b6 0xaa401080a911ea 0x1e6c019800d006e 0x6431687650e96) (w 0x1ebc2a387310012 0x3c0b780750002 0x32c29a4001800a 0x3c0b7802f019e)) (q (w 0x240a840018002 0x600782cf0002 0x2de2001c013146d 0x22403783630076) (w 0x2ec3984009800a 0x3603a800b8002 0x1df2007c0010492 0x1b42009c00100ea)))) (q (q (q (w 0x151c004400b8016 0x3c4054009800a 0x741af400b8016 0x20c07f82250882) (w 0x2c04c803308ca 0x78400b400f800a 0x3600683a9165a 0x2b5c004884b0fb9)) (q (w 0x1ebc01b80a3010e 0x26005809900c6 0x2c04c80750f5d 0x3341c78b50802f) (w 0x287400782ff0fba 0x1e6c013890f101a 0x2d443a8400f800a 0x1d94408881d03c2))) (q (q (w 0xc41c7891301c6 0x1e6c01b800f0e96 0x4c2a380090e62 0x1d40058005002e) (w 0xdc051804e8013 0x443a8400f8092 0xc448980e30eca 0x23dc53781270e96)) (q (w 0x1e6c04c87af0a8e 0x2400780130e62 0x2603a800b000a 0x2c004833d0139) (w 0x46000877c801f 0x2c2007c037001d 0x1d2c09282970b4a 0x10fc220807f121e)))))) (q (q (q (q (w 0xdc00781d90e62 0x2c004833d08ba 0x23a004c0090196 0x6a007c0090002) (w 0x882000c0010012 0x28c025802d04ae 0x22a009c00b000a 0x400980178436)) (q (w 0x12401b81170112 0xd7a000c0750012 0x45c044809f065e 0x6000800b006e) (w 0x12c239805d0a99 0x11cc02b868d0016 0x8a427240138016 0x6bc234838b02d2))) (q (q (w 0x23402640198016 0x34001836308f6 0x17dc00c87dd071e 0x57c44a86731256) (w 0x5402f890f03b6 0x1b042a3895b055e 0x4c1ba879b0e96 0x140078037012e)) (q (w 0x53400540138012 0x3403c8072802b 0x24ac26e85f708f6 0xe3c07587070ce6) (w 0x1f740af88950842 0x256c487801903c2 0x1d2c1ba82af0a8e 0x71403380150f36)))) (q (q (q (w 0x1404b80370026 0x4406a8009001e 0x600480010e62 0x1e4407280810241) (w 0xe3c2638107127e 0x54210812d0e0e 0x35404b8031013e 0x24002800f0016)) (q (w 0x603a80010022 0x4b4071881d0ec9 0x1401880150432 0x5c04440138016) (w 0x11a407f40178012 0x1c00b40198016 0x2400880d50002 0x11ec03c804c800f))) (q (q (w 0x19c4006800306c6 0x78449585e70bee 0xe3c16181d903b6 0xdd43ee82af0a8e) (w 0xcc00c879b0e96 0x25c0568037002a 0x1cc40048005001e 0x4406a8001000e)) (q (w 0x97c09040038012 0x2ac17181af032e 0x3c005801301ba 0xc07e8731012e) (w 0x2c000801101aa 0x750012 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h28 h30 h44 h56 h58 h59 h60 h62 h64 h74 h84 h92 h94 h120 h122 h125 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u61 := (R u125 Z3105 125)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u90 := (R (R (R (R (R Z1337 u74 74) u89 89) u92 92) u94 94) u122 122)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475727 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z938 u3 3) u20 20),(R u101 (R u71 Z1988 71) 101),Z3373⟩,⟨(R u71 Z330 71),(R u71 Z1172 71),(R u37 Z2285 37),Z3823⟩,⟨Z525,Z1559,(R Z2485 u128 128),Z4004⟩,⟨Z761,Z1756,(R u120 Z2791 120),Z4079⟩⟩,⟨⟨(R u1 Z44 1),(R u84 Z1019 84),(R u57 Z2067 57),Z3471⟩,⟨(R u71 Z366 71),Z1222,(R Z2353 u62 62),Z3919⟩,⟨(R (R Z593 u74 74) u92 92),Z1583,(R (R Z2589 u113 113) u122 122),(R Z4022 u90 90)⟩,⟨Z787,Z1819,(R u120 Z2833 120),Z4102⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),Z1076,(R (R (R Z2167 u74 74) u105 105) u122 122),Z3613⟩,⟨(R (R (R Z436 u74 74) u89 89) u105 105),Z1296,Z2374,Z3947⟩,⟨Z637,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2647,Z4040⟩,⟨Z808,(R u37 (R Z1888 u5 5) 37),(R u125 (R u121 Z3132 121) 125),Z4123⟩⟩,⟨⟨(R Z269 u5 5),(R u7 Z1132 7),Z2250,Z3703⟩,⟨Z461,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2409,Z3967⟩,⟨(R u7 Z719 7),(R u101 (R u65 Z1698 65) 101),(R u37 Z2710 37),Z4059⟩,⟨Z881,(R u37 Z1913 37),(R (R Z3262 u123 123) u128 128),Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u84 Z947 84),Z2011,Z3385⟩,⟨(R u7 Z337 7),Z1184,(R u125 (R u101 Z2310 101) 125),Z3866⟩,⟨Z535,Z1564,(R u57 Z2493 57),Z4008⟩,⟨Z770,Z1761,(R u120 Z2795 120),Z4086⟩⟩,⟨⟨(R u65 Z65 65),Z1023,(R u57 Z2080 57),Z3500⟩,⟨(R u71 Z370 71),(R u120 (R u84 Z1226 84) 120),Z2359,Z3926⟩,⟨(R Z597 u92 92),Z1588,Z2600,(R Z4026 u90 90)⟩,⟨Z794,(R (R Z1842 u44 44) u164 164),(R u120 Z2839 120),Z4107⟩⟩,⟨⟨Z180,Z1089,Z2183,Z3645⟩,⟨Z447,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2383,Z3951⟩,⟨Z665,(R (R Z1653 u92 92) u94 94),(R u60 Z2661 60),Z4045⟩,⟨(R u1 Z817 1),(R u101 Z1892 101),(R u125 (R u121 Z3142 121) 125),Z4131⟩⟩,⟨⟨Z290,(R u7 Z1141 7),Z2256,Z3743⟩,⟨Z497,(R (R Z1393 u89 89) u123 123),Z2420,Z3971⟩,⟨(R u7 Z725 7),Z1727,(R u101 Z2729 101),Z4065⟩,⟨(R Z885 u20 20),(R u101 Z1933 101),Z3321,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z958,(R Z2035 u56 56),Z3412⟩,⟨(R u7 Z341 7),(R u84 Z1209 84),Z2329,Z3902⟩,⟨Z557,Z1569,Z2541,Z4012⟩,⟨Z774,(R Z1787 u3 3),Z2799,Z4090⟩⟩,⟨⟨(R Z87 u74 74),(R Z1046 u5 5),Z2126,Z3506⟩,⟨(R u1 Z392 1),(R u57 Z1242 57),Z2366,Z3938⟩,⟨Z605,Z1592,(R (R Z2616 u59 59) u179 179),(R (R Z4032 u62 62) u90 90)⟩,⟨Z798,Z1865,(R (R u120 Z2907 120) u128 128),Z4113⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1102 u30 30) u150 150),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3663⟩,⟨Z453,Z1355,Z2389,(R Z3958 u62 62)⟩,⟨(R (R Z678 u30 30) u142 142),(R (R Z1657 u92 92) u128 128),(R u120 (R u84 Z2680 84) 120),Z4051⟩,⟨(R u65 Z840 65),(R u101 Z1899 101),(R u125 (R u121 Z3150 121) 125),Z4135⟩⟩,⟨⟨(R u7 Z304 7),(R u7 Z1148 7),Z2264,Z3752⟩,⟨Z509,(R (R (R Z1472 u30 30) u61 61) u157 157),Z2450,Z3975⟩,⟨(R u71 Z739 71),Z1734,Z2760,Z4069⟩,⟨(R u84 Z902 84),(R u101 Z1938 101),Z3325,(R Z4167 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u84 Z1002 84),Z2055,Z3427⟩,⟨(R Z360 u136 136),(R u120 Z1217 120),Z2340,Z3910⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1579,(R (R Z2565 u58 58) u178 178),(R Z4018 u90 90)⟩,⟨Z778,Z1813,Z2821,Z4094⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1058,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3547⟩,⟨(R u1 Z401 1),(R u57 Z1250 57),Z2370,Z3943⟩,⟨(R Z625 u5 5),Z1605,(R (R Z2642 u113 113) u123 123),Z4036⟩,⟨Z802,Z1869,(R u57 Z2926 57),Z4118⟩⟩,⟨⟨Z189,(R Z1126 u94 94),(R (R Z2219 u105 105) u123 123),Z3689⟩,⟨Z457,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2401,Z3963⟩,⟨(R (R Z704 u74 74) u94 94),(R u37 (R u1 Z1672 1) 37),(R u84 Z2689 84),Z4055⟩,⟨Z864,(R u37 Z1907 37),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z4141⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1163 71),(R Z2275 u124 124),Z3757⟩,⟨(R Z519 u3 3),Z1555,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4000⟩,⟨(R u71 Z748 71),Z1752,(R u120 Z2783 120),Z4073⟩,⟨Z917,(R u37 (R u7 Z1962 7) 37),Z3352,Z917⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z940 u3 3) u20 20),(R u101 (R u71 Z1997 71) 101),Z3375⟩,⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1175 71),(R u37 Z2287 37),Z3824⟩,⟨Z526,Z1560,(R Z2486 u128 128),Z4005⟩,⟨Z764,Z1758,(R u120 Z2792 120),Z4080⟩⟩,⟨⟨(R u1 Z45 1),(R (R u84 Z1020 84) u92 92),(R u57 Z2070 57),Z3472⟩,⟨(R u71 Z367 71),(R u120 Z1223 120),(R Z2354 u62 62),Z3920⟩,⟨(R Z594 u74 74),Z1584,(R (R Z2591 u113 113) u122 122),(R Z4023 u90 90)⟩,⟨Z788,Z1822,(R u120 Z2834 120),Z4103⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),Z1077,(R (R (R Z2168 u74 74) u105 105) u122 122),Z3632⟩,⟨Z443,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2375,Z3948⟩,⟨(R Z649 u69 69),(R (R (R Z1630 u30 30) u64 64) u160 160),(R u60 Z2649 60),Z4041⟩,⟨Z809,(R u101 Z1889 101),(R u125 (R u121 Z3136 121) 125),(R Z4128 u62 62)⟩⟩,⟨⟨Z284,(R u7 Z1135 7),Z2251,Z3704⟩,⟨Z462,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2411,Z3968⟩,⟨(R u7 Z720 7),Z1712,(R u37 Z2712 37),Z4060⟩,⟨Z882,(R u37 Z1915 37),Z3317,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u84 Z948 84),Z2022,Z3386⟩,⟨(R u7 Z338 7),Z1196,(R u101 Z2311 101),Z3868⟩,⟨Z538,Z1565,(R u57 Z2497 57),Z4009⟩,⟨Z771,Z1763,Z2796,Z4087⟩⟩,⟨⟨(R u65 Z67 65),Z1025,(R u57 Z2083 57),Z3501⟩,⟨Z386,(R u120 (R u84 Z1227 84) 120),Z2361,Z3928⟩,⟨(R (R Z598 u74 74) u92 92),Z1589,Z2606,(R Z4027 u90 90)⟩,⟨Z795,(R (R Z1843 u44 44) u164 164),(R u120 Z2841 120),Z4108⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z1097 u30 30) u150 150),Z2185,Z3647⟩,⟨Z450,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2385,Z3953⟩,⟨(R (R Z673 u30 30) u142 142),(R (R (R Z1654 u92 92) u94 94) u128 128),(R u120 Z2674 120),(R Z4048 u62 62)⟩,⟨(R u1 Z823 1),(R u101 Z1895 101),(R u125 (R u121 Z3143 121) 125),Z4132⟩⟩,⟨⟨Z293,(R u7 Z1143 7),Z2258,Z3745⟩,⟨Z499,Z1447,Z2432,Z3972⟩,⟨(R Z728 u143 143),Z1728,(R u125 (R u101 Z2734 101) 125),Z4066⟩,⟨(R Z887 u20 20),(R u101 Z1934 101),Z3322,(R Z4156 u62 62)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z969,(R u120 Z2049 120),Z3417⟩,⟨(R u7 Z342 7),Z1210,Z2330,(R Z3904 u90 90)⟩,⟨(R (R Z567 u28 28) u140 140),Z1571,Z2560,(R Z4015 u62 62)⟩,⟨Z775,(R Z1788 u3 3),Z2804,Z4091⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1049 u5 5),Z2135,Z3519⟩,⟨(R u1 Z395 1),(R u57 Z1244 57),Z2367,Z3939⟩,⟨Z609,Z1597,(R (R Z2618 u59 59) u179 179),(R Z4033 u90 90)⟩,⟨Z799,Z1866,(R (R u120 Z2909 120) u128 128),Z4114⟩⟩,⟨⟨Z185,(R Z1123 u94 94),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3665⟩,⟨Z454,Z1358,Z2392,Z3959⟩,⟨(R (R Z699 u74 74) u94 94),(R (R (R Z1658 u92 92) u94 94) u128 128),(R u84 Z2683 84),Z4052⟩,⟨(R u65 Z843 65),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3210 u94 94) u122 122) u128 128),(R Z4138 u62 62)⟩⟩,⟨⟨(R u7 Z314 7),(R u7 Z1149 7),Z2267,Z3753⟩,⟨Z512,(R (R Z1473 u61 61) u157 157),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3978 u62 62)⟩,⟨(R u71 Z740 71),Z1735,Z2772,Z4070⟩,⟨(R u84 Z903 84),(R u101 Z1939 101),Z3327,(R u84 Z903 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u84 Z1006 84),(R u120 Z2056 120),Z3445⟩,⟨(R u71 Z362 71),(R u84 Z1219 84),Z2342,Z3913⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1580,(R (R Z2566 u58 58) u178 178),(R Z4019 u90 90)⟩,⟨Z779,Z1814,Z2824,(R Z4099 u62 62)⟩⟩,⟨⟨Z141,Z1060,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3548⟩,⟨(R u1 Z402 1),(R u57 Z1251 57),Z2371,Z3944⟩,⟨Z626,Z1606,(R Z2643 u113 113),Z4037⟩,⟨Z803,Z1870,(R u57 Z2927 57),Z4120⟩⟩,⟨⟨Z261,(R Z1127 u94 94),(R (R Z2220 u105 105) u123 123),Z3690⟩,⟨Z458,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2404,Z3964⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1677 1) 37),(R u120 (R u84 Z2692 84) 120),Z4056⟩,⟨Z869,(R u37 Z1908 37),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z4142⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1167 71),Z2276,Z3818⟩,⟨Z520,Z1556,Z2462,Z4001⟩,⟨(R u71 Z749 71),Z1753,Z2784,Z4074⟩,⟨Z928,(R u37 (R u7 Z1971 7) 37),Z3353,Z928⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u84 Z944 84),(R u101 (R u71 Z1999 71) 101),Z3382⟩,⟨Z334,Z1177,(R u37 Z2291 37),Z3825⟩,⟨Z529,Z1562,(R Z2487 u128 128),Z4006⟩,⟨Z765,Z1759,(R u120 Z2793 120),Z4083⟩⟩,⟨⟨(R Z61 u130 130),(R (R u84 Z1021 84) u92 92),(R u57 Z2074 57),Z3488⟩,⟨(R u71 Z368 71),(R u120 Z1224 120),Z2356,Z3922⟩,⟨(R (R Z595 u74 74) u92 92),Z1585,(R Z2593 u122 122),(R Z4024 u90 90)⟩,⟨Z790,Z1831,(R u120 Z2836 120),Z4105⟩⟩,⟨⟨Z178,Z1080,(R (R Z2169 u74 74) u122 122),Z3635⟩,⟨Z444,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2376,Z3949⟩,⟨Z652,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2650,Z4043⟩,⟨Z811,(R u101 Z1890 101),(R u125 (R u121 Z3137 121) 125),(R Z4129 u62 62)⟩⟩,⟨⟨Z287,(R u7 Z1137 7),Z2253,Z3706⟩,⟨Z493,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2414,Z3969⟩,⟨(R u7 Z722 7),Z1724,(R u37 Z2716 37),(R Z4063 u62 62)⟩,⟨Z883,(R Z1931 u166 166),Z3318,(R Z4151 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u84 Z950 84),Z2029,Z3388⟩,⟨(R u7 Z339 7),(R (R Z1205 u20 20) u56 56),(R u101 Z2317 101),Z3896⟩,⟨Z540,Z1566,(R u57 Z2499 57),Z4010⟩,⟨Z772,Z1765,Z2797,Z4088⟩⟩,⟨⟨(R u65 Z68 65),Z1028,Z2086,Z3503⟩,⟨Z387,(R u120 Z1228 120),Z2362,Z3930⟩,⟨Z599,Z1590,Z2613,(R Z4028 u90 90)⟩,⟨Z796,(R (R Z1844 u44 44) u164 164),Z2858,Z4109⟩⟩,⟨⟨Z182,(R (R Z1098 u30 30) u150 150),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3651⟩,⟨Z451,Z1341,Z2386,Z3954⟩,⟨(R (R Z675 u30 30) u142 142),(R (R (R Z1655 u92 92) u94 94) u128 128),(R u84 Z2677 84),Z4049⟩,⟨(R u1 Z825 1),(R u101 Z1896 101),(R u125 (R u121 Z3144 121) 125),Z4133⟩⟩,⟨⟨(R Z295 u69 69),(R u7 Z1145 7),Z2260,Z3746⟩,⟨Z500,(R (R (R Z1469 u30 30) u61 61) u157 157),Z2435,Z3973⟩,⟨(R u71 Z733 71),Z1729,(R u101 Z2742 101),Z4067⟩,⟨(R u84 Z891 84),(R u101 Z1936 101),Z3323,(R Z4160 u62 62)⟩⟩⟩,⟨⟨⟨Z35,(R u84 Z999 84),(R u120 Z2051 120),Z3424⟩,⟨(R u7 Z343 7),(R u84 Z1213 84),Z2333,Z3906⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1572,(R (R Z2562 u58 58) u178 178),Z4016⟩,⟨Z776,(R Z1791 u3 3),Z2806,Z4092⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1051,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3524⟩,⟨(R u1 Z396 1),(R u57 Z1245 57),Z2368,Z3941⟩,⟨(R Z621 u5 5),Z1598,(R (R Z2619 u59 59) u179 179),Z4034⟩,⟨Z800,Z1867,(R (R u120 Z2910 120) u128 128),Z4115⟩⟩,⟨⟨(R u84 Z186 84),(R Z1124 u94 94),(R (R Z2217 u105 105) u123 123),Z3666⟩,⟨Z455,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2394,Z3961⟩,⟨(R (R Z701 u74 74) u94 94),Z1659,(R u120 Z2685 120),Z4053⟩,⟨(R u65 Z849 65),Z1905,Z3211,Z4139⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u71 Z1158 71),(R Z2270 u124 124),Z3754⟩,⟨(R Z514 u3 3),Z1553,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3979⟩,⟨(R u71 Z745 71),Z1749,(R u120 Z2780 120),Z4071⟩,⟨(R u84 Z906 84),(R u101 Z1940 101),Z3328,(R u84 Z906 84)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R u84 Z1017 84) u92 92),(R u120 Z2057 120),Z3446⟩,⟨(R u71 Z364 71),(R u84 Z1220 84),Z2344,Z3914⟩,⟨Z579,Z1581,(R (R Z2567 u58 58) u178 178),(R Z4020 u90 90)⟩,⟨Z780,Z1817,(R Z2829 u56 56),(R Z4100 u62 62)⟩⟩,⟨⟨Z156,(R Z1073 u69 69),(R (R Z2164 u105 105) u122 122),Z3550⟩,⟨(R u1 Z405 1),(R u57 Z1253 57),Z2372,Z3945⟩,⟨Z631,Z1614,(R (R Z2644 u113 113) u123 123),Z4038⟩,⟨Z804,(R u37 Z1883 37),(R u57 Z2928 57),Z4121⟩⟩,⟨⟨Z264,(R Z1128 u94 94),(R Z2221 u123 123),Z3696⟩,⟨Z459,Z1384,Z2406,Z3965⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1678 1) 37),Z2700,Z4057⟩,⟨Z871,(R u37 Z1910 37),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R Z4145 u62 62)⟩⟩,⟨⟨(R u71 Z327 71),(R u71 Z1169 71),(R u37 Z2278 37),Z3820⟩,⟨Z522,Z1557,(R Z2482 u128 128),Z4002⟩,⟨(R u71 Z751 71),Z1754,Z2788,(R Z4077 u62 62)⟩,⟨Z932,(R u37 (R u7 Z1973 7) 37),Z3359,Z932⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u84 Z945 84),(R u101 (R u71 Z2000 71) 101),Z3384⟩,⟨(R u7 Z336 7),Z1182,(R u101 Z2304 101),Z3854⟩,⟨Z531,Z1563,(R u57 Z2490 57),Z4007⟩,⟨Z768,Z1760,(R u120 Z2794 120),Z4085⟩⟩,⟨⟨(R u65 Z64 65),(R (R u84 Z1022 84) u92 92),(R u57 Z2076 57),Z3495⟩,⟨(R u71 Z369 71),(R u84 Z1225 84),Z2358,Z3924⟩,⟨(R (R Z596 u74 74) u92 92),Z1586,Z2594,(R Z4025 u90 90)⟩,⟨Z791,(R (R Z1839 u44 44) u164 164),(R u120 Z2837 120),Z4106⟩⟩,⟨⟨(R u84 Z179 84),Z1088,Z2170,Z3644⟩,⟨Z446,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2382,Z3950⟩,⟨Z653,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u60 Z2655 60),Z4044⟩,⟨(R u1 Z814 1),(R u101 Z1891 101),(R u125 (R u121 Z3138 121) 125),Z4130⟩⟩,⟨⟨Z289,(R u7 Z1139 7),Z2254,Z3742⟩,⟨Z496,(R (R Z1392 u92 92) u123 123),Z2418,Z3970⟩,⟨(R u7 Z723 7),Z1726,(R (R Z2722 u61 61) u181 181),Z4064⟩,⟨Z884,(R u101 Z1932 101),Z3319,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u84 Z952 84),(R Z2034 u56 56),Z3390⟩,⟨(R u7 Z340 7),(R (R Z1207 u20 20) u56 56),(R u125 (R u101 Z2322 101) 125),Z3898⟩,⟨Z546,Z1568,(R u57 Z2503 57),Z4011⟩,⟨Z773,Z1773,Z2798,Z4089⟩⟩,⟨⟨(R u65 Z71 65),Z1032,Z2117,Z3505⟩,⟨(R u1 Z389 1),(R u57 Z1239 57),Z2365,(R Z3936 u62 62)⟩,⟨Z602,Z1591,(R (R Z2615 u59 59) u179 179),(R Z4029 u90 90)⟩,⟨Z797,Z1852,(R (R u120 Z2906 120) u128 128),(R Z4112 u62 62)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z1100 u30 30) u150 150),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3661⟩,⟨Z452,Z1353,Z2388,Z3955⟩,⟨(R (R Z676 u30 30) u142 142),(R (R Z1656 u94 94) u128 128),(R u120 Z2679 120),Z4050⟩,⟨(R u1 Z828 1),(R u101 Z1898 101),(R u125 (R u121 Z3149 121) 125),Z4134⟩⟩,⟨⟨(R Z298 u69 69),(R u7 Z1146 7),Z2262,Z3750⟩,⟨Z503,(R (R (R Z1470 u30 30) u61 61) u157 157),Z2439,Z3974⟩,⟨(R u71 Z736 71),Z1732,Z2753,Z4068⟩,⟨(R u84 Z894 84),(R u101 Z1937 101),Z3324,Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u84 Z1000 84),(R u120 Z2054 120),Z3425⟩,⟨(R u7 Z344 7),(R u120 (R u84 Z1215 84) 120),Z2336,Z3908⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1574,(R (R Z2563 u58 58) u178 178),(R Z4017 u90 90)⟩,⟨Z777,Z1799,Z2817,Z4093⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1054,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3545⟩,⟨(R u1 Z398 1),(R u57 Z1248 57),Z2369,(R Z3942 u90 90)⟩,⟨(R Z623 u5 5),Z1603,(R (R Z2641 u113 113) u123 123),Z4035⟩,⟨Z801,Z1868,(R (R u120 Z2911 120) u128 128),Z4116⟩⟩,⟨⟨(R u84 Z187 84),Z1125,(R Z2218 u105 105),Z3670⟩,⟨Z456,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2395,(R Z3962 u90 90)⟩,⟨(R (R Z703 u74 74) u94 94),(R u37 (R u1 Z1666 1) 37),(R u120 (R u84 Z2686 84) 120),Z4054⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z1906 37),Z3231,Z4140⟩⟩,⟨⟨(R u71 Z319 71),(R u71 Z1161 71),(R Z2274 u124 124),Z3756⟩,⟨(R Z515 u3 3),Z1554,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3999 u90 90)⟩,⟨(R u71 Z746 71),Z1750,(R u120 Z2781 120),Z4072⟩,⟨(R Z915 u90 90),(R u101 Z1941 101),Z3351,(R Z915 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u84 Z1018 84) u92 92),Z2059,Z3469⟩,⟨(R u71 Z365 71),(R u120 (R u84 Z1221 84) 120),Z2347,Z3916⟩,⟨Z581,Z1582,(R (R Z2588 u113 113) u122 122),(R Z4021 u90 90)⟩,⟨Z785,Z1818,(R Z2830 u56 56),Z4101⟩⟩,⟨⟨Z159,(R Z1075 u69 69),(R (R (R Z2166 u74 74) u105 105) u122 122),Z3610⟩,⟨(R Z410 u137 137),(R u57 Z1254 57),Z2373,Z3946⟩,⟨Z632,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2646 u113 113) u123 123),Z4039⟩,⟨Z806,(R u37 Z1885 37),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z4122⟩⟩,⟨⟨Z267,Z1129,(R (R Z2222 u105 105) u123 123),Z3701⟩,⟨Z460,(R (R Z1388 u89 89) u92 92),Z2408,Z3966⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1692 65) 101),(R u37 Z2703 37),Z4058⟩,⟨Z873,(R u37 Z1911 37),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4146⟩⟩,⟨⟨(R u71 Z328 71),(R u71 Z1171 71),(R u37 Z2281 37),Z3821⟩,⟨Z523,Z1558,(R Z2484 u128 128),Z4003⟩,⟨Z758,Z1755,(R u120 Z2790 120),Z4078⟩,⟨Z935,(R u37 (R u7 Z1974 7) 37),Z3372,Z935⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
