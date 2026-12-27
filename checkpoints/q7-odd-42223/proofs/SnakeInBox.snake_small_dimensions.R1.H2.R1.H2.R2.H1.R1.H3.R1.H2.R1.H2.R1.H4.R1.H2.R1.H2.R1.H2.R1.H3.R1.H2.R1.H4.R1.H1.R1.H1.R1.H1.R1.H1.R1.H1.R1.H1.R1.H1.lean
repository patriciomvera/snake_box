import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2376024 : Store4 := (node (node (node (node (node (lf 1161964990027055108) (lf 6107586587) (lf 3178801) (lf 1161964990027055108)) (node (lf 18144022470681) (lf 16040878279) (lf 3391859) (lf 18144022470681)) (node (lf 35738222026781) (lf 132507192107241) (lf 12885426216) (lf 35738222026781)) (node (lf 1925327) (lf 141304359002361) (lf 138551887888456) (lf 1925327))) (node (node (lf 1179785) (lf 51132995575837) (lf 3375433) (lf 1179785)) (node (lf 1867948) (lf 16040960235) (lf 3473791) (lf 1867948)) (node (lf 2089119) (lf 679987) (lf 13892943916) (lf 2089119)) (node (lf 8707854109071898083468) (lf 141303956119745) (lf 17047347326) (lf 8707854109071898083468))) (node (node (lf 1187857) (lf 140202833862871) (lf 3473749) (lf 1187857)) (node (lf 11068532865974057410572) (lf 132507057873069) (lf 11543085080) (lf 11068532865974057410572)) (node (lf 46734412161093) (lf 8523833451) (lf 123157785346106) (lf 46734412161093)) (node (lf 101553901283135817486237712) (lf 3244301) (lf 16644833376) (lf 101553901283135817486237712))) (node (node (lf 153933775577096) (lf 7181475939) (lf 3375461) (lf 153933775577096)) (node (lf 62126769446929) (lf 69826438324271) (lf 11543085084) (lf 62126769446929)) (node (lf 1646665) (lf 14020088513050138345532) (lf 138551351017536) (lf 1646665)) (node (lf 12618104422856248672326) (lf 3490073) (lf 12618104422856248672326) (lf 12618104422856248672326)))) (node (node (node (lf 1170973287317045253) (lf 137453853442267) (lf 3408193) (lf 1170973287317045253)) (node (lf 53328528777241) (lf 16712016101) (lf 3219847) (lf 53328528777241)) (node (lf 68723570860061) (lf 9445818464107209818288) (lf 1695784) (lf 68723570860061)) (node (lf 5436448837) (lf 141304358969569) (lf 14362001487) (lf 5436448837))) (node (node (lf 24740957888517) (lf 123160135155916) (lf 3490121) (lf 24740957888517)) (node (lf 162730942472200) (lf 68727060930667) (lf 229383) (lf 162730942472200)) (node (lf 175926223011888) (lf 8523800663) (lf 125355869110316) (lf 175926223011888)) (node (lf 909391) (lf 3195139) (lf 16107044948) (lf 909391))) (node (node (lf 5435957257) (lf 1843297) (lf 3408215) (lf 5435957257)) (node (lf 7449485359) (lf 132507057823949) (lf 13422362648) (lf 7449485359)) (node (lf 55530236715013) (lf 17114833147) (lf 138550948364346) (lf 55530236715013)) (node (lf 132506252353737) (lf 3244303) (lf 16644866148) (lf 132506252353737))) (node (node (lf 1270064574955225115) (lf 1876069) (lf 3506533) (lf 1270064574955225115)) (node (lf 132503030833297) (lf 17114734831) (lf 13422362652) (lf 132503030833297)) (node (lf 1477224663142154248) (lf 1153060609606910172) (lf 14362001475) (lf 1477224663142154248)) (node (lf 14899937495) (lf 3277083) (lf 14899937495) (lf 14899937495)))) (node (node (node (lf 1122313) (lf 68725718605909) (lf 3522881) (lf 1122313)) (node (lf 53330676293657) (lf 136905372803301) (lf 3441021) (lf 53330676293657)) (node (lf 68723570745373) (lf 974947) (lf 15301640232) (lf 68723570745373)) (node (lf 6241755205) (lf 141304224751857) (lf 15302516836) (lf 6241755205))) (node (node (lf 13691617421) (lf 53332690034775) (lf 3244363) (lf 13691617421)) (node (lf 32438613270563) (lf 62129722662989) (lf 13422362631) (lf 32438613270563)) (node (lf 1441187618913386528) (lf 17181909208) (lf 139649520484396) (lf 1441187618913386528)) (node (lf 1958095) (lf 3391749) (lf 123159664394326) (lf 1958095))) (node (node (lf 7674638256168252833928) (lf 1585320401323032608) (lf 3318163) (lf 7674638256168252833928)) (node (lf 62125695688745) (lf 132507057627309) (lf 14362001432) (lf 62125695688745)) (node (lf 125907840344261) (lf 17114816747) (lf 12885549120) (lf 125907840344261)) (node (lf 6107603027) (lf 3211543) (lf 138554572243056) (lf 6107603027))) (node (node (lf 1302559) (lf 1603340847750594628) (lf 3285391) (lf 1302559)) (node (lf 3959840803) (lf 62129856946257) (lf 15033171996) (lf 3959840803)) (node (lf 647245) (lf 140754468831452) (lf 13422420040) (lf 647245)) (node (lf 123709622509769) (lf 3375401) (lf 123709622509769) (lf 123709622509769)))) (node (node (node (lf 40133852274697) (lf 53332555767837) (lf 3211591) (lf 40133852274697)) (node (lf 123156108132496) (lf 7449976939) (lf 3359103) (lf 123156108132496)) (node (lf 2089153) (lf 1007699) (lf 17046683688) (lf 2089153)) (node (lf 14027432133) (lf 141304224686273) (lf 2031823) (lf 14027432133))) (node (node (lf 9961593105864873607174) (lf 69825364451415) (lf 3342673) (lf 9961593105864873607174)) (node (lf 15704883371) (lf 68726792429645) (lf 16107044871) (lf 15704883371)) (node (lf 565315) (lf 8523849851) (lf 12482895930) (lf 565315)) (node (lf 62128917192777) (lf 3547567) (lf 138552827412566) (lf 62128917192777))) (node (node (lf 1261025489527685128) (lf 9445746397716005191888) (lf 3473761) (lf 1261025489527685128)) (node (lf 62126769446957) (lf 8855504637150434525356) (lf 2031640) (lf 62126769446957)) (node (lf 12027628456416746422278) (lf 2072701) (lf 123158187999296) (lf 12027628456416746422278)) (node (lf 186922681647172) (lf 3375385) (lf 139654889193596) (lf 186922681647172))) (node (node (lf 6375596055) (lf 1062977070778040516) (lf 3457393) (lf 6375596055)) (node (lf 11585104750433446215706) (lf 1657386792662171728) (lf 16912449564) (lf 11585104750433446215706)) (node (lf 1695949) (lf 1720444884832141406) (lf 123158724870216) (lf 1695949)) (node (lf 123159866687688) (lf 3506473) (lf 123159866687688) (lf 123159866687688))))) (node (node (node (node (lf 872488965) (lf 104576584825608357357961242) (lf 3359035) (lf 872488965)) (node (lf 53330676293663) (lf 1859783) (lf 3252619) (lf 53330676293663)) (node (lf 68723839311931) (lf 132507192107217) (lf 548904) (lf 68723839311931)) (node (lf 1925339) (lf 141304359002353) (lf 139651399532616) (lf 1925339))) (node (node (lf 1638537) (lf 68725718556701) (lf 3408201) (lf 1638537)) (node (lf 19864617001) (lf 15906726059) (lf 3506559) (lf 19864617001)) (node (lf 139650863153310) (lf 13651140118577370775602) (lf 11543412780) (lf 139650863153310)) (node (lf 663631) (lf 141303419248833) (lf 14362001492) (lf 663631))) (node (node (lf 5435957261) (lf 123710025162911) (lf 3490133) (lf 5435957261)) (node (lf 15906218155) (lf 139104127639781) (lf 12482723864) (lf 15906218155)) (node (lf 55530505183301) (lf 8523833435) (lf 125356808634426) (lf 55530505183301)) (node (lf 132506252353741) (lf 3326221) (lf 138553498501216) (lf 132506252353741))) (node (node (lf 32437673631771) (lf 6778806307) (lf 3391845) (lf 32437673631771)) (node (lf 91882494582086001678942224) (lf 13503521126143666798638) (lf 12482723868) (lf 91882494582086001678942224)) (node (lf 44535120437257) (lf 1711436585126035516) (lf 139650862661696) (lf 44535120437257)) (node (lf 12618104422856248672278) (lf 3522841) (lf 12618104422856248672278) (lf 12618104422856248672278)))) (node (node (node (lf 73735) (lf 1810525) (lf 3440961) (lf 73735)) (node (lf 53328528777233) (lf 15638241481) (lf 3375485) (lf 53328528777233)) (node (lf 35738221912093) (lf 9445818464106941382832) (lf 688168) (lf 35738221912093)) (node (lf 6241787981) (lf 141304358969537) (lf 14362992726) (lf 6241787981))) (node (node (lf 42334217805837) (lf 138553499295962) (lf 3539273) (lf 42334217805837)) (node (lf 162730942472200) (lf 62129722712109) (lf 327687) (lf 162730942472200)) (node (lf 175926223011872) (lf 141303956185305) (lf 131952938975276) (lf 175926223011872)) (node (lf 1712335) (lf 3227907) (lf 2031700) (lf 1712335))) (node (node (lf 5436219409) (lf 1585320401457348688) (lf 3424599) (lf 5436219409)) (node (lf 7449468971) (lf 132507057823917) (lf 647192) (lf 7449468971)) (node (lf 55531042086981) (lf 16980599019) (lf 139650460008506) (lf 55531042086981)) (node (lf 132505178546321) (lf 3260687) (lf 138553766936676) (lf 132505178546321))) (node (node (lf 1270064576834289691) (lf 1603340847750594628) (lf 3539301) (lf 1270064576834289691)) (node (lf 132504104607889) (lf 17114718443) (lf 1695772) (lf 132504104607889)) (node (lf 1477224663142137864) (lf 140754468946156) (lf 15301640259) (lf 1477224663142137864)) (node (lf 14497276102) (lf 3326235) (lf 14497276102) (lf 14497276102)))) (node (node (node (lf 22541666164741) (lf 51133398294557) (lf 3547567) (lf 22541666164741)) (node (lf 53330676293649) (lf 132506789388489) (lf 3473789) (lf 53330676293649)) (node (lf 1581243) (lf 974931) (lf 16107044904) (lf 1581243)) (node (lf 5167947789) (lf 141304224751841) (lf 16107044943) (lf 5167947789))) (node (node (lf 647185) (lf 69825498701915) (lf 3342667) (lf 647185)) (node (lf 58826892337187) (lf 62129722662957) (lf 688135) (lf 58826892337187)) (node (lf 17248559281) (lf 16712007896) (lf 105565599039546) (lf 17248559281)) (node (lf 1712209) (lf 3416479) (lf 125358687682646) (lf 1712209))) (node (node (lf 47830836387863) (lf 123710025212121) (lf 3375457) (lf 47830836387863)) (node (lf 62126769446959) (lf 139104127590605) (lf 15033171992) (lf 62126769446959)) (node (lf 13691846853) (lf 17114816731) (lf 13893107776) (lf 13691846853)) (node (lf 6107619411) (lf 3227927) (lf 139654083887216) (lf 6107619411))) (node (node (lf 6375612447) (lf 195720318328900) (lf 3309935) (lf 6375612447)) (node (lf 1531963) (lf 62129856946225) (lf 15301640220) (lf 1531963)) (node (lf 745551) (lf 2089087) (lf 13893173320) (lf 745551)) (node (lf 136904298930391) (lf 3408169) (lf 136904298930391) (lf 136904298930391)))) (node (node (node (lf 40134926016521) (lf 68725987057741) (lf 3227975) (lf 40134926016521)) (node (lf 123158188531870) (lf 7449960547) (lf 3383707) (lf 123158188531870)) (node (lf 17114341535) (lf 1007667) (lf 102266124582956) (lf 17114341535)) (node (lf 14832738501) (lf 141304224555201) (lf 16912449615) (lf 14832738501))) (node (node (lf 1302673) (lf 69825364418591) (lf 3375445) (lf 1302673)) (node (lf 15704998059) (lf 68726792429613) (lf 2031623) (lf 15704998059)) (node (lf 581699) (lf 8389615723) (lf 13893058618) (lf 581699)) (node (lf 62127843385361) (lf 3178761) (lf 139652339056726) (lf 62127843385361))) (node (node (lf 153933775577110) (lf 9445746397716005126304) (lf 3490145) (lf 153933775577110)) (node (lf 35737416572945) (lf 1957999) (lf 16912449560) (lf 35737416572945)) (node (lf 12027664488512300269574) (lf 1711436586065690716) (lf 125357211287616) (lf 12027664488512300269574)) (node (lf 186923151433796) (lf 3408153) (lf 186923151433796) (lf 186923151433796))) (node (node (lf 1319071) (lf 1908963) (lf 3482023) (lf 1319071)) (node (lf 11585104749883086422042) (lf 1657386792662171696) (lf 17046683676) (lf 11585104749883086422042)) (node (lf 1794253) (lf 1720444884832075870) (lf 125357748158536) (lf 1794253)) (node (lf 136354476007638) (lf 3522857) (lf 136354476007638) (lf 136354476007638))))) (node (node (node (node (lf 4630585349) (lf 14967087323) (lf 3350935) (lf 4630585349)) (node (lf 18143888220177) (lf 130857454813382) (lf 3449251) (lf 18143888220177)) (node (lf 33539064438813) (lf 9445818464107210014928) (lf 13422362664) (lf 33539064438813)) (node (lf 128657491869900) (lf 141304359002337) (lf 688207) (lf 128657491869900))) (node (node (lf 1155085) (lf 139103322218715) (lf 3424585) (lf 1155085)) (node (lf 162730942472200) (lf 1941613) (lf 3539327) (lf 162730942472200)) (node (lf 1581121) (lf 2056419) (lf 117659287601196) (lf 1581121)) (node (lf 647239) (lf 9482770506746634698944) (lf 15033172052) (lf 647239))) (node (node (lf 2214731785) (lf 140202699612375) (lf 3539285) (lf 2214731785)) (node (lf 15906250925) (lf 139104127639725) (lf 12885426200) (lf 15906250925)) (node (lf 55531042054213) (lf 8523833403) (lf 131953878499386) (lf 55531042054213)) (node (lf 123709085556881) (lf 3162383) (lf 139653010145376) (lf 123709085556881))) (node (node (lf 50031738724379) (lf 1876195) (lf 3424613) (lf 50031738724379)) (node (lf 106114751766673) (lf 16175194347) (lf 12885426204) (lf 106114751766673)) (node (lf 1477224663142154308) (lf 141304224768237) (lf 13422362691) (lf 1477224663142154308)) (node (lf 12618104419007622332438) (lf 3162395) (lf 12618104419007622332438) (lf 12618104419007622332438)))) (node (node (node (lf 188423) (lf 53332555817045) (lf 3473729) (lf 188423)) (node (lf 53330676293661) (lf 16712081641) (lf 3391869) (lf 53330676293661)) (node (lf 68723839311917) (lf 9445818463007429755056) (lf 14362001448) (lf 68723839311917)) (node (lf 7315529805) (lf 141304358904033) (lf 15034081376) (lf 7315529805))) (node (node (lf 9887797121270329483268) (lf 138553499295948) (lf 3162443) (lf 9887797121270329483268)) (node (lf 32438747504683) (lf 68726792478821) (lf 11543085063) (lf 32438747504683)) (node (lf 1441187618913386528) (lf 140754200363224) (lf 16644407340) (lf 1441187618913386528)) (node (lf 1695943) (lf 3252619) (lf 16912449620) (lf 1695943))) (node (node (lf 10805715085) (lf 1585320401457348640) (lf 3490135) (lf 10805715085)) (node (lf 1450033) (lf 139104396091597) (lf 1695768) (lf 1450033)) (node (lf 55531042021381) (lf 16980599003) (lf 12885450816) (lf 55531042021381)) (node (lf 132506252353681) (lf 3293455) (lf 139653278580836) (lf 132506252353681))) (node (node (lf 10478164998020239958042) (lf 195720318328930) (lf 3539307) (lf 10478164998020239958042)) (node (lf 105564995944592) (lf 1144046262788374734) (lf 688156) (lf 105564995944592)) (node (lf 8560262142083443769540) (lf 140754468946140) (lf 16107044931) (lf 8560262142083443769540)) (node (lf 122060287959238) (lf 3391773) (lf 122060287959238) (lf 122060287959238)))) (node (node (node (lf 40134925950981) (lf 53332555767885) (lf 3178821) (lf 40134925950981)) (node (lf 123708011454623) (lf 136904835899593) (lf 3506557) (lf 123708011454623)) (node (lf 17114341563) (lf 974899) (lf 2031656) (lf 17114341563)) (node (lf 7315628109) (lf 141304224751809) (lf 16107823216) (lf 7315628109))) (node (node (lf 647199) (lf 69825498701911) (lf 3178833) (lf 647199)) (node (lf 58827831877675) (lf 68727060930637) (lf 14362001415) (lf 58827831877675)) (node (lf 17248559265) (lf 140754200363224) (lf 12482797626) (lf 17248559265)) (node (lf 53331750395977) (lf 3482023) (lf 131955757547606) (lf 53331750395977))) (node (node (lf 1252017190694215686) (lf 141302345474265) (lf 3408225) (lf 1252017190694215686)) (node (lf 35737416605737) (lf 139104127590573) (lf 15301640216) (lf 35737416605737)) (node (lf 15302492357) (lf 17114816699) (lf 12885590080) (lf 15302492357)) (node (lf 1531274456545771588) (lf 3277079) (lf 16913465468) (lf 1531274456545771588))) (node (node (lf 2080595991) (lf 15906676963) (lf 3408241) (lf 2080595991)) (node (lf 11585104750433446281258) (lf 62129856716849) (lf 16107044892) (lf 11585104750433446281258)) (node (lf 876623) (lf 14093884496544902529118) (lf 13422461000) (lf 876623)) (node (lf 136903762043081) (lf 3424553) (lf 136903762043081) (lf 136903762043081)))) (node (node (node (lf 40134926082057) (lf 53332555702301) (lf 3260743) (lf 40134926082057)) (node (lf 123158188531856) (lf 7449960491) (lf 3408255) (lf 123158188531856)) (node (lf 1532063) (lf 811091) (lf 105564659515436) (lf 1532063)) (node (lf 15906611405) (lf 141303956250849) (lf 16913129596) (lf 15906611405))) (node (node (lf 1695889) (lf 140202833862875) (lf 3391829) (lf 1695889)) (node (lf 1417261) (lf 132507057873125) (lf 229400) (lf 1417261)) (node (lf 811075) (lf 8389615707) (lf 12482936890) (lf 811075)) (node (lf 62128917192721) (lf 3326217) (lf 125359358771296) (lf 62128917192721))) (node (node (lf 153933305790472) (lf 9445746396616225063072) (lf 3514795) (lf 153933305790472)) (node (lf 62126769446953) (lf 69826572574827) (lf 17046683672) (lf 62126769446953)) (node (lf 14430052551) (lf 1711436586065690684) (lf 131954281152576) (lf 14430052551)) (node (lf 1761367) (lf 3424537) (lf 1761367) (lf 1761367))) (node (node (lf 14966595743) (lf 1958121) (lf 3506545) (lf 14966595743)) (node (lf 16778748074) (lf 1657386792661942320) (lf 11543085096) (lf 16778748074)) (node (lf 1925325) (lf 1720444884563640414) (lf 131954818023496) (lf 1925325)) (node (lf 136354476007624) (lf 3457325) (lf 136354476007624) (lf 136354476007624))))) (node (node (node (node (lf 4630618117) (lf 16846135515) (lf 3375425) (lf 4630618117)) (node (lf 35736342732825) (lf 16175145189) (lf 3187075) (lf 35736342732825)) (node (lf 68723570860077) (lf 8892402629997261095088) (lf 647208) (lf 68723570860077)) (node (lf 1679437) (lf 141304358969585) (lf 1695828) (lf 1679437))) (node (node (lf 24740957921293) (lf 139103322218701) (lf 3457353) (lf 24740957921293)) (node (lf 19864559624) (lf 62129722712165) (lf 196615) (lf 19864559624)) (node (lf 1441187618913386528) (lf 2048226) (lf 123156845821996) (lf 1441187618913386528)) (node (lf 778319) (lf 3187075) (lf 15301640276) (lf 778319))) (node (node (lf 3288473609) (lf 9371954918371161129118) (lf 3359063) (lf 3288473609)) (node (lf 1062946280693907596) (lf 139104396091621) (lf 548888) (lf 1062946280693907596)) (node (lf 46734143692805) (lf 8255135803) (lf 16644522042) (lf 46734143692805)) (node (lf 132505178579089) (lf 3211535) (lf 131956697071716) (lf 132505178579089))) (node (node (lf 1270046982769180699) (lf 1925347) (lf 3457381) (lf 1270046982769180699)) (node (lf 132504104607917) (lf 140203907735787) (lf 548892) (lf 132504104607917)) (node (lf 1477220814650114056) (lf 139105067180253) (lf 688195) (lf 1477220814650114056)) (node (lf 122060287959238) (lf 3195163) (lf 122060287959238) (lf 122060287959238)))) (node (node (node (lf 581639) (lf 68725987057755) (lf 3506497) (lf 581639)) (node (lf 53328528744465) (lf 16712016073) (lf 3416479) (lf 53328528744465)) (node (lf 68723839311901) (lf 1007735) (lf 15033172008) (lf 68723839311901)) (node (lf 5436448781) (lf 141304358904001) (lf 15301640271) (lf 5436448781))) (node (node (lf 112711552868493) (lf 1826911) (lf 3195211) (lf 112711552868493)) (node (lf 58827026571307) (lf 68727060930661) (lf 12482723847) (lf 58827026571307)) (node (lf 175926222913568) (lf 17181909224) (lf 138550008840236) (lf 175926222913568)) (node (lf 1827023) (lf 3350935) (lf 17046683732) (lf 1827023))) (node (node (lf 11879587985) (lf 1585320401457250336) (lf 3359067) (lf 11879587985)) (node (lf 35737416622121) (lf 139104396091565) (lf 688152) (lf 35737416622121)) (node (lf 97926681079912863791333380) (lf 16980598971) (lf 109964048269376) (lf 97926681079912863791333380)) (node (lf 5839167571) (lf 3326223) (lf 16644964464) (lf 5839167571))) (node (node (lf 10478164998020239958028) (lf 195719848542276) (lf 3211631) (lf 10478164998020239958028)) (node (lf 131954281685164) (lf 1974385) (lf 14362001436) (lf 131954281685164)) (node (lf 8560262142083443769480) (lf 139105000063196) (lf 2031683) (lf 8560262142083443769480)) (node (lf 14899929286) (lf 3522845) (lf 14899929286) (lf 14899929286)))) (node (node (node (lf 22541666230281) (lf 68725987057749) (lf 3227973) (lf 22541666230281)) (node (lf 123708011454609) (lf 136905372803273) (lf 3539325) (lf 123708011454609)) (node (lf 1581215) (lf 1007715) (lf 16912449576) (lf 1581215)) (node (lf 7315496973) (lf 141304224686305) (lf 2031695) (lf 7315496973))) (node (node (lf 647215) (lf 69825498701855) (lf 3211601) (lf 647215)) (node (lf 58827831894059) (lf 68727060930605) (lf 15301640199) (lf 58827831894059)) (node (lf 140750441808032) (lf 2056315) (lf 109963645616186) (lf 140750441808032)) (node (lf 62128917192781) (lf 3514795) (lf 16644751446) (lf 62128917192781))) (node (node (lf 1252047977422446598) (lf 123709890961569) (lf 3440993) (lf 1252047977422446598)) (node (lf 62125695672361) (lf 139104127393965) (lf 16107044888) (lf 62125695672361)) (node (lf 1630279) (lf 16846119099) (lf 117660629778496) (lf 1630279)) (node (lf 186923151433810) (lf 3326231) (lf 17047683198) (lf 186923151433810))) (node (node (lf 6375596059) (lf 15906709733) (lf 3441009) (lf 6375596059)) (node (lf 11585104750433446281242) (lf 62129722499121) (lf 2031644) (lf 11585104750433446281242)) (node (lf 12175328519692063703106) (lf 1720444884832141422) (lf 117661166649416) (lf 12175328519692063703106)) (node (lf 136904298930377) (lf 3457321) (lf 136904298930377) (lf 136904298930377)))) (node (node (node (lf 79791760605864921497911300) (lf 68725987057693) (lf 3342663) (lf 79791760605864921497911300)) (node (lf 1876141) (lf 109412288176133265261609002) (lf 3441023) (lf 1876141)) (node (lf 2089147) (lf 811059) (lf 109962706092076) (lf 2089147)) (node (lf 14832738445) (lf 141303956250817) (lf 17046683727) (lf 14832738445))) (node (node (lf 13825720464) (lf 123710025195679) (lf 3424597) (lf 13825720464)) (node (lf 11068532865974057410602) (lf 139104396091627) (lf 327704) (lf 11068532865974057410602)) (node (lf 1613893) (lf 8389615675) (lf 117660227125306) (lf 1613893)) (node (lf 101553310987325458780586000) (lf 3195149) (lf 131956428636256) (lf 101553310987325458780586000))) (node (node (lf 1261025489527685128) (lf 1859683) (lf 3539297) (lf 1261025489527685128)) (node (lf 62125695639569) (lf 69826572574767) (lf 327708) (lf 62125695639569)) (node (lf 117661570236615) (lf 1711436586065559612) (lf 16644571200) (lf 117661570236615)) (node (lf 52232641372183) (lf 3473689) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 1318945) (lf 1908935) (lf 3539313) (lf 1318945)) (node (lf 35738222026797) (lf 1657386792527724592) (lf 12482723880) (lf 35738222026797)) (node (lf 1794255) (lf 1153061709118554334) (lf 16644636744) (lf 1794255)) (node (lf 6376104027) (lf 3522861) (lf 6376104027) (lf 6376104027))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8760db821d04a1 0x14f42edc14503a9 0x10022eec5370a86 0x10c2200c3c5090e) (w 0x40bb83ab0906 0x89411381848bbf 0x178e247843c8bc3 0xee420845e58812)) (q (w 0x179e23d84668823 0xeae00083ad0755 0xeb6037802d0782 0xe41d48489078d) (w 0x121420543c18002 0x17ae247848c8bd3 0x4ac1af85ed8812 0x17c62f6812a8bdf))) (q (q (w 0x31a2f7c0910bdd 0xedc22140bb8176 0xede2f281d6818f 0x25604a8097007d) (w 0xf3a2f9c21f0499 0x107c1d7c039075e 0xf1424383ba879f 0xd7a1ddc039003e)) (q (w 0x126c24545f58446 0x17e624d84068bef 0x6122fdc2a506d5 0x121422545fd85a6) (w 0x76a2ffc49f0897 0x8bc1ba46018bca 0x181604381308c07 0xc9a303c2350499)))) (q (q (q (w 0x126c24c4609869e 0x864046824c8c17 0x12662fc84988c1b 0x11522fcc5eb08e9) (w 0x1236246860f891e 0x117422d4611849a 0x934309c40f08b7 0x185e2f681308c2b)) (q (w 0xcba30cc289065d 0xd241b5461b8522 0xf1c244842e8c3b 0xdc230fc03902ee) (w 0x182c22946218336 0x1896144832c8c47 0x16aa2fec2c30bf9 0x189e2d285af0712))) (q (q (w 0xdaa232c48508c9 0x183c21e42d585aa 0x12241f3460f84a2 0x762314c3d107cf) (w 0xb3c1b5462b839e 0x18be24784628c5b 0xbfc139863188ea 0x124c23d83fc8c67)) (q (w 0xfbe1dc83ee87fb 0x125231ac07b007d 0x11ec220463788ba 0x1154128463988ce) (w 0x18f623d84928c77 0x30606083fd06b9 0xd7a1fec31906bd 0x5740f5463f867e))))) (q (q (q (q (w 0x1076238841c8c83 0xfb2321c34906d1 0x99413c43ed891e 0x191e10b82508c8b) (w 0x61208dc11b007d 0x192e1a58649869a 0xde231dc3b30c75 0xd542ec464d846a)) (q (w 0xe041b6464f869e 0x194e21781768ca3 0x10fa32ac15d03dd 0x195e248843f890a) (w 0xc5618a831b06f1 0xdea32cc34501e9 0x78a1bdc37d061e 0x11409741e3839e))) (q (q (w 0xec04e4045808e 0xb34324409b8136 0x2761b8836d057e 0xea21bec33906b9) (w 0x10b40bb46498912 0xb340c243a7874e 0xfa32dc2bf085b 0x17dc201465d81d6)) (q (w 0x111e24d84468bef 0x197e048861706b9 0xa44330c39f065d 0x9b418b835c8cc7) (w 0x199e2f681288ccb 0xdc41b5834b0bc1 0x19a60dc81688bc3 0xf72335c31704d9)))) (q (q (q (w 0x11741f0466d8bd2 0x19be07f812887c3 0x182338c39506e1 0xa541964673803a) (w 0x19de0e785ba8ceb 0x76a33cc0890ce5 0x514315467b828a 0x7cc2c185bb0cfb)) (q (w 0x374098467f83ee 0x1a0614b85d30a32 0x76233bc67703ad 0x19ea341c26f063a) (w 0x24402d46858432 0x1a260a282728d0f 0xcbc142839105d9 0x1a2e1a58349064a))) (q (q (w 0x5ac26e801d0a31 0x110433f85c50372 0x119c1d983b50846 0xb3413985d308c6) (w 0x137233fc145054a 0x174c0dc816b003a 0xecc211828d0a32 0x1714105867b087a)) (q (w 0xcc433f85e106e2 0xd242d0864b072a 0x23431d468d828a 0x1a0c0dc84fb087a) (w 0x17841b885c50416 0x5142d0828d0ba6 0x18ee1a4868d0ac6 0x11040ed820b06e1)))))) (q (q (q (q (q (w 0x51431d8467076a 0x168432583310cfe 0x18bc1f943b58692 0xfdc23d83de8c77) (w 0x37400e80ab00c2 0x19ea1fbc09107bf 0xfdc26e467f8c1e 0x1a3e2e985c50a32)) (q (w 0x158c1da83910726 0x1a0a1dac3490d1a 0x175a21ec43d08c6 0x21c09544638692) (w 0x10c621881768d1b 0x1a321dac3b508c5 0x6e412844638202 0x1a4606e80a28d1b))) (q (q (w 0xe541c885630ba6 0x146419783490bae 0xfcc1a485d7076a 0xece0a2843d0766) (w 0x10921dac01d0155 0x5ac097843d8bd2 0xfd2349c1b90122 0x2ac09785e98bd2)) (q (w 0xc9431082788d2b 0x1684325828905a6 0x175c1a483b30b9a 0x12141fa43b38692) (w 0x17a62f480aa87eb 0xe441c9868f0ac5 0xecc1a485d7072a 0x9e414a85d68767)))) (q (q (q (w 0xcba310c2d302a2 0x1a5e1ca868f851e 0xd241d985830bae 0x1a6e1ca832e8d33) (w 0x9b20cfc19f0175 0x9440eb82f7063a 0x4b234ec0890432 0x4c234fc4450822)) (q (w 0x37410c86a1876e 0xe441c985d30b8a 0x82c1db86808d47 0x160c351832f06e2) (w 0x152c08085190766 0xd2434c8563069e 0x9a405082d70bae 0x21c0e785a10c96))) (q (q (w 0xd2426e86990ac6 0xedc31085cc876f 0x160c2d0864b064a 0x16ec27d83490766) (w 0xa3c19943b78692 0x160c340c1f50c43 0xedc2eb83b30d33 0xe4c2eb43b38692)) (q (w 0xd241d985ae876f 0xf1e1e380388d47 0xf721dcc3b907c5 0xabc1ae43dd890a) (w 0x119e31e846687c7 0x9aa31ec08904a1 0x100401c446788ce 0x1a96072803e8803))))) (q (q (q (q (w 0xd74353c5f905fd 0x1aae0f983308d53 0x195c0eb46ad8742 0x75a358c3610d5f) (w 0xc640eb46b38642 0xa5c0fb83348d6b 0x1ade10b81d6866b 0xe9235cc45704a1)) (q (w 0x1aee1998331052e 0xd7a219c43302ed 0x111c21046bd843e 0xa12210c16503c2) (w 0x120c20b46bf85d2 0x1b0619c8378882f 0xdfa361c49106b5 0x5ec11546c585d2))) (q (q (w 0xa4c13c422b845a 0xa4e1328284845b 0x792363c1b905fd 0x18dc1b141e5839e) (w 0x6ac18544438886 0x48401f46378362 0x1b2608b803e8243 0x6120f3c20503cd)) (q (w 0xc2c186819d0542 0x1b2e0e781d68617 0x14fa366c2d10611 0x1b3e2a0854b046a) (w 0x7b21e5c4710795 0xce41af447182ba 0x1b4e0a2826a8da3 0x11ba36ac6af06bd)))) (q (q (q (w 0x5dc171842f0912 0x13e027863482ef 0x2201c49b0805 0x19241e843a98752) (w 0xf2c01c40018002 0x10be35a835e8797 0x91a176c1b105d9 0xe7419a4247835e)) (q (w 0x15e0068056866b 0x5620dfc1a3037d 0x3c0ad4159801e 0x7e005801e801f) (w 0x53a0adc1a905c5 0x68c0e0414f8272 0x15600680548383 0x5da171c00b0775))) (q (q (w 0x18dc18541778352 0x261d880088617 0xe21d8c3c90071 0xf3401c43bb878a) (w 0x80e22782028073 0xc8a14fc46d053d 0x126c10143238902 0xf1623d84268407)) (q (w 0x10a21e4c47b08f1 0x117422643cd88ba 0x262478008884f 0x1092191c48f0645) (w 0x104c1ff4425890a 0xfee20983fa87ff 0xeea1f2c48707c9 0x12241df43bb890e))))))) (q (q (q (q (q (q (w 0xea624483a8877f 0x106a209c4890ca5 0x120c1e9441b8906 0xe6228803887a7) (w 0xf0a1dec4050779 0x10141eb43c3880a 0xfae20283ea87af 0x3a0acc13b02b1)) (q (w 0x6940ac400f8276 0x3e0d2800e8277 0x3f20acc1ad02bd 0x9dc050415f86ae) (w 0x404085851a880b 0x138407f84e28853 0xf3c00744298852 0xf7435c444d834a))) (q (q (w 0xcc2228c1b9089f 0x76a22ec549072a 0x2b41e0446d828e 0xe541c9855888df) (w 0x51c00a800888f3 0xb5c0c240098052 0xdb41b8834b069a 0x120600e866888f7)) (q (w 0x22410c84510cf1 0x120e06a866e88a3 0xcba242c0910ce5 0x12261c88487851a) (w 0x56a247c1b70c3d 0x32c14e803908e6 0xe61a2837701f6 0xa3c065c1f50659)))) (q (q (q (w 0x56e159868881f7 0x61214ec53b08f5 0x11ce16b82c50aa6 0x126e1b6834d06e2) (w 0xdc424d80c5026d 0xe541c085628c93 0xd342c881848ca7 0x10b4295466f86da)) (q (w 0x161c23d46b98a42 0x5c04780608daf 0x8cc11b861e8db3 0x11ee2cc847a8db7) (w 0x1a0a36ec2cf06e1 0x7d433a46df828a 0xec420d813a8ceb 0x1936194864c8dc3))) (q (q (w 0xa1409f815702c9 0xbf415282db04f2 0x9941e283c905fe 0x4fc1b282788dc7) (w 0x1b960ab8165064e 0xa24132868b064d 0x1b9e10c84bc8d17 0xd9413c813f03b6)) (q (w 0xa243718441064e 0x132426b81b904ca 0xe4c26983910d02 0x1bae16e84128dd3) (w 0xc4c20c860b06ee 0x3c106821508c2 0x59433d868303b2 0x5140dc83cd018e))))) (q (q (q (q (w 0x5ac00d86da879b 0x110418883c506f2 0x9bc14c82b105be 0x128c17f82fd0d06) (w 0x5141e6847d08d2 0x129c26386e909aa 0x131406e84dd0996 0x132426b81b903ba)) (q (w 0xe541c083910d02 0xec2230c39309a6 0x93c17e809305be 0xf4c20e813b0372) (w 0x132c253805507aa 0x784091807101ba 0x109c22d83c903c6 0x8d41bc84a30942))) (q (q (w 0x118426881cf0652 0x134c26e84d7068a 0xe4c1c08391098a 0xdc202ac4c3072a) (w 0x19242604071854a 0x1a2220ec0d701ba 0x109e03882ff0c62 0xdc2230c3b306d9)) (q (w 0x107421384d504ee 0x7cc269832f0372 0x107619881f50992 0xcbc20e828d09ad) (w 0x109e14781f8883b 0x128619783310492 0x1a2423480c703b1 0x1352038c14500e2)))) (q (q (q (w 0x13440e780710c32 0x128426981f70992 0x10141b840718662 0x15420e8070880b) (w 0x83410a843280ab 0x10760a2826e80e3 0x35c15981b90c65 0xdd42ff81e08943)) (q (w 0xbb617682848bff 0x4bc231809109e1 0x1212319c3930c63 0xcca242c40b07ba) (w 0x28a374c29503ea 0x18cc051c40b07ea 0xd14326463381ba 0x18ce31980548ddb))) (q (q (w 0x29404f80d70a39 0x1a2c372842b07f6 0x6e42a982650512 0x11e41ca86810a9e) (w 0x178c31786828d17 0x1bbe0b584230dcb 0x6e4345855b028a 0x11e41ca86810a9e)) (q (w 0x1a2c00e854e8d17 0x75a345c3950d02 0x178c27286f18432 0x11e40e78395093a) (w 0xe5434585570c9a 0x11f2345c4790ca6 0xd14345447d88b6 0x18ce02a86330ca6)))))) (q (q (q (q (q (w 0x244345c0a3025d 0x1bd62f186f08de7 0x14cc2a080dd0de5 0xe4c1ca80550c66) (w 0x1bde23184f48c67 0x24433983e1081e 0x1a042be43e18b7e 0x1bda1f0c55d07c2)) (q (w 0x16d432684a50822 0x174c2df834507c2 0xe4431985450aba 0x1541ca83930702) (w 0x24404384f087c3 0x14a416b866e8c67 0x2ac1f9862f0d12 0x118c0fb84e9003a))) (q (q (w 0xa9406e86310906 0x28c1b6834b06e2 0x374198832f04ee 0x101202ac05506e2) (w 0x15414ec32f053a 0x1016202832e80ab 0x1012318c3fb0155 0xf8402a86498c92)) (q (w 0x19be16780a080ab 0xf6c37bc5e30cf5 0x1ae416784f48df3 0x4a237dc0ff0202) (w 0x16540c246fd8146 0x1c0616782d70dff 0x1bf406a86b98d72 0xa741a5834d0df6)))) (q (q (q (w 0x9ba37dc37106da 0x108a381c4410bce 0x1bec32447058c5e 0x86437c86788df7) (w 0xf8402a86fa8df3 0x55c16d828480ab 0x34005805c87c3 0x4dc08b86a480bb)) (q (w 0x1a041da85748df7 0x182c1fa86ed0b46 0x37409784070816 0x16942d785a90122) (w 0xe4c1c083910aaa 0x1b5c2024707872a 0x15429e84cf0e0e 0x1016132832680ab))) (q (q (w 0x16da36bc25f04d9 0x28c09847078652 0x13dc08080870147 0x1c2606e84d90a8e) (w 0x9409f81b30341 0x116c03781db04a2 0x102420783ed0bc6 0x13dc080821908c6)) (q (w 0xdbc1a5834d030a 0x2442a38599059e 0x15c1eb84388343 0x944031802b0382) (w 0x1a1c36c806d00de 0x3fc04882190cf2 0xf7422d86ed09ee 0x102c207860b07da))))) (q (q (q (q (w 0x14b424184070812 0xe0c2e085d70342 0x16ac38485cf072e 0x1b5a0d0c54709b2) (w 0x93422a83270c5e 0xb5c0c28209045e 0x16641b782a5058a 0x82604f85c90b82)) (q (w 0x1b24017c02f0175 0xd341b281850266 0x22410c82090696 0xe6c2e0859909ee) (w 0x28413a83268267 0xa2c13c420986de 0x116c1fc427582a2 0x740dc80a504a2))) (q (q (w 0x86405082750afe 0xd940c284f70112 0x824192834b069a 0x173c099852d01ae) (w 0x157c1cd83990b82 0x166426c85ab0342 0x11ec16980a08267 0x16641a6818506e2)) (q (w 0x4ce099836d0696 0x8b204ec5990139 0xa9c17d41a182a2 0x984136420985ba) (w 0xbd41bd422d854e 0x4ca153c24f04eb 0x1a042dc405580aa 0x182c099c3450c9a)))) (q (q (q (w 0x10ec37884f885eb 0x1a042dc81cf05ea 0x1bba241c3a10b86 0x160400e81450372) (w 0xe842e184830cf3 0x114c126448389b6 0x1ba42dc823505ea 0x116414486e285eb)) (q (w 0xbd42c081b904a2 0x172c27c80890432 0x136c1d085c30906 0x120e08084f885eb) (w 0x160236bc1f70c41 0x102c1fa86d7076a 0x15841d284830252 0xdcc17784db05ea))) (q (q (w 0x18bc22d869c85eb 0x1a7624e84a30bc6 0x4cc2c081b90cfd 0x13e404482190d3a) (w 0xe842e1809f0b96 0x35c06e852f0ac2 0x28a099c4db05ea 0x37424180a38122)) (q (w 0x19fe2e182f58ac2 0x4cc2ec838b0712 0xa3c33c413389b6 0x1a7631884448cf3) (w 0x740a281cf03b2 0x7dc0f985810b72 0x172a33cc6790b86 0xcbc33c86ef8c32)))))))) (q (q (q (q (q (q (q (w 0x33409b46798662 0x16b409984db0cf2 0x19fe0fb867e8cf3 0x170c0f9862b0b71) (w 0x4c217ac2f5028a 0x121606e8091090a 0x18c422282f50ddd 0x37433f8581003a)) (q (w 0x4cc19886790ac2 0x4ce2a484db0b5a 0x121a17ac1170cb9 0x12640954679873e) (w 0x2442ec85b90dda 0xccc2e1838703ea 0x126614b8335065e 0x102c33fc3dd0ce5))) (q (q (w 0xe742e180910256 0x121c24184990b02 0x4cc2e886790ac2 0x15426d85490baa) (w 0x93410c84de80ab 0x1bb411a84a308b6 0x1266340850c8267 0x34c377c2370899)) (q (w 0x4b40b2824f01c2 0x178c20883c508aa 0x5140ec84450882 0x36434f47098372) (w 0x27c09f84fd03b2 0x994193836504f2 0x144419583950a02 0x146409984ab0e12)))) (q (q (q (w 0x143c1ca85010702 0x40426f469f8726 0x9bc1e684688e17 0xc741a285030a0e) (w 0x86430043cd828a 0x13f406c84df025a 0xd9413c809f027e 0xe542808265064e)) (q (w 0x144419583930a1e 0x244099869f079a 0xe4c28783810a32 0x18061ca85010e16) (w 0xa2428883cd0e11 0x12ac3008333079b 0x146404881330e16 0x14041c9850f0702))) (q (q (w 0x4cc24c8505072a 0x140428785190122 0x13fc1ca83930702 0x24409984608933) (w 0x7d40fb850d0a1e 0x12ac1e641338662 0x7e40ee84610122 0x141428584bf0492)) (q (w 0x4b41798272879b 0x182c20885e706ee 0x76421d84450882 0xca41448511028a) (w 0x143423081cf068a 0x14141e6850f03e6 0xcbc25f850b0266 0x137c043870b0662))))) (q (q (q (q (w 0x142c25f84990c92 0x19bc1b8413389fe 0xf361c8832f0522 0x14340f982190a1d) (w 0x12660ec81db039e 0x4ce09983cd0a25 0x14521e6c5090309 0x15602a85170266)) (q (w 0x4ce1a282df06ed 0xbfc17d81b70dd5 0xd1411b83788c03 0xf2c1ea80568c93) (w 0x6a40d3837487ab 0x1ce03983788cdf 0x80a000c00100ad 0x1a7e0e8820d0466))) (q (q (w 0x80c0e881ff03ad 0x80e0e880650426 0x7621d4c0f10751 0x93a0c8c1d70322) (w 0x76a375c1a3034e 0x17a0c5c18b0312 0x93202fc00d0016 0x27c2de420d841a)) (q (w 0x23409545278a4e 0x6f41e347098202 0x942300c2ff0c02 0x1334325408b8116) (w 0x35c06e851c8c97 0x126e24d851c8e1b 0x10b62e385910859 0x1bfe16382d30dfd)))) (q (q (q (w 0x21600b808500c1 0x612216c6ff0859 0x24409546ff8b0e 0x1c462ce81848e1f) (w 0x187a17ac2f5026d 0x12de2c7856b096e 0x6fa2c7c26304d9 0x69c12541bf886a)) (q (w 0x27c27047138346 0x5a600e81688e2b 0x14a2170c2e106ed 0x24409847178e2a) (w 0x98c1d5471981aa 0xd441bf471b8862 0x3240bb471d85ce 0xcfc08485f482ef))) (q (q (w 0x3c413183228e3f 0x4dc072811a84c7 0x1c8606e81288647 0x1c8e248843f03a9) (w 0x1c96248843f03b5 0x17ba393c0650d3d 0xc7435b45ef842e 0x1094248472984da)) (q (w 0x85c0dc835b02d6 0x10fc23287288e57 0x1ca610b835b0922 0x1bba396c38b065d) (w 0xbfc12580d101be 0x10941e4845b0cd2 0xd6c2488493092a 0x73c35b40df8372)))))) (q (q (q (q (q (w 0x740a2872a8ddf 0x224323472b855e 0x204036472f8372 0x23c323408180c6) (w 0x12343974647837a 0x37430247318e3e 0x1cce1e284408c0b 0x85c39ac72506b5)) (q (w 0xa540fb83328e6f 0xadc06b86a88e73 0x1cf604386728e77 0x1cfe135831d03a9) (w 0x7cc1964741828a 0x88c392871e865b 0x124421f867a8e87 0xdd23a2c21706be))) (q (q (w 0x111c30581e107c2 0x8d41ba43e18652 0x124c1ae47478652 0x43c27147498bce) (w 0x1d361ee84568e97 0x150a3a7c5f905f5 0x14dc39587518512 0x152c2a08339051e)) (q (w 0xd8a3a9c38b0742 0x71c36647558c2e 0x14c1e040e981d2 0xf060098060838f) (w 0x145a366c28f0b01 0xa542e8858108a2 0x1b323abc5c30522 0x170c3ab85cb0df2)))) (q (q (q (w 0x1aac2dc47578a2e 0x2923acc0c70c56 0xf140b5868905ee 0xfe423486df0882) (w 0x160400e81450eb2 0xa342e88757051e 0xbdc14485ca85ef 0x1b3404383de85ef)) (q (w 0x1d5c17b83a10ac2 0xbde28b828d0ba2 0x51433d863904e5 0x88c357871e87f3) (w 0x1b361e4840c8d5f 0x1823a5c1030e95 0x4c23abc40b07ba 0x14ec2fe47598bd2))) (q (q (w 0x1d7606e83b48eb7 0xbfa3afc3c508b1 0x1d6a23ec25108fa 0x1d861b6836b044a) (w 0x1d6c0c2822706e1 0x14ec3b0834d0696 0x1d861c9832e8eb7 0x4ba196c3930659)) (q (w 0x11f23b1c3dd0816 0x11f610c81b9011a 0x186a366c6cd05f5 0x14ec2f047658722) (w 0x17760e785dc8bc3 0x11141dc873d09fd 0x14fc10585dd09c6 0x1d9e29b83930d56))))) (q (q (q (q (w 0x14da3b4c3fb0769 0x1db6344876b851e 0xa3c26187670539 0x14cc29e83930eb6) (w 0xd6422e429d8ec2 0x31c315429d853a 0x14dc0a2868908d2 0x1aac198853f03ee)) (q (w 0x1d6c2a182a50a7a 0x6141c9822706e2 0x117629d834d0696 0x17823adc3930eb5) (w 0x17722f0c393054a 0x11a41b680c70416 0xa740fb85e10eda 0x150c355853f0a7a))) (q (q (w 0xcbc1c9845d0eb6 0x178c224429d8726 0x11260e781d703c2 0x150c14884510a89) (w 0x1a6c14e85410df2 0x17761a5836a88bb 0x14dc29e845d09c5 0x13fc1ca833103ea)) (q (w 0x7e4198445d8986 0xe5422e876b02c2 0x4ba22ec69b053a 0x1a3c29b45e18122) (w 0x150429e84e308a2 0x6e4371475b853a 0x1d9e2f181d68ec3 0xbf23adc75b0985)))) (q (q (q (w 0x184c097476d8372 0x1d6e3ad84fe8edf 0x9c2065c2970195 0x121c2a24271863a) (w 0x6f4247475b8eb6 0x1dc606e84fe891f 0x19a2133c267064d 0x10c400d841b001e)) (q (w 0x19a604684e28037 0x1db423f8411025e 0x3742a0828f0a6e 0x11340a1816488ff) (w 0x187a3b9c2350db6 0x19a429947758686 0x1dde14e854108ba 0x8d411b801b0ee5))) (q (q (w 0x94412782b103fe 0x10941e4845b05fe 0x4bc205840d081e 0xa3c29b81b90eee) (w 0x14e423f82df05ba 0x152c2a084af0a6a 0x3741c0829d0666 0x14cc3ad83910a8a)) (q (w 0x13fc199875108ba 0x51437185428037 0x640978693081a 0x7fe0dc809101c2) (w 0x504128875f02c9 0xb7422686db042a 0x6e411b823505be 0xbf4069844c88ff))))))) (q (q (q (q (q (q (w 0x1a4e1e283c902ca 0xbf2069c0d3025d 0x59421284770ee2 0x1a4c20680d3089a) (w 0x11fc0dc8237046a 0x7fc29c8535095e 0x14cc26180910656 0x7d429b853d08ba)) (q (w 0xe042a5801b0d9e 0x15043ad83910a8a 0xd9419341ff853a 0x5142a1826504f2) (w 0x14dc29e81ff027e 0xa741c086cf03ea 0x7fe3ad801b0656 0x14f419481cf03c1))) (q (q (w 0x13fa0f0c1f50a7e 0x93c22f83fb0d22 0xebc16f837a85fb 0xd043ba4365883e) (w 0x14c1b2813a883f 0x111c30581e103c6 0x130c0de84af0a72 0x7d429f83290a7a)) (q (w 0xf3a1b2c1b90a6e 0x7840f1813b00a6 0x14f426184af0a72 0x14dc0fa853f0652) (w 0x127c13a812e83c3 0x101c06981e10896 0xbf40dc81bd06ca 0x15142a081ff0cd2)))) (q (q (q (w 0x14cc1c883810a96 0x1d6c00d829d08ba 0x7860a982788037 0x180424781950495) (w 0xb7c16e83430c3e 0xdec32680830126 0x115c23b849f025e 0x6e412741958816)) (q (w 0x7fe086812883c7 0xccc0fa864d0a7d 0x15242a583390c16 0xa3c127c5410036) (w 0x7b4121812284eb 0x87c27141ed84fe 0x11d42f583630487 0x14cc3a580dd05fe))) (q (q (w 0xabc19c854b0716 0x374354801b0a92 0x150c27f81b9055e 0xa3c14485450a6e) (w 0x9fe00d8549051a 0xbbc1d2812503d9 0xcac1b9801b024a 0x102c1fa875c83db)) (q (w 0x130c14ec0dd0252 0xbf600d85490e96 0x152c1c4827f0a81 0x6c2a4874b03da) (w 0x9fe0f9833283db 0x7d429b848509fd 0x15243a584c30666 0x150217fc1ed0036))))) (q (q (q (q (w 0x7b60f682ff04fe 0xaa43b080d10db5 0x5ac06f85430282 0x6e400e872b0496) (w 0x1d4c19981f50a6e 0x14fc25785350a72 0x85c1c5854b0672 0x191c24884250926)) (q (w 0x6c2a4849508b6 0x34627f83a10a82 0x37e15b809f0a35 0x152413fc2af0e51) (w 0x34429942a98036 0x346261853f03da 0xd6a17fc76708a9 0xaa42a180d101be))) (q (q (w 0x85c1c5854b0672 0x7b429983a10a82 0x34600d85490a7e 0x14f206fc73302d5) (w 0x17bc29e40d181a2 0x130c1ce85410e96 0x152c19c839f0a66 0x15240688545070e)) (q (w 0x27c2a140d18036 0x152415b82af0a36 0x2242f941ed8036 0xcae308835e8553) (w 0x1b3c3a580910672 0xe7c1c385330a96 0x774261801b0a92 0x90c1b2c24901a2)))) (q (q (q (w 0xdcc1248125074a 0x187a121c01b0a92 0x14f21e7c2df05ba 0xdd424e85e30dde) (w 0xca400d85490672 0x7e21bac0d1046a 0x1124199813b02c2 0x106c29e8753042e)) (q (w 0x15141ba82dd0862 0x8d41218533073e 0x152429a85390652 0x3440ee84c30036) (w 0x1adc29e413b8492 0x3743a580a28487 0xe1c1c585450a66 0x6c2a4813b0a96))) (q (q (w 0x2a2051c4ff0986 0x13fc3a3801d05e6 0x1d2c299838b0a96 0xfec2f5835b06be) (w 0x114c22f84550c16 0xcf426181b90496 0xd942a280d10462 0x2a600d8549041e)) (q (w 0x924125827508a5 0xa3c127848a8277 0x6c2a482f106b6 0x12742f18242849f) (w 0x152c09d824f0e8e 0x8c419e82490716 0xd942a280d103a6 0x14dc00d8549041e)))))) (q (q (q (q (q (w 0x24419540a98152 0x8c405485330e96 0x6c2a4820f067a 0x14ca054c0d10986) (w 0x1d2c2a5813b8716 0x15241ad83630672 0x24409d41d38036 0x116c12582510d9e)) (q (w 0xad40db81d3092a 0x152410d83650a8a 0x3440ee84c30036 0x28e05480a30492) (w 0x14cc1ce82fd0a89 0x13fc05185410742 0x2a436b85368153 0x1502051c0a30a82))) (q (q (w 0x76c29f821703e6 0x2a600d85490c56 0x182068c6a706c5 0x1ab429f413b889e) (w 0x6e421f85410d96 0x88c1b180d10922 0x14f40f6801b0a92 0x35c00d85490222)) (q (w 0xa72068c4e309fe 0x146c06885330e96 0x130c00d8549013e 0x2a200dc54509fe) (w 0x14f40a286890c72 0x150c0f680a30662 0xcbc3b585450036 0x28c197828d0146)))) (q (q (q (w 0x28e0a284208037 0x752054c2890665 0x1c140b240d18bc6 0xe1c19741d384d6) (w 0xde4311824c83db 0x85c1fe86b68437 0xdfa118c5eb0bc6 0x90e1748241071a)) (q (w 0x1c6a127c2870c89 0x6e4125427584c2 0x9c613881d88497 0x3da14ec6b506b5) (w 0xd4c19342b5820a 0xbf62cc865a85e7 0x6121b2c5990bf9 0xce435e437589d6))) (q (q (w 0x106e10f832a87fb 0xd7a224c2230d95 0x2dc1d8444b842e 0x5540b640b78862) (w 0x5560bc81ab035a 0x5b60d881af06fd 0x13b411a821f0435 0x113619485a50b5a)) (q (w 0x113e2ac839f0b7d 0x11761c5839f0ba5 0x139217fc2ff0499 0xe542d6447f8222) (w 0xe842ae448f8aaa 0xe1c2ae449f873a 0x158222ec45d0ac6 0x1742257c55d0722))))) (q (q (q (q (w 0x12be257839f072a 0x138e29783810a61 0x13ae2e883810ba5 0x1b5227fc13f0c55) (w 0x110c0eb451b8446 0x60c11444438446 0x1694044844c8a67 0x73c28d444d89da)) (q (w 0x23410c82fe8a6b 0x14de2fc835a85ff 0xd8a29cc2b706f9 0x22410f8251091a) (w 0x5f4299448d8372 0x6e406f867a8a67 0x88c35840df828a 0x5242ef453f839e))) (q (q (w 0x86412841438286 0x86430786848293 0xa840f045418112 0x99414282ed02fa) (w 0xbb6161836a8543 0x2e60c180b901f9 0x16a2a1c5a10309 0xb141b545458cda)) (q (w 0x17f6329836c8a93 0x18b2068c0d10845 0x6c2a346018722 0x18462cc81848a8f) (w 0x1b72311c53b0309 0xb14380462d8732 0x93e163824e8c8f 0x120a163c49f089d)))) (q (q (q (w 0xb240d0444f8206 0x120e1a1869e8343 0x1c9a05cc3570171 0xe2c1914357868e) (w 0x11fe086847e8647 0x17fa329c1a70db5 0xd1c10145ff8652 0x71e00681c68407)) (q (w 0x50a1a3c1a9079d 0x8d40ca41438272 0x122c305864c832b 0xf3e10b833906be) (w 0x196e16882c10e21 0x1a22334c44503b1 0xaf438846858c76 0x8d410d46918592))) (q (q (w 0x1a7e15f836a8d27 0xa762f185eb0539 0x1282353c21703b5 0xe342e744a1828a) (w 0x1562354c5d70b82 0xdb2356c5630712 0xd2435ec36b033a 0xabc13946cf8702)) (q (w 0x143c06e85be8db7 0x173c15785d48dbb 0xe9c0df47018b92 0xe9e20885e0837f) (w 0x9c62f1862f04e1 0x94e129825506fd 0x119423b81b905f1 0x7cc0ac42558d12))))))))) (q (q (q (q (q (q (q (q (w 0x6c4149470583ee 0x47c2d04293835a 0x5e419f83390c46 0xa12311c17f0302) (w 0xc940d681b1051a 0x5b62d0838702da 0x1634388c7290b0d 0xce4146832f073a)) (q (w 0x5fc323865b02da 0x2820b6c2a50b2a 0x13320b6c16d04d2 0x18dc1ce858d0cbe) (w 0x154c07680d5021a 0x148401e86230cc2 0x10b416586910522 0x5fc0c0816d0b22))) (q (q (w 0x166428482a50b2a 0xb2e1a7836a82db 0xc141cf809f01d9 0x6c42cc8291060e) (w 0xf40b685950356 0x3b63a28586807b 0x111423586df0b0d 0x1424266801d0c62)) (q (w 0x6c42ca8309019a 0xf42c881ab02da 0x5e40878374885b 0x3b4290c17f0302) (w 0x1654216839d0b1a 0xf42c886230b32 0x24411a832a81db 0x168410b858b0a42)))) (q (q (q (w 0x16342c381f5099a 0xa5c19a815503da 0x1664311803d0b2a 0xf40768572807b) (w 0x3b61468304807b 0x6c401e859d0722 0x16640b685950356 0x154c1cf80ec807b)) (q (w 0x6c40d5816d007a 0xa4a01ec5950b32 0x195c1ad40ed8512 0x51415781d502ab) (w 0x14ec1a2837882db 0x1640b381df0226 0x110430583b9078a 0xca4315843b088a))) (q (q (w 0x7520d8c587028a 0x4dc10580cd0d3a 0x161c0d581af04b6 0x6ac03f81b08357) (w 0x740768591028a 0x162c2c38573039e 0x168419886ab03ee 0x11442c341ab8232)) (q (w 0xf40d5858d0ae6 0x5e40bf818106ea 0x6ae266832f051e 0xcbc1ef828f0ae5) (w 0xdd401e84cd010e 0x154c0bc817f0302 0xabc38841ab8356 0x163401e809f0b22))))) (q (q (q (q (w 0xe542ce83390742 0xf60d5838b0b42 0xf601e80ed0141 0x161c2c5853506e9) (w 0x5e4311852103de 0x6b40bf8181035e 0xbfa076c03d0aa6 0xdd40d8c1cf046a)) (q (w 0x16840f785870b16 0x16741c983810b1a 0x6040d7817901da 0x154c0d581ad02fe) (w 0xf5c038403d807a 0x3b6087860480e3 0x16620bcc2b706b9 0xbea01ec509007a))) (q (q (w 0x6f4045417f8bf6 0x60600282e28117 0xdaa0d5c3930661 0xf4c02b41ad872a) (w 0x6f61c884f4835f 0x1b320efc63b0eb9 0x18a402b429385b6 0xd34308433580d2)) (q (w 0xa2428843d78696 0x10b60aa86b687bf 0xdea228c5e704d5 0xf401f44cd845e) (w 0x25601e8094807f 0x18d2284c03d0cb9 0xf408d4521807a 0x48601e81208237)))) (q (q (q (w 0x1b22027c03d009d 0xf43524535807a 0x61601e81848a77 0xbd22a9c03d0df5) (w 0xf419142f5807a 0x16bc1c085ac807b 0xe841c585c48647 0x8141bf45738d5a)) (q (w 0xdb418082bf0d72 0x10b215fc2ef06d6 0x894308442d842e 0x72c1854587844e) (w 0xb4c32141cb81d6 0xb4c0c2430b844e 0x155a2c6c2c30b17 0x13422c8c5630652))) (q (q (w 0x10722cac4dd0652 0xc4c2ed441d8622 0x167606e876c8b33 0x112a2d0c74f06b9) (w 0xb140c2444b861e 0xb2415e86108bb7 0x176419485b88c47 0x171419485b08c53)) (q (w 0x174c19485b48c57 0x18de16b864a8c6b 0x13ba31dc7070bad 0x15da323c4fb0652) (w 0x168a32bc5830652 0x99a32dc5af0652 0xc3c2f742678696 0xcc414683a48cbb)))))) (q (q (q (q (q (w 0xa24150465f8666 0x87c087832a8543 0x54e0a9824e8657 0x4ba041c0830499) (w 0x1b82330c3b1019e 0x2341954691834a 0x836119820c8657 0x1a7629481450a3d)) (q (w 0x1142352c14d04dd 0xdaa228c441062e 0x3540ff46ad84ee 0x43c2f886d08d73) (w 0x3743b781e28be3 0x1b26024825083c7 0xd1a366c2350c19 0x1b861bd83790686))) (q (q (w 0x1bee1a3841f06ed 0x3460a280d102c9 0x23410d831905fd 0x87c2f847078432) (w 0x43c0954711811a 0xa94344471b811a 0x234085812a8e4f 0x6a40d3837a8e57)) (q (w 0x1a34309812c86f7 0x942399c0d90c27 0x24e049812f0096 0x1cfa041c2370105) (w 0x124439fc465087e 0x1f603e82468e8f 0xd0e1a1823306f1 0xd1a3a5c2b104e9)))) (q (q (q (w 0x8dc153474f846e 0xa9e069812f0df6 0x6de10a81b704a1 0xdb2071c40101c5) (w 0x6f61058219037a 0x18cc10ac2230be1 0x1d3c1bc440189e2 0xef421c474f86ee)) (q (w 0x62c0b181c1003e 0x76c12880610092 0xb140af8184803f 0xd3c1b586bd0186) (w 0xd0c1a3859c877b 0x11d424e80930106 0xd0e37b840908aa 0x8d4264868109a1))) (q (q (w 0x23408587070e66 0x134c04f84c1097a 0x65421f81d688eb 0xac41a14195839e) (w 0x1a04264434387f2 0x65426883430e0f 0x132c06e847509aa 0x136426984a7098e)) (q (w 0xd0e0a086fa832b 0x134c3738195097d 0x1c241a7801a832b 0x1bdc152840906d6) (w 0x134406584c907f2 0xe443b284d50362 0x136426984bd0432 0x4aa0cac19509ae))))) (q (q (q (q (w 0xa9a0d8c3dd0816 0x8b2153c12f01c2 0x38430f849d0c5e 0xa9e09780d3054e) (w 0xddc16d8287060d 0xeec1a082e0860f 0x70421b84350826 0x6240c6873e85c3)) (q (w 0x6360b182e08313 0x1be420f83070b91 0x12ec2b78597019e 0x165c1708515019a) (w 0xb3c17784bb0ade 0x20c106812f0a5a 0x86412881b30126 0x19542bf43078122))) (q (q (w 0x8bc2db8307036a 0x86430686cd04a2 0x17220dac4f70122 0x27c14c829b04da) (w 0xddc177856f02ee 0x27c2e441778466 0x1ad410d81770296 0x11542f1862f03b6)) (q (w 0x654048812f036a 0x5de29684f70432 0x944024818b0319 0x76c030820d0106) (w 0x103c2f183dd08b6 0x2440bb84090816 0x65425d856f0b2e 0x5de17784f70432)))) (q (q (q (w 0x7c21a80cf0775 0x140c581630382 0x76c04182510126 0x178c22d812f00c2) (w 0x127425184110772 0x2441778177094a 0x8640ca84bb0b2e 0x37428a401f89ee)) (q (w 0x636048812f02ef 0x6dc1bb8049068d 0x184106808304a2 0x178c1ee845b0d6a) (w 0x634204840b081e 0x65425d856f0122 0x7c2e784f70432 0x1a3406e8180831b))) (q (q (w 0x1840ed80830126 0x178c22d812f01a6 0x127425184110772 0x7c2e7818d094a) (w 0x8640ca85970122 0x1d3c170401f89ee 0x64c01380d382c6 0x184106808304a2)) (q (w 0x116c03781db0d6a 0x182c1f685e307ba 0x101c204840b081e 0x24400f810b0e56) (w 0x65425d856f0b2e 0x34a00fc4f70432 0x76c35a818b0272 0x17e02f837b00c2))))))) (q (q (q (q (q (q (w 0x182069c251041a 0x20c12880d30092 0x182c2f183dd08b6 0x101c204840b081e) (w 0x34e048812f0093 0x182c2f183dd00bd 0x83420384090816 0x7bc2da418184a2)) (q (w 0x37430484890506 0x14440db82a6831b 0x140c300809f0a26 0x8d40c0818d09fa) (w 0x1bac106824d045e 0x38a0dac34f0122 0x63406482e30686 0x19341bb822f0466))) (q (q (w 0x1ad409c80050436 0x178c1bd806103b6 0x117c22a860b0772 0x34c04881b508a6) (w 0x38e2f186b4800b 0x8dc041821b08aa 0x12ac06e84b8831b 0x6d61a784ad0c02)) (q (w 0x4ea14cc74d00c1 0x6d4002804b008e 0x1604880d3031a 0x8dc207845b0301) (w 0xe2023c3450436 0x3c41ec84030c16 0x15c03483ab0d0e 0x8d411b8233034e)))) (q (q (q (w 0x4e4170814707a6 0x182c2f181db0316 0x15c34383d907b6 0x19841e583d307d2) (w 0x69c38580cf01ba 0x86c11a82370466 0x118c097870f068a 0x1400d8091008e)) (q (w 0xf5201cc09104a2 0xee41bb805b0192 0xe4229845f0c16 0x86c11a8237034e) (w 0x244023812f068a 0x118c25480050036 0x1400d8091008e 0x116c3648060800b))) (q (q (w 0xe6205840f07ba 0xe402282990125 0x1a2a002c091000a 0x86404884df01ba) (w 0x11600d834f037a 0x3cc1ac809b00a9 0x7c002820b008a 0x36c3b14005832a)) (q (w 0x602022c0910db2 0x103c22d8091031a 0xb4c05c8184808f 0x82c1b780a10586) (w 0x137c06a812f008e 0x1141a780bd0122 0x1c402b404b89be 0xc8405a84e703ae))))) (q (q (q (q (w 0x16c19a80f701f2 0xdec32486ed041a 0x182c2f183dd08b6 0x1024205840f0806) (w 0xd1407f812b080e 0x12e048804b0036 0x12c10c80490e55 0x7c0ca80050122)) (q (w 0x7e0dc8540800b 0x4ba024c0050b81 0x14278404b8a8a 0x122436e868a80d3) (w 0x12403480870a1e 0x1752002c195000a 0x24427b82190be2 0xce408685ee8093))) (q (q (w 0x1402484d880d3 0xae40c486c28093 0x5143a3835a80e3 0x1c430f81c1055a) (w 0x85c19c820d04a2 0x187a038c3af0872 0x19c15c82ad0906 0x114c22a85eb06b6)) (q (w 0xce41e383e700e2 0x1c4425e4067842e 0x12f2049c00509b6 0x11402f40c9821e) (w 0x178c203860b0122 0x17e20583dd0812 0x1c2069c3a70889 0x178406780dd0952)))) (q (q (q (w 0x8dc0d3804500be 0xce4273821b0466 0x85c04882510e22 0x37402e806680e3) (w 0x117c2f083b9019e 0x137c0228071008e 0x8dc38a84f309ce 0x1a410d8103034e)) (q (w 0x85c19c80910bde 0x11e09280930e22 0x137a02ec1f50d75 0x341ea4067821e) (w 0x4b404684bc80d3 0x1c604f84c101aa 0x172c37b83db0ce5 0x17c2f04093813e))) (q (q (w 0x1604049852f01aa 0x93411a85b900ba 0x244106808304a2 0x14024804709b6) (w 0x1a2024c373024a 0x63434386b50c9a 0x178c09780db019e 0x115430584110772)) (q (w 0x166c024845308be 0x1402384db0122 0x86427c4049824a 0x49400280470092) (w 0x49400280470a2e 0x1261d2832e808f 0x134c00284010b85 0x1aa002c125008e)))))) (q (q (q (q (q (w 0xe7424340478402 0x8e400a874a80bf 0xde4052827304de 0x110430583fb0bce) (w 0x82c0ea843b088a 0xd14091807b00aa 0x129c13d86090986 0xcbc1b984cb098e)) (q (w 0x135c30c84d5028a 0x1aac26881cf0912 0x6ac0fb84c90726 0xd7a00ac4bf09b6) (w 0x43c2fa407b8422 0x24e08685388107 0x51415787490db5 0x88c3918082819f))) (q (q (w 0x36e2e384f5028a 0x3ce2db86d70aed 0x89430882fd0bb9 0xda204ec09d044e) (w 0x3e617e8611044e 0x141428980cf0a21 0x48e2f68082819f 0x13e209cc10f0c0a)) (q (w 0x19b4302413b85ee 0x21c10a41818e7a 0x32406e86fc8313 0x1c14150418b897e) (w 0x6560548739031b 0x13cc27486850eb9 0x4e400281b58dae 0xabc27941bd8672)))) (q (q (q (w 0x65419c8139037a 0x62e0c5800506e6 0x65403386d7019d 0x62c002833906e6) (w 0x6c60d8873c8317 0x1b5c2be84f5010e 0x43c27a41bd800a 0x62c28984d7037a)) (q (w 0x2aa0dec4db0317 0x11ac34140ab87ea 0x740a28631088a 0x65436b85cb0b02) (w 0xfca100c5d101ba 0x8360a2875d0dca 0x145c00283730401 0xcba0c5c1bd0316))) (q (q (w 0x62c1468005073a 0x6a40d385fe8317 0x6f62c481cf034a 0x49426b80dd0029) (w 0x56002818b06b2 0x856162822506e9 0x520c6c18d0c49 0x4a200ac00500be)) (q (w 0x8ce06e821b8bd2 0x16d41f985e30cf9 0xe4c355820d014e 0x21c27940a7803a) (w 0x374055840b025e 0x29e00e80a70b8e 0xa6639e866d08c5 0xa6e11382d706e1))))) (q (q (q (q (w 0x8561b6821506d5 0x540c580a70009 0xa9e13d8608814f 0x71c11d869103c9) (w 0xd14099826306f2 0x111c30582a70036 0x4c00b84070812 0x3cc0e782330252)) (q (w 0x62c1c9832f0d56 0x15942b88015000a 0x15f406e857b0962 0x42c2ed851e8027) (w 0xdac35e84e9044a 0x61200ac34f06da 0x4042744017869a 0x29c00980150036))) (q (q (w 0x1224002818b0726 0xe4c30d40138316 0xe4c1b9818d002b 0x140c58013014f) (w 0xb6415180fc8027 0x4c0fb81aa81fb 0xf32009c18b000a 0xa6c162836d044a)) (q (w 0x12fa094c34f0596 0x1af407e41c78026 0x3f61a7812906d6 0x137c23185e50931) (w 0x14440fb8505028a 0x6ac1c980fd0036 0x140c58013038e 0x632009c18b0912)))) (q (q (q (w 0x1439c839306e6 0x4c00a80130316 0x6fa009c0050316 0xbec17c814b01c2) (w 0xb3c165401584d6 0x3f600984d881c3 0xce409c801309ed 0x173c009851501fa)) (q (w 0x4a600985d50026 0x43406c86670125 0x16e043805a8127 0xc2a0c5c34f0359) (w 0xe5c04e418d870a 0x6b609e8274813b 0xe20dfc383057d 0xdec37d4039811e))) (q (q (w 0x6fe1a481be811f 0x23e1098221011d 0x71e32280b906c9 0x7962ca870709b1) (w 0x65426a82af0da5 0x1194096808d09a6 0x20c24b84910822 0x12f425f80dd05de)) (q (w 0x3ce079862a8107 0xcb411782ff09a5 0x1824141827b03de 0x234309412d897a) (w 0x7cc0d542218432 0x12f408082208477 0xc4c06e812d0a8e 0xc441878082825b)))))))) (q (q (q (q (q (q (q (w 0x136c064837303ca 0x792041c0fd09b2 0x20c11d84d3025a 0x3f426c83730b2a) (w 0x4e43234083897e 0x122096c30f0b72 0x49409c82f70402 0xabc0da404985de)) (q (w 0x1384200809f09e6 0x13e4274809307ee 0x124194812d0d02 0x20c1778129061e) (w 0x6541d2404986e6 0x1a0403380cf0c32 0x494024850d0a2e 0x4a4194830f06e6))) (q (q (w 0x4e427b404985de 0x1242ea830f0106 0x12428a82ef0252 0x16c406986f08093) (w 0xa9c19783930c8e 0x8342de40678626 0x1bcc2bc409387ee 0x1822049c0dd0126)) (q (w 0x1a0404980cf84ca 0x19e06e80670476 0xa6420486f501e5 0x151c189864708c6) (w 0x124009832900ce 0x13c2049c3730106 0x19c2a3829907ee 0xdcc04180130652)))) (q (q (q (w 0x19e02480930476 0x10242f186f109d1 0x1a0403385790bc2 0x4c18980930476) (w 0x19e04180dd0092 0x24e2bf81f10c81 0xb7c0d682a50029 0x82c047821306de)) (q (w 0x172436581910412 0x12ec00282490092 0x14c0e785970ade 0x178c203860b0096) (w 0x10341e484090c5e 0x102c1ee83c10e7a 0x20c04380dd025e 0xa2c27f81c6802b))) (q (q (w 0x1cf42bf8015013e 0x102420585e307ba 0xd3c06e8087025e 0x10427b80830092) (w 0x19c2db811d007e 0xf7439e8092802b 0x13dc043812f0816 0x3740418015007f)) (q (w 0x1ba00ac067000a 0x23c1a381db0326 0xde41bb80850472 0xfb42f183dd0266) (w 0x102420580530c16 0x118c080804b080e 0x20c1a280dd010e 0x15bc25d85b709ee))))) (q (q (q (q (w 0x8bc23840858a8e 0x15fc30581f106f2 0x20c2318299080e 0x2142a38345000a) (w 0x19c27b8067002a 0x18ec06e803e802b 0x541b9808300ce 0x178c37884f6807f)) (q (w 0xfc2e085e10812 0x20c03380150626 0x8ec286401581ba 0x1bc410c860e807f) (w 0x141428784df0372 0xfc28686330d02 0x20c00983130652 0x5428a80150092))) (q (q (w 0x135403884be802b 0x1244208843f0b32 0x32410b844b092e 0x17c26d84d303ca) (w 0x3f400a837309ae 0x12624484d6807f 0x133c26c8015007e 0x19e166864a807f)) (q (w 0x35418682cf0a59 0x5431a4071819a 0x13b2041c3730cb6 0xfcc2f5837d021e) (w 0x142c2d482af0eba 0x4c2ba85ad0b4e 0xabc0ef826c810b 0x15d42d685a70a16)))) (q (q (q (w 0x36c2be408f802a 0xc4c04785a90ba2 0x17c042830f0622 0x1c442764085807e) (w 0x4c047c5a50b5a 0xc4c0ec4093810a 0x11042f3841c81a7 0x13a2069c14501a6)) (q (w 0x34c2bc865d021e 0x197408784f281a7 0x34e01f80d30b7a 0x16042e186f909f1) (w 0xfc06985cb0a2e 0x2160428093011e 0x374240843d0bc1 0x24e06a8758811f))) (q (q (w 0x652069c39d0c35 0x34e04280d306e6 0x13c42f7810d0e29 0x1ae206dc3390312) (w 0x24404f85230eae 0x15d42d2850b003a 0x34c042803f01b6 0x2ae00e80aa81b7)) (q (w 0xdcc31480130b59 0x13e408581b081e7 0x1604048809f0a5e 0x21401f85170b86) (w 0x13da042c0db01a6 0x17542d5803f0312 0x1b52042c08501a7 0x7e206dc21103a2)))))) (q (q (q (q (q (w 0xa9c1de83330726 0x2440f140fd8142 0x404119411d846a 0x142c2d4801d09da) (w 0x4a624480830026 0x4b604180130b51 0xdcc32b80130ae9 0x168c08e85a48273)) (q (w 0x20c09680130a16 0x18ac00985a4823b 0x151c09481388313 0x3f6042803f01fa) (w 0x4e43b280a70239 0x29e042803f01fa 0x3f62ba80150af9 0x476053823b0109))) (q (q (w 0x3742d280910d29 0x19ca094c01d002a 0xc4c09cc6690772 0x16a40488013028a) (w 0x3f409485c70b7e 0x21208ec03f023a 0x144a08ec11d0912 0x4a628580150912)) (q (w 0x13d208ec11d010a 0xa820c8c0150532 0x16a42d2808f02ae 0x3f406785470322) (w 0x29c08e823b06e6 0x2143b2803f010a 0x23e0428129023a 0x54002809d0b9d)))) (q (q (q (w 0x18ec04780850b56 0x16aa053c373011e 0x33e04e85cf002a 0x33a07ec0d50a29) (w 0x3d208ec085011e 0x15c05683d10752 0xc5415a406980d2 0x2b61a28063046e)) (q (w 0x170404881450271 0x1f402a41398a2a 0x66c20281e9069e 0x1724127815302f6) (w 0x142e783130272 0xdcc2d581fd002a 0x29c2bf8359007e 0x1f6047811d010a))) (q (q (w 0x18aa042c33907c5 0x23e1b980130cba 0x13ba053c3730311 0x4c0478329021e) (w 0x23c22685a2811f 0xce403e803f0dae 0x1b5c03e408f81e6 0xdcc09286bb01e7)) (q (w 0x23e03e808f03ea 0x182c22d821d0dc1 0x13b4203840f00a6 0x159c2f0804b046a) (w 0x4c06e85a30966 0x1142448083025a 0x3cc05380910252 0x1f4340803f011e))))) (q (q (q (q (w 0x7ba01fc0d30027 0x2742e082ff045e 0x7ec189815d09ee 0xfc03e809d000a) (w 0x4c2d580150b9e 0xdcc320863a802b 0x4c067803e808b 0x12c02280048097)) (q (w 0x5400985ab00fa 0x560338370800b 0x11607880b10cb1 0x12e33783390b35) (w 0x187a029c33d00f5 0x14b2033c569096a 0x33406a830905a2 0x19e2c4806680f7))) (q (q (w 0x1b203ec28d0d7d 0x8ac02a406d8432 0xbf41b540838136 0xb5c321408f848a) (w 0xecc1b5409d844e 0x2c62f186ca814f 0x33e2ea82310b81 0x7402f823309e9)) (q (w 0xe2419881f709d2 0x3ce118840881a7 0x34c27886330256 0x7b2069c4f709be) (w 0x34c27c411d852e 0x4a614681ec81a7 0xe1427086cf0429 0x137c00e821a825b)))) (q (q (q (w 0x3640d581f709d2 0x13dc24484f5025a 0x4e600280d30766 0x13a400e8093037d) (w 0x24e19784df023a 0x82c346828f09d1 0x116c27a84f106da 0x24c197812b081e)) (q (w 0x18cc27b80d30766 0x4e427b8381000a 0x48c095409381a6 0x3f607e852c81a7) (w 0x75c0e881af016d 0x20402d85e3016f 0x100c1f683dd01ea 0x88c20384090816))) (q (q (w 0x65c1b04081867e 0x2041f685eb00de 0xcfc11180870812 0x2042f186b28103) (w 0x1ec02081270812 0x21c17485150242 0x88c2b785970976 0x151c0ee80930baa)) (q (w 0xd4c30881c306aa 0x1ee12182410e3a 0xcfc18482a50d61 0x47c0908547039a) (w 0x49c06681cf05d2 0x16dc36584450822 0x175411185cf00f6 0x102203dc093010e))))))) (q (q (q (q (q (w 0x334040c1270162 0xb9c0e6820b0612 0xbf407c812106d2 0xecc12185b7010e) (w 0x1b12058c093000a 0x1ec1d980b1047a 0xbca03dc0050b9e 0x1182058c1ef0502)) (q (w 0x47c2a340cd800a 0x1754069833f01f3 0x514138411d810e 0x7c4093857f0812) (w 0x1724296825901b2 0x9040c6809d038a 0x184204ec643054a 0xbac090809d0162))) (q (q (w 0xbac2c3824106fe 0x47204ec24106fe 0x1a82058c093019a 0x73c058820b02ee) (w 0xecc043809d0b6e 0x14049807b023a 0x33c204871a80f7 0x173a04ec5c10baa)) (q (w 0x1ec04e83b3011e 0x272047c0050126 0x14049807b014e 0xc040388514814f) (w 0x23c1bf80a70606 0x1ec04e83b30b9e 0x3e2038c0050126 0xf441df802d00d2)))) (q (q (q (w 0x1d40c9800700ae 0x1bc35a81db00b6 0xfb42f183dd00da 0x101c204840b0806) (w 0x4840208071024e 0x165c25d808703ba 0x1ec2e082190ade 0xb3c07e40578126)) (q (w 0x173c049809d014e 0x15c2db808100f6 0x1ec2e08219010e 0xb6c0bf40578126) (w 0x18340bb822f06fe 0x103420783c908b6 0x2741d980570256 0x1ec04380050b82))) (q (q (w 0xe3406740578126 0x1c7c07c40698706 0x10242f583850baa 0x3d2038c0870256) (w 0xeb407886cb016e 0x151c02880ef017a 0xc0d9811f0242 0x1bc12886b5004a)) (q (w 0x86401c80790022 0x16c030860d043a 0x173c038809b0b82 0x178c03483dd08b6) (w 0x102c207840307da 0x49409584070812 0x15bc2cb84bb010e 0x1022001c0570126))))) (q (q (q (w 0x88c09580d301c6 0xbda012c5170023 0xdb201cc0870022 0xe41d9827d04a6) (w 0xe24198832f000a 0x4aa01cc0930006 0x6042df40578c2a 0x1d5202dc5790a1e)) (q (w 0x9f41bf4069855e 0xbdc1d98057045e 0x8640438011065e 0x14094868100b6) (w 0x15e04980390006 0x13ac01284850b01 0x16c00880570702 0x24c01c80870d02))) (w 0x9600180050252 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,25994340245071138465562628),(1,9408956417033065955353),(2,1040449),(4,126033652970105136648265733),(7,21878194247),(8,4612068860133869092893),(9,16711147585),(10,9445872514449899487256),(11,139105067155660),(13,16711630906),(15,34155881083312061513179161),(18,9408807798245362728985),(23,71335257356829807382732945),(28,9408852834241636433945),(30,1148554807130562720),(31,16912474177),(34,11585127268431583092771),(35,1270060728543592475),(36,139104931938328),(37,1720513604644421711),(39,1450145),(41,1711436583985127484),(42,120958762614908),(46,76776087826061569155473600),(47,16712081633),(51,529870376669163829950157144080),(52,309519165702405851792168845344),(54,85837312243827926880198682),(57,14093884496544901898271),(62,1148554810352222406),(65,1135030264286101628),(66,14020097521898996146236),(69,12987016787981905403921),(73,9408222319298352480281),(74,15101075617),(81,2393574425531799634104970014957638),(84,16711983320),(85,1896055578518954009),(86,945881095376780154737839562781),(92,14698373292),(93,8707917147370107019404),(96,37783433354932895166603276),(99,3514709),(100,68723839311896),(101,1153058409979502793),(104,30528771529030002891366470),(109,563017029738209340),(111,34155881083315910609543176),(112,1153060609002528941),(116,9445818464105129156753),(118,96718677764131256136867865),(121,1445724206372921404),(124,2089018),(125,140754200223945),(141,17114341520),(144,2089104),(148,17114800369),(150,77078356178970718060773404),(153,14093884494345543311407),(157,9298280537558256099353),(161,262473817026211141840735059974),(164,12986944723789992427549),(167,11953940561512800755716),(170,1535796200598241372),(172,14362935495),(173,13134590742770135670829),(175,14698373290),(180,12101424440460527869977),(182,309521886228262389718572482633),(188,14020088513050473627693),(194,15705260236),(197,1139547610761666747),(207,71335257428897847452237997),(208,1085493419445952713),(219,12987016787981436035104),(222,963840147433627727),(223,1148557009375535148),(224,12396716465226405969936),(229,633898146455031147735266369681),(233,32644723813294625893433412),(240,8707908163813707972808),(243,995415928669397190),(246,140204444623080),(255,1441220604597764141),(257,15238541878790879404061),(277,16913268957),(278,195720653922405),(291,1144037465621479582),(293,12987016787982040137801),(298,34156213174253781890277449),(307,2072811),(319,4612235519711112863829),(329,1445786879609634864),(333,1153060607928934573),(334,1878069771338743893),(335,130568490019389275818967082),(336,9372067517708432376006),(340,12987070831177568067609),(355,1157562000948854848),(357,140754468831419),(362,1153060609606852781),(374,1153060609606901989),(378,140753663172768),(401,1157562001888608340),(405,4612235510914549817373),(419,2576145827663652890332513010057222),(427,124826276785104381853261853),(442,128657491853340),(446,1711437685778645052),(469,1787965338231554052),(472,14610172612439680614406),(473,139105066270805),(474,1333105625097642009),(475,1157564759191330942),(476,3547417),(477,14351918195407746891782),(481,3350797),(482,3481929),(484,3481969),(487,4686035998007800537148),(491,139105067270348),(495,136904834842664),(496,1022608598485762101104721190994),(498,3186971),(501,3350811),(503,3547421),(506,3449129),(507,4169401049958750429209),(508,486444291267928137),(509,3547433),(510,14020097521897922068509),(511,3547437),(513,3383611),(514,2048229),(520,3547457),(521,14499618272979467206722),(523,3252549),(525,37783433305411991768399901),(526,1603346895064440905),(528,292182262238213496642069905476),(530,3449161),(531,1121524415354052822),(532,102266124640317),(534,4612235516962065260626),(535,14021056788618216644668),(536,14610298737421724516418),(537,15053020595190753755202),(543,3449173),(545,4612172453921891516445),(548,1531292598621872157),(551,138542827675707),(552,1535795100147032132),(557,3514721),(558,1157562001888510016),(562,3449189),(563,1715930838434857028),(566,1531274456545697797),(567,12961311744027297408778765592730583044),(569,9335119974268373672000),(572,1157564209166024768),(573,1153060609472561325),(574,279807093454676733519435530269),(575,105561505374253),(576,99136086609449551411879961),(578,34155733401262084791279641),(579,17181909233),(582,309519165960682791220285775897),(583,1157562001754062912),(589,9445872497404179644460),(591,1157562008532287552),(592,34155881083312061513310249),(599,1157562001754292288),(603,564532698138107373520033136656),(614,210021687222382),(625,9482747944760381505580),(644,132504104607902),(653,4612235504316674703389),(656,1319056),(659,123152013983788),(665,15772418269),(666,1581200),(667,1661896990164615260),(669,106114751766686),(671,37783433354947741056729117),(673,1144042962843959422),(675,1523770),(676,1153060609606901933),(681,140750441783456),(697,1157562001888378944),(709,1139541013557977306),(710,139104127590618),(711,195720318328867),(712,1144031965982154816),(718,111225344864155832655814697),(720,37783433377478385120804912),(751,262470492037476332791580901380),(753,3416405),(755,3481957),(757,3416445),(761,12987070831177568092189),(763,3121467),(764,3121521),(765,140754468946029),(766,9335178538107838382144),(768,1139548161390289069),(769,14094316844858177667182),(771,12987079838376689066016),(772,16980394171),(773,3383679),(776,136355147104460),(779,1715907196182986784),(780,17181909221),(781,140754200436965),(782,140754603188460),(784,16711876809),(785,1117025214645706970),(787,141295700672596),(790,1139543211641413805),(791,3416421),(793,123149664657433),(795,1139548710340239384),(796,2924885),(798,12986944727638283100185),(799,1711436584052031547),(800,14497276105),(805,139105066909720),(807,138001259675772),(808,1148557009979646172),(809,2576128492272046993798200480104454),(810,14899929289),(812,11585127268431583133738),(815,9372081033454781399232),(817,136905372770497),(818,14021128846213328445500),(821,195721325019237),(824,1139547610761887937),(825,1261048030589878297),(826,1153058409174196425),(827,12544930002084047847509),(828,16712081601),(829,1531279404817883209),(830,1531279404482338889),(831,1896055578049118233),(832,16711868617),(836,1603340847750488137),(838,12987016787981905764384),(839,17181909193),(841,38387896309796549945909280),(843,139104932667585),(844,1144051208979202120),(845,139104932921537),(846,8412616112100734443564),(847,1153060609606951147),(849,16980598910),(850,1603336999258464261),(851,1531292599292960836),(852,1157561452132696160),(854,1153060609606885605),(855,562996688168902685),(856,37783433354950489835978812),(858,186925231865941),(859,1531292599292960850),(864,1720444885033467998),(867,13577312604388260913200),(869,186923151450197),(871,140204713124045),(872,1711437685778513980),(874,4612235508165166907452),(875,16711950537),(877,1603350194404761668),(879,1603468391099310153),(881,128456928654690993488601136),(884,136904567349449),(887,1531292599292977237),(888,1531277205324840989),(891,1878056576125411401),(892,30528955996465789566951449),(895,128657491853396),(896,1135043461647204461),(897,187473511333956),(902,864785694038827049),(905,193520556802127),(907,94564711235612),(908,96717644530287597777657881),(910,1153061708514549982),(911,1711436583582261277),(912,1441214007528095785),(914,209463139803204),(915,1603411766250479689),(916,4612235516962333794389),(918,140204444549313),(919,871547570758171727247049990169),(920,309519165554800378403080085529),(922,4612235516961729716292),(923,4612235516962065260612),(925,37783433377461889225039913),(928,107606942218116410311876681),(929,562996687229378589),(930,37783433323428041223381052),(934,2892057),(943,2892105),(948,1950098774047399961)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2376024,get4 s2376024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2376024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x15e1988427065d 0x15c1c0811f0105 0x940088003024a 0xe04980870072) (w 0x13ea008c72706d5 0x186c2c185cd0df2 0xc02f85c50196 0x19fc2c14025800a)) (q (w 0xe44095805d0816 0x17140488125004a 0x1464002800300be 0x9600280030bae) (w 0xcbc198829703f1 0x4ac07985d88073 0x171404880390722 0x94001800500be))) (q (q (w 0x9600180050bae 0xa6c16282250a85 0x1b5c2c1403986da 0x175c390840b0156) (w 0x942e9851901ba 0x13ea02bc003000a 0x1a042dd81cf0de2 0x4ac20485e30bae)) (q (w 0x146424285830122 0x15c2e280250ba6 0xd6a001c003000a 0x113c07c40258cd6) (w 0x40407c40578006 0xdfa02dc00309ee 0x374102812f0526 0x137c27a83750c66)))) (q (q (q (w 0x40430082c5025a 0x1b3c2a3842901fe 0xe041b582a506da 0x15c1d9800300b6) (w 0xb2a02bc11f000a 0x14c432783b70072 0x13ec08785d90216 0xe600280570006)) (q (w 0x10242f186810ced 0xfdc06e8583025e 0x21c30085d30a32 0x14c4087864f0bb2) (w 0x171410c80030216 0x15c00284fb0072 0xe602b80050bae 0xe42a5810109f5))) (q (q (w 0xe00280570006 0x169a01cc2af0919 0xb241864057855e 0x17615d866480b7) (w 0x1429683950a39 0x1c623c836a80bf 0x17f203ac6390cf9 0xc26e40798d46)) (q (w 0x4c203dc0050b5e 0xde2040c08d0216 0x10ba041c0f700ee 0x182043c5e30bd6) (w 0x7a40fa854f02c6 0x88c1ed855704a2 0x22422a85f3045e 0x76c04384490abe))))) (q (q (q (q (w 0xfac03540618446 0x1dc0c7833b0866 0x1bc38f805306be 0x10fc1f7849100da) (w 0x9442f98061088a 0x15442a6808708aa 0xd6a029c0890446 0xd8a030c33b055a)) (q (w 0xd6a035c2b70222 0xf3c22e407788ce 0x14c272408f858e 0x131425782c70aaa) (w 0x24e257851d08fe 0x7d42ab85910d25 0x22432f86f90a9e 0x1554280855b043e))) (q (q (w 0x131419c809f09ca 0x117404983870722 0x127c2ae84af058e 0x139408480528127) (w 0x24c243855c8137 0x276381867c8127 0x1cd2053c4570c0d 0xe0419840ab8446)) (q (w 0x2de1a486508163 0x3dc32c806308dd 0x87c0354063868a 0x17ac317805c8197) (w 0x3dc2fb835c80bb 0x29e21f80a6819b 0xfe2067c2190c79 0x1d40ad40d3854a)))) (q (q (q (w 0x38e083817880eb 0x3be19e820f06b5 0x3c61a7839506d9 0x18fa06dc33d01b5) (w 0x11a401240f3842e 0xcfc0714025892a 0x25429d813681c7 0x3d611786c0812b)) (q (w 0x75207bc2bd0609 0x51410b816d08a2 0xc6418e807681fb 0x85c0a282af01fa) (w 0xc6c19086b080ef 0x8dc039824c81fb 0x6006800080e7 0x18a006c0570b51))) (q (q (w 0xb1c04a4057820a 0x1202031c55d0b7e 0x5a04ac68d0ebe 0x3fe338836d05ae) (w 0x42e0a8829504f1 0x8a202bc04500ad 0xdac165834d033e 0x47629982cf01ce)) (q (w 0x9dc1a580ff0141 0xe541b8836d0d36 0x186207fc5c30b82 0x180c0f74123872a) (w 0xbc40ab83170766 0x107413786890022 0xf142f3816b02ce 0x16fc21d84410c16)))))) (q (q (q (q (q (w 0x2840a2811d03b6 0x3fc10581230b7a 0x7e4287801d0b4a 0x15e42e085c3072a) (w 0x1a6c2e1401189a6 0x1704008828f0b82 0x17042e183950662 0x134c00185a48023)) (q (w 0x1122008c0110ab2 0x15e207fc22302aa 0x1a0421f84650e82 0x3fc1ad85b10922) (w 0x4762d280110446 0x49e2df82c7090d 0x49c157811d09e1 0x4762d280030022))) (q (q (w 0xcfc2e281150a8d 0x1564008811d0672 0x15e208ec5a50006 0x16c41f986e9076a) (w 0xadc06b80ff053a 0xce4093850f0a4e 0x16f400186190ae6 0x13c40088223023a)) (q (w 0x462e084d30b4a 0x154208ec0030b09 0xe241d0859f000a 0x182c02541278b2e) (w 0x1c4c1c584530b3e 0xd6400182170aa2 0x1542093c1270022 0x28a095c59f0716)))) (q (q (q (w 0x7dc00840a3839e 0x47608e84ca825b 0x42097c39b0021 0xe4c00841398712) (w 0x54e0f9801082a3 0x420aac3a10021 0xe740084163872e 0x5de1d1801082db)) (q (w 0x420bcc2270021 0x8f4008417b8386 0x60611f801082ff 0x420c4c1c90021) (w 0x7c4008418d839a 0x64612b8010831f 0x420c9c2250021 0x9740084097812e))) (q (q (w 0x4612d8010832b 0x91a0cbc2490455 0x9240fc41ab8492 0x6be1248228835b) (w 0x1c6204cc2490131 0xd1404141b1821a 0x33619f80cc8107 0x15a012c2af0049)) (q (w 0x64c0c24057820a 0x6d634b85968367 0x4760da811d0aa1 0x142a881230b2d) (w 0x5c40b98035096e 0x6d60ba8033006e 0xbd40e1c0970a69 0x5141948420838b))))) (q (q (q (q (w 0x54c2c28589039e 0x71e0d381a50346 0x19c4211820b0ded 0x51412a8165054a) (w 0x16140d481a50346 0xcc42438593038e 0x165c0028551072a 0x5960da811d0ae2)) (q (w 0x68c068831d03a5 0x12da068c145034a 0x161406881b58c32 0xe04105836b054a) (w 0xdc01a8033016e 0x15c40ba817302e2 0x5942cf8349023a 0x68c05140d18b2e))) (q (q (w 0xcc2051c1a7034a 0x5a4265411d825e 0x5a60a9833082cb 0x167a0d3c1790365) (w 0x55409c8551007e 0x164a01fc0d10b2e 0xc440e98487055e 0x6940d180a3028a)) (q (w 0x28e068859b0b0a 0x7d400181bd0255 0x161418783330996 0x132a095c28f0d1e) (w 0x166c347812b024e 0x1ada093c58501a2 0x85c38984550bc6 0xc4c068859b0b0a)))) (q (q (q (w 0x162405181b48257 0x4ac01f833102a6 0x5c401b80350066 0x49c2b8817502e6) (w 0x28c0b480668257 0x5c401b80350066 0x49c2b8817502e6 0xdc01a8033036a)) (q (w 0xce0ba817302e2 0x1c4c22b842502c9 0x68c2838033042e 0x1614068859b034a) (w 0x164a019c1270ae2 0xe2c1c385510b3a 0x182c1e4804b0b3e 0x1c4c283845308b2))) (q (q (w 0x4ac019803f042e 0x166c0d481270ae2 0xce2cb858501a2 0xd626080030a39) (w 0xde1a6834b0b15 0xdc401fc13500a9 0xd6413c81850336 0xd341a5834f064a)) (q (w 0xa2c2bf404b806e 0xaac14f40558096 0x80c2ef80b505ba 0x240228057063e) (w 0xfcc1fd84030bc6 0x10406b80a507e2 0xa1c08285350b9e 0x12ec2b7833709ee))))))) (q (q (q (q (q (q (w 0xcc28a84d9003a 0x151c1eb852d030e 0x12c04f86a3069e 0xec2004c0550b56) (w 0xcc218404b8066 0x19e01983ba80ab 0x50a051c0330825 0xcc2ef40b58066)) (q (w 0xce019805681a3 0x157a02bc0050d45 0x42a004c0570012 0x15e0048037064a) (w 0x612082c1790c95 0x15e1a6834b00ae 0x10aa085c1230011 0x55c09f81670ed2))) (q (q (w 0x7414482a104f2 0x153c177870d098a 0xd24192810b0126 0x243518013006e) (w 0x140201bc057013e 0x1a8c00980370246 0xeac02540098012 0x12e20b8054806f)) (q (w 0x190202ac2e501ed 0x54c0ac4057831e 0xd4c37f40f7825a 0x4841bf871d01d2) (w 0xb4416086fe81d3 0x155400985aa8217 0x44c08f80138b5e 0x4860ae81e6823f)))) (q (q (q (w 0x3a4117832b02fd 0x13b418080050b5e 0x16ac33c832f0aaa 0x47c29e833f0216) (w 0x133c076850a81d3 0xd7424b841109da 0xcfc07485a901db 0x40e08f853d0206)) (q (w 0x25c01c828f0ae9 0x332085c72d0236 0x15d418f80b500ca 0x1b6c136822d0b1e) (w 0x12441978465051e 0x4dc08585af010a 0x12cc27680c50212 0x16a42d3811f0a7a))) (q (q (w 0x15542d584cf01d2 0x16aa032c09f0206 0x9ec1934085865e 0xb1437f834d016b) (w 0x1942d6808505ae 0x5f4017853480cb 0x16b419f80ec805f 0x47c29e84ed0202)) (q (w 0x16a2042c0650c3a 0x16ac1978085051a 0x21408c8554810b 0xa3c3398574810b) (w 0xdf424b83b9065e 0xbc37f40c58212 0xdc41b582070696 0x142c27680c50b5a))))) (q (q (q (q (w 0x47c29e813700fe 0x15542d584cf00ca 0x19604285af000a 0x1554032804f0aa5) (w 0x19604285af000a 0x1482042c0970235 0x1bfc2a9802f01ca 0x47c1b5834b069a)) (q (w 0x142aa8065054a 0x16b404f800c812f 0x25e0328097001b 0x25c2d7861d0019) (w 0x16ac2438065054a 0xb640c181ae801b 0x3600680a080cb 0x25e13c81990609))) (q (q (w 0x3162d586190019 0xdb2066c00905d9 0x1a5c2ec40e98012 0x1a940a580d081db) (w 0x163c1ad831704d6 0x141d9406180c2 0x21e111808681a3 0xca080c1770b9d)) (q (w 0xec29040338082 0x14c4002851c8077 0xf82020c387073e 0x14b2081c1cf046a) (w 0x17c27140418082 0x19202fc52d0a5e 0x196078818b033a 0x282085c0350a45)))) (q (q (q (w 0x14b408581550c32 0x47e00486ac8237 0x14b41ac805f0c31 0x86406f405f8142) (w 0x13040018522824f 0x178c35385228257 0x17c297816b0846 0x130400e811b0372)) (q (w 0x148c30c869c826b 0x13f4296813502c2 0x4de197852c826b 0x4d428f80fb0a59) (w 0x151c08a8530827f 0x73c07f86af0672 0x148c02f852f055e 0x147409f852509c2))) (q (q (w 0xa5409b41158256 0x147c29681150a52 0x121c2964115826a 0x1c5a08ac1150a56) (w 0x46c26080770e5e 0x104295805f0a5e 0x1a0428f4041822a 0x149424a845b0082)) (q (w 0x46c10b83cf06be 0x14b41c585310672 0x148c02f852f022a 0x44c2a340418216) (w 0x138408ac1090217 0xd4020805f0a5e 0x2420240358a46 0x17ac07780608083)))))) (q (q (q (q (q (w 0x1b1a02fc2170c5e 0x85c1ad4061855e 0x46e2a9803481df 0x55419881910aa5) (w 0x2416a412b832e 0x4de00184d4826b 0x142209fc09f0069 0x70c18680110302)) (q (w 0x5e4308401182ee 0x8d420d41438326 0x156a0b2c3390112 0x24a0b3c5cd000a) (w 0x4fa0b5c5d3000a 0x4c420485eb0196 0x131406e810f011a 0x140f684dc8263))) (q (q (w 0x131409884d70522 0x18dc1b64131897e 0x25e164809682e3 0x5e40d3864b0d3d) (w 0x541b6417382c6 0x69a00ac16302e6 0x56a066c0e9019a 0x152422080350bce)) (q (w 0x82c0d3810503aa 0x73c0a8801509ae 0x13240a2815309a2 0x3a608e84cf025a) (w 0x132400a807509ad 0x133c0a984d1025a 0x5c43384105823a 0x5440748105006a)))) (q (q (q (w 0x3a406684d481d3 0x5440b440cd82a2 0x75410580b681d3 0x73c0ad8469018e) (w 0x13540a280e909a2 0x334262800509ba 0x186200ac01509ae 0x2c200ac01502a2)) (q (w 0x137400a84c9025a 0x133c06684c5000a 0x2dc16281a6802b 0x1426e81510c3a) (w 0x5401a80cd098a 0x137400284c4802b 0x2de00a84d88163 0x2c61c083950161))) (q (q (w 0x37423e82a50c39 0x1426e80b7099e 0xcbc14784c9097e 0x131425e84d90162) (w 0x522024c4d90092 0x116c2a984bd00fe 0x1a242508469006a 0x1fe05b81b90162)) (q (w 0x135425f85fb099e 0xcbc14784c90246 0x2c4024867909ae 0x39429a40cd89b2) (w 0x1fc01a82a5005e 0xd3c32584cf0942 0x135c26a84c9019a 0xcbc33c8123051e))))) (q (q (q (q (w 0x136425f80b10092 0x67c316402f816e 0x6ba024c2d701ce 0x3c416b80c302be) (w 0x11ca032c0650316 0x1fe30e836d0326 0xd8205bc1350069 0x45c03140c38e4a)) (q (w 0x55419782890142 0x135c001855d0b9e 0xc26b40638b52 0x33608c85a90aba) (w 0x1d14072c10909e9 0x39404740e78672 0x39c2be81f50b6a 0x15f2047c333065e))) (q (q (w 0x151c073808f051e 0x173c00285c70226 0x13d40198534811f 0x27c01a856d0972) (w 0x1a9c36a81470642 0x10fc24584030672 0x15f410b86d10922 0x41c1e785b50dd2)) (q (w 0x44c2a3809f006a 0x174c0b5808f0b9e 0x16a42e88063019a 0xb3c01a40338b9e) (w 0x23e16b803480c7 0x28204fc0bb0069 0xb1401a40a1817a 0xc605e80308177)))) (q (q (q (w 0xd2066c47b0069 0xf401a40e58a76 0x2e605e80b8807b 0xd205ec5490069) (w 0x4ac01a40e181c2 0x126024803481cf 0x5aa01ac07f0069 0x1fe2e783730246)) (q (w 0x99c2be80d3013d 0x13c290804d051e 0x19419780a10236 0x5ac10c807f0b8e) (w 0x13e27a85cf06e6 0x11940ae86df0a9d 0x54c063849103d6 0x88c2ab802506b6))) (q (q (w 0x59c15784e501fe 0xce40b6816b027e 0x55403d85610ac6 0x55403d855502a2) (w 0xd2c05d807080ff 0x46a038c49b034e 0x272069c07f0386 0xabc07f409d828a)) (q (w 0x23c05d801681d3 0x2f200bc67106da 0x4fc0b3408f8696 0x3a406240bb81a6) (w 0xcc40a984e50aae 0x24c03885610672 0x2ec03f807b0ac6 0x4ec26d407181a6)))))))) (q (q (q (q (q (q (q (w 0x1c4042803c80ff 0x21609b855a807b 0x1f405dc2af0065 0x88c12f83170d62) (w 0x12f408781cf013a 0x1f626284d10992 0xecc00a80030069 0x4e4062803d06e6)) (q (w 0x31c224401580e2 0xabc344846909ca 0x24c2ab854f0ac2 0x1f426d40358006) (w 0x4fc0428015006a 0x3140a9812d01ee 0xf403881390662 0xd606e8068802b))) (q (q (w 0xf6346874d0ce5 0x1a626d81310979 0x1c6049839f0065 0x1ea03ec0030135) (w 0x2c426b8071070e 0x158403e80f880e3 0x1f600a84c50aaa 0x43c01a813f0b4d)) (q (w 0x16b428584ed043e 0x21600a80030122 0x12fc06e861701e5 0x32425e80f9011a) (w 0x1f404284cf09b6 0xe2c1c083870066 0x9fc26a4085802a 0x136c26e813f0672)))) (q (q (q (w 0x5426780b100e2 0x1ad43944071810a 0x31c0124091842e 0x24610b82af0122) (w 0x42434081650b65 0x173427981130a8e 0x1cc408540918122 0x1ca204dc4f30af6)) (q (w 0xabc03b85830672 0xfa048c0910136 0x4fc048803f8226 0x39c0388085002a) (w 0x2461ca839f0066 0x181c2ba86810b45 0x169c012845b0d1a 0x13b409f8089043e))) (q (q (w 0xcc048848f0b5e 0x1ec00a839f072a 0x1b2a048c071010a 0x1a042ab809b814e) (w 0x2240b3801f0a9e 0x24c272813f0432 0x1c404885630026 0x4e00a808500f6)) (q (w 0x85c0018035097d 0x4da01ac10f011a 0x314001803500d2 0xd61ac80150026) (w 0x314034c0030979 0x136a01ac0350026 0x4c0628003005e 0x4c2434035806a))))) (q (q (q (q (w 0xc01a84d700e3 0x49a01ac013018a 0xcbc147854f003a 0x2dc2ad84e50a02) (w 0x5404984c5018a 0x312042c013006a 0x153a046c09304fe 0x2342ad8675007a)) (q (w 0x86419c809b0aae 0x24c28084e50112 0x15842628013018a 0xf601a8015010a) (w 0x21401e807d0ac5 0xf60898035806a 0x46401a86790ba5 0x5401a801d01be))) (q (q (w 0x1fa03ec013018a 0x7c3a18513037e 0x51403e84df0a32 0x151c1978015018a) (w 0x160a01ec013007a 0x4c07d803d0232 0x1a3c0d6403d806a 0x1f60098331002a)) (q (w 0x82c10b807900fd 0xd4092832f007a 0x1f400a8013018a 0x1f608c8034807b) (w 0xf403e813f0b99 0x7bc16e84cc807b 0x55c00784190146 0xcbc1ab83df012a)))) (q (q (q (w 0x15ac19881ad03ba 0x76c0a084530c16 0xf434684550bc6 0x13cc10c85c70112) (w 0x31409f857b002a 0x19e401a810b0026 0x5c03f400f806a 0xcbc062820b042e)) (q (w 0x1f600a8013006a 0xac400580190ca5 0x151c06f824b0266 0x1fa005c609009e) (w 0x4f4130800b0176 0x9bc139825f0622 0x110422a849d0bce 0x1c403e867b0dee))) (q (q (w 0x514197803d002a 0x2e0078013018a 0x31403f833904fd 0x15f4009832f001e) (w 0xf400a800b00e2 0x27c1b380b48017 0x23c0728099009a 0x2c00a8065002e)) (q (w 0x1c40098035065e 0x46c01d800f04d2 0x4c3478013006a 0x2c09f84d48017) (w 0x5e009868e801f 0xbc26b807709b5 0x5400b84c90cf2 0xd40058013018a)))))) (q (q (q (q (q (w 0xc2d6400b801e 0x4a403d400f89b6 0x56050800a8027 0xbbc00986630125) (w 0x4440b24013802a 0x660bd805a802f 0x4c2af80490309 0x34068834b069a)) (q (w 0x36031836b016e 0xd60c580b90b19 0x13b201dc10d00b9 0x2c1f9862f02b6) (w 0x74052801309ea 0xcbc14784e9097a 0x2c00984f501ae 0x554272403d89be))) (q (q (w 0x17423b810d00c2 0x35c1da83f307ea 0x137c005801309ea 0x31c377403d807a) (w 0x4b42778217004a 0x13a4310868109da 0x12f400984f5007a 0x13ec00284e4807b)) (q (w 0x4b407b82a08093 0x13a2026c0130272 0xf2427786e90d8e 0x3bc24584930206) (w 0x35c27d833909da 0x13d400582b709be 0x13414482650026 0xf427980a90c32)))) (q (q (q (w 0xe2c03484e4809f 0xf42798619009e 0xe04024403d89da 0xf601e84f9072a) (w 0x12600586190141 0x5a201ec4f7007a 0x123434c404f82aa 0xadc22485bb009e)) (q (w 0x2c08880130ba6 0x82c1fc858280b7 0x4941ac807901da 0x16e02d85ae80bb) (w 0x176410f8025018e 0x9600985d3072a 0x44401c828f0b05 0x31201cc0130ba6))) (q (q (w 0xcbc01c85d900ba 0x174c00582b3004a 0x9627d85d70026 0xe615b81110919) (w 0x32c248843f00b5 0x173430c83950bb2 0x4c2e9800b004a 0x158a012c4fb0bae)) (q (w 0x160a012c02500f6 0x16ec09685af00ea 0x158c2b9804f0662 0x2c00985d300f6) (w 0xf202dc0250bae 0x47c00d85d90d5e 0x16ec2d781cf0226 0x158c2b9804f065e))))) (q (q (q (q (w 0x9402d85cd00f6 0x3200dc4dd0bae 0xadc363400d81c2 0xc25f402581ae) (w 0x6c002850080b7 0x241b58381072a 0xadc15985170a22 0x260098513054a)) (q (w 0x13c374872f0a09 0x1254286845b009f 0x44419c836301fe 0xd401e85170446) (w 0x2400985130142 0xd625f850b0016 0xf407f804f0a19 0xd1425f80090142))) (q (q (w 0x144c071849508b6 0x2c01a85470026 0x47c19740098a16 0x145c01ac395002a) (w 0x46400d40098012 0x1402004c009009f 0x1454285800900b6 0x1aa4002855e8013)) (q (w 0x16e00982ef02ee 0x72a007c00f0ac1 0x5bc0ca80210242 0x70c0bb815d031e) (w 0x5dc0e240218312 0xec20481fe80bb 0x2c2d5403b81aa 0x10240d884ce80c3)))) (q (q (q (w 0x32c01e40638a16 0x4c2d480630bd6 0x18c19180c480c7 0x312031c00b000a) (w 0x16ac00280630c4e 0x196044806e80c7 0x188a031c0630aa9 0xa1c02a40698026)) (q (w 0x19610c806480ab 0x6a029c00300a5 0xd4c00d406f86a2 0x1d61c5801a80e3) (w 0x6a03bc38f0035 0x91400d407985d2 0x1f609c801a80f7 0x6aa00dc37f0035))) (q (q (w 0x444029407f86e6 0x14c020856080a7 0x2a430c803d009a 0x2c05084c50016) (w 0x1bc0c2405380c6 0xce429f406f80e2 0x151c08485d50b6e 0x1722038c0130baa)) (q (w 0xe640064015802a 0x216029855e801b 0xc046c00b09b1 0x5140614091810a) (w 0xec04640938446 0x12fc0428015001e 0x21400180628077 0x254017803b012b))))))) (q (q (q (q (q (q (w 0x26c2dc403b809e 0x2cc01b40958112 0x3d40f74037815e 0x27600280848133) (w 0x33204fc1550201 0x1754097808f0286 0x1404280a10016 0x174380408f8076)) (q (w 0x14042808f06b2 0x176050800b0076 0x24c2db80570afd 0x284005805d0a7e) (w 0x42401d8345002a 0x2140898547011e 0x2c27b803b000a 0x17605080610142))) (q (q (w 0x5415c814b0e6d 0x23e02e803b0672 0x1cc045834706ed 0xc4c0e88455093a) (w 0x173c380842d00be 0x12ec2b7833906b2 0x13dc10b8015011e 0x13da02fc05d0076)) (q (w 0x5340164073822a 0x10c0e084390786 0x10fc067806503b6 0x125c248845507de) (w 0x1cc3a2835f010e 0x13dc047805f05de 0xce400a80a109b2 0x24402e82170076)))) (q (q (q (w 0xb6050800b0142 0x332021c0a10119 0x195403f8205007e 0x175400f857f022e) (w 0x2840028085005a 0xec00a809b0b6e 0x17427b80890432 0x342e740158086)) (q (w 0x1404280a1002a 0x2c01685d50076 0x28403040058142 0x53c1348005800a) (w 0x563718004801b 0x1200fc1a10009 0xa24002402d83c2 0xfe14380048077))) (q (q (w 0x12021c28b0009 0x4fc002405d84ca 0x15602a800480bf 0x12030c0970009) (w 0x64002406980d2 0x10602080048033 0x14da002c04d0009 0x1a2026c025056e)) (q (w 0x1bc016801b00f6 0x1dc142806102b2 0x6e02e8079007e 0x262016c2b700bd) (w 0x10fc0ae86f10626 0x122c24885b70c16 0x4442d583fd079e 0x186027805f007a))))) (q (q (q (q (w 0x1a62af800309b1 0x1862ea85ab00c2 0x74236800100b1 0x2b402284d90112) (w 0xee421f81130a8e 0x125c24884030c16 0x15bc1fe83cf0916 0x4442d582170a2a)) (q (w 0x92000c05f007a 0x6c2e780cb0bf2 0x145401e805f0002 0x175403080690afe) (w 0xa9400840018b56 0x18440388327040e 0x62400f80550042 0x16ac02e85cf013e))) (q (q (w 0x44c01e80430002 0x14fc02b85b68023 0x42d58011056e 0xce402f803d0222) (w 0x16ac034804f0baa 0x14400c80308023 0x70c29a818d01d6 0x401f805b0046)) (q (w 0x20a000c05f0022 0x12740dd83470806 0x36c24583130282 0xa7407e873b0b42) (w 0x35c1be84430156 0x12ec00085cf056e 0x442bf85150ade 0xf408885ab0446)))) (q (q (q (w 0xce4089854700be 0x16ac034804f0baa 0x5c2d140018082 0x2c01e85ad099e) (w 0xcbc03a8333000a 0x4600086810076 0x8dc00680370095 0x1bc415480ab03a2)) (q (w 0x15a426884b5017e 0xac1ff843f08b6 0x12541e780270052 0x44406084970922) (w 0x2c01683390196 0x136a00bc00102c2 0x4410c8017012a 0xf4340800901ae))) (q (q (w 0x1400980330016 0xec199832f00ea 0xe426740118002 0x11a00bc5ad0aea) (w 0x10541f280670266 0x1c00684b1046e 0xaa40db806d0626 0x146c055848d00ca)) (q (w 0x86404583390112 0x13240268008800f 0x182c1f7845b000e 0xadc2458497092a) (w 0x2c19c80cb0222 0x35c00a40078432 0x6e434684590012 0x1c26d85810112)))))) (q (q (w 0x2c01e80170432 0x1d400280130066 0x401d8333065e 0x36404040058022) (w 0x1ac24b841100a6 0xf403182230016 0x4c0028033001e 0x1f402440078002)) (q (w 0x140038001013a 0x1e0008035000b 0x14c0318003005d 0x8005000e) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h52 h58 h64 h73 h84 h90 h91 h92 h94 h122 h123 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u82 := (R (R (R (R u90 (R Z1336 u89 89) 90) u92 92) u94 94) u122 122)
  have u74 := (R (R (R (R u90 (R Z1337 u89 89) 90) u92 92) u94 94) u122 122)
  have u75 := (R u74 (R u73 (R u65 Z415 65) 73) 74)
  have u77 := (R u74 (R u73 (R u65 Z418 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z422 65) 73) 74)
  have u10 := (R u74 Z440 74)
  have u76 := (R u90 (R u74 (R u73 Z469 73) 74) 90)
  have u78 := (R u90 (R u74 (R u73 Z472 73) 74) 90)
  have u106 := (R u90 (R u74 (R u73 Z476 73) 74) 90)
  have u18 := (R u82 Z864 82)
  have u95 := (R (R (R u91 (R (R Z1390 u75 75) u89 89) 91) u92 92) u123 123)
  have u83 := (R (R (R u91 (R (R Z1391 u75 75) u89 89) 91) u92 92) u123 123)
  have u31 := (R u95 Z1553 95)
  have u19 := (R u83 Z917 83)
  have u87 := (R u95 (R u83 (R u71 Z1172 71) 83) 95)
  have u115 := (R (R (R u83 (R (R Z966 u67 67) u81 81) 83) u84 84) u87 87)
  have u51 := (R u115 Z2594 115)
  have good : Claims4 f s2376024 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),(R u37 Z2294 37),Z3545,(R (R (R u1 Z18 1) u5 5) u9 9)⟩,⟨Z759,(R u115 Z2632 115),Z3835,Z759⟩,⟨Z1503,Z2886,(R Z3984 u84 84),Z1503⟩,⟨(R u101 Z1896 101),Z3291,Z4112,(R u101 Z1896 101)⟩⟩,⟨⟨(R (R (R (R Z188 u66 66) u67 67) u76 76) u84 84),Z2347,Z3652,(R (R (R (R Z188 u66 66) u67 67) u76 76) u84 84)⟩,⟨(R (R u82 (R (R Z913 u66 66) u81 81) 82) u84 84),(R u101 Z2729 101),Z3884,(R (R u82 (R (R Z913 u66 66) u81 81) 82) u84 84)⟩,⟨(R u95 (R u91 Z1598 91) 95),(R u57 Z2928 57),Z4007,(R u95 (R u91 Z1598 91) 95)⟩,⟨Z1957,Z3309,Z4131,Z1957⟩⟩,⟨⟨Z334,Z2414,Z3712,Z334⟩,⟨(R Z1102 u18 18),Z2783,(R Z3941 u76 76),(R Z1102 u18 18)⟩,⟨Z1723,(R u57 Z3116 57),Z4058,Z1723⟩,⟨Z2034,Z3375,(R Z4150 u60 60),Z2034⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R u57 Z2493 57),Z3775,(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨Z1202,Z2821,(R Z3961 u78 78),Z1202⟩,⟨Z1818,(R Z3183 u58 58),Z4077,Z1818⟩,⟨(R Z2191 u44 44),Z3437,(R Z2191 u44 44),(R Z2191 u44 44)⟩⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u18 18),(R (R Z2325 u77 77) u105 105),Z3615,(R (R Z61 u10 10) u18 18)⟩,⟨Z771,(R u115 Z2675 115),Z3868,Z771⟩,⟨Z1510,Z2909,(R Z3989 u84 84),Z1510⟩,⟨(R u37 Z1906 37),Z3296,Z4116,(R u37 Z1906 37)⟩⟩,⟨⟨Z264,(R (R Z2377 u78 78) u106 106),Z3658,Z264⟩,⟨(R (R (R Z995 u19 19) u28 28) u52 52),Z2755,(R Z3897 u78 78),(R (R (R Z995 u19 19) u28 28) u52 52)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R u57 Z3011 57),Z4011,(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z3319,(R Z4136 u106 106),(R u37 (R u7 Z1974 7) 37)⟩⟩,⟨⟨(R u7 Z341 7),Z2435,Z3718,(R u7 Z341 7)⟩,⟨(R u7 Z1139 7),Z2791,(R Z3948 u76 76),(R u7 Z1139 7)⟩,⟨Z1728,(R u121 Z3132 121),Z4063,Z1728⟩,⟨Z2054,Z3385,(R Z4155 u60 60),Z2054⟩⟩,⟨⟨(R (R Z621 u5 5) u9 9),Z2541,Z3782,(R (R Z621 u5 5) u9 9)⟩,⟨Z1224,(R u115 Z2837 115),(R Z3968 u78 78),Z1224⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z3205 u122 122),Z4087,(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R (R Z2219 u75 75) u105 105) u123 123),Z3446,(R (R (R Z2219 u75 75) u105 105) u123 123),(R (R (R Z2219 u75 75) u105 105) u123 123)⟩⟩⟩,⟨⟨⟨Z141,Z2335,Z3619,Z141⟩,⟨Z777,Z2684,Z3876,Z777⟩,⟨Z1520,(R u57 Z2920 57),(R Z3993 u84 84),Z1520⟩,⟨(R u37 Z1910 37),Z3301,Z4121,(R u37 Z1910 37)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z2383,Z3665,(R (R (R Z298 u66 66) u69 69) u78 78)⟩,⟨Z1028,Z2765,Z3915,Z1028⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4016,(R (R Z1632 u28 28) u64 64)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z3330,Z4140,(R u101 (R u71 Z2000 71) 101)⟩⟩,⟨⟨Z386,(R (R Z2461 u44 44) u64 64),Z3756,Z386⟩,⟨Z1189,Z2795,(R Z3952 u76 76),Z1189⟩,⟨Z1750,(R u121 Z3142 121),Z4068,Z1750⟩,⟨(R u57 Z2070 57),Z3424,Z4163,(R u57 Z2070 57)⟩⟩,⟨⟨Z705,(R (R Z2566 u18 18) u58 58),Z3823,Z705⟩,⟨(R u57 Z1253 57),Z2862,(R Z3973 u78 78),(R u57 Z1253 57)⟩,⟨(R u37 Z1873 37),(R (R Z3210 u94 94) u122 122),Z4103,(R u37 Z1873 37)⟩,⟨Z2254,Z3508,Z2254,Z2254⟩⟩⟩,⟨⟨⟨Z159,Z2342,Z3644,Z159⟩,⟨(R (R Z806 u76 76) u78 78),(R u37 Z2703 37),Z3880,(R (R Z806 u76 76) u78 78)⟩,⟨(R u95 (R u91 Z1586 91) 95),(R u57 Z2924 57),(R Z3998 u84 84),(R u95 (R u91 Z1586 91) 95)⟩,⟨(R u101 Z1932 101),Z3305,(R Z4127 u60 60),(R u101 Z1932 101)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z2394,Z3696,(R u7 (R Z317 u5 5) 7)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u87 87),Z2770,Z3931,(R (R (R Z1072 u69 69) u81 81) u87 87)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u57 Z3106 57),Z4054,(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2028,Z3339,Z4145,Z2028⟩⟩,⟨⟨(R (R Z568 u10 10) u44 44),Z2482,Z3761,(R (R Z568 u10 10) u44 44)⟩,⟨Z1197,Z2802,(R (R Z3957 u60 60) u76 76),Z1197⟩,⟨(R Z1788 u51 51),Z3158,Z4072,(R Z1788 u51 51)⟩,⟨(R (R (R Z2141 u10 10) u44 44) u58 58),Z3432,Z4167,(R (R (R Z2141 u10 10) u44 44) u58 58)⟩⟩,⟨⟨(R u7 Z723 7),(R Z2588 u122 122),Z3829,(R u7 Z723 7)⟩,⟨(R Z1471 u31 31),(R (R Z2880 u52 52) u64 64),(R Z3978 u78 78),(R Z1471 u31 31)⟩,⟨(R u101 Z1889 101),(R (R Z3234 u31 31) u64 64),Z4107,(R u101 Z1889 101)⟩,⟨(R (R Z2271 u76 76) u106 106),Z3514,(R (R Z2271 u76 76) u106 106),(R (R Z2271 u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2299,Z3589,(R u1 Z36 1)⟩,⟨Z768,(R u115 (R u83 Z2636 83) 115),Z3854,Z768⟩,⟨Z1504,Z2888,(R Z3985 u84 84),Z1504⟩,⟨(R u101 Z1901 101),Z3292,Z4113,(R u101 Z1901 101)⟩⟩,⟨⟨(R (R (R (R Z191 u66 66) u67 67) u76 76) u84 84),Z2348,Z3653,(R (R (R (R Z191 u66 66) u67 67) u76 76) u84 84)⟩,⟨(R (R (R (R Z992 u18 18) u19 19) u28 28) u52 52),(R u101 Z2736 101),Z3885,(R (R (R (R Z992 u18 18) u19 19) u28 28) u52 52)⟩,⟨(R u95 (R Z1603 u87 87) 95),(R (R u57 Z2929 57) u58 58),(R Z4008 u106 106),(R u95 (R Z1603 u87 87) 95)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z3310,(R Z4132 u106 106),(R u37 (R u7 Z1962 7) 37)⟩⟩,⟨⟨(R u7 Z338 7),Z2415,Z3713,(R u7 Z338 7)⟩,⟨(R u82 Z1109 82),Z2784,(R Z3944 u76 76),(R u82 Z1109 82)⟩,⟨Z1724,(R u57 Z3117 57),Z4059,Z1724⟩,⟨Z2051,Z3380,Z4151,Z2051⟩⟩,⟨⟨Z602,(R u57 Z2497 57),Z3776,Z602⟩,⟨Z1205,(R Z2829 u51 51),(R Z3964 u78 78),Z1205⟩,⟨Z1831,(R (R Z3184 u58 58) u64 64),Z4078,Z1831⟩,⟨(R Z2193 u44 44),Z3439,(R Z2193 u44 44),(R Z2193 u44 44)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2329,Z3616,(R u7 (R u1 Z89 1) 7)⟩,⟨Z773,(R u115 Z2676 115),Z3873,Z773⟩,⟨Z1514,Z2910,(R (R Z3990 u84 84) u106 106),Z1514⟩,⟨(R u37 Z1907 37),Z3297,Z4117,(R u37 Z1907 37)⟩⟩,⟨⟨Z267,(R (R Z2378 u78 78) u106 106),Z3660,Z267⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z2757,(R Z3899 u84 84),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z3095,Z4013,(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u101 (R u71 Z1988 71) 101),Z3321,(R (R Z4137 u60 60) u106 106),(R u101 (R u71 Z1988 71) 101)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z2456 u44 44) u64 64),Z3719,(R u7 Z344 7)⟩,⟨(R u7 Z1145 7),Z2792,(R Z3949 u76 76),(R u7 Z1145 7)⟩,⟨Z1729,(R u121 Z3136 121),Z4064,Z1729⟩,⟨Z2056,Z3386,Z4156,Z2056⟩⟩,⟨⟨(R (R Z625 u5 5) u9 9),(R (R Z2562 u52 52) u58 58),Z3783,(R (R Z625 u5 5) u9 9)⟩,⟨Z1228,(R u115 Z2843 115),(R Z3970 u78 78),Z1228⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z3206 u94 94) u122 122),Z4091,(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R (R Z2220 u75 75) u105 105) u123 123),Z3449,(R (R (R Z2220 u75 75) u105 105) u123 123),(R (R (R Z2220 u75 75) u105 105) u123 123)⟩⟩⟩,⟨⟨⟨Z155,Z2336,Z3620,Z155⟩,⟨Z778,Z2685,Z3877,Z778⟩,⟨(R u95 (R u91 Z1580 91) 95),(R u57 Z2921 57),(R Z3995 u84 84),(R u95 (R u91 Z1580 91) 95)⟩,⟨(R u37 Z1912 37),Z3302,Z4124,(R u37 Z1912 37)⟩⟩,⟨⟨(R u7 Z306 7),Z2385,Z3670,(R u7 Z306 7)⟩,⟨Z1030,Z2766,(R Z3921 u106 106),Z1030⟩,⟨(R u95 Z1641 95),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4050,(R u95 Z1641 95)⟩,⟨Z2011,Z3331,Z4141,Z2011⟩⟩,⟨⟨Z500,Z2462,Z3758,Z500⟩,⟨Z1191,Z2796,(R Z3953 u76 76),Z1191⟩,⟨(R (R (R Z1760 u66 66) u97 97) u106 106),(R u121 Z3143 121),Z4069,(R (R (R Z1760 u66 66) u97 97) u106 106)⟩,⟨(R u57 Z2076 57),Z3425,Z4164,(R u57 Z2076 57)⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z2567 u18 18) u52 52) u58 58),Z3824,(R u7 Z714 7)⟩,⟨Z1447,Z2863,(R Z3974 u78 78),Z1447⟩,⟨(R u37 Z1879 37),Z3211,Z4104,(R u37 Z1879 37)⟩,⟨Z2255,Z3509,Z2255,Z2255⟩⟩⟩,⟨⟨⟨Z160,Z2343,Z3645,Z160⟩,⟨(R (R Z807 u76 76) u78 78),(R u37 Z2712 37),Z3881,(R (R Z807 u76 76) u78 78)⟩,⟨(R u95 Z1589 95),(R u57 Z2925 57),Z4001,(R u95 Z1589 95)⟩,⟨(R u101 Z1936 101),Z3306,Z4128,(R u101 Z1936 101)⟩⟩,⟨⟨(R u71 Z320 71),Z2401,Z3707,(R u71 Z320 71)⟩,⟨(R (R (R Z1075 u69 69) u81 81) u87 87),Z2771,(R Z3933 u60 60),(R (R (R Z1075 u69 69) u81 81) u87 87)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u57 Z3110 57),Z4055,(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2030,Z3351,Z4146,Z2030⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z2485,Z3762,(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨Z1199,Z2806,(R Z3958 u76 76),Z1199⟩,⟨(R Z1791 u51 51),(R (R Z3179 u58 58) u64 64),Z4073,(R Z1791 u51 51)⟩,⟨(R (R (R Z2143 u10 10) u44 44) u58 58),Z3433,(R (R (R Z2143 u10 10) u44 44) u58 58),(R (R (R Z2143 u10 10) u44 44) u58 58)⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R u115 (R u83 Z2624 83) 115),Z3830,(R u95 (R u71 Z739 71) 95)⟩,⟨(R Z1473 u31 31),(R (R Z2881 u52 52) u64 64),(R Z3979 u78 78),(R Z1473 u31 31)⟩,⟨(R u101 Z1891 101),(R (R Z3235 u31 31) u64 64),Z4108,(R u101 Z1891 101)⟩,⟨(R (R Z2272 u76 76) u106 106),Z3515,(R (R Z2272 u76 76) u106 106),(R (R Z2272 u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u101 Z2304 101),Z3613,(R u1 Z39 1)⟩,⟨Z769,(R (R u115 Z2641 115) u123 123),Z3861,Z769⟩,⟨Z1508,Z2906,(R Z3987 u84 84),Z1508⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3293,(R Z4114 u106 106),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩⟩,⟨⟨Z247,Z2358,Z3654,Z247⟩,⟨(R (R (R Z993 u18 18) u19 19) u52 52),Z2753,Z3886,(R (R (R Z993 u18 18) u19 19) u52 52)⟩,⟨Z1606,(R u121 Z2939 121),Z4009,Z1606⟩,⟨(R u37 (R u7 Z1971 7) 37),Z3314,(R Z4133 u106 106),(R u37 (R u7 Z1971 7) 37)⟩⟩,⟨⟨(R u7 Z339 7),Z2420,Z3715,(R u7 Z339 7)⟩,⟨(R u82 Z1115 82),Z2788,(R Z3945 u76 76),(R u82 Z1115 82)⟩,⟨Z1726,(R u57 Z3118 57),Z4061,Z1726⟩,⟨Z2052,Z3382,Z4152,Z2052⟩⟩,⟨⟨Z609,(R u121 (R u115 Z2516 115) 121),Z3778,Z609⟩,⟨Z1222,(R u115 Z2833 115),(R Z3965 u78 78),Z1222⟩,⟨(R (R Z1839 u44 44) u52 52),Z3186,Z4079,(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2194 u44 44),Z3441,(R Z2194 u44 44),(R Z2194 u44 44)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2330,Z3617,(R u7 (R u1 Z99 1) 7)⟩,⟨Z774,(R u115 Z2678 115),Z3874,Z774⟩,⟨Z1515,Z2911,(R Z3991 u84 84),Z1515⟩,⟨(R u37 Z1908 37),Z3298,Z4119,(R u37 Z1908 37)⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z2381 u78 78) u106 106),Z3661,(R Z270 u5 5)⟩,⟨Z1025,Z2758,Z3901,Z1025⟩,⟨(R (R Z1630 u31 31) u64 64),(R (R Z3099 u122 122) u123 123),(R Z4014 u60 60),(R (R Z1630 u31 31) u64 64)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z3322,(R Z4138 u106 106),(R u101 (R u71 Z1997 71) 101)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z2458 u44 44) u64 64),Z3722,(R u71 Z362 71)⟩,⟨Z1182,Z2793,(R Z3950 u76 76),Z1182⟩,⟨Z1732,(R u121 Z3137 121),Z4065,Z1732⟩,⟨Z2057,Z3388,Z4157,Z2057⟩⟩,⟨⟨(R Z675 u10 10),(R (R (R Z2563 u18 18) u52 52) u58 58),Z3809,(R Z675 u10 10)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z2856 u87 87),(R (R Z3971 u78 78) u106 106),(R (R Z1229 u84 84) u87 87)⟩,⟨Z1865,(R (R Z3207 u94 94) u122 122),Z4095,Z1865⟩,⟨(R (R Z2221 u75 75) u123 123),Z3452,(R (R Z2221 u75 75) u123 123),(R (R Z2221 u75 75) u123 123)⟩⟩⟩,⟨⟨⟨Z157,Z2340,Z3632,Z157⟩,⟨Z794,Z2687,Z3878,Z794⟩,⟨(R u95 Z1583 95),(R u57 Z2922 57),(R (R Z3996 u60 60) u84 84),(R u95 Z1583 95)⟩,⟨(R u37 Z1913 37),Z3303,Z4125,(R u37 Z1913 37)⟩⟩,⟨⟨(R u7 Z315 7),Z2388,Z3689,(R u7 Z315 7)⟩,⟨Z1032,Z2767,Z3923,Z1032⟩,⟨(R u95 Z1642 95),(R (R Z3103 u92 92) u123 123),Z4051,(R u95 Z1642 95)⟩,⟨Z2022,Z3335,Z4143,Z2022⟩⟩,⟨⟨(R (R Z514 u9 9) u27 27),Z2473,Z3759,(R (R Z514 u9 9) u27 27)⟩,⟨Z1193,Z2797,(R Z3954 u76 76),Z1193⟩,⟨(R (R (R Z1763 u66 66) u97 97) u106 106),(R u121 Z3144 121),(R Z4070 u106 106),(R (R (R Z1763 u66 66) u97 97) u106 106)⟩,⟨(R (R Z2138 u44 44) u58 58),Z3427,(R Z4165 u60 60),(R (R Z2138 u44 44) u58 58)⟩⟩,⟨⟨(R u7 Z716 7),(R u82 Z2574 82),Z3827,(R u7 Z716 7)⟩,⟨(R Z1469 u31 31),Z2869,(R Z3976 u78 78),(R Z1469 u31 31)⟩,⟨(R u37 Z1880 37),(R Z3232 u64 64),(R Z4105 u106 106),(R u37 Z1880 37)⟩,⟨Z2257,Z3510,Z2257,Z2257⟩⟩⟩,⟨⟨⟨Z161,Z2344,Z3647,Z161⟩,⟨(R (R Z810 u76 76) u78 78),(R u37 Z2716 37),Z3882,(R (R Z810 u76 76) u78 78)⟩,⟨(R u95 (R u91 Z1591 91) 95),(R u57 Z2926 57),Z4002,(R u95 (R u91 Z1591 91) 95)⟩,⟨(R u101 Z1939 101),Z3307,Z4129,(R u101 Z1939 101)⟩⟩,⟨⟨(R u71 Z322 71),Z2411,Z3708,(R u71 Z322 71)⟩,⟨Z1076,Z2780,(R (R Z3939 u76 76) u78 78),Z1076⟩,⟨(R u37 (R u1 Z1678 1) 37),(R u57 Z3111 57),(R Z4056 u106 106),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2031,Z3359,Z4147,Z2031⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z2487,Z3763,(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨Z1200,Z2808,(R Z3959 u76 76),Z1200⟩,⟨(R u115 Z1799 115),(R (R Z3180 u58 58) u64 64),Z4075,(R u115 Z1799 115)⟩,⟨Z2170,Z3434,Z2170,Z2170⟩⟩,⟨⟨(R u71 Z740 71),(R u115 (R u83 Z2627 83) 115),Z3831,(R u71 Z740 71)⟩,⟨(R (R (R Z1498 u77 77) u89 89) u94 94),(R (R Z2884 u52 52) u64 64),(R Z3980 u84 84),(R (R (R Z1498 u77 77) u89 89) u94 94)⟩,⟨(R u101 Z1892 101),(R (R Z3236 u31 31) u64 64),Z4110,(R u101 Z1892 101)⟩,⟨(R (R Z2275 u76 76) u106 106),Z3531,(R (R Z2275 u76 76) u106 106),(R (R Z2275 u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u101 Z2310 101),Z3614,(R u1 Z42 1)⟩,⟨Z770,(R u115 Z2674 115),Z3866,Z770⟩,⟨Z1509,Z2908,(R Z3988 u84 84),Z1509⟩,⟨Z1905,Z3295,(R Z4115 u106 106),Z1905⟩⟩,⟨⟨Z261,Z2369,Z3656,Z261⟩,⟨(R (R (R (R Z994 u18 18) u19 19) u28 28) u52 52),Z2754,(R Z3895 u76 76),(R (R (R (R Z994 u18 18) u19 19) u28 28) u52 52)⟩,⟨(R (R Z1627 u28 28) u31 31),(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123),Z4010,(R (R Z1627 u28 28) u31 31)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z3318,(R Z4134 u106 106),(R u37 (R u7 Z1973 7) 37)⟩⟩,⟨⟨(R u7 Z340 7),Z2432,Z3716,(R u7 Z340 7)⟩,⟨(R Z1126 u94 94),Z2790,(R Z3946 u76 76),(R Z1126 u94 94)⟩,⟨Z1727,(R u57 Z3124 57),(R Z4062 u60 60),Z1727⟩,⟨Z2053,Z3384,Z4154,Z2053⟩⟩,⟨⟨(R (R Z620 u5 5) u9 9),(R u121 (R u115 Z2525 115) 121),Z3780,(R (R Z620 u5 5) u9 9)⟩,⟨Z1223,Z2834,(R Z3966 u78 78),Z1223⟩,⟨(R (R Z1842 u44 44) u52 52),Z3192,(R Z4085 u106 106),(R (R Z1842 u44 44) u52 52)⟩,⟨(R (R Z2217 u105 105) u123 123),Z3443,(R (R Z2217 u105 105) u123 123),(R (R Z2217 u105 105) u123 123)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2332,Z3618,(R u7 (R u1 Z101 1) 7)⟩,⟨Z776,(R u115 Z2681 115),Z3875,Z776⟩,⟨Z1516,(R u57 Z2919 57),(R Z3992 u84 84),Z1516⟩,⟨(R u37 Z1909 37),Z3299,Z4120,(R u37 Z1909 37)⟩⟩,⟨⟨Z289,Z2382,Z3663,Z289⟩,⟨Z1027,Z2764,Z3907,Z1027⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4015,(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z3328,(R Z4139 u106 106),(R u101 (R u71 Z1999 71) 101)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z2460 u44 44) u64 64),Z3733,(R u71 Z368 71)⟩,⟨Z1187,Z2794,(R (R Z3951 u76 76) u106 106),Z1187⟩,⟨Z1735,(R u121 Z3138 121),Z4067,Z1735⟩,⟨(R u57 Z2067 57),Z3390,(R Z4162 u60 60),(R u57 Z2067 57)⟩⟩,⟨⟨(R Z678 u10 10),(R (R (R Z2565 u18 18) u52 52) u58 58),Z3820,(R Z678 u10 10)⟩,⟨(R (R Z1230 u84 84) u87 87),Z2859,(R Z3972 u78 78),(R (R Z1230 u84 84) u87 87)⟩,⟨Z1869,(R (R Z3209 u94 94) u122 122),(R Z4097 u60 60),Z1869⟩,⟨(R (R (R Z2222 u75 75) u105 105) u123 123),Z3458,(R (R (R Z2222 u75 75) u105 105) u123 123),(R (R (R Z2222 u75 75) u105 105) u123 123)⟩⟩⟩,⟨⟨⟨Z158,Z2341,Z3635,Z158⟩,⟨Z804,Z2690,Z3879,Z804⟩,⟨(R u95 (R u91 Z1585 91) 95),(R u57 Z2923 57),(R Z3997 u84 84),(R u95 (R u91 Z1585 91) 95)⟩,⟨(R u37 Z1915 37),Z3304,(R Z4126 u60 60),(R u37 Z1915 37)⟩⟩,⟨⟨(R u7 Z316 7),Z2392,Z3690,(R u7 Z316 7)⟩,⟨Z1038,Z2768,Z3927,Z1038⟩,⟨(R (R Z1658 u92 92) u94 94),Z3105,Z4053,(R (R Z1658 u92 92) u94 94)⟩,⟨Z2025,Z3337,(R Z4144 u60 60),Z2025⟩⟩,⟨⟨(R (R Z519 u9 9) u27 27),Z2474,Z3760,(R (R Z519 u9 9) u27 27)⟩,⟨Z1195,Z2799,(R Z3956 u76 76),Z1195⟩,⟨Z1765,(R u121 Z3150 121),Z4071,Z1765⟩,⟨(R (R (R Z2140 u10 10) u44 44) u58 58),Z3430,(R Z4166 u60 60),(R (R (R Z2140 u10 10) u44 44) u58 58)⟩⟩,⟨⟨(R u7 Z720 7),(R u82 Z2580 82),Z3828,(R u7 Z720 7)⟩,⟨(R Z1470 u31 31),Z2875,(R (R Z3977 u60 60) u78 78),(R Z1470 u31 31)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R (R Z3233 u31 31) u64 64),Z4106,(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2266,Z3512,Z2266,Z2266⟩⟩⟩,⟨⟨⟨Z164,Z2345,Z3651,Z164⟩,⟨(R u90 (R u82 Z908 82) 90),Z2722,Z3883,(R u90 (R u82 Z908 82) 90)⟩,⟨(R u95 (R u91 Z1592 91) 95),(R u57 Z2927 57),Z4005,(R u95 (R u91 Z1592 91) 95)⟩,⟨(R u101 Z1940 101),Z3308,Z4130,(R u101 Z1940 101)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),Z2412,Z3710,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,⟨(R Z1098 u18 18),Z2781,(R (R Z3940 u76 76) u84 84),(R Z1098 u18 18)⟩,⟨Z1712,(R u57 Z3112 57),Z4057,Z1712⟩,⟨Z2033,Z3373,Z4149,Z2033⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z2488,Z3764,(R (R Z571 u28 28) u44 44)⟩,⟨Z1201,Z2815,(R (R Z3960 u78 78) u84 84),Z1201⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z3181 u58 58) u64 64),(R Z4076 u60 60),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2188,Z3436,Z2188,Z2188⟩⟩,⟨⟨Z758,(R u115 (R u83 Z2630 83) 115),Z3832,Z758⟩,⟨Z1502,(R (R Z2885 u52 52) u64 64),(R Z3983 u84 84),Z1502⟩,⟨(R u101 Z1895 101),(R Z3258 u123 123),(R Z4111 u60 60),(R u101 Z1895 101)⟩,⟨(R u37 Z2278 37),Z3534,(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
