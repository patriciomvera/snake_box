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
private def s2462620 : Store4 := (node (node (node (node (node (lf 286725) (lf 4094009373) (lf 1603336999258325028) (lf 3440955)) (node (lf 1543675913) (lf 876635) (lf 110016382146554406048989228) (lf 3457381)) (node (lf 6509830161) (lf 990910679573217476) (lf 679987) (lf 6509830161)) (node (lf 1062946280693907596) (lf 121510733455517) (lf 3162371) (lf 1062946280693907596))) (node (node (lf 9887797112474236461060) (lf 17114325179) (lf 13208400242012121219110) (lf 3227973)) (node (lf 12550643867) (lf 14027432133) (lf 8855504637150434525356) (lf 3441009)) (node (lf 1351717) (lf 972895731106496662) (lf 8523833403) (lf 1351717)) (node (lf 11745452199) (lf 69825498701911) (lf 3244301) (lf 11745452199))) (node (node (lf 5435957257) (lf 55531042086981) (lf 132506789404873) (lf 3178833)) (node (lf 8117288054694580748428) (lf 62128917192721) (lf 140203907735727) (lf 3473789)) (node (lf 2617548809) (lf 14967087323) (lf 14020088513050138345532) (lf 2617548809)) (node (lf 7583703057) (lf 1144037465621446814) (lf 3424537) (lf 7583703057))) (node (node (lf 1220629) (lf 127008023060679) (lf 9224444023324234498218) (lf 3277149)) (node (lf 10671579287) (lf 14430150867) (lf 141303419363505) (lf 125356808634426)) (node (lf 10994736874783114616866) (lf 53332555767885) (lf 141304358756543) (lf 10994736874783114616866)) (node (lf 34638710399019) (lf 9445746396616225063072) (lf 3408169) (lf 34638710399019)))) (node (node (node (lf 2483134469) (lf 11658900734477227884572) (lf 128108474425509) (lf 3244351)) (node (lf 153933775552532) (lf 1925339) (lf 139104127639781) (lf 3424615)) (node (lf 123705863938193) (lf 990910679573102740) (lf 1859795) (lf 123705863938193)) (node (lf 3288719403) (lf 123709890928797) (lf 3252619) (lf 3288719403))) (node (node (lf 112711552966797) (lf 4228358193) (lf 128108608643239) (lf 3375433)) (node (lf 14698373275) (lf 13758931085) (lf 69826572574827) (lf 3539313)) (node (lf 6778363941) (lf 119311441764553) (lf 16980599003) (lf 6778363941)) (node (lf 16040452263) (lf 69825364418591) (lf 3244303) (lf 16040452263))) (node (node (lf 10805715085) (lf 117111747322053) (lf 1925227) (lf 3391829)) (node (lf 990879889489035404) (lf 123709085556937) (lf 1144045712696983726) (lf 3383707)) (node (lf 162730942447652) (lf 14967070931) (lf 140754468946156) (lf 162730942447652)) (node (lf 131953275027628) (lf 1585320401457348640) (lf 3244315) (lf 131953275027628))) (node (node (lf 1243039678521843716) (lf 1646665) (lf 62129722712109) (lf 3318163)) (node (lf 1318945) (lf 1761491) (lf 9445818464107209818288) (lf 1638472)) (node (lf 128655344124075) (lf 53332555702301) (lf 1153061709118554334) (lf 128655344124075)) (node (lf 94905178124558541550665754) (lf 6778806307) (lf 3522857) (lf 94905178124558541550665754)))) (node (node (node (lf 139273) (lf 8523341883) (lf 1062977070778040516) (lf 3375425)) (node (lf 1269787) (lf 6241787981) (lf 132507057823917) (lf 3539307)) (node (lf 123156108116112) (lf 52232641372183) (lf 7986798679) (lf 123156108116112)) (node (lf 4228243499) (lf 139103053717709) (lf 3326211) (lf 4228243499))) (node (node (lf 1302673) (lf 175926021685296) (lf 131407143297191) (lf 3490121)) (node (lf 33537319477269) (lf 1712209) (lf 69826438324327) (lf 3252619)) (node (lf 1368103) (lf 119311374647496) (lf 17114816699) (lf 1368103)) (node (lf 401455) (lf 140202833862875) (lf 3490065) (lf 401455))) (node (node (lf 14027202705) (lf 116561924391109) (lf 7449960491) (lf 3539285)) (node (lf 2080595991) (lf 132505178579089) (lf 1657386792662171696) (lf 3539327)) (node (lf 1400875) (lf 9224371956933029675162) (lf 2089087) (lf 1400875)) (node (lf 168229171781666) (lf 141302345490593) (lf 3440925) (lf 168229171781666))) (node (node (lf 14295474325) (lf 1477220814650114056) (lf 62129722662989) (lf 3440993)) (node (lf 6509830175) (lf 46734814781461) (lf 974947) (lf 1835104)) (node (lf 90671650296583557193433100) (lf 68725718556701) (lf 1148555359906676926) (lf 90671650296583557193433100)) (node (lf 137451705688234) (lf 15504023779) (lf 3391789) (lf 137451705688234)))) (node (node (node (lf 24740152582149) (lf 69823216705567) (lf 1062977070777794724) (lf 3506497)) (node (lf 1270064574955225115) (lf 7315497029) (lf 139104127590605) (lf 3309935)) (node (lf 2886000675) (lf 12618104419007622332438) (lf 8389615707) (lf 2886000675)) (node (lf 7449600047) (lf 8265136760400524181660) (lf 3514795) (lf 7449600047))) (node (node (lf 1140957193) (lf 1613893) (lf 1071984270166769830) (lf 3244363)) (node (lf 85837127537679366701088780) (lf 53331750395921) (lf 132507192090855) (lf 3375485)) (node (lf 1324114368627269666) (lf 6376104027) (lf 68726792364093) (lf 1324114368627269666)) (node (lf 7583703085) (lf 140202699612319) (lf 3277079) (lf 7583703085))) (node (node (lf 1728661) (lf 56630687899719) (lf 16846266603) (lf 3473751)) (node (lf 6375858207) (lf 1728595) (lf 1657386792527724592) (lf 109962706092076)) (node (lf 58827831877675) (lf 53332555816989) (lf 14093884496544902529086) (lf 58827831877675)) (node (lf 1368215) (lf 9445746397716005191888) (lf 3227943) (lf 1368215))) (node (node (lf 1302679) (lf 8560262142083443769540) (lf 68726792429645) (lf 3539297)) (node (lf 2214830097) (lf 1531270608053633044) (lf 1007699) (lf 2064508)) (node (lf 90673421238059478307602444) (lf 123709890978005) (lf 141304224686305) (lf 90673421238059478307602444)) (node (lf 4094124061) (lf 1876069) (lf 3457327) (lf 4094124061))))) (node (node (node (node (lf 17314365444) (lf 8389107757) (lf 13134568224772871192612) (lf 3195197)) (node (lf 2214780937) (lf 181426532859980) (lf 132507057873125) (lf 3506533)) (node (lf 794657) (lf 990910679573217428) (lf 13651140118577370775602) (lf 794657)) (node (lf 1062944631225090188) (lf 139103053766813) (lf 3187075) (lf 1062944631225090188))) (node (node (lf 9887797121270329483268) (lf 140200551866543) (lf 13208400238163494748198) (lf 3162439)) (node (lf 14698127515) (lf 14832771277) (lf 9298240007368015970476) (lf 3457393)) (node (lf 3020202019) (lf 999917878962077846) (lf 8255266875) (lf 3020202019)) (node (lf 12819226795) (lf 53332690001951) (lf 3326221) (lf 12819226795))) (node (node (lf 5436088337) (lf 55531042021381) (lf 132506789388489) (lf 3211601)) (node (lf 990879889489084564) (lf 12396644407632368042000) (lf 140203773485287) (lf 3506557)) (node (lf 3288653833) (lf 14832853203) (lf 1711436585126035516) (lf 3288653833)) (node (lf 7583703057) (lf 1843297) (lf 3473689) (lf 7583703057))) (node (node (lf 1946329093) (lf 14362935495) (lf 1941613) (lf 3211615)) (node (lf 14966579355) (lf 14698586323) (lf 141303419314385) (lf 1523770)) (node (lf 102816082665643) (lf 68725987057749) (lf 140204578824415) (lf 102816082665643)) (node (lf 34638710399003) (lf 1859683) (lf 3424553) (lf 34638710399003)))) (node (node (node (lf 4630618117) (lf 1564735) (lf 130307497681061) (lf 3277119)) (node (lf 153933104447496) (lf 15705260236) (lf 139104127639725) (lf 3457383)) (node (lf 88521290514576) (lf 1761367) (lf 16779067602) (lf 88521290514576)) (node (lf 3288719399) (lf 139103322218701) (lf 3260675) (lf 3288719399))) (node (node (lf 253969) (lf 4228358177) (lf 131407277777063) (lf 3408201)) (node (lf 981886983952629915) (lf 15906611405) (lf 69826572574823) (lf 3359091)) (node (lf 6778298373) (lf 123709622509769) (lf 16980598971) (lf 6778298373)) (node (lf 16040583343) (lf 12913153249393756520478) (lf 3260687) (lf 16040583343))) (node (node (lf 11879456909) (lf 125907840344261) (lf 7449976939) (lf 3424597)) (node (lf 1302559) (lf 132505178579145) (lf 1974385) (lf 3408255)) (node (lf 162730271342600) (lf 14967070875) (lf 140754468946140) (lf 162730271342600)) (node (lf 131953275027600) (lf 1585320401457250336) (lf 3277083) (lf 131953275027600))) (node (node (lf 1286293) (lf 44535120453701) (lf 68726792478821) (lf 3342687)) (node (lf 2214846493) (lf 1794259) (lf 9445818464106941382832) (lf 1736788)) (node (lf 1417261) (lf 68725987057693) (lf 1153061709118554302) (lf 1417261)) (node (lf 94905178124558541550600218) (lf 7181492323) (lf 3195179) (lf 94905178124558541550600218)))) (node (node (node (lf 4899086345) (lf 8523341871) (lf 1062977070778040484) (lf 3408193)) (node (lf 32437673631771) (lf 7315529805) (lf 139104396091597) (lf 3309933)) (node (lf 2617548835) (lf 12618104422856248672326) (lf 2056315) (lf 2617548835)) (node (lf 7449468971) (lf 121510330736797) (lf 3350935) (lf 7449468971))) (node (node (lf 1433745) (lf 175926021685280) (lf 1071984270166999238) (lf 3539273)) (node (lf 51129237020685) (lf 53331750395977) (lf 69826438324271) (lf 3449251)) (node (lf 3154436131) (lf 123159866687688) (lf 16846250171) (lf 3154436131)) (node (lf 7583703087) (lf 140202833862871) (lf 3277077) (lf 7583703087))) (node (node (lf 7674638256168252833928) (lf 125358017413317) (lf 109412288176133265261609002) (lf 3359063)) (node (lf 4228112411) (lf 132506252353737) (lf 13577312605488510795824) (lf 117658213859356)) (node (lf 25841543503907) (lf 1810525) (lf 69826975096895) (lf 25841543503907)) (node (lf 1351829) (lf 141302345474265) (lf 3522845) (lf 1351829))) (node (node (lf 1237015) (lf 1477224663142154248) (lf 62129722662957) (lf 3473761)) (node (lf 2214830097) (lf 51132995510293) (lf 974931) (lf 1867876)) (node (lf 90673421238059478307651620) (lf 68725718491165) (lf 141304359002353) (lf 90673421238059478307651620)) (node (lf 137451705688218) (lf 15772459235) (lf 3457325) (lf 137451705688218)))) (node (node (node (lf 24740957921293) (lf 11732696719070832476190) (lf 1892455) (lf 3522881)) (node (lf 1270064576834289691) (lf 5167947789) (lf 139104127590573) (lf 3342703)) (node (lf 3422871587) (lf 12618104422856248573974) (lf 8389615675) (lf 3422871587)) (node (lf 91277957943850287122169894) (lf 1826911) (lf 3547567) (lf 91277957943850287122169894))) (node (node (lf 5435957261) (lf 55530505183301) (lf 1071983720075411622) (lf 3260747)) (node (lf 85837127663781805736280084) (lf 62128917192777) (lf 140203907735787) (lf 3391869)) (node (lf 15503581351) (lf 8255168603) (lf 1711436586065690716) (lf 15503581351)) (node (lf 7583703085) (lf 140202699579551) (lf 3326231) (lf 7583703085))) (node (node (lf 1269911) (lf 179226167279687) (lf 15906726059) (lf 3490135)) (node (lf 10805829783) (lf 5839167571) (lf 132507192107241) (lf 125355869110316)) (node (lf 32438747488291) (lf 68725718605909) (lf 14093884496544902398014) (lf 32438747488291)) (node (lf 12752044182) (lf 8302034753247350751392) (lf 3309863) (lf 12752044182))) (node (node (lf 1761431) (lf 7969930299079227113608) (lf 68726792429613) (lf 3375461)) (node (lf 53328528777233) (lf 1531274456545656852) (lf 1007667) (lf 2080894)) (node (lf 130303739125925) (lf 139103322218715) (lf 141304291885280) (lf 130303739125925)) (node (lf 8389107771) (lf 59930162274341) (lf 3195187) (lf 8389107771))))) (node (node (node (node (lf 872488965) (lf 8389107741) (lf 1603340847750348836) (lf 3277117)) (node (lf 2214764553) (lf 1794253) (lf 139104396091627) (lf 3539301)) (node (lf 6509830161) (lf 972894631594852500) (lf 2056419) (lf 6509830161)) (node (lf 1062946280693858444) (lf 123709890928845) (lf 3195139) (lf 1062946280693858444))) (node (node (lf 95118293082253) (lf 17114325167) (lf 13208400242012120989734) (lf 3227975)) (node (lf 120409073885339) (lf 14832738501) (lf 1957999) (lf 3482023)) (node (lf 6778298403) (lf 999917328870719638) (lf 17114833147) (lf 6778298403)) (node (lf 16040452267) (lf 69825498701855) (lf 3162383) (lf 16040452267))) (node (node (lf 5436219409) (lf 11953868503918762827780) (lf 128108541542600) (lf 3342673)) (node (lf 990879889489084556) (lf 12396716465226405969936) (lf 1080995317913796782) (lf 3539325)) (node (lf 3288637449) (lf 16846135515) (lf 141304224768237) (lf 3288637449)) (node (lf 132503030849709) (lf 53332690051153) (lf 3522841) (lf 132503030849709))) (node (node (lf 5704491029) (lf 15436677319) (lf 62129722712165) (lf 3244383)) (node (lf 14966579351) (lf 1745107) (lf 9445818464107210014928) (lf 138550948364346)) (node (lf 129205167038635) (lf 53332555767837) (lf 140204578824383) (lf 129205167038635)) (node (lf 67624193466427) (lf 6913040483) (lf 3457321) (lf 67624193466427)))) (node (node (node (lf 1122313) (lf 4228341807) (lf 130307766132933) (lf 3326271)) (node (lf 153933775552520) (lf 1679437) (lf 139104396091621) (lf 3506535)) (node (lf 123156108132508) (lf 52232641470487) (lf 8523800679) (lf 123156108132508)) (node (lf 4228259887) (lf 123709890863261) (lf 3285391) (lf 4228259887))) (node (node (lf 385041) (lf 4228259873) (lf 131407143526599) (lf 3424585)) (node (lf 1286173) (lf 15906480269) (lf 62129856897071) (lf 3391859)) (node (lf 15369347237) (lf 123709622493385) (lf 17114816747) (lf 15369347237)) (node (lf 1450033) (lf 12913288357382577635358) (lf 3293455) (lf 1450033))) (node (node (lf 10805715081) (lf 125908377215173) (lf 7315742763) (lf 3473749)) (node (lf 2214846487) (lf 132506252353741) (lf 62129856946257) (lf 3441023)) (node (lf 162730942447624) (lf 14698569883) (lf 139105000063196) (lf 162730942447624)) (node (lf 131953275011216) (lf 1585320401323032608) (lf 3326235) (lf 131953275011216))) (node (node (lf 14295474325) (lf 44535120437257) (lf 68726792478765) (lf 3375457)) (node (lf 2214846493) (lf 1744981) (lf 9445818463007429755056) (lf 1753174)) (node (lf 33538393350181) (lf 68725718556749) (lf 1153061709118423230) (lf 33538393350181)) (node (lf 94905178124557991190806554) (lf 6913024035) (lf 3244331) (lf 94905178124557991190806554)))) (node (node (node (lf 598025) (lf 8523341855) (lf 1044961022799544484) (lf 3440961)) (node (lf 50031738724379) (lf 5436448781) (lf 139104396091565) (lf 3211631)) (node (lf 2885984291) (lf 12617996332616565440534) (lf 8523849851) (lf 2885984291)) (node (lf 4228243495) (lf 139103053717661) (lf 3449251) (lf 4228243495))) (node (node (lf 11678236816) (lf 175926021586976) (lf 1071984270166999206) (lf 3162443)) (node (lf 51131384569877) (lf 62127843418185) (lf 69826438291503) (lf 3187075)) (node (lf 6912532515) (lf 123159866671304) (lf 16846119099) (lf 6912532515)) (node (lf 401453) (lf 140202833862815) (lf 3211543) (lf 401453))) (node (node (lf 1237141) (lf 125358554316997) (lf 16040960235) (lf 3408215)) (node (lf 4228112407) (lf 132506252353681) (lf 13577312605488510795824) (lf 125354795368476)) (node (lf 32438747504683) (lf 53332555817045) (lf 69826438225983) (lf 32438747504683)) (node (lf 1343636) (lf 123709622460577) (lf 3359011) (lf 1343636))) (node (node (lf 5838725143) (lf 1477224663142137864) (lf 68727060930637) (lf 3490145)) (node (lf 270365) (lf 1531274456545771588) (lf 974899) (lf 1884262)) (node (lf 90673421184014633310388236) (lf 105180088500219139439820828) (lf 141304359002337) (lf 90673421184014633310388236)) (node (lf 137451504222362) (lf 15772475619) (lf 3522861) (lf 137451504222362)))) (node (node (node (lf 24740957888517) (lf 12819325103) (lf 61029808136231) (lf 3547567)) (node (lf 10671595675) (lf 7315628109) (lf 130307497500845) (lf 3375473)) (node (lf 3422904355) (lf 999917878962176198) (lf 8523833451) (lf 3422904355)) (node (lf 11879702699) (lf 53332690034775) (lf 3178765) (lf 11879702699))) (node (node (lf 2214731785) (lf 55531042054213) (lf 132506789404901) (lf 3293515)) (node (lf 85837127663781805736280076) (lf 53331750363153) (lf 140203907735783) (lf 3416479)) (node (lf 15436464295) (lf 6376087579) (lf 1711436586065690684) (lf 15436464295)) (node (lf 401425) (lf 1008928926708973726) (lf 3375385) (lf 401425))) (node (node (lf 1728667) (lf 179227241021511) (lf 16040943843) (lf 3539287)) (node (lf 12819112095) (lf 6107603027) (lf 141303419363565) (lf 1409068)) (node (lf 58827831894059) (lf 51133398294557) (lf 14093884496544365527102) (lf 58827831894059)) (node (lf 1531963) (lf 9445746397716005191840) (lf 3326247) (lf 1531963))) (node (node (lf 14429708439) (lf 8560226109437932765320) (lf 59930162339885) (lf 3391845)) (node (lf 6509830173) (lf 121510599237781) (lf 811091) (lf 6509830173)) (node (lf 130303739076749) (lf 123709890977949) (lf 141304291786976) (lf 130303739076749)) (node (lf 33539064438813) (lf 1603340847750594628) (lf 3227955) (lf 33539064438813))))) (node (node (node (node (lf 1409392645) (lf 68723570745373) (lf 130307766132963) (lf 3326269)) (node (lf 1261025489326342152) (lf 1925325) (lf 132507057873069) (lf 3359079)) (node (lf 123705863954589) (lf 990909030104334484) (lf 2056403) (lf 123705863954589)) (node (lf 1433647) (lf 139103322218709) (lf 3227907) (lf 1433647))) (node (node (lf 112710479126669) (lf 17114325151) (lf 108203214782563297027211302) (lf 3342663)) (node (lf 12550660251) (lf 15906480325) (lf 62129856929895) (lf 3506545)) (node (lf 3020201989) (lf 123709622509781) (lf 16980599019) (lf 3020201989)) (node (lf 12819226791) (lf 69825364451415) (lf 3211535) (lf 12819226791))) (node (node (lf 82209907429036952849055752) (lf 11953940561512800755716) (lf 131957033566408) (lf 3375445)) (node (lf 990878240020267148) (lf 12396716473473078755344) (lf 1144046262788374702) (lf 3359103)) (node (lf 1333091880531165192) (lf 14832853147) (lf 1153060609606910172) (lf 1333091880531165192)) (node (lf 132503030833297) (lf 1585320401457348688) (lf 3195163) (lf 132503030833297))) (node (node (lf 5704425477) (lf 15436792007) (lf 68727060930667) (lf 3277151)) (node (lf 14966841503) (lf 14698602707) (lf 8892402629997261095088) (lf 117661166649416)) (node (lf 128654538801323) (lf 68725987057741) (lf 140203773386943) (lf 128654538801323)) (node (lf 94905178124558541550665770) (lf 7181475939) (lf 3506473) (lf 94905178124558541550665770)))) (node (node (node (lf 73733) (lf 4228341791) (lf 130307497435301) (lf 3350935)) (node (lf 153933775536136) (lf 5436448837) (lf 132507057823949) (lf 3539303)) (node (lf 123156108132496) (lf 47834326425623) (lf 8523800663) (lf 123156108132496)) (node (lf 7449485359) (lf 139103322218653) (lf 3293443) (lf 7449485359))) (node (node (lf 148437157003280) (lf 1441185969645944864) (lf 131407143526567) (lf 3457353)) (node (lf 51129237069845) (lf 8707854109071898083468) (lf 69826572574767) (lf 3424627)) (node (lf 15302230181) (lf 123159866687700) (lf 17114816731) (lf 15302230181)) (node (lf 3288719405) (lf 123710025195735) (lf 3326223) (lf 3288719405))) (node (node (lf 14027071633) (lf 125908377247941) (lf 7449960547) (lf 3490133)) (node (lf 4228128799) (lf 123709085556881) (lf 1657386792662171728) (lf 3506559)) (node (lf 162730942431240) (lf 16846119067) (lf 140754468831452) (lf 162730942431240)) (node (lf 3959840803) (lf 123710025179345) (lf 3391773) (lf 3959840803))) (node (node (lf 1745045) (lf 1477224663142154308) (lf 68727060930661) (lf 3408225)) (node (lf 270367) (lf 51132995624981) (lf 1007735) (lf 138552827412566)) (node (lf 59926672416781) (lf 51132995575837) (lf 1153061708313116862) (lf 59926672416781)) (node (lf 104466155389082) (lf 7181459491) (lf 3309867) (lf 104466155389082)))) (node (node (node (lf 1155085) (lf 69823216705583) (lf 1062975421309026468) (lf 3473729)) (node (lf 1270046982769180699) (lf 6241755205) (lf 132507057627309) (lf 3285391)) (node (lf 3422855203) (lf 12618104422856248672278) (lf 8389615723) (lf 3422855203)) (node (lf 7449468967) (lf 139103053652125) (lf 3482023) (lf 7449468967))) (node (node (lf 1187857) (lf 175925887369248) (lf 1044962122311188646) (lf 3195211)) (node (lf 85835946946058649289785356) (lf 62128917192781) (lf 13503521126143666995246) (lf 3219847)) (node (lf 6912598055) (lf 1794139) (lf 2072701) (lf 6912598055)) (node (lf 3288702993) (lf 140202699612375) (lf 3227927) (lf 3288702993))) (node (node (lf 1269909) (lf 1630279) (lf 15906726115) (lf 3424599)) (node (lf 6375596055) (lf 1008921229187940496) (lf 1657386792661942320) (lf 1277980)) (node (lf 32438613270563) (lf 68725987057755) (lf 14093884496544902529118) (lf 32438613270563)) (node (lf 1564823) (lf 141302345441441) (lf 3211559) (lf 1564823))) (node (node (lf 152837887868951) (lf 128107668906183) (lf 68727060930605) (lf 3514795)) (node (lf 6509830173) (lf 1531274456545771540) (lf 1007715) (lf 1966192)) (node (lf 90673421238059478307651596) (lf 105181121531399715726917660) (lf 141304358904033) (lf 90673421238059478307651596)) (node (lf 4094124077) (lf 128658297356515) (lf 3359023) (lf 4094124077)))) (node (node (node (lf 42334217805837) (lf 12819325087) (lf 13208400242012121219142) (lf 3178821)) (node (lf 102815008792731) (lf 7315496973) (lf 139104127393965) (lf 3408241)) (node (lf 87650737709102135901454371) (lf 999917878962176150) (lf 8523833435) (lf 87650737709102135901454371)) (node (lf 11879702695) (lf 69825498701915) (lf 3195149) (lf 11879702695))) (node (node (lf 3288473609) (lf 55530236715013) (lf 128108608659657) (lf 3342667)) (node (lf 85837127663781805736230924) (lf 62127843385361) (lf 132507192058031) (lf 3441021)) (node (lf 3288653861) (lf 104576584825608357357961242) (lf 1711436586065559612) (lf 3288653861)) (node (lf 925745) (lf 1144037465621479582) (lf 3408153) (lf 925745))) (node (node (lf 115459056910484) (lf 179227241136199) (lf 16040943787) (lf 3359067)) (node (lf 14966595743) (lf 6107619411) (lf 132507192107217) (lf 117660227125306)) (node (lf 58827831861283) (lf 68725718605853) (lf 14093884494345342271550) (lf 58827831861283)) (node (lf 34638710399027) (lf 9445746397716005126304) (lf 3375401) (lf 34638710399027))) (node (node (lf 2214780949) (lf 876621) (lf 68726792233005) (lf 3424613)) (node (lf 270353) (lf 119311307415701) (lf 811059) (lf 270353)) (node (lf 1062946280693907620) (lf 139103053766869) (lf 141304157569248) (lf 1062946280693907620)) (node (lf 68723570860061) (lf 1603340847750594596) (lf 3359035) (lf 68723570860061))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf2237ec24d0601 0xf3237fc359073a 0xd21b4c2b706d2 0x14f2380c109020e) (w 0x1ac431c47038a36 0x1c1600182830b0e 0x1840ea47078482 0x1c2e35e86488e13)) (q (w 0xe44145470d8c26 0x166c30d470f86fe 0x1c4635286808c37 0xc2c3c5890b0d) (w 0x2fc01185a10b13 0x161435b85a68e27 0x24c38ac003005e 0x7605f80bb003a))) (q (q (w 0x1a1a38bc6b30c29 0xb541ef47198d92 0x1c7635e86ba8e37 0x8cc29f871f8c26) (w 0x1c8e35e86128e43 0x1c82392c71f0465 0x5a40c047218206 0x16662cc864e8e4f)) (q (w 0x104a327c70d05ed 0x16ba386c491025a 0x189c2c9c02f0b26 0x1ca603881d48b5f) (w 0x14fa395c6ab0a05 0xb94181472d86e2 0x1aac36486b88e5f 0x16fa355c5030a7e)))) (q (q (q (w 0xb8418e47318d7a 0x1cd636486108e67 0xa2a39bc4630a91 0x1acc32b47398932) (w 0xb8418f473b8d9a 0x1cfe03781d48e7b 0x142a3a0c0f5046d 0xe841e4474385ca)) (q (w 0x1d1e295850a8e8b 0x1d2634486b30d99 0xf223a5c6c90d8d 0x1a223a6c36501fa) (w 0x1cd436346898d66 0x1cd63a5869c8d8f 0x19ba3a7c71d0d3d 0x1aee1e486bb0d7a))) (q (q (w 0x186433ac6770ce9 0x8da3a9c3c90ea3 0xe542a547558e3e 0x1d661c483028eaf) (w 0xa0c2d386b70c6d 0x12b4253875b805e 0x1d7e364869c8ebb 0x142a3b0c74b0cd9)) (q (w 0x122439c405980b2 0x19fe359867e8e73 0x173a3b1c2e500bd 0x1adc2f547238e46) (w 0x17c635e85f08bd7 0x1adc2e347658c26 0xbe23b3c5b50b8f 0x149c387476985b6))))) (q (q (q (q (w 0x16562ca86708ed7 0x15223b6c2e30605 0x1af433e476f892a 0x17ca3b8c69f0cfb) (w 0x174a2f9c6c10d4a 0x1a9432645d38b36 0x1a9436047738d02 0x5e42f9853c8eeb)) (q (w 0x10c621885708be7 0xc123bbc4f90a7d 0x11ec29e477985ca 0x984190477b8a2a) (w 0x1dfe25e856a8efb 0x151a3c0c5250a8d 0x173a3c1c2a7054a 0x126c20945cf8d7a))) (q (q (w 0xfc42084785825a 0x1e260d180348f0f 0x1ae2343c75f0d0d 0x14a4145475f8e96) (w 0x1e223c6c5270f17 0x3760f981f501ba 0xc0a3c4c3a10ab5 0xc7a3c7c39505c2)) (q (w 0xecc2b647918a0e 0x7c23cac5750f27 0x18dc1414797843a 0x1e6e05087628f33) (w 0x15323cec2610649 0x934208479f8a0a 0x1e5e0b187968f43 0x27e04f821f03e5)))) (q (q (q (w 0x192a3d1c4fb0a7d 0x1e9635f864b8d66 0x13ee27a84fb0ab5 0x15723d3c52103cd) (w 0xc5a2aec55f09de 0xd2c1df455f85b6 0x113c1fe47a981c6 0xf411a47ab8896)) (q (w 0xc4088403d807e 0x124c3c5410d821a 0x4462a7854b090a 0x131c0d581a503e1) (w 0x145429e478b88aa 0x70c16084d88f5b 0x1ec635b85848f5f 0xa0a3d9c3e507fd))) (q (q (w 0xa2a2c1c5830c6a 0xc023dac4850926 0x14943bf47b78492 0x1ee6282856a8eff) (w 0x1eee24183f30821 0x1ef61d782e70639 0x14a4208824b0515 0x93421f84148f7f)) (q (w 0x93c180441587e2 0x16ac34b860a8f83 0x194a305c02f0436 0x1ad42ce46538d92) (w 0xb0414180210c6a 0x1d5429e4635856e 0x13dc29e47c38206 0x1c7c11847c587fe)))))) (q (q (q (q (q (w 0x98421f84368f8f 0xaec13947c987e2 0x1f3638b85c08f97 0x18ea3e7c1a102d1) (w 0x19842c6c2830b1a 0x1f460fb82308c77 0x23a3e9c127029d 0x8e417d47d5802a)) (q (w 0x1f6607b87d48faf 0x8da3edc23d05f5 0x13f417c47dd837e 0x11cc1ff47df8802) (w 0x40c04447e187ca 0x1f9611e84048fc7 0x17823f3c3e507f9 0x1cc432447e98cfa))) (q (q (w 0x179435285c28c93 0x1fae07a82328e63 0x1faa31cc6390505 0xaec1e647eb83f2) (w 0x1fbe00a814e8fdb 0x8d438bc7170bc5 0x1d441e647f1829e 0x1f6603287d88fe7)) (q (w 0x105a3fac43d0825 0x4b40ea47f78552 0x178e35985e28ff3 0x1c9a3fdc717029d) (w 0x1ad42d247fd8066 0x17923ffc02f0c82 0x149437d45978b2e 0x6840d181da8bcb)))) (q (q (q (w 0x31c393818100b6 0xa40c148018052 0x31402b80c89007 0x201e1f2841e900b) (w 0x1cc40a7480984b2 0x169e2d3802e8e63 0xc0a2cdc59b0b89 0x1acc2e045c580de)) (q (w 0x202e237853c8b83 0xf32340c7750d01 0x964211477581ee 0x203e3a784d8901b) (w 0x4d421148118a7a 0x1e963d282f69027 0x140417b48158a82 0x1f9e11e87e6902f))) (q (q (w 0xbda40cc4f905ed 0xfb4382481b86c6 0x1dcc1fe43eb87d6 0xfb616d823d05f2) (w 0x1c0a40ec6710799 0x118c2a6470383f6 0x2343e68236903f 0x208e09881da9043)) (q (w 0x14fa31fc63f0505 0x209e28d882586d6 0xc1c18482e10665 0xf242ca86569053) (w 0x188635886208b2b 0x160635a85810005 0x14ea32bc5150ab5 0xe74189482b8d7e))))) (q (q (q (q (w 0x284061482d85be 0xfc41f984c8905f 0x20c625e85688993 0x10ca419c4430821) (w 0xaec26c483587e2 0xc6616d8318906f 0x20e629f84f905e9 0x20ee11282270069)) (q (w 0x9e615282a304f1 0xbda41ec073062d 0xbc4200483f85b6 0x1e442b642f189fa) (w 0x13a23c8c3b30656 0x13aa420c4bb090e 0x13a2275c441097a 0xd1c0f94843892e))) (q (q (w 0x1a5c2d54845868a 0xc8e13083228b57 0xc4a423c5150a7d 0xbd2135c3c704d6) (w 0xe9c3ad484985e2 0x124420c484b8752 0xa8c15584e8909b 0x213e25d856a8547)) (q (w 0x2146299816503e1 0x15c2429c7a50a7d 0xd042b648558766 0x1adc34a4345868a) (w 0x18de14184b70c6e 0x26400185870b91 0x1a5629981f08b0f 0x7160e381c50069)))) (q (q (q (w 0xf62395c6c90e55 0x215e1d982d30656 0x17fa218c43103b5 0x161400145ff8d92) (w 0x216629885708b0b 0x1ec600187b10b69 0x10ca2d5c5ab005d 0xf94210485b84c2)) (q (w 0x88442c485d8956 0x760fe801c90b3 0xa2c8c5910005 0x163c001458b8b16) (w 0x163e2d4802e8007 0xba2d2c5a5005d 0x16c4023402f8b5a 0x47e2ea811e808f))) (q (q (w 0x66a2d4c5f90335 0x17ec0e8419b8bee 0x7462fe81d08b5b 0xcfa141c63d0505) (w 0x1a44229433f8cbe 0x16c6356850288a7 0x47a281c6af0a05 0x1b240cd411f8d92)) (q (w 0xcfe364833e8337 0x1a2a2eac6a50c5d 0x1a9435145f78d4a 0x16a635285a88bf3) (w 0x196a2fdc6770c61 0x19dc02345fd8cee 0x16c635e85b0808f 0x140a316c6b30c59))))))) (q (q (q (q (q (q (w 0x18742fa45038d66 0x17a630e85e88beb 0x169230ec6b50c45 0x1adc2cf45a58d6a) (w 0x180e35b86028b3f 0x1e622c2c6b70b09 0x1adc2d646238d6e 0x189635886248b5b)) (q (w 0x17622dbc6b10b6d 0x1ac40e845d98d62 0x162e34b858a83a3 0xba001c6690005) (w 0x19a4141402f8cd2 0x168e30785a28507 0x17322ddc60f0b75 0x183c2ee45cd8c1e))) (q (q (w 0x181e30786068bbb 0x1642306c60f0c19 0xfa439545918c1e 0x18be1f3872a8c1f) (w 0x18c6110853103e1 0x18f629a80a903e5 0xa9e15582a7060d 0xd4232dc3f30a15)) (q (w 0x14cc0f9465f8a6a 0x21141c980a10516 0x19de2c9866a8cd3 0x2ea345c5070605) (w 0x53a348c36b01fa 0xaf402346978252 0x1f3404740478036 0x1a960dd84d88d47)))) (q (q (q (w 0x97a356c1290fc1 0x178c35046af8b5e 0x170440e46b189b2 0x1eca35ac2bb0d67) (w 0x127c14546b78252 0x152c2a785270a52 0x1b2600a87ca8d7b 0x3dc1b286b50fb1)) (q (w 0x1ad60da87d081ef 0xf323ccc1210e11 0xaec3ea827505e6 0x142418e47cb802a) (w 0x1f2e08187ca8fa3 0x17be00185ef02c1 0xa2a3f0c2b70eb5 0x6c0bc481d8146))) (q (q (w 0x3c0a5485f836e 0x122c40e80c290c3 0x404047481d893e 0xe943ad48638022) (w 0x18b43504865873e 0x163c312825c90cf 0x1434255855890d3 0x1e26287878890d7)) (q (w 0x152a436c2e90a15 0x1b1c435486f8bca 0x21c629082110462 0x18fa439c4a509a1) (w 0xc4a43ac35506c2 0x1df239dc5570e76 0x17043e5477d85d2 0x186433a86150c5a))))) (q (q (q (q (w 0x21de290886a8f97 0x21e6032836505ed 0xc72353c6750d4d 0x134243dc07d077e) (w 0x194c2de47718ee2 0x21fe33a83c890fb 0x6fc08187cb0469 0x220e22a84c49103)) (q (w 0x1e22442c12907fd 0x156a443c5210422 0x1c2c3ed48898a1e 0x19f4315488b8b7e) (w 0xd9444587d8911b 0x160c320488b80ca 0x8542c7488f858a 0x1d2c2ae48918426))) (q (q (w 0xa440248938c22 0x225629385290516 0x1682190c87b0641 0x1cc0ed487b8c42) (w 0x8443f548978262 0x6140ce81689133 0x105c14582a90306 0x153428285270a52)) (q (w 0x1bc20cec12d0936 0x40c44dc6fb0aea 0x7dc35a82370422 0x18fc03a8592913b) (w 0x217c00f8089113f 0x31436b80f500ca 0x5c173834d0dda 0xd9400e40c5866e)))) (q (q (q (w 0x442ba80f50de2 0x1ac0a786fb0dae 0x1bd40ea887100c2 0x31428583f10816) (w 0xa2c0ab815502b2 0x1264244817902e6 0x173c0fb84630a8a 0x178c2e086130be2)) (q (w 0x760df889d0c2a 0x153428285270f7d 0x178c3f786e9003a 0x3160df889d0c2a) (w 0x1532205c8710de9 0x1bd443885e5003a 0x1fbc37480c5087e 0x7dc44e86150bc6))) (q (q (w 0x5440bb401d837e 0x104c2a28058818b 0x1c1202cc1d507e2 0xa2c15b84a7066e) (w 0x126424484d909a2 0x15d42a686f108c6 0x1bd443886fb0bca 0x227430b85f900b2)) (q (w 0x48c09081bf03ee 0x166375801d024e 0x1efe29384890a99 0xcc43e583db0de1) (w 0x23a450c6eb0dd2 0xcbc081827b001a 0x21c437d85750de2 0x228421f86f504ce)))))) (q (q (q (q (q (w 0xa2c15882e70692 0x101c20684d90a16 0x6fc23185450932 0x185c2fc86150b82) (w 0x10ec0d584c684f7 0x95c098807303b6 0x54138814d0116 0x8e412586f50dd2)) (q (w 0x179420b828b10e2 0x153428285250a52 0x75403087bf04f6 0x18b42f185c10996) (w 0x48402c81bf0c2a 0x1b740fb889d003a 0x6fc37186eb033a 0x1534035881c803b))) (q (q (w 0x1cd42684059912a 0x8442558877033b 0xf8c09884348357 0xd4213dc3ff0292) (w 0xf2416c80910736 0x1941b288790176 0x1d4120875a8693 0x23c04482f90022)) (q (w 0xcdc16c82e70dda 0x4940958706880f 0x142c1f183ff07fa 0x1bec25484af080e) (w 0xcdc1a486f10aea 0x122c24f84d10516 0x173c032854d08c6 0x1704309867d0e16)))) (q (q (q (w 0x19d430b85f90c2a 0x7e407a82370c32 0x143c3764407837e 0x12941308559081b) (w 0x72a21bc435086e 0x4840bf81830096 0x4c409d814902d2 0x1bb41cd888882d3)) (q (w 0x60e13b826107b6 0xe6c376832b0639 0x12942ac855d0a1e 0x5a421b81830876) (w 0xa2c10882c90816 0x14a42f285450afa 0x141c28985250a4e 0x1f5437484070a0a))) (q (q (w 0x18543a585c10bc6 0x3d403282370c22 0x1bac02c86d703f2 0x1bcc0df84cb0dc6) (w 0x16142eb4059803a 0xf9412181698272 0x10140a4815702aa 0x19f42f1817307fe)) (q (w 0x4a430986150be2 0x1b740fb889d08e6 0x6fc00e86f300b2 0x153200ec6e30dd6) (w 0xac41574059912a 0xbec1e680170472 0x173c3858675017e 0xd943f586130c32))))) (q (q (q (q (w 0x16436b81f900ca 0x153429385290516 0x16608186e3092a 0x5e436b80171009) (w 0x1bcc14581290692 0x118c24684850926 0x19120c1c5790de2 0x7c16280770b76)) (q (w 0x2ec05f83cd0126 0xd943ec87e310c6 0x72e0fb810300ca 0x20120c1c1830a99) (w 0xc82164c4110552 0x10f42218265066a 0x4bc0ea42c98592 0x151414582c900d6))) (q (q (w 0x141428385270a52 0x1bb40e586d70306 0x1c2c2e08675110e 0x18643a585cf0be2) (w 0x227430886130c2a 0x16436e81b503ee 0x1bc437d81030422 0x7437b85790ae6)) (q (w 0x5a200ec6e30dd6 0x5240ab81550016 0x178c0bc8173080a 0x184c30a85f10cfa) (w 0x8440fb81ab0d6a 0x1b7437981290372 0x153c35e84630932 0x149c294828b0bca)))) (q (q (q (w 0x166371801d0a96 0x5a60ab81590e09 0x1bda0c1c24b1065 0x7600e80590222) (w 0x134202cc2190ab5 0xbda0d5c4a908ca 0xffa0e5c2dd06aa 0x10ea10cc46507ce)) (q (w 0x14342ab42c984c2 0x176409c43218956 0x101e0df81488693 0x8da205c1cf0e09) (w 0x10de0df81030f96 0x21da00ec01d0df1 0x1e7c20b44c78422 0x101412086228b77))) (q (q (w 0x12bc2ac47078432 0x1caa10bc521042e 0x1cd609283e905e2 0x16629083a500b1) (w 0x16e62d585b900ed 0xcfa3cfc7b100ed 0x1ec616e8355073e 0x1f2e16e833905ed)) (q (w 0x1f6607780d70111 0x8c240ec49b0a99 0x8ca419c1b1041a 0x161243bc0ef041e) (w 0x19841bb4889839e 0xa5c17c43778b1a 0x183c123429785ee 0x160c2c8861f039e)))))))) (q (q (q (q (q (q (q (w 0xfec268460f8c7e 0x6cc0ca81990292 0xa4414782fa8367 0x225616283cc8cc3) (w 0x23244ec12103a9 0xd541e448a180ee 0x1ad610886b49147 0xbdc1bbc29706ed)) (q (w 0x3f411948a58f96 0x3ec1e648a783f2 0x4407f808e9153 0x22b62c488909157) (w 0xffa411c20b1045 0xe6c2b448af824a 0x440a748b18792 0x22d616983de9167))) (q (q (w 0x3ce00880f3011d 0x53a45bc2cd07bd 0x12342a348b9836e 0x22f608182329177) (w 0xb0a45fc06b03a9 0x119438247ff8ffe 0x4b445f446588e2 0x1c1c23886229183)) (q (w 0x225c0a644718432 0x230e02d81da8e0f 0x44462c1390299 0x23262288160918f) (w 0x44e0a781130299 0x4ac0a748cb8b12 0x73c395414f801e 0x233e383808c919b)))) (q (q (q (w 0x142a3e9c00f0fa5 0x10fc20948d185ce 0xfa4457441387e2 0x234e32082c2915f) (w 0x23561b684750a75 0x1c5246bc0d103d1 0x18ec1ba48d98022 0x6f407f823686eb)) (q (w 0x236e25985588c77 0x120624082830d25 0x1c2c121812b0fbd 0x17ac2d346938cfa) (w 0x6c410982308bd7 0x237e081823691bb 0x4b438448e1836a 0x18e41f485888e13))) (q (q (w 0x12ec296856891c7 0x239e0c7863691cb 0x23a628d81ff0e59 0x23ae0cb818f0291) (w 0x16c60e783e90b61 0x23b62c4812302e1 0x33606680d70791 0x1c32477c0250191)) (q (w 0x6d43e148f187e2 0x1afc32582f491e7 0x1afc32582fa91eb 0x23e6175850a91ef) (w 0x146c0fd81bf0f85 0x6fc3aa853e91f7 0x23f628d81fb0206 0x1c12390c3630e41))))) (q (q (q (q (w 0x18b435f48ff86b6 0x23f61b188fc9203 0x1d7616082b70eb9 0x2ea481c4d909a2) (w 0x1d02075c09301d6 0x23dc29d4741837e 0x1ec3be48f786c6 0x11dc0dc88108efb)) (q (w 0xd6c47a853e920b 0x3d43ea490785ba 0x173431f490980ca 0x79c0f4844d0132) (w 0xff427e82f49217 0x2132487c23d121b 0x1924045484d825a 0x11ec442491185f2))) (q (q (w 0x1cd409585909227 0x140427982f10c7e 0x241c17a847908d6 0x1ae411e87db121e) (w 0x14fc35f867f0c96 0x4840a342f186c6 0x23ee23788fa8e6b 0x243e28783a10aad)) (q (w 0x11ec38886c10a79 0x129420f47119226 0xac420884e507c6 0x144413882730472) (w 0x1d3c268491384b2 0x201248bc7ad122b 0x1d542a1404b8096 0x246e28483049233)))) (q (q (q (w 0x14cc2bb8221109d 0x71c1688842909f 0x210e03a8714838f 0x18e0078063011d) (w 0x96a48ec1a90989 0x108420f81370b5e 0x8c2cf85a68843 0x34e05d80bf01a6)) (q (w 0x9ba269c2c309a5 0x1c642ea841f099a 0xfb43b486470c9a 0x8f41f2851104b2) (w 0x16be05081f287db 0x1012326c1a102cd 0x1dce11e87db0ee6 0x15aa165c2cb055d))) (q (q (w 0x23a20d3c1a70352 0x1e9603283710f4a 0x8ca48fc5f90c2d 0x1c011492181e2) (w 0x1fee3fd8236800f 0x248e18182a504a5 0x19ca492c1bf0fdd 0x185411749278baa)) (q (w 0x24ae170850a9253 0x21f618b887d0111 0x135c11a85550795 0x17042fc86150ce2) (w 0x5415d808f0b86 0x222496c103037e 0x192607a82f70c92 0x24be34285e90fdd)))))) (q (q (q (q (q (w 0x243a498c5270a91 0x17f4366831309f2 0x17f620f868d0d12 0x100413881410845) (w 0x196433e85d50bee 0x40c11a45d58caa 0x196638582f68bef 0x135a499c47309a1)) (q (w 0x96420f49358576 0x17561f285d4926f 0x1f82201c4fd0805 0xdfc18147e18582) (w 0x24ee1fa850a9273 0xc0249ec51f0eb5 0x147449e493f85c2 0x16942ce8020927b))) (q (q (w 0x21ac27b841e9283 0x251615d83ca9287 0x12f42bb87b90875 0x251e10182308f73) (w 0x20223eec1030fb9 0x201a404c50f0956 0x1092403c50d0956 0x84c09b886b0e92)) (q (w 0x48449249498956 0x196632c866e9297 0x253611987cd0119 0x195a4a7c46b0eb5) (w 0x1aec29f49518e96 0x12bc254875a8d77 0x119c28b853c92a7 0x255e03a831692ab)))) (q (q (q (w 0x256610982150eb5 0x203e0dc880f0a85 0x256e1d1839d0eb5 0x25760de8105046d) (w 0x14f414e83570c71 0x146429f495f8a7e 0x9ba4b1c35712c3 0x1782137c3fd111a)) (q (w 0x12ac0ce488d8e3a 0x184043496590d6 0x1364433827492cf 0x25a61ad875a90cf) (w 0x22c2c2c0670b09 0x6760ce855892d7 0x1d862ad87610791 0x1e24046859b0da1))) (q (q (w 0xd8c1e4496d8206 0x1d624b8c10312df 0x1b1c45e475985ca 0xd8c3bb881a92e7) (w 0x14f23bbc71d0e16 0x156240dc51708da 0x15dc2b4475f8ebe 0x187432049758766)) (q (w 0x12e41fa885a8c3b 0x25d625e897492ef 0x25e61cb84930a99 0x1e1a478c43d11e1) (w 0x15cc3bf497b887a 0x25f62ec858e8eff 0x16062c0861f0489 0x238a1afc35f12c1))))) (q (q (q (q (w 0xe7c1e443e787ce 0x13f41fe435986b2 0x11ac29e461f85f2 0x206429d48e38a2e) (w 0x7f60fe81e892c3 0x2342156c2ad0fed 0x13f439d47f78a5e 0x143c1d085fd09ee)) (q (w 0x19f43ef44fd84b2 0x145441245fd8e16 0xec4297856c8e77 0x18e40ae858e8fbf) (w 0x209608187d482bb 0x20f232cc6590791 0x68c0b3483d8736 0x2346101877a8347))) (q (q (w 0x1b524bfc52b03e5 0x8e43b4498180d6 0x1941b888529307 0x261e2378916930b) (w 0x262628a846f12c9 0x196607e83650cb1 0x143410984b50ab1 0x13443a7853a9317)) (q (w 0x1eb24c6c46f06c6 0x1a1c268498f88ee 0xb9402a83068d0f 0x248e49183049323) (w 0x20e6385871d1071 0x1afc325867f1219 0x11542a4490d8a82 0x8fc3824993898a)))) (q (q (q (w 0x238c4af423f8476 0x20361f2880c932b 0xc924cbc0a1018d 0xc7a4ccc2e900f6) (w 0x7d213bc32504ee 0x2a4144863d0346 0x1bac17086ec8347 0x266e30a82348c7b)) (q (w 0x15224cec7cd0111 0x934182499f8916 0x268e0b281f49343 0x7b2324c3710c91) (w 0x25ea4d2c51b02ae 0x11044bb497b891a 0x60e247818292ef 0x1fd23d8c51f0f61))) (q (q (w 0x14d40d147f587e2 0x1a4610286908347 0x209a483c519120d 0x73c4d241ff83fe) (w 0x11e07d8046904f 0x73207dc50d1291 0xb120e4c1c90066 0xa3c2d286410956)) (q (w 0x10c2c7862504ba 0x157c06a83c9078e 0x19d413587890332 0x1afc32582f50d86) (w 0xb6c28783a10626 0x1ae43a5890f0ca6 0x10e1b185150a7e 0x10420e6c0650c91))))))) (q (q (q (q (q (q (w 0x29432f425d9236 0x121c25c846084d7 0x1e6420043c782ca 0x1186328868505f2) (w 0x24a225cc7e90fc9 0xd5c3ad46498bc6 0x238c3d6853f08f2 0x2544308465f8a2a)) (q (w 0xb942e247e5917a 0xb2625282c88fd3 0x1a52487c4850a91 0x2940f9469588b6) (w 0x1c744b0491b8a6a 0x8f448649298e16 0x404008808c921b 0x156c0cc85569293))) (q (q (w 0x11ec09485f292a3 0x258609687288be7 0x6024d2c2650649 0xe3c43741818052) (w 0x1dc62558770934f 0x1532349c0670d25 0x1bda4d4c49b0a52 0x26ae37d86f10aee)) (q (w 0x152a4d6c4ef0a79 0x10124d7c5490556 0x14543c449b188de 0x1d5e29587568f13) (w 0x1bcc37b846f0df1 0x160e2c188d29367 0x187a469c3491121 0x26c24dac70b0cfa)))) (q (q (q (w 0x5324d8c12b0486 0x1dc43d949b78106 0x1ece06a80888ee3 0x80c4a3871f0ef5) (w 0x26ee38f87ac9373 0x1ca24dec2e5060d 0x75c02f49bf8242 0x10ea4e0c0a10b5e)) (q (w 0x14ac2a447d18fa2 0x271602b81d49387 0xc6a388c2030e21 0xfa408f431b80e6) (w 0x13643538944938f 0x272609087fa8d4f 0xf224bec97d0271 0x207a058c0b50162))) (q (q (w 0x8143a040b586a6 0x2736148875a9397 0x1a62c585b300d1 0x245a2c5c2590625) (w 0x13422d9c1bb08ee 0xb0445447378e6e 0x4140e182369153 0x270617489c0922f)) (q (w 0x1bdc29584950a99 0x1da4e7c6f90dba 0xa441e549d18b6e 0xe5437c42918792) (w 0x1bca4e9c6eb0dae 0x1bd437686e90f92 0xefc07381f28f93 0x39e29982890f52))))) (q (q (q (q (w 0x1d9e04c876700ed 0xa2c4eac527133d 0x275e35e838b06f6 0x276627884731109) (w 0x1bf24edc2e704d5 0x14cc1e349dd8652 0xd0414543c787ea 0x1104130873304f2)) (q (w 0x275c36e427992ee 0x14cc29a828a87eb 0x25de1f8824f0a16 0x27724efc7a9063d) (w 0xd242d049dd85c2 0x16860dd88de8693 0x4f24f0c05b03e5 0x99418e41a7834e))) (q (q (w 0x2796260803493c7 0x20ec2b6856b0776 0x279e298850a8777 0x27a625e844109c9) (w 0xe2c4f5c37b0515 0x2106420828a93db 0x152c4d7837f0515 0x27c60c1828a93df)) (q (w 0xa2a4f9c4990f01 0xe2c4f949f5849e 0x27de11c878693e7 0x27e619389f5127d) (w 0x31c06d8049021d 0x8840ed40db8186 0x27f62b9854a93f7 0x27fe37685110de9)))) (q (q (q (w 0xa2a244c489082d 0x1d9a500c383072e 0x122c145476781a2 0x28163ef828a9407) (w 0x211a122c87b0489 0x165c0a6487b91ea 0x8c441181468b2f 0x24d60df89349047)) (q (w 0x27da48ac9150a79 0xef42b849f788c6 0x28263a88236940f 0x27d2505c44912b5) (w 0xe141454a0d8cb6 0x123c241828a941f 0x125c243828a8907 0x14c42d74a118dba))) (q (q (w 0x14bc1db85709427 0x285e1a983c8942b 0x1bea50cc0a100bd 0x1c43c7440d881a) (w 0x24ee293893a8f1f 0xba403d89df00bd 0x1c842a986ba93bf 0x286e08184ef06c6)) (q (w 0x266246bc8d71215 0xba403d805f0f52 0x28763da854c9217 0x221a50fc50705ce) (w 0x229e10888a70d8e 0x25464a886370aad 0x18dc46e871711d5 0x288634084048e2f)))))) (q (q (q (q (q (w 0x288e1b582050d75 0x28961d080fd0a2a 0xf22513c25112f5 0x21243ed4a2981e2) (w 0x1f6e11e867d0e16 0x152c2a684950af9 0x22440d882349457 0x6cc3054a2d8b1e)) (q (w 0xa441aa86228367 0x3e42c743558792 0x6f44484a2f81da 0x5862f581609463) (w 0x4f22f5c0fd1445 0x76c0f881a18342 0x28ce1c180c29447 0x15342a5848d0af9))) (q (q (w 0x28de11583c8946b 0x21922eac23d0ba9 0x28e62ac898b0962 0x228a281c5030c01) (w 0x9343bc4601873e 0x8cc51882368ef3 0x248a451c8dd145e 0x1a545004a2f85ca)) (q (w 0x9c2518c54b0a92 0x1fe436e4a3b8c56 0xba450c4a3d836a 0x16bc283805e9433) (w 0x90c2004a3f8142 0x129409884389483 0x28ce0528a328873 0x254a4a3c1b5128d)))) (q (q (q (w 0xbd2521c51511aa 0x27d418345398a72 0x29163df85070a52 0xa8416b4a47946a) (w 0x1c9442342a18822 0xfc43c242d7840a 0x3e411a4785887e 0x1041e64a49837a)) (q (w 0x29060958a409497 0x1d32526c7b50af9 0xf9c2004a4f8742 0xf3401d80b894a3) (w 0x29560b1803494a7 0x268e05089a30515 0x6fc25588930469 0x254c49e85589127))) (q (q (w 0x3f41b582d694af 0x1a6c15c859294b3 0xae63f084b70c6e 0x296e07e82050465) (w 0xa2a52ec67d0801 0x1a2c5154a5f890a 0x3f410082328d17 0x8d402283cc94c3)) (q (w 0xe945144045820a 0x11cc15d86a49453 0x192c20182f494c7 0x299635f84038cfe) (w 0x24e21dfc0df077d 0xfcc244493985c6 0x1c643a589428913 0x28dc2ad49438956))))) (q (q (q (q (w 0x13ea51bc51f073e 0x14ac2d74a67874a 0x29ae33c83cc94d3 0xe5c536c49f0a99) (w 0x29c61d2895294df 0xade1b082b70799 0xe62539c4af0b51 0x5940bf4a75908a)) (q (w 0x26bc53a4a778916 0x3c0474a758a96 0x1da4148824694f3 0xb5a123c0770742) (w 0x29c42ad4a7b86e2 0x14ac2a54a718ab2 0x126624c854c94fb 0x29fe295807b1445))) (q (q (w 0x2c14d81b501a5 0x8dc11988dd0c76 0x1c2c30a80bf05f6 0x1942df85c10b9e) (w 0x276e1c189da9503 0x139c21e8a390de9 0x28f2541c559094a 0x166c0478a8580c2)) (q (w 0x2a0c543c1030da2 0x8d40de81ad091a 0x166c4504a898206 0x8f43ed8a3a9143) (w 0xe8451c86af0de6 0xacc00a81bd0362 0x22843684a3b8a42 0x541598a891476)))) (q (q (q (w 0x163c2db82b10742 0x40c11a81bd0362 0x2a1417d4a3b8a42 0x12942ac86cb0e16) (w 0x1234374844309ce 0x4d42c24a85835a 0x1c642cc842305f6 0xf94202867b0d06)) (q (w 0x100c37945998de6 0x166415c85590d9a 0x9fc1478293150a 0x148451d82c504b6) (w 0x189430286410412 0x16942d383a10562 0xf241e6858f0b56 0x132c05685371452))) (q (q (w 0x6c40da88bd0c02 0x9fe0818235037a 0x74271804f0541 0x144c295855b1512) (w 0x28d4543854f0a0a 0x40c11a8537091a 0x21d2150c269002a 0x277c37642b98a3a)) (q (w 0x2340308075091b 0x156c368859b104a 0x181430385ab0572 0x1bca2ccc0150206) (w 0x209403382f314a2 0x1b44365859b0cfa 0x28ee1b081030c02 0x16642ad85210411))))))))) (q (q (q (q (q (q (q (q (w 0x1abc13745998a6e 0x28e411e844b089e 0xae42ac86f310ca 0xe941d083c50b26) (w 0xcd41508a3b0b32 0x6d445e80ad04d2 0x40c11a81bd0362 0x9be13f836106a6)) (q (w 0xd5424a84490e4d 0x43c01980490dba 0x82406581dd003a 0x190c32086030b4a) (w 0x132c29b83cb058a 0x1b9c47889e28067 0x14a44f883350db2 0x28d43df85050a0e))) (q (q (w 0xa86220885a8197 0x14a4145806b1001 0x219424a8a2b0892 0x181410481dd0dba) (w 0x9bc01983a50b56 0x6f413f835306c2 0x8d40d681b50362 0x40c0568537117a)) (q (w 0x1bb4174831e8067 0x1bca137c39b0742 0x144c27b8a3508c2 0x156c1a982ef05e6) (w 0x234039826f0792 0x9a400a8825066a 0xfcc500427f8206 0x110c36e80cb0e1a)))) (q (q (q (w 0x147446d40cb8dd2 0x190c32086230b4a 0x14ac4e042b9858a 0x5e403081f70dc6) (w 0xbbe14a82930cc2 0x4c43e481350f3d 0x444a48067028e 0x32c17782b910c6)) (q (w 0x17c430084cb07f2 0x178c13f86130e16 0x186c308874b0b82 0x1bb41cd83cd1452) (w 0x185408183c90742 0xa4c20142ef8066 0x22cc15c428f851e 0x132c17786f3051e))) (q (q (w 0x17042f1827f0c02 0x28a430d86110e96 0xcc30a8103079a 0xae414786f285df) (w 0xbbc0da81bd0196 0xf241e6839b0742 0x40c30084cb1452 0x1d2c30a85c104fe)) (q (w 0xbbe019861b0c22 0xb1428e83550c85 0x1bd21aac3cb0ab6 0x156451c84a50542) (w 0xe8437685050a26 0x5640c988648543 0x14840fb81eb0ab2 0x276c1a886e30122))))) (q (q (q (q (w 0x153451587b50dba 0xe843768a1f0542 0x1ba426583550736 0xd540de88b286ab) (w 0x9fc177835306c2 0x17fc3a585c10bc6 0xcc30886150c36 0x16643ed40338206)) (q (w 0x1cc51e826f0de6 0x209419a808d00c2 0x19bc0568269002a 0x22f4336874b0b36) (w 0x8d40de81b1036a 0x40c01986790c36 0x824303863e84df 0x9fe290851d0a3e))) (q (q (w 0x21942a684491401 0x14dc13f87610542 0xbbe36e8495015a 0x153437183831345) (w 0xa342ad85130a42 0x90442482fa86ab 0xe6c1d080cb0de6 0x125408182ef06aa)) (q (w 0x156a065c6e90dba 0xd84515827f0542 0x9bc37480cb06a6 0x6d40d881bd0dba) (w 0x1c2c33e88bd046a 0x19e4337874b0c36 0x40c29b80330cda 0x276c50e4033815a)))) (q (q (q (w 0x640b440cb8a56 0x280200cc17902e6 0x5d20b4c6bd13aa 0x168c2c8802102a6) (w 0xbdc31f846300ce 0x144c27c851d0a92 0xf341608a5714e2 0x18443a581bb1452)) (q (w 0x1804309870b0be2 0x40c30c8675056e 0x29c40fb801882eb 0x153c28986e308c6) (w 0x5d41a9854b14fa 0x17c433a8601056e 0x184430986190e96 0x6ec0568103046a))) (q (q (w 0x15f437b81690dba 0x9b415c40198066 0x24f454186f28067 0xae40d681b11116) (w 0x8d436e84950996 0x114514874d0c02 0x40c1b283cd0562 0x62c27b842682eb)) (q (w 0x16ac4c5825b031e 0x17242e586f50c4a 0x2e4039809b0f3a 0x1c642cd85d30112) (w 0x1ba432386510686 0xacc14a86610732 0xe6c3768175051a 0x293c51483cd008a)))))) (q (q (q (q (q (w 0xd9403286010e9a 0x1b5c44c8103046a 0x113c1ff86f28137 0x1bd447388f10896) (w 0xe7c2ac84cb1472 0x1bcc221884c82eb 0x540ba86e90482 0xf411c88190ec2)) (q (w 0x1c2c33e808f05f6 0x26c33c866f0b36 0x2264371852b1456 0xd940328103046a) (w 0xf636e80190dae 0xf3402086610065 0xbec04786011452 0x186438585c10cea))) (q (q (w 0x40c01e86130c2a 0x6436b836500ca 0x6c42d240338996 0x198413682c50c82) (w 0xbec51483cd008a 0x1c2c33a8235011e 0x1b2c367861b0b36 0x40c26580330da2)) (q (w 0x6436b836500ca 0xf60df82348067 0x1044a940458206 0x28a41e682b70ab2) (w 0x19d440c808f0c02 0x185430c870b0b82 0x19408180450c26 0x1bdc00c86d706ca)))) (q (q (q (w 0x186c01e40418066 0xcc37b80410da2 0x29c415c40338206 0xa6c00d803d84da) (w 0x23c3008a29079a 0x19d405f82fb1032 0x1d2c2e7870b0b82 0x184430986150c32)) (q (w 0x40c019820114c2 0x6436b836500ca 0x5439888248033 0x8c05c403380ca) (w 0x1062cd85d300c6 0x209401982291501 0x29aa019c0650206 0x19142ce82c50082))) (q (q (w 0x294a020c5930b4a 0x16fc2e085cf0ce2 0x132c019804101e6 0xa344d780650afa) (w 0xd1c50083990dae 0x14ac4bf8a2b0122 0x82c37186dd10a2 0x6410982150422)) (q (w 0x29a436b40338206 0x82c01983650dc6 0x1b5a019c0190422 0x14ac03280418b5e) (w 0x8dc39180ba808b 0x114020809b8402 0x14ac4bf80910206 0x84410586e3036a))))) (q (q (q (q (w 0x2502019c0330032 0x2945264045800a 0x14ac4bf8a310a9a 0xd4c1b286e30dae) (w 0x64108820b0066 0x2064330803c8033 0x1c2c2e0808f05f6 0x184430986150e96)) (q (w 0x2062019c3cd0c02 0x28a43b0866f0e16 0x1fcc11a403d874a 0x23a052c1c30582) (w 0x18642e086751496 0x17044cd40b98c2a 0x5d60818863037a 0x19d4081803d0065))) (q (q (w 0xddc40c40338c32 0x6600c86f0831f 0x1262136c99d0469 0x2354538426f872e) (w 0x2943a5871d073e 0xd8c30886130ec2 0x6fc37c85f70a2a 0x145437c40a58206)) (q (w 0x1afc33f88ae84ff 0x11e443242958a76 0x1bcc14a82a18896 0x6f40308585147a) (w 0xf3214ac3630362 0x1dcc120866f0572 0xe941cf88f71252 0x1bcc15083630ab6)))) (q (q (q (w 0x156414a806b147a 0x6f42ad83a50b4e 0x82408185f70362 0x156c1d285ab0c0a) (w 0x6c40de88bd04fe 0x1bca104c1dd0bee 0xf3451e8293129e 0xd8c035853b1452)) (q (w 0x19d4300827f0df2 0x82436586cf0e3a 0x17dc0d881bd0206 0x1be40fd86e28413) (w 0x1b5c05288bd0412 0x12dc09a85908413 0x1a640a788eb0292 0xa0c31f8481035a))) (q (q (w 0x118c158829309d2 0x14ec1e684a50896 0x1bdc28a83630ab2 0x178c33a86010df2) (w 0x185430c874b0e3a 0x40c10486110c26 0xb5c37c40a5814a 0x29608180a506ca)) (q (w 0x1be428a82030e41 0x29600c857b014a 0x1b0c2aa867512e1 0x1454237853b131a) (w 0xa3c415420986c6 0x299429d427f88f2 0x1d6c162846b047a 0x145430083cd04fe))))))) (q (q (q (q (q (q (w 0x9fe2c9864506c6 0x11e423587b10eb5 0x19bc38e853b012e 0x169c2e3827f0cda) (w 0x295204bc3630a2a 0x28451f81ef00f2 0x8a41048097006e 0x40c10982150416)) (q (w 0x1b5c03587f90de6 0x9fa04bc2110dc6 0x19d446f895d037e 0x211c36286c30c36) (w 0x1ac3fc86f3012e 0x1be41b186d70dba 0x25e0818213042a 0x18842db827f048d))) (q (q (w 0x1d0403189090fc6 0x19bc32588a312ba 0x1ddc35f86130b7e 0x19437c82050e76) (w 0x40c1098215012e 0x80c3aa8846812f 0x40c0da86f906c6 0x6600c80a5012e)) (q (w 0x25e174807b063d 0x1322052c06714f1 0x1c34273817f02c6 0x620bfc12d0922) (w 0x17da00cc55105da 0x7be0ba81450066 0x232104c06b0dad 0x237c0a282478b72)))) (q (q (q (w 0x1b1430d859b0c76 0x40c1b18043108e 0x752021c2150426 0x10c102827f8412) (w 0x9fa021c0190242 0x640218a590242 0x4844e2897e8087 0x64021820b0df2)) (q (w 0x1bca021c2110dc6 0x28e411e86f511e2 0x198415c86dd0dee 0x206417d83cd0792) (w 0x1d2c3858671146e 0x16fc2e0816d037e 0x23c45e85f70b7a 0x40c0f7803d0066))) (q (q (w 0xd94104403382ea 0x4840ea80610066 0x268a00cc0190086 0x17c014850705d6) (w 0xce05080db132e 0x169a01ec0190de1 0x11cc3b8404381fe 0xd6c29f40db8252)) (q (w 0x5d629c87e682db 0x1cb20f7c2db0b15 0x80c4c7427f840a 0x19fc3f386f28507) (w 0x9fa147c53d0d7e 0x288214ac37111ea 0xa86468847b0252 0xa5215cc1bb1265))))) (q (q (q (q (w 0x1ed4498429585b6 0x4441c5837b0516 0xbae1c5854685af 0x17a177c7b50516) (w 0x95204ec079013a 0x1c7c13f42558f06 0xd1e10287410687 0x1c421aac2030b65)) (q (w 0x3d453d436187ca 0x268c299828a86ef 0xe7e1be838d0733 0x9406e85350731) (w 0xe7c4cb80c30052 0xbcc04740dd8142 0x5061fe853b0282 0xbce00880150ffd))) (q (q (w 0x30a1fcc0150299 0xbca1cfc0a1073e 0x532042c0850cc2 0x22bc408808511a6) (w 0x192c2f482150426 0x8dc31d86bf0cfe 0x145429e86c50c36 0x2362179c46f037e)) (q (w 0x19fc0a7814d115e 0x100e36286bf0bd2 0x16140178011010d 0x4e403985d70bb6) (w 0x19fc09888af03b6 0x1b1435f84030b36 0x109e25c89248807 0x9c442580ef0d5d)))) (q (q (q (w 0x186c3168657046a 0x1ae436286bf0e96 0x120447f853a8903 0x219c09282b5057e) (w 0x12a400a823d084e 0x14540df819d095e 0x2144be814c856b 0x22bc26c80ef01fe)) (q (w 0x192c33f85f9046a 0x1afc360861b0bd2 0x6fc01e83c30d8a 0x190c46382c28903) (w 0xad431f86230bba 0x2354254803d0786 0x12bc240853b06b6 0x18542f18515033a))) (q (q (w 0x184c33e88af1362 0x6fc30b85f909b2 0x1b6c4c080dc856b 0xd6c29d40dd8daa) (w 0x3bc07f84811486 0x6760ce8235095e 0x17e40a6808509b1 0x1afc36085e90c96)) (q (w 0x2a0448444818d8a 0x9ea248c0f506e2 0x4a415c8473094a 0x178c309867d037e) (w 0x9ee30b85f90c2a 0x8f449285fd0bc1 0x12e608988c48933 0x9d442388e31399)))))) (q (q (q (q (q (w 0x1ae431d887711ba 0x132600a86110c52 0x18ac385867d02e9 0x8f416d825904e2) (w 0x169c421896a82eb 0x166c2f4863b0226 0x4ac2c445398c36 0x45c08d814a8a9f)) (q (w 0x18ec46e85a70b5a 0x195a08bc61b0bd2 0x18cc36882710622 0x7ac0c988c88237) (w 0x64e2c485870bda 0x1b143b489f70f59 0x1f3444c457b8ca2 0x1d2440445879212))) (q (q (w 0x3bc021458b90d6 0x9040e185828087 0x70e1fe84d1099e 0x9b21fec45707ed) (w 0x261a267c0f500ca 0x160e37984ab037e 0x19f438e814110b9 0x1aa434f87190b36)) (q (w 0x13443b8822b0d3a 0x12ac28a81bf1312 0x16ba0a0c46f07ca 0x37437045998416) (w 0x160c0fd82050282 0x37601e84ab06aa 0x14ea0a0c9e11445 0x1bda2c1c36d08f2)))) (q (q (q (w 0x1fe206ec6f901ba 0x16ce36e85ad8412 0x171e31d8969108d 0x14541a383550b65) (w 0x37437c86f70956 0x80c10285b281bb 0x1726014899686ab 0x214429d828b06a6)) (q (w 0x82448d86dd0806 0xbcc37182030456 0x82c1088213042a 0x14541a386d7037e) (w 0xbcc15a819c85e7 0xf41e186f31366 0x4e20cec1bf0a2a 0x241424080850226))) (q (q (w 0x192c36285e908ee 0x8dc44885d90d7e 0xa0c362861b0c76 0x84c10a85b30406) (w 0x4e628a8347037e 0x1b7215ac9470b65 0x1c7414182f39182 0x1b5c09c82b50c26)) (q (w 0x14541a3803d0786 0xad644b808c8273 0x1bdc06e81390339 0x13e40c740dd8df2) (w 0xa0a09cc51d0a3e 0x63e10181bb0f8e 0x6763ec87cb0eb5 0xa0e07a80650111))))) (q (q (q (q (w 0xb0a201c07d0069 0xb0e26884d70526 0x94a240c43f04c5 0x15d44f942a98552) (w 0x172e1c189a88a77 0x20322ecc52513f9 0x14440f745dd8a22 0xb5e2bc82d683df)) (q (w 0x250a022c0390089 0x14ac51845ed8a1a 0x2e608080b88bfb 0x9e2080c5150271) (w 0xdbc52b41398652 0x68c39c427986ba 0x312300c7870347 0x2442a681f508c6))) (q (q (w 0x14ac05f80b706a6 0xd4c04880bc816f 0x118c0a8854d03ea 0x754090885f02e2) (w 0x3e400d80b700c2 0xfc4436401b8a56 0x31603d8a18816f 0x154420680f98412)) (q (w 0x13bc37c83470dae 0x942301c4cb01ba 0x4b420984171006 0x54423189b307e2) (w 0x17fc38e87a7135a 0x8c436e86110c26 0x1b8c10881fb031e 0x6fc1a386d70c06)))) (q (q (q (w 0x1be427784f505da 0x132c06e850d0dea 0x684461897e831f 0x82c0c7852b03e2) (w 0x15341c5828a8343 0x15c0ea817b0152 0x1bcc06d86dd10a2 0x5ee29581f112fe)) (q (w 0xa5c0ce88690625 0xa2a128c2db1156 0xe3c48d826f0f7e 0x186c3a043478a56) (w 0x134436e86a90402 0x104e0df84630936 0xa2c301c8510db9 0xe2c1bd809b0c0b))) (q (q (w 0x104c032854d06a6 0x12ac1a386d701ea 0x63c29581bf0dea 0x8440d086e28137) (w 0xfa415f88ac8343 0x1a4c2fd846104ea 0x5342f085e70bd2 0xb6c0df8015047a)) (q (w 0x5240928842868f 0x166c2f4828301e6 0x442cb460780ca 0xd74128875b0b86) (w 0x1aa414b82f70356 0xb6c0df86510cba 0x18c303425180ca 0x6fc07a82510b36)))))))) (q (q (q (q (q (q (q (w 0x854379834704a3 0x1b5c0d0841b0426 0x76c09886ed14d2 0x17428583f100b6) (w 0x63c295820b12fe 0xb7423243478342 0x1c2c33e82f90c3e 0x12642df81250256)) (q (w 0xbe6032823d1212 0x1ba4232c32b0ef9 0x10437982f90933 0xba43a345978a56) (w 0xd1c2cbc59707e2 0x684105803d031e 0x5ea0d0c2110dc6 0x6fc4bf80910136))) (q (q (w 0x26e0c786f5007a 0x224c30883110bd9 0x3d4032823504da 0x824477417b837e) (w 0x4021a3c6d70dba 0x1ce43858a3300c2 0x259426886f30d3e 0x15341a3846301b6)) (q (w 0x5ec36b838f0e02 0x26c10f821d006a 0xf41e181bf0dda 0x14ac37a84ab0342) (w 0x29fc0c7409b831e 0x96c30e82c28203 0x184430b85ed0bf2 0x6fc07a82f9046a)))) (q (q (q (w 0x1c04477417b8956 0x5ec36b8209071e 0x6fc37980db0dba 0x36e01b818f0786) (w 0x15341cd83d3012d 0x3d420988930a92 0x276a0bdc52b0956 0x1534161c739075e)) (q (w 0x36c0bd86d7071e 0x40410f821d006a 0x63c295809b0616 0x26e37a81a1007a) (w 0x8d41c780e90039 0x1b440fc861b0dae 0x26c37184c710e2 0x63c29b82ed0dea))) (q (q (w 0x26e0d0803d037e 0x1d417c8a7304a1 0x8d413686f30c2e 0x3d4032813107e2) (w 0x54436b81db0a16 0x7c4534805b00ba 0x106c0d081bf12fe 0x1bb40c7852b0136)) (q (w 0xf9c23181c281b7 0x9e41ae854d095e 0x20fc14b81ab06a6 0xf41e1818f0de6) (w 0x194136807505b6 0x19f438586110e96 0x242430b85f90c26 0x8d430a85c100c6))))) (q (q (q (q (w 0x1802080c0f5037e 0x4043c2843f1306 0x1c2c2e089090dd2 0x19411a86130c2a) (w 0x63c29581bf01ea 0x17449d84a08203 0x1ac06480c3004e 0x5ac295854d0996)) (q (w 0x1ce40358a3282f7 0x1c042a6834702f6 0xdc08086d7071e 0x36c10f821d006a) (w 0x26c0d0803d0dda 0x126206dc18f0a56 0x8d430a85c11212 0x4a4213410181ea))) (q (q (w 0x5ec16186f282f7 0xd1c23184650dd2 0x1b5c1c787010a9a 0x87c10e80350202) (w 0x14ac06d81018b2e 0x68401e81bf031e 0xa6c05f40db8136 0xe9c13c895305f6)) (q (w 0x85c2ad855901e6 0x1d2c2e7870b0b82 0x1844309861500ea 0x1fac0fc806504da) (w 0x5ee29081bf01ea 0x23400a801110d1 0x175c25c41ab8632 0x16c404081c38b0a)))) (q (q (q (w 0x20638586f3114a 0xfc421d84810869 0x129425481ab0102 0x178c2ad85590752) (w 0x1854329874b0b82 0x61c09d86110c26 0x740748701046a 0xb6c0bd86d7071e)) (q (w 0x63c29b82ed0dda 0x106c01e83c3037e 0x10ea040c6e30a42 0xc8c18e850903b2) (w 0x156c2ac839b094a 0x1ba43a582610656 0xf43f585870c22 0x36c04086e30a42))) (q (q (w 0x1f420bdc1a10136 0x1fba0d5c2610656 0x6ac37487d50f32 0x156c2ac839b094a) (w 0x18543a585c10bc6 0x1c0411a813b0c22 0x1b5c1c7801d01d2 0x1b8c290808102f6)) (q (w 0x14dc176809b01b6 0x68401e81bf031e 0x15f42fe8a748103 0x844371852b0b2e) (w 0x63c26582ed0416 0x143437a8551081a 0x14ac080409b8102 0x161c24c40db837e)))))) (q (q (q (q (q (w 0x26c06d86e30dae 0x63c206850d0dea 0x25a080c0810aa2 0x5ee4eb83d707a2) (w 0x55c00a81c30fa9 0x7dc4ec87a70f92 0x17042f1817b0dba 0x184c30a85ff0cfa)) (q (w 0x8d40c3813b0c22 0xe3c00e80e90e02 0xbb406d86e30202 0x13d40df818f0a6e) (w 0x1bd42a8840d0a1e 0x36e04d80810a1a 0x40636b806b1215 0x184c130870b10f2))) (q (q (w 0x1bc444085f70dd2 0x103437a809b01b6 0x154404084f30a1a 0xcac1324081837e) (w 0x36e06885b88137 0xeac3d382db0a05 0x12dc1408451089e 0x66a09dc5590ab6)) (q (w 0x5ee0aa8137096a 0xf9420086810a7d 0x63e0da89b8830f 0xcc1c983810731) (w 0x6d40de81608337 0x11d415f884a82c3 0x134426b832108ce 0x1c64344869d0d9a)))) (q (q (q (w 0xc020d0c4ab0a2a 0x14cc29a81ab93ea 0x125436e41c38a0e 0x7660d681b509da) (w 0x22ea128c97704c9 0x14ac40e426d8af2 0xa06295854c84f3 0x23ca161c379141d)) (q (w 0xc4a17cc20308f6 0x256216fc33905be 0xc06471835f08f2 0x1b14182859b12cd) (w 0x14540c388470472 0x1c74180853c830f 0x208404681bd0b7e 0xc0607a8515129a))) (q (q (w 0xc4e23789bb0e81 0x11bc492888d0f59 0xc860388758863b 0x6fc07d81a1100d) (w 0x9ca07dc2590a2a 0x16520d0c3cb124e 0x25b2191c82d06ae 0xc8c4ac875b00ea)) (q (w 0x12d40d082b3057a 0x145412c84fd0962 0x541d081030a1e 0x6fc15d86a68567) (w 0x6d43fd42bd88de 0x1ef432d89f88647 0x123c208434785c2 0x70e0e18346875f))))) (q (q (q (q (w 0x18a431981170e55 0x175418c827100ea 0x14541f2825902ea 0x5d616d823d002a) (w 0x246c145838d0b91 0x874380839e868f 0x1bd41e3834707a3 0x1b5c10486dd02ea)) (q (w 0x37411e82950542 0x1bb40ee86f90a2a 0x76a06ec551081a 0x107c09885550636) (w 0xf9432987190bba 0xb1a0bac20b04b2 0x233a14ac5a50c82 0x8ec14a81bd01fe))) (q (q (w 0x177c314827104e6 0x96400a81750b7a 0x103410982150416 0x5d637680fb0aa2) (w 0x3d436b8209073d 0x46a163c6dd01d2 0x8cc4a6861b047e 0xaa4183423f802a)) (q (w 0xe2417289970637 0x8fc10286d70412 0xd8406e86eb058e 0x12c42ee81350a2a) (w 0xf9412c8719083e 0x10343a58657074e 0x1bcc1e181750aa2 0xe7e37686e90df2)))) (q (q (q (w 0x6c41e9c1bd0529 0xb1c046823500ea 0x18a413882730476 0x5d41cf85bd0c22) (w 0x145407d836104b2 0x1bb400a83c30df2 0x256207dc6e90de6 0x1c74471884705be)) (q (w 0x85414a82730c56 0x240429e41758426 0xb7e11d847904e2 0x18ec11b81bf02e9) (w 0xe7e28a801505be 0x233c139846f07a5 0x17042f1862d0f5a 0xe7c30986150e3a))) (q (q (w 0x82c00a851505be 0xd1a1cfc213042a 0x1b7436b820910a2 0xf5e101820507a7) (w 0xb1c0ba81290639 0x14541cf82df01fe 0x154420680150786 0x5d610583d70dda)) (q (w 0xc4c18e89bf0dad 0x45c36288e2863b 0xfa42ab872b096e 0x14544218311061e) (w 0x85401786990e96 0x8241a341178426 0x18ba1a3c6dd0dae 0x155c00084b703a2))))))) (q (q (q (q (q (q (w 0xc04188830f022e 0x1a6436e8851068e 0x8dc448802f036a 0x8540ee85150c76) (w 0x1d2c10583d70426 0xbe1af83468003 0x11e4188885112a2 0x238c3d6808d0dba)) (q (w 0x185438e85c10ef6 0xf5c28a80010c26 0x1a5a000c74b0416 0x8b416388d1111a) (w 0x40ba4117802a 0x154420680150ca6 0x82c1eb831d0dda 0xbc4ac4001822e))) (q (q (w 0x1eb436e847910a2 0x1ae431d877b11c6 0x82c1eb80010c22 0xfec38b40018de6) (w 0x46c16f88e30f5a 0x184c30d83110e3a 0x54119894d063a 0x195c1d385150ab2)) (q (w 0xbe3768551081a 0x1b5c0bac20907a1 0x74636e820507ae 0x74411986c7005d) (w 0x3ec000818f058e 0x1be437980dd0dd6 0xb0c2e240018dd2 0x1bac31e8327005f)))) (q (q (q (w 0x1b7442883470922 0xc2c28a86e906c2 0xf4a06ec6f907ae 0xf5c11e84910542) (w 0x8b6094832281f7 0x8b436e83c7005d 0xc9c18e81170dee 0x1bd407d86eb0c7a)) (q (w 0x1bcc37c83d701ba 0x418586e9002a 0x3e436b402f8416 0x171207cc37701bb) (w 0x184c38e884706a6 0xc9c16381d10466 0xc2c07c86eb0c7a 0x1be4017818f0002))) (q (q (w 0x1b44cb40018de6 0x214448d828a805f 0x46c06b83aa80db 0x10c119894d0c36) (w 0x11e423586230cc6 0x1434147898b0cae 0x8f448380150a2a 0x253430d811a81f3)) (q (w 0x3ee0fd82110466 0x1c7446e87ab0b8d 0x18cc315861b0cfa 0x3a41ed82b104ea) (w 0xea41a9836d01f6 0x195c2ac887b0736 0x1bb4206833105b6 0x5410885150aa2))))) (q (q (q (q (w 0x241c264874b05da 0x1ba437c81fb047a 0x160c471840a81f7 0x1d9c38e869303d2) (w 0x7ec119894d0c26 0x12cc16f858c822f 0x199c31285ab04be 0x195c2ac83ab0cca)) (q (w 0x184488411b8a2a 0x2443b383530186 0x13d427981e910f6 0x3a407780ff0236) (w 0x3e407d830b022e 0x241c26485ff0e96 0x14542c3823d0dae 0x1ba400a81fb0786))) (q (q (w 0x1b8c10886f30df2 0x16c411f40f98002 0x238c4238339061a 0x184c3a5871d0cae) (w 0x1454119894d0c22 0x3ee00a81fb0422 0x1c406482e50635 0x3a407a86d70712)) (q (w 0x1bb420680fa822f 0xc9c2e240fb8aa2 0xd4c07d82e10237 0x8cc309871d108e) (w 0x7ec07c86eb022e 0x84437986f90dd2 0x64a000c0010dc6 0x1da43bd83a900ce)))) (q (q (q (w 0x1c742d886570ab2 0x184c2ff874b0e16 0x3e616d85150c22 0xbe1c98029005d) (w 0xb8c1c083c104d5 0xbc036828b043e 0x1b5c37586f7078e 0x289401e82bd0dea)) (q (w 0x1bb420683a10566 0x1b7437481030aa2 0x4378851505f2 0x1b120c9c6f90de6) (w 0x28b432f85b71142 0x85400a810312ba 0x6f4467423f8426 0x1c742e085e30cbe))) (q (q (w 0x40c11f86130c2a 0x84c10a820b002a 0x8fc10280dc847f 0x296406e423f8616) (w 0x1ba40c9823f04bf 0x1be437980010de2 0x235c53380768327 0x16dc23c8357047f)) (q (w 0x1c744ca87ad108e 0x184430985ff0e96 0x296445e894d0616 0x1b8c10881fb01f6) (w 0x1be437985150326 0x5400086f10206 0xbc03640018dd2 0x1f540308a3e805f)))))) (q (q (w 0x208430a80730b82 0xa2a036c015046e 0x16bc0618533071a 0xb7442940c38142) (w 0x1c1c04540fb86b6 0x30a045c59b0bd2 0x246c03680e900d6 0x1b5c2d981b500db)) (w 0x82c00083d70922 0x30e37486eb0df2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,138553767559295),(1,27179368452),(3,9887797121270665052173),(12,1008876143438995541),(13,6085426107509272666331549702266897),(14,990908478737612924),(23,959371186785329309),(25,8265132239755848949908),(30,123153826103381),(32,137451705688092),(33,26307051553),(34,2804112281281264459785),(35,1062181872851422762905601449992),(37,990889235539271825),(44,14093884494344469569567),(49,153933775609861),(52,378321062276014084),(54,68009087958330347587338288),(64,8523751509),(66,841828244070040647423020482569),(69,1950163095477452808),(75,14899937495),(77,1035951623917723847),(78,115459392512148),(79,137451504132253),(82,153937332404229),(88,12986944728736519659541),(90,139104999022685),(91,137454457495767),(92,1445708812874055697),(97,76170628625427892020437055),(98,118210050629780),(101,76473450421188901289287837),(102,1585320401322631191),(105,3166831054731319291781066349023288816226664452),(109,387334858533429264),(110,14429937692),(115,1144043513002582203),(117,85837127663796649277497364),(121,153933574209553),(123,508960089911664669),(124,29322792866432138113184199188456286780558961762332),(125,4612235507615410913300),(128,1144037465084444700),(134,15033704604),(136,140754468872412),(137,162730942423048),(139,1026944424394424353),(141,1013430876867567826),(143,124825206662251983023669283),(156,8892371096552391483593),(157,19185066738726219515021015080199619458378941300305114117292062),(160,137454390067387),(167,162734499299333),(174,119686976898087566174306320),(176,3910930445299819495454),(180,140754468315293),(182,14020088513048997437500),(186,8301895123514074308636),(189,1022576859644805406342852763693),(191,628946386297925649934191034541),(192,8707786537483153784989),(193,1085493419445952713),(195,19732647419189125150691960277705883740378572701704),(199,572025878931292205),(205,8265100714558457356436),(206,6896712543703607241105439746850832),(208,29319919473868721944264712),(209,1139541013222088876),(211,1153061709118488743),(213,70730610047153344981147858),(217,61150491711343856828893641610168090640),(225,567044548187597776958386651323),(226,132503030833310),(227,9445818464105129156753),(228,16107577516),(229,1531277205727518740),(230,562996688168656918),(232,1013412728884666412),(236,9445872508951737270321),(247,12618036868861838139465),(254,777463219196379063835288641562),(255,1711436584387567645),(260,1220636),(267,14093884494345543311407),(268,1603343596932341796),(278,454896550733414408),(287,2341888174533315802192360682324496455401496501298808455191),(290,9924726655810712150020),(291,84627980420187897330794504),(296,69218862431778806787776699),(298,9445872513899271192773),(302,71335183677956398759051412),(303,7932942194652803244094),(309,8191345281055680061597),(310,9335178533710396661980),(311,1139548160047816861),(315,8597182655677521797270),(316,1139536614571597997),(317,11843854657436259229741),(319,1711436586065502237),(320,139104060407995),(321,153937332379670),(328,1585320401457225760),(330,33853465088905123471802384),(331,1531270608053706772),(337,9445818464106203160752),(339,1067470223769706644),(340,125357748953229),(342,1031448573240443021),(346,1261112351885885448),(347,12987016787981436035104),(348,1657386792662114349),(353,128657961754837),(355,123707607842849),(356,8523413693780588806255),(357,72846488485888830138253452),(363,16980517089),(373,9445872513899808170189),(375,77380587633869977913401562),(376,37783433323428041223381052),(377,15369216044),(380,563017030409396269),(393,4686036006804832878621),(396,12618104419007823659030),(400,123709555384477),(415,124826092304153396034289690),(417,1445724208050642973),(418,1153061707172241598),(420,1211524377943007266),(426,15368953917),(428,12987079838376621506589),(431,1711436583984922653),(432,563017030543646765),(436,12987016787980898795549),(442,32040076413534074370097180),(443,572025877857550365),(460,981896881503576221),(471,8892375604550803497156),(477,9445881521099398373520),(479,1144037465621479585),(483,1085496718316232877),(489,1013414382312718364),(491,1013414382313381949),(501,463925193485156356),(502,34155954888303855178162196),(506,140754468741164),(508,162732620251174),(510,130307564798179),(513,118209178165392),(515,162735304523812),(518,17047404663),(522,1040457422299799716),(528,7261394825205829871599525940150288),(536,77078245412923037732814998),(539,508960089911664700),(540,1044962120431427623),(553,130568490019389275818967082),(560,15938441797129191702596),(568,118790096367880086886195236),(577,132507057823962),(580,1139539913710534820),(582,1144037465151144022),(604,10921796606004816101384),(615,382840056408416278),(617,61151302975540655438302022750599249936),(629,77380661380308376802107568),(637,1720444882952634419),(638,4685968447312595968073),(668,8782498785639896442034780257714180),(669,1148557008570163405),(679,218259836411938),(686,1720444884026638398),(687,12618104422856248696854),(701,71783017863411018163398554051192258580),(704,3099395317541934219268),(705,14020088513049668526157),(706,216059739389973),(707,572003886819663901),(708,26642497540),(709,314473646385412922965360189502),(711,217706389553168),(712,27447803908),(713,224853215133712),(716,137451504115775),(717,3547417),(719,3219725),(720,1441214009675579437),(721,3350797),(722,213858098855952),(723,215507366297616),(724,128452426897000134244384806),(726,15369347100),(727,137451705688221),(729,15368290332),(731,3252503),(732,387334858734755856),(733,9335115476717939490980),(736,3449113),(738,120960776315090),(739,63144820485331225318908636850035212318),(741,1139536614504374429),(742,3350811),(743,3416349),(745,3547421),(748,140204713058524),(753,3449129),(754,16980598910),(756,3547433),(757,563017030140936221),(759,3910916933401425756164),(760,3416365),(761,37783433323407697775009804),(762,3547437),(764,3481969),(765,3514697),(766,1153060605579976861),(767,3383611),(769,129205368479788),(770,981896881705017388),(773,4648863265240255807504),(774,3350847),(775,562166743273912865331638794849408153772036),(781,3547457),(785,216061149134924),(786,3252551),(790,3449161),(792,17114292394),(794,279806488991789448598548226052),(795,33854018603831622046941230),(796,217710416576588),(797,21475328017),(798,14160674900),(799,224307486343244),(804,1337603178216423456),(805,3449173),(806,128654404575399),(807,1445706063625732116),(809,3383639),(811,14093884498194169839678),(812,3579091735399373185044),(813,137454725931218),(820,995412628389453981),(826,3514721),(827,192967377928208),(830,3416421),(831,3449189),(835,1616854396015837232),(837,628950012780196060645507309716),(840,10478313637148706947092),(841,229254953082885),(842,130307900031163),(843,1333121018260463624),(849,176473763905544),(850,1657386792527724589),(853,309521886412716319656584380466),(854,1603343596663906349),(856,1337631218984419376),(857,1265564827779727392),(858,175930383753261),(859,1603340847884836909),(861,37783433305411993916112928),(862,140754468700333),(868,1477242806694649926),(894,8449599696438547857609),(895,12986944727088997072925),(896,123706736386205),(897,208915598770235),(898,477431043625074692),(900,15369347093),(901,3416405),(903,139103926198485),(905,386576056485749317008611684165726412865540),(906,207184276570112004),(908,3383655),(909,77380144799411771899379857),(910,3416445),(911,3121473),(912,4612235510913945813052),(914,209461126332448),(915,71335257271255916770336908),(916,14295531677),(917,15237560108916392214578),(919,120960776315028),(921,999917878962200774),(922,1333156202632495112),(923,111230621277059775625805872),(924,139104127590618),(925,14020097521897922068509),(926,999917878962200726),(927,1745060),(928,175929444237341),(929,16779067605),(930,12987079838376689066016),(933,3383679),(934,1585320401457291293),(935,3121521),(936,2892097),(937,1445708813008863264),(938,209460992016416),(939,1153060607123480733),(941,3911115109377417396240),(942,34156250045221731679477790),(943,14056991008397483425854),(944,314473646569853338256736239648),(945,117108324352148),(946,2629933),(947,405371247342608407),(948,1531271707766587412),(949,139105067049173),(950,990912329042010260),(951,1153060609606951085),(954,1585320401323032605),(955,15385147560759206051860),(956,1031443076219478164),(957,14020097521898190503981),(958,127008090284233),(959,1148557009375518910),(960,1153061709319864540),(962,1139537714687320237),(964,14093884498192760496190),(965,9372072021308731138235),(966,16980598988),(967,1139529467410686109),(968,77380661308241986201305238),(969,9445881521098324631742),(970,9408979025751650787518),(971,137451504263341),(973,959369535504433300),(974,8523395679382683590806),(975,387328261664989188),(976,8707908163813708046537),(977,1711436584052031539),(978,562996688168902685),(980,139653010940059),(982,1711437685778645052),(983,1657386792527863825),(985,1261042532427751444),(986,139104396091610),(987,8117540287063797637321),(988,77077913371531360161218726),(989,1085496718383685828),(992,8449599696438547857613),(993,4612235516962065055792),(994,114861087508179586625536036),(998,2629913),(999,128655344099495),(1001,162730942504965),(1002,153936527097876),(1003,1531332181376016404),(1006,175929444540476),(1007,1153061707440677054),(1008,34156065550755547924774942),(1009,153938137628692),(1010,38388006990260992337231932),(1012,14765719765),(1013,175926021677085),(1014,12987016787981905764384),(1015,162732620251172),(1016,279249567592218632),(1018,1085497268072390820),(1019,140202900938967),(1020,15369347220),(1021,270242368337477640),(1022,71335257271255916702998668),(1026,120957017759884),(1028,108203546837467422882717769),(1029,14020088513050473963580),(1031,37783101313557162728325165),(1032,37783433377477283730128944),(1033,13208400238163494748195),(1034,309521886043754412736338427924),(1035,1531274456545517588),(1036,1531291499445788692),(1037,1711436585058664493),(1038,1139548160047939757),(1039,139104999932013),(1040,270242368068960264),(1041,96724986717234902706978824),(1042,153938138046484),(1043,94905288805022433112514586),(1044,8265132254051312369812),(1047,990894733097410708),(1048,9445881521099398504670),(1049,175925887459375),(1050,1071984270167023814),(1051,13577312604388260913200),(1052,15385147558010427047996),(1053,17114325136),(1054,12618577332155284381778),(1055,1531274456680013844),(1056,633902378027427675967910707373),(1057,3209940653101562331140),(1058,121510733267131),(1059,1711437685778513980),(1063,1148550411903049915),(1064,129205368479917),(1065,37783433282889047305846804),(1066,9408965508355698909374),(1067,77380661380305079072645321),(1068,140203706269883),(1072,162730271342597),(1076,3763460089245669244944),(1077,14093884496544566927422),(1078,16779067607),(1079,140754468700286),(1081,1657456062096048176),(1082,1837526928593756245),(1083,175925887459359),(1084,1531277205324840989),(1086,35666780058375667755171860),(1087,1932097572764876832),(1088,508960089911664702),(1089,1080995318115123374),(1090,1603340847750594605),(1091,1720444883154165819),(1092,216057994698756),(1095,33853834064321745101848592),(1098,7140240110045289796707033200984080),(1100,175930383753245),(1101,141304223744096),(1102,1212453),(1103,32039855025575892959289360),(1105,1783601382822477853),(1107,572010484828954653),(1108,12987016787981905403921),(1109,18790645777),(1111,195720318328867),(1112,871587168318328558143272615968),(1114,77380144799411771899715744),(1115,77380144799411771899748512),(1116,1333090231129350152),(1118,175928370511932),(1119,1343645),(1121,12752044187),(1125,1788091783008288772),(1126,124826092412243085021896739),(1127,10921733603988544421896),(1134,175930383761455),(1135,175928370495536),(1136,175928370495533),(1137,1711436585059000380),(1138,1153061708514549982),(1140,1711436583582261277),(1141,162735170379812),(1142,983015062842888521827097870340),(1144,132506655170733),(1148,16779067611),(1149,563012082607071291),(1150,563012082338537531),(1153,911158025053404639615177326622),(1156,153937332740125),(1157,1144037465084444820),(1158,309521886043794948981476892732),(1159,1153060609606951147),(1161,487338852971504678199288353649029175386120),(1162,37783433377478385120804912),(1163,1441214009675579409),(1164,4612172457768705720352),(1165,120409275457693),(1166,1080995317913796775),(1167,3023169),(1168,1441205211233746975),(1169,8412688192243150422164),(1173,137454121836757),(1174,572019281593180180),(1175,196267724898340),(1178,1657386792662081609),(1179,108203214782563297027350601),(1180,1139531116745236628),(1181,139103993389266),(1183,990910679707459780),(1186,12987016787982039982112),(1187,175930249560109),(1188,153938137628689),(1189,162738794799177),(1190,279256164393467912),(1194,1711436585461702716),(1195,12618104422856248672287),(1197,32040113316027771239383056),(1198,175928370495505),(1199,119697676230361338300080188),(1200,125908376985757),(1201,1711436584387829820),(1207,12987070831177568526368),(1209,210562986786876),(1210,9408965510005369086167),(1212,1139548160853123229),(1213,1139543212379906244),(1214,3763342978062366261264),(1215,139100973129882),(1218,4612235504316674703389),(1221,1720444884832018479),(1224,120960574849175),(1225,77380587633869428493172910),(1228,14899929286),(1231,1153060609606901933),(1232,8449581680390569533588),(1234,8486502191235264479382),(1235,1153060607928541310),(1237,141295700803680),(1239,140754468946125),(1241,138554573095021),(1242,15385071001764564074516),(1243,1333091880531140631),(1246,120960574849172),(1249,140754468831419),(1251,124825317342716425280978979),(1252,743126927086452744),(1253,175930249977885),(1255,990894730681122860),(1256,218258829721623),(1257,121504357056540),(1261,9335052420825262547101),(1262,1031445275377049801),(1263,1144037465151692948),(1266,1148550412170936464),(1267,140202900865211),(1268,77380661380311127124738249),(1269,1139539363686490316),(1270,139103926231261),(1271,1153060609606893781),(1272,8892384611750058344649),(1274,1053968221517553861),(1277,140200283259030),(1279,15436791927),(1280,139103926198429),(1281,1139541012484030637),(1282,9445881512302231519422),(1283,631424986680928959785380331678),(1284,194067829227552),(1285,71027970998599562123657232),(1286,9224403481030506987717),(1288,132507057733676),(1289,140200484757661),(1290,1148548761561784510),(1291,1585388571379613728),(1292,968376734759174292),(1293,4686036010103099531324),(1297,1126026363432034454),(1298,572025878663061533),(1299,76473450461726245536760008),(1301,9372085537604164616365),(1303,1026939476592099476),(1306,9372085537604500193500),(1311,855786744074911892),(1312,1603336999258464261),(1314,9335183030712350187668),(1315,76776124629477724362809492),(1316,175926021431313),(1324,572025878662856733),(1325,1441220606745362461),(1326,1878056576527925284),(1327,1139543212782469324),(1328,1441205211233624093),(1329,13577312600539970215981),(1334,1139548159443837101),(1335,1139548158436941981),(1339,9335110950025614958756)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2462620,get4 s2462620 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2462620 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bd410188f10db9 0x1bc400c850d1436 0x1bac04086f70186 0x5c2061c0010df2) (w 0x164409181470232 0xd7c23f80b30c7e 0x18c3d688471036 0x17042f18147811e)) (q (w 0x184c30a85f10e3a 0x5437c80f5046e 0x27d20c9c1b50dd2 0x28fc4c885af0a66) (w 0x9d61c480711236 0x70a147c06f0ff1 0xc9c170893f04a2 0x946299865a8387))) (q (q (w 0x70e17081c30586 0xf5c13a81930dad 0x82c14786dd0df2 0x178c46741938002) (w 0x40c46f86150b82 0x6d40c982030de2 0x5437c828f0dba 0x30c000820b0dd2)) (q (w 0x1c0416a83da8187 0x1b410f821d006a 0x195c423839b06a6 0x1844309874b0e3a) (w 0x16cc10181b5128e 0xddc36b80810dee 0x15442068331007a 0x30c37586e90002)))) (q (q (q (w 0x18450c406d8df2 0x5441087d500e6 0x65c39a87f48327 0xeac4c5855d0dea) (w 0x198c0c980ef0086 0x118c14e835b0c46 0x178c3d688471036 0x18543a5871d0b82)) (q (w 0x251c39086110c26 0x14542d98203036a 0x1b5c04086f7002a 0x1bac036830b06ee) (w 0x30c00086f90dd2 0x11fc236863e80db 0x18fc22881768327 0x64c2a183730166))) (q (q (w 0x3d4031808f0b22 0x75c3cd40b3836a 0x1b5c0388275032f 0x1bc41d381130166) (w 0x178c3c486570ab2 0x1d2c2f8871d0b82 0x251c30886130c2a 0x437c8515036a)) (q (w 0x1bb42a8840d002a 0x1a8c11942758dd2 0x16cc3fc80f500c2 0x5400082750dba) (w 0x540a342758dd2 0x1c742f881b50dd2 0x18542f185c10c26 0x51e07a86f9128e))))) (q (q (q (q (w 0x51c03080c50dad 0x251c30a85c1104a 0xd5413a81c30de2 0x31637480010df2) (w 0x1fe42e080611049 0x31445e86dd0c2a 0xd5413a81c30de2 0x1b400086f90dd2)) (q (w 0x2942c8406d8186 0x138c41a86f48187 0x10c1ee83db1316 0x44c31180c301d2) (w 0x129414e819306a6 0x211c40d839b074e 0x178c32b85590f5a 0x18543a5871d0b82))) (q (q (w 0x6d435a86110c26 0x1bdc37480150002 0x7ec39086f10102 0x145403686e30422) (w 0x98c19882f30df2 0x42a886ed081a 0x1ba437585870dae 0x209a062c06d0dc6)) (q (w 0x544a680c30ece 0x13ec0f340c383f6 0x3bc02183ab02aa 0x18fc31186630186) (w 0x211c40d829d06b6 0x1d2c38e85c10f5a 0x184430986150bfe 0x7ec39085870d6a)))) (q (q (q (w 0xc2c17985150422 0x1bac2c386d7018a 0x1b437180010dd2 0xa741ba40c38df2) (w 0x2cc3d688471036 0x195c2ac83a70226 0x1c742e085e3110e 0x184c30a874b0be2)) (q (w 0x14540da86b50c22 0x1642059c1fb0422 0x18fc0f581e9023a 0x211c14e844b015e) (w 0x23c1d385150f5a 0x170432b855900c6 0x18542ff874b0e3a 0x3d43f586110c26))) (q (q (w 0x7ec10880150a2a 0x3164b086d6815f 0x103405986dd015e 0x5400085510dda) (w 0x1be403686e30dd2 0x51a057c0c305da 0x1b437181fb0422 0x16dc11f40b38df2)) (q (w 0x40c4af8357129a 0xd4c18183270de2 0x206c3d68847053a 0x7ec10880150a2a) (w 0x1d2c2ff82e10616 0x1c4309871d0c22 0x1ba405986b50dae 0x2bc37c806d0dc6)))))) (q (q (q (q (q (w 0xd4c08d40b38186 0x1be452c88470de2 0x1fac309871d05c2 0x31437c81fb0422) (w 0x30c05780b30dba 0x6000806d0dc6 0x1b60da86490d2d 0x6aa057c973110d)) (q (w 0x2ce28385270a52 0x1bda036c1f700d9 0x20401e80c385ae 0x1a1a062c0010dd6) (w 0x94a077c8090956 0x142408ec307054e 0x3bc37a843300de 0x1bdc2238463037e))) (q (q (w 0x1bb416b854d0f16 0xe1c37986e904c6 0x14ac2a8840d018a 0x10e40a640ef8002) (w 0x18543a585e30ab2 0x45c11a41478c22 0x6fc2c586f5028e 0x98c37686f7088e)) (q (w 0x31437986e9002a 0x14841088551081a 0x416b80ef0dc6 0x7542f4894a81df) (w 0x24b44a280610cf2 0x21fa08bc1030dd2 0x52c2a685e706a6 0x75449c81210f6a)))) (q (q (q (w 0x16c0ed806f0262 0x1bdc00a820b12fe 0x1bb437483a1022e 0x51e000852b0206) (w 0x6ae0da81290fe1 0x139c428821f0389 0x13f40d084a50562 0x5437a844504b2)) (q (w 0x1c3c1e383a10dd2 0x6ac36e89cf092a 0x1bcc00a8537028e 0xe8408b86f70666) (w 0x1ba42a8840d018a 0x1bc400081030dda 0x1c4345411781de 0x1b436b89d30dba))) (q (q (w 0x45c3718211114e 0x5437986ed0a6e 0x103406282ed0dd2 0x40c19980010aa2) (w 0x1532036c0ef0de2 0x1bac1c382790346 0x1b416b86f70102 0x8da062c0010a56)) (q (w 0x214436e8201036a 0xf2433c861b0416 0x29da077c1030742 0x29840d686dd025a) (w 0x19e430d80ef046a 0xd4c38789d30792 0x40c1d086eb146a 0x14ac06286f10032))))) (q (q (q (q (w 0x154420680010a6e 0x12e2062c06d0dda 0x45e290886b042e 0x45c37b8a4504d9) (w 0x1841c380030bb6 0x18c089808f0dd6 0x1ba400a81b51212 0x178c2e0800100da)) (q (w 0x8cc308874b0c2a 0x8442a8840d01ea 0x1b8c0fb80c50dc6 0x252c0ea4003818a) (w 0x178c00186d700e2 0x7dc0dd82310c2a 0x31437182110dd2 0xb5c37b80810dd6))) (q (q (w 0xbfc05940038002 0x4b440e81d50b76 0xe1c00186dd0936 0xb5c37b80810dd6) (w 0x291a001c00100da 0x2ce36b89d300e2 0x1bc400c88a70dd6 0x1bb400085370006)) (q (w 0x1b8c0368551081a 0x8440574003818a 0x18f41c3811a8033 0xb5c37b80810dd6) (w 0x1b600080030616 0x5542da888903cd 0x7f2057c5b900ee 0x148404983a509f6)))) (q (q (q (w 0x11c05788208127 0x40c00a81b500c6 0x18542e086190a42 0x18442ff874b0126) (w 0x1844ef409394c2 0x8f4230859b0faa 0x72062c6f10206 0x2dc04b852b077e)) (q (w 0x25ec5138285054a 0x143437a80c50de6 0xf437b84f109e6 0x154437583350102) (w 0x400186e90a6e 0x32c2be40b780da 0x274c4bf85fd0f52 0x80410586e30dae))) (q (q (w 0x14dc11681ab03ee 0xf1c132890a818b 0x270c0fa857d00ae 0x28ac387848b02ca) (w 0x13d402c40578a56 0x6f404885b903d2 0x52c3f8805f0316 0x1f5403081d50242)) (q (w 0x17fc3a585c10bc6 0x2534308861500e6 0xb8418581f91132 0x15c37185210422) (w 0x5417680c50dba 0x2dc37881030dd2 0x1544000800300da 0x43c0d687fc80b3))))))) (q (q (q (q (q (q (w 0x48406487f1013a 0x75429385450552 0x1c40b48a2b1052 0x84402c86d713a6) (w 0x31436e80570dc6 0x429b85510de6 0x5403686f10206 0x2dc17082ed0dd2)) (q (w 0x94438740578006 0x166170852b146a 0x27617685370165 0x170436e87090fa9) (w 0x1fac0fc86150126 0x1643718211013a 0x42a880b700ae 0x40c001830b0dd2))) (q (q (w 0x285a000c06d0de2 0x6437140038736 0x16628485c480af 0x61a036c63b0eb5) (w 0x4fc0a181db00e6 0x14341f284230262 0x2ce124828a8127 0x2de46f876502e5)) (q (w 0xc6403980831045 0x17a431d823710d2 0x1ae436286530c36 0x6d41b0877b0252) (w 0x1b8c1eb898507a6 0x82c10882150426 0xb6c28a800104d2 0x20e2a8840d0dda)))) (q (q (q (w 0x1b5c36e817507a5 0x14542c185c6818b 0x238c1d3860e8197 0x1a4c23086570b06) (w 0x184c30d874b0e3a 0xf9416d85150c22 0x1aac0e78584822f 0x12c43af411b90a6)) (q (w 0xd6c1b6863f11c6 0x21dc2c985a70236 0xf9408b863b11ba 0xb6c28a800104d2) (w 0x45e2a8840d0dda 0x73c2c482430ed1 0x192c18c813b00fe 0x1ae435f86530e96))) (q (q (w 0x160c47185c680ff 0x21a4335869b00fe 0x8cc43b85930b1e 0x4134863b11ba) (w 0x103437680810a2a 0xfec475407f8aa2 0x238c1d380f90c6e 0x195c2ac85830f5a)) (q (w 0x18543a5871d0bc6 0x45c03f86110c26 0xddc37680810a2a 0x1b8c0fd8551081a) (w 0xf0c1bb818f018a 0x108a03fc6f90106 0x36c12d80870286 0x8dc45180bb0c4a))))) (q (q (q (q (w 0x186c2cd85d30c76 0xdc435c86c50e32 0xf4c07a827f00ca 0x1454000826906c2) (w 0x1bd41f2850d07ae 0x84410986e30efa 0xc2c37586f30416 0x7aa041c0010656)) (q (w 0x4d41d58161067a 0x108421186570962 0x14542ff87190e96 0x96c33581fb0a1a) (w 0x413485930c4e 0x1ae447180ca81f3 0x2374118887701f2 0x32e0fd83e50c76))) (q (q (w 0x18942c4825b1025 0x211c471835b0c72 0x19f438e8a410b06 0x32c30886130e32) (w 0x63c06286e303f6 0xf0c28a800104d2 0x1bd4286837707ca 0xc2c37586f30efa)) (q (w 0x1fc04180010656 0x1fe37586f30df2 0x154c37185eb01b9 0x103437885150422) (w 0x1032041c03d0aa2 0x286a065c55104be 0x20c06586e303f6 0x1be403f86f1007a)))) (q (q (q (w 0x14cc4f8407f8dd6 0x20e48d85af0a0a 0x6b40da817f0db9 0x9fc362861b046e) (w 0x110c04186d701ea 0x1b8c065c2d306aa 0x42a8820b0422 0x37604086f70a2a)) (q (w 0x211c1a9806b105d 0x1c044a386130e3a 0x154406580c5043a 0x404086f70a2a) (w 0x3741bb86d706aa 0x6740bd86f4818b 0x1bdc221857b1156 0x186c0da80010102))) (q (q (w 0x206c30a85c10e16 0x184c38e884706da 0x103432b86ed06aa 0x251c308874b0aa2) (w 0x26441385908197 0x195c1d480cb00ce 0xddc2a886ed081a 0x1734308874b0bfe)) (q (w 0x211c1ad87ad0326 0xd544a386130e3a 0xe6c28686568133 0xcac3be80970dea) (w 0x251c308874b0132 0x31437180dd0002 0x3741bb86d705e6 0x26637c807f0dd6)))))) (q (q (q (q (q (w 0x2643788a1b0079 0x1be4375807f06aa 0x1c41c480c880ff 0x5c07480f50dae) (w 0x80c0da85f3046e 0x1b1430d807f0a2a 0x26637c82030ef6 0x1b8c42882c30fd1)) (q (w 0x4196820b0422 0x211c1a987e8818b 0x8cc065c6130e3a 0x419681d1058e) (w 0x26436e80c50df2 0x32c44c409980fe 0x1b8c0fd8001065a 0x26637c807f0132))) (q (q (w 0x264062c3210dad 0x1bcc03f8001065a 0x32e17286fc8133 0x37623b854306a6) (w 0x1fc196806f0ef1 0xbe204cc0990002 0x26437886f90a2a 0xd4c01986e281f3)) (q (w 0x40c28a86bb0032 0x1be451286d70742 0x1b8a019c0990de2 0x1b7401981fb0336) (w 0x289436b807101f2 0x1be400083290dda 0xce03f80990de2 0x24c3f481390de9)))) (q (q (q (w 0x228c46f862504b6 0xc4c38c861b0dee 0x1ae436286ed0c7a 0x1b5c1b5873b144a) (w 0x82c10886e3005e 0x40c176800104d2 0x1fc37c80990de2 0x24e07c86dd0066)) (q (w 0x1c43a587890919 0x296445e86d70c22 0x1bc403f85510126 0xce01986f90132) (w 0x1b5c0178209032d 0xcc0fd82050dc6 0x1fc37c80f90dba 0x289437c402f8de6))) (q (q (w 0x1fc00083290dda 0xc1a019c0990de2 0x1b5c03882e50cd2 0x82c10886e30066) (w 0x1fc000802f049a 0x1bb420683a10fca 0x1bc400085510652 0xbc37c83550132)) (q (w 0x1bc12e403380fe 0x1b5c1b5854308c6 0x37437b84430106 0x6d446f86130e3a) (w 0x844371828f0dba 0xd5404c86f10416 0xbc019824d0df2 0xc12041c00100fe))))) (q (q (q (q (w 0x1d2c3c4863d00de 0xcc04188bd0c22 0xd5404c86f105da 0x4017824d0df2) (w 0x19432c402f80fe 0xcc1cd89988067 0x98408082d70de2 0xcbc279850d0dea)) (q (w 0x42a882d7007a 0x1bac04086f7005e 0x10343be86f48067 0x30a03fc5510a1a) (w 0x20601786eb0102 0x4040807f0079 0x2662019c0330dd6 0x1edc3c6403d84c2))) (q (q (w 0xcb41c3807f8a0e 0xe1c02c87428103 0xbc0198081065a 0xb8c2e240598002) (w 0x46400f85808103 0x5e420281490fa6 0x17c433e85e3016e 0x168430986150252)) (q (w 0x4134820108e6 0x1bdc0df803305da 0x1e344cf401f8de2 0x1b7435e83910e1e) (w 0xcc2a8857d003e 0x11442ab401f805e 0x188c231851d02e6 0xb141a986430502)))) (q (q (q (w 0xf2c1ac82910792 0x173c2f886750036 0x184430986190e96 0x1b8c0da8129046e) (w 0x1bb420683a1114e 0x413485510652 0x132c07a802f0066 0x2043da401b8402)) (q (w 0x20403f854c8103 0x1bb403789de8103 0x2041a987450107 0x6d411b86190cea) (w 0x42a882010036 0x1bc407a802f0066 0xa6444f401b803e 0x23ac1ff8401062e))) (q (q (w 0x13e428f855d1492 0x186c2f4867d07ca 0x1d8409086530e96 0x19b433c866f0dea) (w 0x11241e380ef03aa 0xd4c38782fd0e8a 0xe8445386e3139e 0x154419486ed081a)) (q (w 0x3d401985370002 0x20601786dd0996 0x19ba03fc07f1455 0x8e4090874514ba) (w 0x25c18281d50dda 0x1bd41f2806f05ca 0x1bc42a883c701ce 0x6404140938dba)))))))) (q (q (q (q (q (q (q (w 0x1c3c04986e303f2 0x1b74040807f06a6 0x42a8801f0036 0x1bc407a802f0066) (w 0x31400dc6f300b2 0x7e0008033065a 0x24e413583290781 0xa042be87b505c6)) (q (w 0x1c42958757013e 0x1bb4194878e80b3 0x16437181f70032 0xbb44e980010aa2) (w 0x1bc401785370066 0x6600d86d7003e 0x1e3412480290595 0x5a4515857d0a8a))) (q (q (w 0x274c00f80190dba 0x42a8801b0dae 0xbc01982ed0a6e 0xe1c19680ca8033) (w 0x1bb429580568037 0x1bc42a889dd146a 0xbc01980190036 0x18f432d401f8002)) (q (w 0xe4438787450f1a 0x186433a801f06a6 0x27410081b5046e 0x1bc408182ed0aa2) (w 0xbc01980190036 0x1c3c2dd401b8002 0x1b7424d812d0912 0x400c824d0036)))) (q (q (q (w 0x9b2000c033005e 0x5b200cc52906f6 0x1fe4379401b8a32 0x86c4658608803f) (w 0x6f4008806703ba 0x431d86150bc6 0xa600081dd0c16 0x1c12017c3d30de1)) (q (w 0xce00d87a3023e 0x5440a281430532 0x145c41c81f1011a 0x19b435d851309ee) (w 0xd8c2a186790b36 0x8dc4b7866f0e3a 0xbc4b786790c36 0x19c01480d501b2))) (q (q (w 0x1f3431d40298416 0xa5c3ad40579156 0x15c305405981f6 0x1fe000802903ba) (w 0x1d6c1b684790a85 0x25ba040c01b11c6 0xbc041c7770cde 0x82c014807f01b2)) (q (w 0x145c44e80328053 0x14fc2a1829309ee 0xbc1b183cd014a 0x170433a82090e3a) (w 0x184430986150c32 0x6540c68191046e 0x34a014c20b0052 0x2fc01f8005053e))))) (q (q (q (q (w 0x19442cd85d3011e 0x19413f85431032 0xa6c069402f86e2 0x2fc17d803f000a) (w 0x166c2e9864b011e 0x19401786c50d7e 0x206413f402f86e2 0x8dc309870b0e3a)) (q (w 0xdc4032802f0067 0x24428981f2805f 0x173c38e80bb04fe 0xbc014407f86e2) (w 0x25e032807e8127 0x184c049818d046d 0xa61058029012e 0x844764093836a))) (q (q (w 0x1bb204bc5a3014a 0x2764d580998f26 0x25e31f80970c71 0x1834016802b0435) (w 0x7c40a8863f012e 0x2462015c1dd0416 0x1bea016c36d08fe 0x401580978a62)) (q (w 0x6c30a85c10be2 0x8dc309871d1036 0xa60148093005a 0xae37888550dd9) (w 0xdc403280930065 0x2401040298052 0xbd2004c17702e6 0x102016c36d0536)))) (q (q (q (w 0x3d4000820b012e 0x166436b40298052 0x404b8029040a 0xe3401388048053) (w 0x12ec38080350516 0x21cc01540338982 0x161402c40418616 0x16628d815902ae)) (q (w 0x1640bb802d0011 0x17d407f80430b3e 0x14f435f864b0d8a 0x2452016c51b03f6) (w 0x27425284770376 0x1b741e1830b0056 0x123c12582ae8057 0xf8419883610de6))) (q (q (w 0xd4166838d004e 0xed437a87010516 0x1f7c25e84c10976 0x26ac37b856d0ad6) (w 0xb43aa40278786 0x9c23b81bb0a7a 0x1b7401586ed05b6 0x146c0fd800105da)) (q (w 0x1d3c0204027815a 0x16b44d9402b8a7a 0x2742bb81bf0056 0x14dc000830b0f26) (w 0xca015c3c3015a 0x15b42b587df076a 0xce1e189ab0dee 0x18402b80fb0eb5)))))) (q (q (q (q (q (w 0x26cc23a84670ff2 0x14e2021c4cb0a6e 0x2044042808b00ce 0x186c11b86bf0c96) (w 0x15e0df853d0d8a 0xac37680330086 0x7ec00083c3004e 0xd2013c6e30a36)) (q (w 0x4f401281db00f2 0x12ec47086dd0e4e 0x137427084bd0982 0x15b42b8861b0afe) (w 0x1aec29f839b0d8a 0x9c378810306c6 0x1b8c28d81fb0a6e 0xf0c3a0809c804f))) (q (q (w 0xeb401d86768057 0xac3788083079a 0x2fc05d883f012a 0x186c2e9864b0cea) (w 0xdc436286bf0d86 0x1b5c07a806511d2 0x1b8c0fd8001004e 0x1b8c107820d0416)) (q (w 0x437d40278052 0x2792013c0270057 0x15dc2b6856b076a 0x141c3c889a48077) (w 0xe3438d40598766 0x3c01140678e02 0x8dc04380bf036a 0x1b1430d859b0ba6)))) (q (q (q (w 0x3d403288e906e2 0x16942ce80670dae 0x1640398403006e 0xa342b784bd0982) (w 0x14bc14586f71356 0xf0c00081fb0a5a 0x255403640798766 0x178c38e86150036)) (q (w 0xfe4374406d8bc2 0x76c18f81310656 0x1b72041c3b30a0e 0x20a021c4770086) (w 0x6fc036808380f6 0x82c1458079051a 0x7ec013852d0a5e 0xa4371820f041a))) (q (q (w 0x1b7424b818080db 0x157a03cc1ad036a 0x3a41ef839b136e 0x194c30d85e9046e) (w 0xb3437686b90d8a 0x64c01b8592810b 0x7140cf86dd006a 0xb341da856309d2)) (q (w 0x118c297852d0516 0xf7c2608700810f 0x27fc042408b8ade 0x118c01686dc810b) (w 0x21427589e9038a 0x8dc07483e10662 0x7ec17686c50c36 0x1e9436b838d059a))))) (q (q (q (q (w 0x14b414586ed05b6 0x21c29e402d8a5e 0x1f3c03c802d0036 0xa2c0fd85130262) (w 0x1e9436b852f0a5a 0xed437682db0dc6 0x1e624b86dc805b 0x2160d681b509d2)) (q (w 0xc544ff82570f71 0xab2043c2db0abe 0x1bcc06086dd025a 0x2042c980e90326) (w 0x18ec11b801b0a7a 0x197432a861b0e3a 0x16c02a8085010e 0x158c01681db00e6))) (q (q (w 0x1b5c1c6808b0736 0x26ac16d82cd0f4a 0x141414586ed0dee 0x7ec296852f0a26) (w 0x6e1e180010dc6 0x144c376804300ad 0x1b400d83c303f6 0x9c371820d041e)) (q (w 0x7a00dc20b0052 0x1904162820905e2 0xf342d286dd005e 0x186c33a863b11c2) (w 0xd8c29f86c50d86 0xa2c378828d0206 0x9c296852f0a26 0x1b8c107820d03f6)))) (q (q (q (w 0x1bc2013c01b0052 0x1b8c00d802711fa 0xe34045401b8052 0x15dc1d98027859a) (w 0xb60e284e88053 0xbe2bb83b50ac6 0x6e000801b0df5 0x10e145828d0eb5)) (q (w 0xa2a02ac0cf0f65 0x1bdc37686d70052 0x1b92014c52d0a5e 0xa2a02bc5250a62) (w 0x211452f406d8976 0x15cc2ec89af0a92 0x15c37786df0103 0x22e00d86f8810f))) (q (q (w 0x6c02b820b0102 0x12ec4d7828a8103 0x15cc2b6856b076e 0x20402b86e50127) (w 0x20600d820b010e 0x1bda043c3650175 0x116c4f540818102 0x26bc2a4854b03e2)) (q (w 0x1be204ec6ef0aea 0x82c04e87930aea 0x284a02bc01b00ae 0x19404340b78416) (w 0x184c2e780b70dae 0x25fc04881bf11be 0x22c37880c18416 0x30c08186f08187))))))) (q (q (q (q (q (q (w 0x15e371808100ae 0x1522040c3b713b5 0x1bda061c3b70f6a 0x24e00085e50126) (w 0xe6c1e483530a95 0x4a40a440c58ada 0xa2c1f9886c8197 0x72c3ad40cf84de)) (q (w 0x75414580610892 0x1b74090801114de 0x1bcc0658149029a 0x2472067c2b7019e) (w 0xedc50a82e70f3a 0x76c09880cf0512 0x1ec3ca86f10996 0x19d42f186130e16))) (q (q (w 0x10dc37481030c32 0x1bc40df88df0c2a 0x33e00085e50f2a 0xa0c05d80f301b5) (w 0x33c36b806506ca 0x184c30a85cf0b82 0x6fc37888df0206 0x42f287950126)) (q (w 0x15ac1a2806c8127 0x1b62b989790bb2 0x82c107820d0125 0x269a02bc08b00ae) (w 0x15c37640938aea 0x3d4032887c80af 0x15cc3bf81a6819f 0x33a069c1db0dee)))) (q (q (q (w 0x15b44ff86d70736 0xc2c2b9877f00da 0x1bdc00085e505b6 0x179410580d300e6) (w 0x1154500406d8002 0xa2a067c54b0a92 0x34e4d7854908aa 0x17942b580dd8fbe)) (q (w 0x1d4406240e78002 0x33c36b80f511be 0x31600085e50ad6 0x15ac06280dd0de1) (w 0x82c00085e5037e 0xd4c00e40c580da 0xef41e480df013e 0x40c06040dd8736))) (q (q (w 0x1b7413d86f28183 0x1314537826f0856 0x3a60d484cb0516 0x6a407484c30279) (w 0x19d437880dd0ae2 0x82406340dd8c32 0xd2c1dc810f0092 0x57c22940e9815a)) (q (w 0x1f84421852307de 0x15c425284d50582 0x153400e846301d2 0x6fc06e83370706) (w 0x186c18586f10206 0x1cc0ed86170bf2 0x21e436b401d8dc6 0x304371820d003a))))) (q (q (q (q (w 0xb6c00d80d5014a 0x18542e086130e16 0x1bc408181bf11be 0x42f280c50aea) (w 0x76176820b00da 0xd4c5008a0b0791 0x1b74457801e81ab 0x3542a6846302f2)) (q (w 0x83c02285a70b0a 0x4844a486e3041a 0x1b5c03081d50182 0x7414180891042) (w 0x19f42e08675056e 0x184c30a86190be2 0x15d4378810311be 0x179403681bf018a))) (q (q (w 0x29bc145401d8002 0x246c22f81a502ce 0xd14069404583e2 0x76a036c56b0a96) (w 0x740454089834e 0x7e436f401d80ae 0x1e544d3809d0da6 0xf3202bc5e50aea)) (q (w 0x27616087af016a 0x1b8a022c045140d 0x19d400140b5816e 0x115c2f385710a9a) (w 0x4c4145814908ba 0x142c02f81db0146 0x75409082e900f6 0x1bc436e8a6f00d6)))) (q (q (q (w 0x179410580038dda 0x8a405a81f70002 0x7404580570456 0x2d6000820b0036) (w 0x30607982c10d65 0xe6c2b8803d0989 0x6cc379403d8e9a 0x1cc511878500aa)) (q (w 0x1c2c2fc828305f6 0x19bc339859b0bd2 0x1ba4060803d0cf2 0x1b7407b88510f2e) (w 0x80403283650dc6 0x1bb436b86f703f2 0x6c02b822b0de2 0x42f2806d0ae6))) (q (q (w 0x2d400e808b0416 0x15241c187b48037 0xf3201ec5730222 0x15e1a980d50582) (w 0x49409889c70cf5 0x1cc42181db115e 0x5f405180c680db 0x1b43f140b583aa)) (q (w 0x1ac05a406d814a 0x3062a6848b0516 0x179453782b700ae 0x256c19f40c58002) (w 0x7c092824108e2 0xbdc17a80610b0a 0x356224887505b6 0x118c05a806100d9)))))) (q (q (q (q (q (w 0x28042e5854d0de6 0x169c2c980d50516 0x1c2c33e88cf0022 0x19e4337859b0bd2) (w 0x1b7453780c50cda 0x7dc0ef820d041e 0x1b8c0f181e503c2 0x1bc401e86f7016e)) (q (w 0x179400d822b0452 0x22c00e80930416 0x246c022406d8002 0x15d41fa4045813e) (w 0x27e36b86f10402 0x10bc2b8839b0cb1 0x1744fd89e71446 0x194371897f00b6))) (q (q (w 0x42f286d703f2 0x82c036809f05b6 0x6e045801b003a 0x761c5849f0f01) (w 0x2ec05f803901b5 0x3d42cd85d30506 0x17942a4403980ca 0x166c01c808e80bb)) (q (w 0x19405d403980ca 0xb64327406d81ea 0x6e00d802a8117 0xa0a05ac70b107d) (w 0x1ddc37840b78b82 0xe3445b40bb8df2 0x3162b484bb0516 0x26ca06ac5310ad9)))) (q (q (q (w 0xf7206dc4770b66 0x35206ec8b50662 0x178c04140d58442 0xa40df82310c2a) (w 0x312014c6ed0f26 0x19c1be828b0a5a 0x612033c7010e36 0x4b41ef802500a2)) (q (w 0x11dc4d983530dba 0x1c7429e853f08c6 0x1bdc0df82310c26 0x20ec28d870100ce) (w 0x35401486e3044a 0x9637683b30dae 0x14c411080db0081 0x11dc17989b28053))) (q (q (w 0xa4371851b0a7a 0x184c30b871d0bf2 0x26ac2bb81bf0462 0x6c00083c3004a) (w 0x16ba012c6ed0dae 0x146c37180298442 0x6c37887210a26 0x14629880288083)) (q (w 0x10f437481ef0de9 0x1b7423d86f30306 0x14f4231802f09ca 0x184430986530e3a) (w 0xe6c2b180850462 0x14b41458027059a 0x146c26580330a0a 0x7a013c7df0dc6))))) (q (q (q (q (w 0x202c23b86dd00d6 0x8c4309871d0a7a 0x1b5c00d86f7037e 0x21442086dc803f) (w 0xbe1188947035a 0x118c1a9804b09d1 0x184c38e853d0a7e 0xb541d88567005e)) (q (w 0x89441d870100ce 0x15dc371851b004e 0x144371851b003e 0x6c0008041004a) (w 0x14f200fc6f90dae 0x14b401d40258e4a 0x215a013c28b1076 0x20f4044402f8aee))) (q (q (w 0xce11085310ada 0x7c2ba89a70dad 0x1d4c2d0403b8002 0x1bc437b86dd0206) (w 0x121424585690736 0xd4c1c1828b01a6 0x17942a58549135e 0x48c38240418002)) (q (w 0x1344253863502f2 0xfc447c404b89b2 0x1ce419b804b0dea 0x1bdc378854d103e) (w 0x1843eb404b8ae6 0x5c2028c1d50912 0xe7431a870502a6 0x48417486ed00ae)))) (q (q (q (w 0x11241f9850b00a2 0xd4c50083cd0792 0x1bc415b80a50096 0x12e17985730dee) (w 0x22bc47583490041 0x1ab406582b902f2 0x302028c12908e6 0xcec0f5406194de)) (q (w 0x4dc09a85ef0e0a 0x24ec02f86f50122 0x19e22482e900f6 0xe74041c1330e09) (w 0x1b8c03386ed00ae 0x4840a4806b0732 0x28041e48449117e 0x29bc03083530706))) (q (q (w 0x1bcc04e80510dba 0x19d405282b70096 0x19f42e085e30bf2 0x18642ff85f10e16) (w 0x184430986150c2e 0x1bdc08181bf0466 0x6c02085730de2 0x7c01d80010bca)) (q (w 0xd0c119401f8dae 0x10604d831e8077 0x1bca025c49305d5 0x146231848f121a) (w 0xecc01782651331 0x6d436e406792ea 0x26e0d687270113 0xbdc16e89d102b9))))))))) (q (q (q (q (q (q (q (q (w 0x3ac141870b013b 0x17fc2e785c103ce 0x6c30886130c2a 0x30628d837100ca) (w 0x316192827704c9 0x13b417480d380f6 0xaac060822f035a 0x7c07a801b00ce)) (q (w 0xdc4ba83b30616 0x88437183bb05aa 0x35614686f90f26 0x2fc0d780050e25) (w 0x174c01c822f011e 0xbdc328861b0b36 0xa3406a8501039e 0xdc403280f50036))) (q (q (w 0xdc185801f0df2 0x1e4c11086e30776 0x1cc05b85d081ab 0x13b400b80c5017e) (w 0x19407a81ad0136 0xa7c2a0409b86e2 0x3042e7871d017e 0xdc403280f50c26)) (q (w 0x34c27640b78a36 0x6240f340c1835a 0x1ae436285ff0072 0x8bc06084630a82) (w 0xdc407a801b016e 0x1b8c28d80370616 0x10419240398df2 0xe428081cd00e6)))) (q (q (q (w 0x7c06a828b05ce 0x25d41d988e50df2 0xeec16a87930442 0x62422680428073) (w 0x8bc0f380eb0a82 0x2dc2ff85cf0e3a 0xb742de85bf006e 0x73414180350a02)) (q (w 0x15bc039807d0982 0x19407a801b00b2 0xecc472830b06e2 0x14c4371852f0a26) (w 0x14401786e88083 0xdc40d6809b0546 0xb3429885130a0e 0xecc472852f0516))) (q (q (w 0x7c0208565044a 0x2dc3858816805f 0xbc021c22f0c26 0x6c020883b006e) (w 0x1be41b8806501ea 0x14c4371830b003e 0x21401b8042805f 0xbc25e856f1076)) (q (w 0xdc403280f50036 0x1b8c185801f0df2 0x14bc14582cd0a62 0xbe01c83b311ca) (w 0x191c32982db0065 0xdc403286ed107e 0xbc4ff801f0df2 0x73c38940338dee))))) (q (q (q (q (w 0x20541f5816f0e56 0xcc371851b012a 0x1b416d8647051a 0x6c30d822f007e) (w 0x2fc2cd808f000a 0x1bb441f86510ba6 0x3d437c837100ca 0x1bdc01789ff003e)) (q (w 0x88450240338dea 0xfac4664039909e 0x20540b7829f0e26 0xe4371851b012a) (w 0x191c4ff86f50066 0x8bc01f806d05b6 0x23c002801b0c36 0x19442e980bf0b36))) (q (q (w 0x1bdc01786ed107e 0x3d437c837100ca 0x118c40a4033803e 0x1b8c16a851b09d2) (w 0x12f42b582211076 0x8bc0d682db0066 0x1bb441f86510c36 0xdc403286f7005e)) (q (w 0x6c00f80f50df2 0x79c0c485a48067 0x1c4c01181cf0b3a 0x2054371816f053e) (w 0x1401985130a62 0x8bc04780bf007e 0x17fc30d859b0ba6 0x734323865100ea)))) (q (q (q (w 0xbc37682db107e 0x3d400d86f906e2 0xbe37b801f00ca 0x2394177837b00cd) (w 0x95413e40338766 0x137c02683d90662 0x3742b4883b09b6 0x641d887df0f02)) (q (w 0xcc13382ed06f6 0x8bc05a86128033 0xd4c27481ad0073 0x9c2a384bb05aa) (w 0x3d400d87b505de 0xcc376804b00ca 0x9e00f80010bca 0x9c1d888310031))) (q (q (w 0x437b802f0bca 0xecc4c985688033 0x1fda013c795044a 0x21ba017c999085a) (w 0x88404c40338002 0x146c38586e3107e 0x8cc01d86130a26 0x3d400d86f906e2)) (q (w 0x22c285403b80ca 0xfe36e81bb045e 0xec2f284cb004d 0x9e000801f0032) (w 0x10600f80e70075 0x8bc309867d0d59 0x7437986dd0376 0xec07a801b0a76)))))) (q (q (q (q (q (w 0x10e37a801f0032 0x12b432185f909a5 0x8bc3ad86230c2e 0xfc0dd835d06de) (w 0x122c22b83ed0dba 0xa2c03a86f30892 0xe6c1d8887d0e72 0x7c03280f50036)) (q (w 0xb6c00085e50786 0xfe231883b006e 0x10c01f88830ad1 0xec2f284cb0f02) (w 0x1bd4000801f0032 0x89401389ff0dda 0x6fc01c403f8082 0x9c376803f06a6))) (q (q (w 0x6403280f50036 0x8f44da4027803e 0xcac11786e90c26 0x1bcc36e83d90376) (w 0xecc29d801d059e 0xa2a00ec78108c6 0x1e5441d801d005e 0x27b41d985690986)) (q (w 0x761d985690986 0xbe00f80330075 0xd4c0df864f045d 0x7437682db005e) (w 0x179403280f50036 0x400f80190076 0x184c52d4019804e 0x19400d86f90176)))) (q (q (q (w 0x30c37b401d8de2 0x7c00c801d0bca 0x17400e40278002 0xbe000801f0032) (w 0xbc26f84db03b1 0x179437b80270ad2 0x400f8019003a 0x1b8c110897e804f)) (q (w 0x16d42cf8023015e 0x34414d800b00ee 0x206417d82830122 0x1c2c2e08087017e) (w 0x184c30a85ff0b9e 0xdc013822f0c22 0x3d400d830b0776 0x1794378836500ca))) (q (q (w 0x400f8019003a 0x1254044400b8dee 0x1bdc00f801d005e 0x2c37680390032) (w 0xd9403280f50036 0x2e00f80190de2 0xe6c2b484a50e6d 0x17e433a874d037e)) (q (w 0x2c11986170c32 0x4378801d0bca 0x7c00c80f50036 0x15cc2bb80ba8017) (w 0x1b8c110807e8033 0x1c742ba86f911d2 0x6c07a82330c26 0x6a409e402380ca))))) (q (q (q (q (w 0x79a013c1db0ae2 0x4d40e78407022a 0x14c0e4816b0e26 0x9c110883b0dc6) (w 0x178c30885ff0dea 0x1400b800d0c2a 0x8cc30985cf017e 0x9f2013c6f70562)) (q (w 0x76c2b884310856 0x20fc04e81e6805f 0x7240b58713039e 0x88441d86e300a6) (w 0xac411c8027005e 0x206400b80050dd2 0x2fc3f683cd05f6 0x1cc06b800d0736))) (q (q (w 0xda41b280b90bca 0x74141808f0e9a 0x1bdc011810d0de2 0x1c2c00c85c10cea) (w 0x185430c85ff0b9e 0x411986110c26 0x19407a80ad0036 0x2462002c00b003e)) (q (w 0x1c7c2a1400b88de 0x53409b8842802f 0x1401540198226 0x81401486d6800b) (w 0x140fd86e30a62 0x15cc3b7401d8df2 0x33c1a988b0803f 0xf8c16440238a96)))) (q (q (q (w 0x221437a813109a2 0x207c37986b70196 0x18c2013c39704de 0x2162014c28108b6) (w 0xf241cd863108be 0x9c145802906a6 0x184c33e88810dd2 0x19d430b85f90bc6)) (q (w 0x6fc11a86150c32 0x179401e86f70036 0x404986f10206 0xe62013c01d0102) (w 0x20401386dd14de 0x9e00e80010bca 0x13d427785ef03d9 0x1bd420f8137026a))) (q (q (w 0x24ec12b8091099a 0xc9402f83ff079a 0xf8c1a98a010ac2 0x18410c800303ae) (w 0x52417486f30a16 0x1ac0ea8121025a 0x9c37181f70dba 0x1c642ff830b0046)) (q (w 0x178c309867d0c22 0x19d430a85c1014a 0x6c0df82350c32 0x40c2f2803d0dee) (w 0x7400280930de2 0x88402240038002 0xe7404181488047 0x15c1e481210892))))))) (q (q (q (q (q (q (w 0x1841a988bf1402 0x8c37181f70dba 0x29415b80030dda 0x18642e085e30cea) (w 0x40c0df82350c2a 0x24c01e86f10dee 0x742f280050036 0xbc0a040038002)) (q (w 0x341cd82b10442 0x23c3a683cd0472 0x1c2c2e0867505f6 0x1cc30986150c32) (w 0x220426782350dd2 0x27c37b8365037e 0x80437186dd003e 0x1b5c07a81f900ca))) (q (q (w 0x1794002801b0006 0xe0158001003a 0x1623b80170b41 0xeba006c90f13dd) (w 0x127c501401793ea 0x760dc80ca8037 0x7e07e8201046d 0x8e23b82070a85)) (q (w 0x9e25681370849 0x11f40bc829b0809 0x4443b5800c8053 0x8e1b58022801b) (w 0x1fb2015c4770d49 0x10f437a402f9412 0xde20d82648067 0xfda01cc3f10de9)))) (q (q (q (w 0x10a437a403b8836 0xfe25e86f4807b 0x1bd2020c4410de9 0x106c2224043887e) (w 0x12e25f86f4808b 0x27fa026c4150de9 0x24ec37a40518836 0x15e20d83fc80a7)) (q (w 0x8ca02cc06f054d 0x15a202ec20f01da 0xe4285405f807e 0x19619686f080c3) (w 0x1bc2033c3870de1 0x424378406b871e 0x1ce1c486f080db 0x1bc203bc5770de1))) (q (q (w 0xb34378407d870a 0x2061d986f080ff 0x1bc2041c3b10de1 0xb4c3784085876a) (w 0x22616a86f0810f 0x1bc2045c3d50de1 0xc9c378408f879e 0x2661bc86f08127)) (q (w 0x1bc204dc1070de1 0xf64378409d87c2 0x2961ee86f0813f 0xcca057c3c30779) (w 0x80c47040b58786 0x1760fc805c816f 0x5a002c2030009 0x19c2a54017850a))))) (q (q (q (q (w 0x294027809e80cf 0x10c01c87a0809f 0x1fc03e809e8087 0x2ee04c828a8173) (w 0x2fe1a6834f0a15 0x142a060c0010bc9 0x26437e40c387c6 0x83c49040c585c6)) (q (w 0x33e0cc860a8197 0x218202fc08300bd 0xec28540d18256 0x35604384e481a7) (w 0x27603280870139 0x7a2057c341015d 0xd4206bc4ff09ee 0x3841a840bf817e))) (q (q (w 0x37620e893481b7 0x1dd2062c0650189 0xafc26c40e186d6 0x3a635887ee81cf) (w 0x3ae07881050b4d 0x2462076c0930e65 0xba077c36b01fa 0x203a017c103037e)) (q (w 0x1f414540f388ee 0x3e609686dc81ef 0x1b7207dc1c70db9 0x4445c40fd82c6) (w 0x40624386dc81ff 0x4ba082c49d0db9 0x122c36e410782d6 0x4360be86dc8213)))) (q (q (q (w 0x1b72087c16b0945 0x5ac3264113838a 0x45e14786dc822b 0x1b7200dc01b0db9) (w 0xb436e411b94da 0x1d411d8294805b 0x4960e98a2e823f 0x1cfa005c1bf0015)) (q (w 0x1fc016412b8242 0x5cc08c858080ff 0x53c0148405003a 0xc094847314c6) (w 0x184c33e85f10402 0x185c2fc86150bc6 0x20da00ec1b9003e 0x1ca436b4119923e))) (q (q (w 0x6e423b8836825b 0x4c603986d6825f 0x4ce17083291341 0x12a038c0710dad) (w 0x12e27684e9008a 0x26aa02fc52f00bd 0x1f0209bc4cb0002 0xe0436b413980fa)) (q (w 0x4f610286d68277 0x752029c2e500a5 0x32436b4107820e 0x13b4022803e8193) (w 0x1bec4d58089005a 0x2842018c6f70062 0x1bec37b89ab00be 0x20604086fa80bf)))))) (q (q (q (q (q (w 0xa2c00b85090271 0x19412684430f76 0x1dc37d40c5818a 0x4e600a824680ef) (w 0x15209fc2210df5 0x2202ac0d90162 0x3ac3ad859f02b2 0x8dc078895d1066)) (q (w 0x245c065875b08d2 0x6ec118820d003e 0x5e14380168013 0x1bea00fc3910235) (w 0x4f42a140838106 0x248a039c35300e6 0x144449b40b18a0e 0x3ae100874081b3))) (q (q (w 0x1cf2077c20501dd 0x14b437d40f18652 0x4f629786fa8237 0x1bea0a0c5730df5) (w 0xfc37d41438ace 0x51625d86fa807f 0x1bea0a3c2270df5 0x88c37d4149844a)) (q (w 0x21604286fa8297 0x1bea0a6c56f0df5 0x15b437d414f8ad6 0x54e2b486fa82a3) (w 0x1b5a050c0a10dad 0xe4c36b40a38146 0x55e1ca86d682ab 0x1b5a035c06b0dad)))) (q (q (q (w 0x26c36b406d80da 0x31e06386d68137 0x42a055c0ad0155 0x11401f40ad815a) (w 0x19404784e909da 0x23e080802c808b 0x1db2080c13f03e5 0x964138410b8132)) (q (w 0x10602080d482b3 0xb840498081063d 0x4c0db804681ab 0x11e07280da8027) (w 0x36e09e811b0515 0x54a03bc07702a5 0x20407640e58102 0x57600186ea81db))) (q (q (w 0x1cba064c2a90191 0x7c20afc0710262 0x4642d040fd81fa 0x28c06341198376) (w 0x25c0a580fc818f 0xd4089804a81fb 0x4e643b81388097 0x230a050c0a10201)) (q (w 0x3a2080c97f022a 0x19406440e98576 0x1c40af8131137a 0x45609f86028193) (w 0x179444d806b0a95 0x19e44d806680d7 0x6fc202892f0dd1 0x26cc03281210472))))) (q (q (q (q (w 0x1cbc0ea89bd0dee 0xc375813100e2 0x474025414b8de6 0x194045809b00da) (w 0x1c439780c905ca 0x52c37581370262 0x19a025c06b0006 0x1c408340678bca)) (q (w 0x12e02580030dd6 0xb601680790515 0x20c0898a110089 0x51c0164045810a) (w 0x1dc0a6813d0236 0x23c07d828a805b 0x46c0a280e480d7 0x29402780ac80db))) (q (q (w 0xa2c09e8099008e 0xb8404980b900da 0xaba023c08101aa 0x51414580b300f2) (w 0x2b4041804900d6 0x12604e808701be 0x19f438e812b0f89 0x81423789cb0c26)) (q (w 0x53402280b0809f 0xd2022c15d029e 0x51c0a481130062 0xfc020806f008a) (w 0x5744d586f700be 0x284403f828a8063 0x53409e811b010a 0x1f41844041829e)))) (q (q (q (w 0x194085828b0166 0x1bb406c86e900de 0x5415a83f8808b 0x20c07b804880bf) (w 0x54409e828a8093 0x1ba403280490172 0x1a3c2cd85e900be 0x1042528145008a)) (q (w 0x26ac37b804701ea 0x1ac041802c808b 0x5240a380350112 0x2e405d809e805b) (w 0x364374806500d7 0xb425281450286 0xd430880890e32 0x82c0a38149045e))) (q (q (w 0x11c37680f5008a 0x102022c9ab0dee 0x47c139402d805a 0x5412c8159011a) (w 0x21c024806a8083 0x17ec020404980ca 0x6f4347868d0b36 0x1ba402280d90362)) (q (w 0xb425281450092 0x11c376803107ca 0x3d40ae86f30dee 0x41a016c9ab0096) (w 0x13c102802d00de 0xb60ae804b0de6 0x574018c0670df1 0x25c0f8402d805a)))))))) (q (q (q (q (q (w 0x11604b87428083 0x342023c0970141 0xffc2c483e512fa 0x163c2f4867f115e) (w 0x6f436286bf041e 0x1f0c38180250362 0x9628d81fb0206 0x40c30d859b0271)) (q (w 0x10042ff80d68093 0x32c10782390c22 0x14fc3ad8353137a 0x12434286c512c6) (w 0xc2c03d87630122 0x1fec05a81b1037a 0x40c1348015024a 0x11e4235851b03f6))) (q (q (w 0x1263798121004a 0x18ec2c986451129 0x186c33a88771066 0x40c29f86c50d86) (w 0x169a025c51b03f6 0x186c43b88330c76 0x36c06184010d0a 0xc1c31182390492)) (q (w 0x1ba4025835306ae 0x9423584790092 0xb447d812105ca 0x11c37181fb0de6) (w 0xc375807103aa 0xb4401e84e6808f 0x18140ed8113006a 0x16c053803f1422)))) (q (q (q (w 0x142c0f9803b0152 0x3f4172813f022a 0x153c0124035812e 0x163c35f867f115e) (w 0x186c419863b00ba 0x9610281ff0d8a 0x25405e80070d21 0xdac23584790eb6)) (q (w 0x7fc36285d3040a 0x20cc01285a70b3e 0x1b1430d863b00ba 0x1bdc01a86e303fe) (w 0x40c37982050016 0xc375802d06d6 0x6d423d80ee800f 0xb43798047000e))) (q (q (w 0xa41228020800f 0x17c433e8179080a 0x1fec3098011001e 0x1c37c400b8fba) (w 0x3e0a086f6800f 0x42408680c70515 0x55c038854d03aa 0x5140a94011803e)) (q (w 0x7e2f2870f015e 0x33a010c0530e1d 0x13443d781f900aa 0x19d43508237046a) (w 0x1a0c33f861b0b36 0x8e409084050d0a 0x118c03789bd03aa 0x40c2f280210a9a))))) (w 0x10c0030dd6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,127),(1,85),(2,563012082338594861),(3,16913301630),(4,6491113871347839241657385656737837),(5,1260139122482961101424790846199165845254701084),(6,140754468872405),(7,141304223744112),(8,1139548158972755996),(9,15827743304541844774929),(11,8892375604550803562701),(12,732891636306749853694563516420),(13,139104127500332),(14,508962289739997213),(15,5192923329040641087499011533815905),(16,626435745211143863270157713437),(17,14020088508101597437981),(19,13208400243661388431407),(21,1657393389933035565),(22,15301853280),(23,508960090381426748),(24,117106445090912),(25,132506789388390),(27,13423403111),(28,15369789542),(32,104466155389054),(33,1062975420436652134),(34,124259109658750),(38,1031441426146426982),(40,14362271847),(43,130307430572135),(44,130306423800013),(47,10921733603990222274592),(48,137454323122278),(49,153933775609861),(50,119311307448416),(52,378321062276014084),(56,14295408668),(57,14020520908643285958752),(65,122610244370528),(76,121510733455456),(81,14698111004),(85,981886983952621597),(91,175930249846829),(95,9224389972431117967570),(96,2072827),(98,1085493418573504608),(102,1585320401322631191),(105,1126028565005615207),(109,16845996158),(110,111225344832630635264270375),(112,1585335794821365789),(115,13577312604386650095633),(116,4169450602749327966244),(117,175929444114461),(118,968391031161602144),(120,999917329072070806),(121,4612194975768184848429),(123,1053963823471042656),(124,15369281580),(127,162730741104657),(128,9335106448075993210925),(130,130307497500716),(132,139104127639596),(135,9298240007368015970349),(136,140754468872412),(138,129205166653484),(139,15369674796),(140,4169450602749328064557),(141,16846250110),(150,14295531548),(151,13577366650332568428589),(152,121510329843740),(153,1031442526463664276),(157,121510733455388),(158,16846119038),(159,12819325054),(160,141304224686206),(162,132507192090750),(163,12819095678),(167,1153058959533785214),(170,121510330736668),(171,139103053717532),(172,12101528030948740333576),(174,212),(175,118761550774300),(426,15368953917),(436,12987016787980898795549),(508,162732620251174),(577,132507057823962),(717,3547417),(720,1441214009675579437),(724,128452426897000134244384806),(736,3449113),(753,3449129),(754,16980598910),(756,3547433),(762,3547437),(764,3481969),(781,3547457),(790,3449161),(798,14160674900),(809,3383639),(813,137454725931218),(826,3514721),(842,130307900031163),(868,1477242806694649926),(895,12986944727088997072925),(898,477431043625074692),(903,139103926198485),(906,207184276570112004),(910,3416445),(927,1745060),(928,175929444237341),(929,16779067605),(942,34156250045221731679477790),(945,117108324352148),(975,387328261664989188),(989,1085496718383685828),(1012,14765719765),(1021,270242368337477640),(1040,270242368068960264),(1042,153938138046484),(1095,33853834064321745101848592),(1108,12987016787981905403921),(1153,911158025053404639615177326622),(1161,487338852971504678199288353649029175386120),(1173,137454121836757),(1195,12618104422856248672287),(1197,32040113316027771239383056),(1237,141295700803680),(1252,743126927086452744),(1274,1053968221517553861),(1286,9224403481030506987717)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2462620 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1d74106815b0b51 0x1c141d1895b026a 0xda445483c9079a 0x170433a80630dfe) (w 0x1d0430a86170c32 0x112408a86e303f2 0x6fc08183530e1e 0x6c17180d2804b)) (q (w 0x84012854d0212 0x440df86f3005a 0xc37580070bca 0x3c407180aa8037) (w 0xbc03d86e90ec6 0x454371806f03f2 0x961a9837f0e1e 0x8401280570a99))) (q (q (w 0x6c31e86ed0a16 0x1c2f2802d0022 0x6fc37980030dd6 0x1a5408080408023) (w 0xc005401b827e 0x6fc09480e90206 0x6c371400b88e6 0x55c2a6800b03ee)) (q (w 0x7400186eb0bca 0xb400386f30022 0x3c00686f68017 0x53a001c0030dd6) (w 0x1c3c00f8145028e 0x2c001400d8bca 0x4ec1454003800e 0x8142a1400782aa)))) (q (q (q (w 0x1940af400b86d6 0xe0008002801f 0x4b2008c1c101cd 0xa00dc00301f2) (w 0xb8c05f401d822e 0x7e09e80830132 0xcc00b80db0e85 0x1b8a00bc0030072)) (q (w 0x186c2fa8009008a 0x3cc354836706ae 0xa004c2bb025e 0xfcc0014021849a) (w 0xa62048002804b 0xa016c4190005 0x103c0014033882e 0xee1278002806b))) (q (q (w 0xa01ec1050005 0x196c001403f8886 0x11648980028083 0xa023c9f50005) (w 0x2834001404986aa 0x13602680028097 0xa01cc0390005 0x10c001404f8f76)) (q (w 0x14e07c80028087 0xa02ac4830005 0x31400140578266 0xe030800280b7) (w 0xc02c8459021d 0x10c026805305ca 0xa2c01e80328087 0xb940204033808e))))) (q (q (q (q (w 0xce00f80330236 0xc183811b008d 0x7c038813105ca 0x46c07b403d8072) (w 0xcc1b5802e808f 0x6e01c80530036 0xf40ea80f51391 0x6fc00a801b0012)) (q (w 0x1bc37b86e90092 0x400b80430072 0xb9400140098df2 0xe0ae80090182) (w 0xd42004c0410e1d 0xd418340178132 0x55c0ea854d05ca 0x57200dc0c100e2))) (q (q (w 0x48407f401d803a 0xfc010888f005a 0x11c183402d84d2 0xa400f82e50a16) (w 0x1e0038306803f 0x1a014c1410221 0x8401f804f05ca 0x82c02f400780e2)) (q (w 0x186c2cd85e9045e 0x49c0348824805f 0x18543fd85c10246 0x1ba40da80b7002a) (w 0x40c176801d000e 0x1e00d86f90092 0x240c16c83c512ad 0x194c2fc83070056)))) (q (q (q (w 0x184430b835306ae 0x14437680b7000a 0x6ec038802100ae 0x7400386f708ee) (w 0x16001801b0df2 0x1ba402484770231 0x1c00286f90dee 0xb2002c01d0036)) (q (w 0x1bfc231846d08fe 0x178c33a800b01c2 0x184c30a86190e3a 0xc1c38786f9016e) (w 0x1bc02b86ed05ca 0x74265803f009e 0x1e01080050206 0x3041728009060d))) (q (q (w 0x1c7401186f900de 0x1c37b85a10c26 0x7400282010042 0x33400c879e800f) (w 0x49c2f186750026 0x1fec30a86190246 0x40c1b580b71042 0x5400e81b50402)) (q (w 0x24ac00640098006 0x504014870f004a 0x1b22005c0c10002 0x18b42fc83f901ba) (w 0x168430a86170bc6 0x2437c800b0dee 0x80400386e9036a 0x574001801d000a)))))) (q (q (q (w 0x1c7403987e8800b 0x1bdc07584770c26 0x1402d800f00ca 0x28c00b4007803a) (w 0x409e82e30106 0x36c0254009800a 0xb9400083070076 0x2600281310012)) (q (w 0x141718099060d 0x11400f873e8017 0x56411c800b00aa 0x3d401786330d1e) (w 0x26ac37b82030012 0x1bb400a801d036a 0x1ba4002803701da 0x1bc0018001000e))) (q (q (w 0x9c00887148017 0x1aa403a8123024e 0xbc41087fb0d1e 0x80c00a800901ea) (w 0x3b4376825900a2 0x6ec0008005006e 0x1ba4005801d08ee 0xe0378003000e)) (w 0x1400180010061 0x2ba 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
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
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u96 := (R u92 (R u91 (R u90 Z1421 90) 91) 92)
  have u76 := (R u92 (R u91 (R u90 Z1423 90) 91) 92)
  have u124 := (R u92 (R u91 (R u90 Z1424 90) 91) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u12 := (R (R (R Z3957 u60 60) u76 76) u124 124)
  have u20 := (R (R (R Z3996 u60 60) u84 84) u124 124)
  have u32 := (R (R (R Z4076 u60 60) u96 96) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2462620 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u32 Z1514 32),(R (R Z2565 u52 52) u58 58),Z3593⟩,⟨(R u12 Z548 12),(R u37 Z1885 37),Z2776,Z3780⟩,⟨(R u12 Z776 12),(R Z2164 u122 122),(R u57 Z2928 57),(R u12 Z776 12)⟩,⟨(R Z1126 u94 94),Z2362,Z3317,(R Z1126 u94 94)⟩⟩,⟨⟨(R Z269 u5 5),(R u91 Z1592 91),(R Z2616 u52 52),Z3635⟩,⟨(R u73 Z631 73),(R u101 Z1932 101),Z2802,Z3828⟩,⟨Z864,(R Z2220 u123 123),(R u57 Z3118 57),Z864⟩,⟨(R u71 Z1167 71),Z2388,Z3375,(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 Z341 7),Z1729,Z2679,Z3689⟩,⟨Z700,Z2031,Z2841,Z3877⟩,⟨(R u20 Z973 20),(R u101 Z2304 101),(R Z3183 u58 58),(R u20 Z973 20)⟩,⟨(R u20 Z1201 20),(R Z2433 u103 103),Z3434,(R u20 Z1201 20)⟩⟩,⟨⟨Z440,Z1799,Z2748,Z3746⟩,⟨(R u71 Z742 71),(R u121 Z2093 121),Z2894,Z4059⟩,⟨(R Z1046 u5 5),Z2340,Z3247,(R Z1046 u5 5)⟩,⟨Z1449,Z2487,Z3509,Z1449⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1525 u26 26),Z2571,Z3609⟩,⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R u101 Z1901 101),Z2784,Z3787⟩,⟨Z799,(R Z2169 u122 122),(R u121 Z2942 121),Z799⟩,⟨(R u7 Z1132 7),Z2368,Z3322,(R u7 Z1132 7)⟩⟩,⟨⟨Z293,(R u32 Z1608 32),Z2624,Z3652⟩,⟨(R u73 Z644 73),(R u101 Z1938 101),Z2808,Z3832⟩,⟨(R u20 Z877 20),Z2251,(R u121 Z3137 121),(R u20 Z877 20)⟩,⟨(R u71 Z1174 71),Z2401,Z3385,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z362 71),Z1749,Z2700,Z3708⟩,⟨(R Z704 u94 94),Z2048,(R Z2858 u103 103),Z3881⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R u101 Z2313 101),(R (R Z3206 u94 94) u122 122),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z2458 u44 44) u64 64),Z3445,(R (R Z1230 u84 84) u96 96)⟩⟩,⟨⟨(R (R Z465 u9 9) u26 26),Z1818,Z2757,Z3756⟩,⟨Z758,(R u121 (R u73 Z2106 73) 121),Z2909,(R (R Z4111 u60 60) u124 124)⟩,⟨(R (R Z1075 u69 69) u81 81),Z2344,(R Z3258 u123 123),(R (R Z1075 u69 69) u81 81)⟩,⟨Z1470,(R u57 Z2497 57),Z3515,Z1470⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R u32 Z1557 32),(R Z2588 u122 122),Z3614⟩,⟨Z599,(R u37 Z1907 37),Z2792,Z3809⟩,⟨(R (R Z810 u76 76) u96 96),Z2188,(R u57 Z3013 57),(R (R Z810 u76 76) u96 96)⟩,⟨(R u7 Z1143 7),Z2372,Z3327,(R u7 Z1143 7)⟩⟩,⟨⟨(R u71 Z320 71),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2639,Z3658⟩,⟨Z664,Z2011,Z2817,Z3854⟩,⟨Z917,(R (R Z2273 u76 76) u124 124),(R u121 Z3144 121),Z917⟩,⟨(R u32 (R u20 Z1187 20) 32),Z2411,Z3397,(R u32 (R u20 Z1187 20) 32)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z1760 u66 66) u97 97),(R u37 Z2716 37),Z3715⟩,⟨(R u7 Z716 7),Z2053,(R (R Z2881 u52 52) u64 64),Z3886⟩,⟨Z1023,Z2325,Z3211,Z1023⟩,⟨(R (R (R Z1256 u9 9) u26 26) u27 27),Z2471,Z3454,(R (R (R Z1256 u9 9) u26 26) u27 27)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z1842 u44 44) u52 52),Z2765,Z3760⟩,⟨(R u32 Z768 32),Z2126,(R u57 Z2920 57),(R (R Z4150 u60 60) u124 124)⟩,⟨Z1097,Z2348,(R Z3263 u123 123),Z1097⟩,⟨(R (R Z1495 u89 89) u94 94),(R u121 Z2516 121),Z3528,(R (R Z1495 u89 89) u94 94)⟩⟩⟩,⟨⟨⟨Z259,Z1569,(R Z2593 u122 122),Z3618⟩,⟨(R (R Z621 u5 5) u9 9),(R u37 Z1911 37),Z2796,Z3824⟩,⟨(R u1 Z823 1),(R Z2194 u44 44),(R u57 Z3111 57),(R u1 Z823 1)⟩,⟨(R u7 Z1149 7),Z2377,Z3337,(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z335 7),Z1712,(R Z2645 u123 123),Z3665⟩,⟨Z674,Z2026,Z2833,Z3873⟩,⟨(R (R Z943 u3 3) u27 27),(R u37 Z2278 37),Z3178,(R (R Z943 u3 3) u27 27)⟩,⟨(R u20 Z1195 20),Z2424,Z3427,(R u20 Z1195 20)⟩⟩,⟨⟨(R u73 (R u65 Z422 65) 73),Z1773,(R u101 Z2734 101),Z3721⟩,⟨(R u7 Z725 7),Z2064,(R (R Z2885 u52 52) u64 64),Z4005⟩,⟨Z1032,Z2333,(R Z3233 u64 64),Z1032⟩,⟨(R u92 (R u91 Z1375 91) 92),Z2482,Z3501,(R u92 (R u91 Z1375 91) 92)⟩⟩,⟨⟨(R u91 (R u73 Z531 73) 91),Z1865,Z2770,Z3764⟩,⟨(R u32 Z772 32),(R (R Z2141 u44 44) u58 58),(R u57 Z2924 57),(R (R Z4165 u60 60) u124 124)⟩,⟨Z1102,Z2356,Z3304,Z1102⟩,⟨(R u32 Z1503 32),Z2541,Z3540,(R u32 Z1503 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R u32 Z1515 32),(R Z2566 u58 58),Z3599⟩,⟨(R u12 Z551 12),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2780,Z3782⟩,⟨(R u32 (R u12 Z777 12) 32),(R Z2166 u122 122),(R (R u57 Z2929 57) u58 58),(R u32 (R u12 Z777 12) 32)⟩,⟨(R Z1127 u94 94),Z2365,Z3318,(R Z1127 u94 94)⟩⟩,⟨⟨(R Z270 u5 5),Z1594,(R Z2618 u52 52),Z3642⟩,⟨(R u73 Z632 73),(R u101 Z1933 101),Z2803,Z3829⟩,⟨(R u20 Z865 20),(R Z2221 u123 123),(R u57 Z3123 57),(R u20 Z865 20)⟩,⟨(R u71 Z1169 71),Z2389,Z3380,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z343 7),Z1732,Z2685,Z3690⟩,⟨(R Z701 u94 94),(R Z2033 u39 39),Z2843,Z3878⟩,⟨(R u20 Z976 20),(R u101 Z2307 101),(R (R Z3184 u58 58) u64 64),(R u20 Z976 20)⟩,⟨(R u32 Z1202 32),Z2435,Z3436,(R u32 Z1202 32)⟩⟩,⟨⟨(R u12 Z451 12),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2753,Z3752⟩,⟨(R u71 Z746 71),(R u121 Z2096 121),Z2902,(R (R Z4062 u60 60) u124 124)⟩,⟨Z1051,Z2341,Z3251,Z1051⟩,⟨Z1450,Z2488,Z3510,Z1450⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1553,Z2574,Z3610⟩,⟨(R (R (R u12 Z570 12) u28 28) u44 44),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2788,Z3789⟩,⟨(R (R Z805 u76 76) u96 96),Z2170,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),(R (R Z805 u76 76) u96 96)⟩,⟨(R u7 Z1135 7),Z2369,Z3323,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z304 7),(R u32 Z1609 32),Z2627,Z3653⟩,⟨(R Z649 u69 69),(R u101 Z1939 101),Z2811,Z3833⟩,⟨(R u20 Z880 20),Z2254,(R u121 Z3138 121),(R u20 Z880 20)⟩,⟨(R u71 Z1175 71),(R Z2404 u39 39),Z3386,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z363 71),Z1750,(R u37 Z2703 37),Z3710⟩,⟨Z705,Z2049,Z2859,Z3882⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R u101 Z2317 101),(R (R Z3207 u94 94) u122 122),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z2460 u44 44) u64 64),Z3446,(R (R Z1233 u84 84) u96 96)⟩⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z1819,Z2758,Z3757⟩,⟨(R u12 Z759 12),(R u121 (R u73 Z2109 73) 121),Z2910,(R (R Z4137 u60 60) u124 124)⟩,⟨Z1076,Z2345,(R Z3259 u123 123),Z1076⟩,⟨Z1471,(R u57 Z2499 57),Z3519,Z1471⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R u32 Z1562 32),(R Z2589 u122 122),Z3615⟩,⟨Z602,(R u37 Z1908 37),Z2793,Z3816⟩,⟨(R u1 Z814 1),(R Z2191 u44 44),Z3105,(R u1 Z814 1)⟩,⟨(R u7 Z1145 7),Z2373,Z3328,(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 Z321 71),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z2641 u123 123),Z3660⟩,⟨Z670,Z2022,Z2821,Z3861⟩,⟨(R u20 Z918 20),(R (R Z2274 u76 76) u124 124),(R u121 Z3149 121),(R u20 Z918 20)⟩,⟨(R u20 Z1189 20),Z2414,Z3417,(R u20 Z1189 20)⟩⟩,⟨⟨Z386,(R (R Z1761 u66 66) u97 97),Z2722,Z3716⟩,⟨(R u7 Z719 7),Z2054,(R Z2882 u52 52),Z3972⟩,⟨Z1024,Z2329,Z3230,Z1024⟩,⟨(R u92 (R u90 Z1328 90) 92),Z2473,Z3458,(R u92 (R u90 Z1328 90) 92)⟩⟩,⟨⟨Z493,(R (R Z1843 u44 44) u52 52),Z2766,Z3761⟩,⟨(R u12 Z769 12),Z2135,(R u57 Z2921 57),(R (R Z4155 u60 60) u124 124)⟩,⟨Z1098,Z2349,Z3292,Z1098⟩,⟨(R (R Z1496 u89 89) u94 94),(R u121 Z2519 121),Z3531,(R (R Z1496 u89 89) u94 94)⟩⟩⟩,⟨⟨⟨Z261,(R Z1579 u27 27),Z2594,Z3619⟩,⟨(R (R Z625 u5 5) u9 9),(R u37 Z1912 37),Z2797,Z3825⟩,⟨(R u1 Z825 1),(R Z2195 u44 44),(R u57 Z3112 57),(R u1 Z825 1)⟩,⟨Z1151,Z2382,Z3339,Z1151⟩⟩,⟨⟨(R u7 Z338 7),Z1724,(R Z2646 u123 123),Z3666⟩,⟨Z675,Z2028,Z2834,Z3874⟩,⟨(R u91 Z961 91),(R u37 Z2290 37),(R (R Z3179 u58 58) u64 64),(R u91 Z961 91)⟩,⟨(R u32 Z1197 32),Z2427,Z3430,(R u32 Z1197 32)⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u101 Z2736 101),Z3722⟩,⟨(R u71 Z736 71),(R u57 Z2067 57),Z2886,Z4011⟩,⟨Z1034,Z2335,(R Z3234 u64 64),Z1034⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2483,Z3505,(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩⟩,⟨⟨(R u91 (R u73 Z535 73) 91),Z1866,Z2771,Z3775⟩,⟨Z773,(R (R Z2143 u44 44) u58 58),(R u57 Z2925 57),(R (R Z4166 u60 60) u124 124)⟩,⟨Z1109,Z2358,(R (R Z3313 u96 96) u124 124),Z1109⟩,⟨(R u32 Z1504 32),Z2560,Z3555,(R u32 Z1504 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u32 Z1516 32),(R (R Z2567 u52 52) u58 58),Z3602⟩,⟨(R u12 Z557 12),(R u101 Z1891 101),Z2781,Z3783⟩,⟨(R u32 Z778 32),(R Z2167 u122 122),(R u121 Z2939 121),(R u32 Z778 32)⟩,⟨(R Z1128 u94 94),Z2366,Z3319,(R Z1128 u94 94)⟩⟩,⟨⟨Z287,(R u91 Z1597 91),(R Z2619 u52 52),Z3645⟩,⟨Z635,(R u101 Z1936 101),Z2806,Z3830⟩,⟨(R u20 Z868 20),(R Z2222 u123 123),(R u121 Z3132 121),(R u20 Z868 20)⟩,⟨(R u71 Z1171 71),Z2392,Z3382,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z344 7),(R Z1734 u33 33),(R (R Z2697 u84 84) u124 124),Z3696⟩,⟨(R Z702 u94 94),(R Z2034 u39 39),(R Z2855 u103 103),Z3879⟩,⟨(R u20 Z982 20),(R u101 Z2310 101),Z3186,(R u20 Z982 20)⟩,⟨Z1212,Z2437,Z3439,Z1212⟩⟩,⟨⟨(R u12 Z453 12),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2754,Z3753⟩,⟨(R u71 Z749 71),(R u121 (R u73 Z2100 73) 121),Z2906,Z4063⟩,⟨Z1058,Z2342,Z3252,Z1058⟩,⟨Z1451,(R u57 Z2490 57),Z3512,Z1451⟩⟩⟩,⟨⟨⟨Z141,(R u32 Z1555 32),Z2579,Z3612⟩,⟨(R (R (R u12 Z571 12) u28 28) u44 44),Z1905,Z2790,Z3791⟩,⟨(R (R Z807 u76 76) u96 96),Z2183,(R u57 Z3010 57),(R (R Z807 u76 76) u96 96)⟩,⟨(R u7 Z1137 7),Z2370,Z3324,(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z305 7),(R u32 Z1614 32),Z2632,Z3654⟩,⟨Z652,(R u101 Z1941 101),Z2813,Z3835⟩,⟨(R u90 Z908 90),Z2260,(R u121 Z3142 121),(R u90 Z908 90)⟩,⟨Z1182,(R Z2408 u39 39),Z3388,Z1182⟩⟩,⟨⟨(R u71 Z365 71),Z1752,(R u37 Z2710 37),Z3712⟩,⟨(R u7 Z710 7),Z2051,Z2862,Z3883⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R u101 Z2320 101),(R (R Z3209 u94 94) u122 122),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z2461 u44 44) u64 64),Z3449,(R (R Z1234 u84 84) u96 96)⟩⟩,⟨⟨(R u73 Z473 73),Z1831,Z2762,Z3758⟩,⟨(R u32 Z761 32),Z2117,Z2911,(R (R Z4144 u60 60) u124 124)⟩,⟨Z1087,Z2346,(R Z3260 u123 123),Z1087⟩,⟨Z1473,(R u57 Z2503 57),Z3521,Z1473⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R u32 Z1563 32),(R Z2591 u122 122),Z3616⟩,⟨Z609,(R u37 Z1909 37),Z2794,Z3820⟩,⟨(R u1 Z817 1),(R Z2192 u44 44),(R u57 Z3106 57),(R u1 Z817 1)⟩,⟨(R u7 Z1146 7),Z2374,Z3333,(R u7 Z1146 7)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2642 u123 123),Z3661⟩,⟨Z671,Z2023,Z2824,Z3866⟩,⟨(R u20 Z921 20),(R (R Z2275 u76 76) u124 124),(R u121 Z3150 121),(R u20 Z921 20)⟩,⟨(R u32 (R u20 Z1193 20) 32),Z2418,Z3424,(R u32 (R u20 Z1193 20) 32)⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),(R (R Z1763 u66 66) u97 97),(R u101 Z2729 101),Z3718⟩,⟨(R u7 Z722 7),Z2057,(R Z2883 u64 64),Z3974⟩,⟨Z1025,Z2330,Z3231,Z1025⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z2479,Z3477,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z1844 u44 44) u52 52),Z2767,Z3762⟩,⟨(R u32 (R u12 Z770 12) 32),(R (R Z2138 u44 44) u58 58),(R u57 Z2922 57),(R (R Z4159 u60 60) u124 124)⟩,⟨Z1099,Z2351,Z3293,Z1099⟩,⟨(R (R Z1498 u89 89) u94 94),(R u121 Z2525 121),Z3534,(R (R Z1498 u89 89) u94 94)⟩⟩⟩,⟨⟨⟨Z264,(R u91 Z1590 91),Z2613,Z3620⟩,⟨(R u73 Z626 73),(R u37 Z1913 37),Z2798,Z3826⟩,⟨(R u1 Z828 1),(R Z2217 u123 123),(R u57 Z3116 57),(R u1 Z828 1)⟩,⟨(R u71 Z1158 71),Z2383,Z3372,(R u71 Z1158 71)⟩⟩,⟨⟨(R u7 Z339 7),Z1726,Z2674,Z3668⟩,⟨Z676,Z2029,Z2837,Z3875⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R u37 Z2291 37),(R (R Z3180 u58 58) u64 64),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,⟨(R u32 (R u20 Z1199 20) 32),(R Z2430 u103 103),Z3432,(R u32 (R u20 Z1199 20) 32)⟩⟩,⟨⟨(R u73 (R u65 Z431 65) 73),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u101 Z2738 101),Z3724⟩,⟨(R u71 Z739 71),(R u57 Z2070 57),Z2887,(R (R Z4014 u60 60) u124 124)⟩,⟨Z1038,Z2336,(R Z3235 u64 64),Z1038⟩,⟨Z1447,Z2484,Z3506,Z1447⟩⟩,⟨⟨(R u91 Z538 91),Z1867,Z2772,Z3776⟩,⟨(R u32 Z774 32),Z2156,(R u57 Z2926 57),(R u32 Z774 32)⟩,⟨Z1121,Z2359,(R (R Z3315 u96 96) u124 124),Z1121⟩,⟨Z1508,(R (R Z2562 u52 52) u58 58),Z3557,Z1508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z1520,Z2568,Z3604⟩,⟨(R (R u12 Z567 12) u28 28),(R u101 Z1892 101),Z2783,Z3784⟩,⟨Z788,(R Z2168 u122 122),(R u121 Z2940 121),Z788⟩,⟨Z1129,Z2367,Z3321,Z1129⟩⟩,⟨⟨Z288,(R u91 Z1598 91),Z2620,Z3651⟩,⟨(R u73 Z637 73),(R u101 Z1937 101),Z2807,Z3831⟩,⟨(R u20 Z876 20),Z2250,(R u121 Z3136 121),(R u20 Z876 20)⟩,⟨(R u71 Z1172 71),Z2394,Z3384,(R u71 Z1172 71)⟩⟩,⟨⟨Z360,(R Z1735 u33 33),(R (R Z2699 u84 84) u124 124),Z3707⟩,⟨(R Z703 u94 94),(R Z2035 u39 39),(R Z2856 u103 103),Z3880⟩,⟨(R (R u20 Z991 20) u28 28),(R u101 Z2311 101),(R Z3205 u122 122),(R (R u20 Z991 20) u28 28)⟩,⟨Z1224,(R (R Z2456 u44 44) u64 64),Z3443,Z1224⟩⟩,⟨⟨(R u12 Z455 12),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2755,Z3754⟩,⟨(R u71 Z751 71),(R u121 Z2102 121),Z2908,Z4106⟩,⟨(R (R Z1072 u69 69) u81 81),Z2343,Z3257,(R (R Z1072 u69 69) u81 81)⟩,⟨Z1469,(R u57 Z2493 57),Z3514,Z1469⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R u32 Z1556 32),Z2586,Z3613⟩,⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R u37 Z1906 37),Z2791,Z3792⟩,⟨(R (R Z809 u76 76) u96 96),Z2185,(R u57 Z3011 57),(R (R Z809 u76 76) u96 96)⟩,⟨(R u7 Z1139 7),Z2371,Z3325,(R u7 Z1139 7)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u32 (R Z1627 u28 28) 32),Z2633,Z3656⟩,⟨Z659,Z1957,Z2815,Z3837⟩,⟨(R (R (R Z913 u66 66) u81 81) u84 84),(R (R Z2272 u76 76) u124 124),(R u121 Z3143 121),(R (R (R Z913 u66 66) u81 81) u84 84)⟩,⟨(R u32 Z1184 32),Z2409,Z3390,(R u32 Z1184 32)⟩⟩,⟨⟨(R u71 Z369 71),Z1755,(R u37 Z2712 37),Z3713⟩,⟨(R u7 Z713 7),Z2052,(R (R Z2880 u52 52) u64 64),Z3885⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R u101 Z2322 101),(R (R Z3210 u94 94) u122 122),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u57 Z1253 57),Z2466,Z3452,(R u57 Z1253 57)⟩⟩,⟨⟨(R u90 (R u73 Z476 73) 90),(R (R Z1839 u44 44) u52 52),Z2764,Z3759⟩,⟨(R u32 (R u12 Z764 12) 32),Z2124,(R u57 Z2919 57),Z4145⟩,⟨Z1092,Z2347,(R Z3262 u123 123),Z1092⟩,⟨(R (R Z1494 u89 89) u94 94),(R u57 Z2506 57),Z3524,(R (R Z1494 u89 89) u94 94)⟩⟩⟩,⟨⟨⟨Z247,Z1568,(R Z2592 u122 122),Z3617⟩,⟨(R (R Z620 u5 5) u9 9),(R u37 Z1910 37),Z2795,Z3823⟩,⟨(R u1 Z819 1),(R Z2193 u44 44),(R u57 Z3110 57),(R u1 Z819 1)⟩,⟨(R u7 Z1148 7),Z2375,Z3335,(R u7 Z1148 7)⟩⟩,⟨⟨Z334,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z2644 u123 123),Z3663⟩,⟨Z673,Z2025,(R Z2829 u39 39),Z3868⟩,⟨(R u20 Z924 20),Z2276,Z3158,(R u20 Z924 20)⟩,⟨(R u20 Z1194 20),Z2420,Z3425,(R u20 Z1194 20)⟩⟩,⟨⟨(R u73 (R u65 Z418 65) 73),Z1765,(R u101 Z2732 101),Z3719⟩,⟨(R u7 Z723 7),(R Z2059 u103 103),(R (R Z2884 u52 52) u64 64),(R (R Z3977 u60 60) u124 124)⟩,⟨Z1028,Z2332,(R Z3232 u64 64),Z1028⟩,⟨(R u92 (R u91 Z1373 91) 92),Z2480,Z3500,(R u92 (R u91 Z1373 91) 92)⟩⟩,⟨⟨(R (R (R Z519 u3 3) u9 9) u27 27),Z1852,Z2768,Z3763⟩,⟨(R u12 Z771 12),(R (R Z2140 u44 44) u58 58),(R u57 Z2923 57),(R (R Z4162 u60 60) u124 124)⟩,⟨Z1100,Z2353,Z3298,Z1100⟩,⟨(R u32 Z1502 32),(R (R Z2537 u81 81) u97 97),Z3536,(R u32 Z1502 32)⟩⟩⟩,⟨⟨⟨Z267,(R u91 Z1591 91),(R Z2615 u52 52),Z3632⟩,⟨Z628,(R u37 Z1915 37),Z2799,Z3827⟩,⟨Z833,(R Z2219 u123 123),(R u57 Z3117 57),Z833⟩,⟨(R u71 Z1161 71),Z2385,Z3373,(R u71 Z1161 71)⟩⟩,⟨⟨(R u7 Z340 7),Z1728,Z2676,Z3670⟩,⟨Z678,Z2030,Z2839,Z3876⟩,⟨(R u20 Z971 20),Z2299,(R (R Z3181 u58 58) u64 64),(R u20 Z971 20)⟩,⟨(R u32 (R u20 Z1200 20) 32),(R Z2432 u103 103),Z3433,(R u32 (R u20 Z1200 20) 32)⟩⟩,⟨⟨(R (R u73 Z436 73) u89 89),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u101 Z2742 101),Z3733⟩,⟨(R u71 Z740 71),(R u57 Z2076 57),Z2888,Z4057⟩,⟨Z1041,Z2339,(R Z3236 u64 64),Z1041⟩,⟨Z1448,Z2485,Z3508,Z1448⟩⟩,⟨⟨(R u12 Z547 12),(R u37 Z1876 37),Z2773,Z3778⟩,⟨(R u32 (R u12 Z775 12) 32),Z2158,(R u57 Z2927 57),(R u32 (R u12 Z775 12) 32)⟩,⟨(R Z1124 u94 94),Z2361,(R (R Z3316 u96 96) u124 124),(R Z1124 u94 94)⟩,⟨Z1510,(R (R Z2563 u52 52) u58 58),Z3589,Z1510⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
