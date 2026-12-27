import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2472505 : Store4 := (node (node (node (node (node (lf 286739) (lf 1482805) (lf 8121000009) (lf 1105999)) (node (lf 10805715081) (lf 1794243) (lf 679987) (lf 136351522422836)) (node (lf 972865490711134356) (lf 990910679573102740) (lf 141304157634800) (lf 15033172047)) (node (lf 125905424130181) (lf 6510338139) (lf 3227987) (lf 125905424130181))) (node (node (lf 4630814725) (lf 103916399648939) (lf 1941613) (lf 16912449543)) (node (lf 1220629) (lf 1695823) (lf 8121147479) (lf 1523779)) (node (lf 1279072873855746060) (lf 136903762043093) (lf 3244303) (lf 131955623329876)) (node (lf 97318121824421) (lf 9445746397716005191888) (lf 3514795) (lf 97318121824421))) (node (node (lf 1122313) (lf 1630403) (lf 139104396091597) (lf 131951596797976)) (node (lf 117110136283283) (lf 132506252353741) (lf 16712122584) (lf 1597519)) (node (lf 123705863954585) (lf 14967070931) (lf 3244315) (lf 136354743648356)) (node (lf 1351106279309082636) (lf 1876069) (lf 3539321) (lf 1351106279309082636))) (node (node (lf 647185) (lf 8486466157489704943750) (lf 141303419363505) (lf 131952670539816)) (node (lf 118209782145171) (lf 1744981) (lf 208915598884956) (lf 16912449603)) (node (lf 2751766563) (lf 8389402717) (lf 3522869) (lf 2751766563)) (node (lf 132503030849705) (lf 1108012517094375590) (lf 10200743943) (lf 132503030849705)))) (node (node (node (lf 1597573) (lf 169328347742228) (lf 8121098281) (lf 14362001415)) (node (lf 14027202705) (lf 1679437) (lf 2023635) (lf 1597622)) (node (lf 155037179535378) (lf 12618104419007622332438) (lf 3227907) (lf 15435874383)) (node (lf 1368103) (lf 123710025195735) (lf 3539285) (lf 1368103))) (node (node (lf 10000375941) (lf 1126002723126591642) (lf 8389501035) (lf 12215058456)) (node (lf 5704425491) (lf 909391) (lf 16712130791) (lf 1695930)) (node (lf 10671579287) (lf 136903762043033) (lf 3490065) (lf 125358687682646)) (node (lf 92919873962120) (lf 9445746397715736690848) (lf 3359079) (lf 92919873962120))) (node (node (lf 40134926082057) (lf 55531042054213) (lf 1957999) (lf 12215189544)) (node (lf 117110136283269) (lf 6107603027) (lf 8389615723) (lf 14362001475)) (node (lf 123156108132496) (lf 9224371956933029675162) (lf 3522845) (lf 138553901154406)) (node (lf 11879702695) (lf 129757741859012) (lf 3391869) (lf 11879702695))) (node (node (lf 1433759) (lf 4899512329) (lf 1153054011731837136) (lf 12483723316)) (node (lf 7896026205551489900678) (lf 12544200348022960848916) (lf 1153060609606910172) (lf 14227767368)) (node (lf 3557105701) (lf 8389369933) (lf 3440961) (lf 3557105701)) (node (lf 1466419) (lf 8121016421) (lf 12080021511) (lf 1466419)))) (node (node (node (lf 1597603) (lf 99517749035156) (lf 7449976939) (lf 15301640199)) (node (lf 3422724115) (lf 6241755205) (lf 2056371) (lf 14228570196)) (node (lf 120409073868947) (lf 118211661586583) (lf 3416479) (lf 16643981391)) (node (lf 127005875314855) (lf 1843297) (lf 3490135) (lf 127005875314855))) (node (node (lf 1105927) (lf 16912982196) (lf 68726792429645) (lf 10201137176)) (node (lf 5704458261) (lf 1958095) (lf 16577781943) (lf 15302344804)) (node (lf 270361) (lf 136904298930329) (lf 3326231) (lf 138552827412566)) (node (lf 102816082649251) (lf 6778806307) (lf 3482023) (lf 102816082649251))) (node (node (lf 92919001325701) (lf 117111747289221) (lf 132507192090855) (lf 11274879016)) (node (lf 47830433718291) (lf 102157552558725185994768402) (lf 16980599019) (lf 15301640259)) (node (lf 2886000675) (lf 6510321755) (lf 3391789) (lf 2886000675)) (node (lf 16040452263) (lf 129757741613220) (lf 3506557) (lf 16040452263))) (node (node (lf 3288473613) (lf 876623) (lf 1153054011597390000) (lf 12080242740)) (node (lf 1261021641035644936) (lf 121510330785989) (lf 1153060608667254972) (lf 15435874376)) (node (lf 3557072901) (lf 123709890928845) (lf 3227973) (lf 3557072901)) (node (lf 12550840499) (lf 7584145481) (lf 1523719) (lf 12550840499)))) (node (node (node (lf 4630585349) (lf 135252212596886) (lf 16846282987) (lf 16107044871)) (node (lf 10403094675) (lf 14832738501) (lf 1126035161941164210) (lf 15436529766)) (node (lf 6241296397) (lf 9076770979996205891734) (lf 3178761) (lf 117661971955796)) (node (lf 8486322024707295297670) (lf 1585320401323032608) (lf 3408225) (lf 8486322024707295297670))) (node (node (lf 1122439) (lf 581699) (lf 139104396091627) (lf 117657945423896)) (node (lf 5704687637) (lf 53331750363153) (lf 141303956299993) (lf 16912957564)) (node (lf 794657) (lf 1794139) (lf 3473689) (lf 136354475212896)) (node (lf 128655344124075) (lf 15772459235) (lf 3408249) (lf 128655344124075))) (node (node (lf 1155085) (lf 56630687899719) (lf 1974385) (lf 117659019165736)) (node (lf 100615582834835) (lf 14698602707) (lf 16846119099) (lf 16107044931)) (node (lf 15235063971) (lf 68725987057749) (lf 3391797) (lf 15235063971)) (node (lf 925745) (lf 127008828350631) (lf 3408255) (lf 925745))) (node (node (lf 3288604689) (lf 1794253) (lf 1007699) (lf 123157382692916)) (node (lf 84122774184073) (lf 990910679573217476) (lf 141304224751857) (lf 14227767375)) (node (lf 125905424130211) (lf 1008927827197329612) (lf 3244363) (lf 125905424130211)) (node (lf 12282388643) (lf 6912811049) (lf 1597575) (lf 12282388643))))) (node (node (node (node (lf 9518817198302440767492) (lf 169328347856932) (lf 8120999977) (lf 1695879)) (node (lf 11879456905) (lf 1925315) (lf 13651140118577370775602) (lf 138550545711156)) (node (lf 972861642219094152) (lf 1761367) (lf 141304157569248) (lf 15034081376)) (node (lf 125906229436549) (lf 6510338135) (lf 3391829) (lf 125906229436549))) (node (node (lf 10000343173) (lf 1126003273486450858) (lf 68727060930667) (lf 16912539772)) (node (lf 29138736029715) (lf 663631) (lf 974951) (lf 1597626)) (node (lf 10805829787) (lf 119311441764505) (lf 3260687) (lf 136353669906516)) (node (lf 92919941079177) (lf 8302034753247350751392) (lf 3539297) (lf 92919941079177))) (node (node (lf 22541666164741) (lf 1728707) (lf 139104127590605) (lf 136349643374616)) (node (lf 99516071190661) (lf 1008921229322190992) (lf 17181909208) (lf 1695939)) (node (lf 123705863905425) (lf 16846151899) (lf 3277083) (lf 138553766936676)) (node (lf 1351139265060618252) (lf 13134568224772871192612) (lf 3187075) (lf 1351139265060618252))) (node (node (lf 148439304372230) (lf 44535120453701) (lf 141303419347153) (lf 136350717116456)) (node (lf 118209782210711) (lf 1531274456545771588) (lf 208915598770268) (lf 16913031292)) (node (lf 29139809902627) (lf 68725718556749) (lf 3350935) (lf 29139809902627)) (node (lf 132503030800529) (lf 1108016365720617126) (lf 10201653272) (lf 132503030800529)))) (node (node (node (lf 1204359) (lf 103915996881045) (lf 7583899689) (lf 14362402902)) (node (lf 7674638256168252833928) (lf 5436448837) (lf 2023603) (lf 1491016)) (node (lf 102815008776339) (lf 12618104422856248573974) (lf 3252619) (lf 15436734566)) (node (lf 100616656707747) (lf 123710025195679) (lf 3359063) (lf 100616656707747))) (node (node (lf 11074183301) (lf 139100906021045) (lf 68727060930661) (lf 12483493912)) (node (lf 46732801122323) (lf 1712335) (lf 16712130775) (lf 14228602964)) (node (lf 14966579355) (lf 136904298930389) (lf 3211543) (lf 126458199326806)) (node (lf 96768366002312) (lf 9445746396616225063072) (lf 3211631) (lf 96768366002312))) (node (node (lf 79791760605864921497911300) (lf 55531042021381) (lf 7584211047) (lf 12483625000)) (node (lf 810731505810817156) (lf 5704933395) (lf 8389615707) (lf 14362894422)) (node (lf 123156108083344) (lf 1810525) (lf 3424553) (lf 136355548954736)) (node (lf 16040468655) (lf 129757741858980) (lf 3416479) (lf 16040468655))) (node (node (lf 1695919) (lf 5436416009) (lf 1153054011731837104) (lf 12080144436)) (node (lf 1253401) (lf 1531274456545656852) (lf 1153060609606910140) (lf 14362001480)) (node (lf 6778331173) (lf 123709890978005) (lf 3506497) (lf 6778331173)) (node (lf 3557187619) (lf 6913040457) (lf 12080701492) (lf 3557187619)))) (node (node (node (lf 873787397950718084) (lf 846776247694688404) (lf 7315742763) (lf 15301927012)) (node (lf 1812127763) (lf 7315628109) (lf 1859795) (lf 14362787926)) (node (lf 102265185853586) (lf 9076798002144061571270) (lf 3449251) (lf 16644694136)) (node (lf 127005875298467) (lf 1585320401457348688) (lf 3539287) (lf 127005875298467))) (node (node (lf 73735) (lf 21475229728) (lf 8389501029) (lf 10201194520)) (node (lf 29138736029701) (lf 1712209) (lf 16577650871) (lf 15436562534)) (node (lf 6509830169) (lf 1117015867454570708) (lf 3375385) (lf 125359358771296)) (node (lf 129205167055019) (lf 7181492323) (lf 3359091) (lf 129205167055019))) (node (node (lf 92919001391241) (lf 125908377182341) (lf 132507192058031) (lf 11274936360)) (node (lf 1252013892092182534) (lf 14430150867) (lf 16980599003) (lf 15302418532)) (node (lf 11208532131) (lf 68725718605909) (lf 3457325) (lf 11208532131)) (node (lf 1450033) (lf 1892455) (lf 3539325) (lf 1450033))) (node (node (lf 2214731785) (lf 12175328519692063703106) (lf 1007735) (lf 13893009460)) (node (lf 1261025489527685128) (lf 121510599237829) (lf 974943) (lf 16107044936)) (node (lf 6778429477) (lf 139103322218709) (lf 3211591) (lf 6778429477)) (node (lf 12148170915) (lf 7584145449) (lf 1523847) (lf 12148170915)))) (node (node (node (lf 2483134469) (lf 1107986125593821334) (lf 16040943787) (lf 16107233392)) (node (lf 10403111059) (lf 15906480325) (lf 2023543) (lf 16107618416)) (node (lf 1279039888104259596) (lf 9076798002144061472918) (lf 3326217) (lf 123159530176596)) (node (lf 1384489) (lf 141302345490653) (lf 3440993) (lf 1384489))) (node (node (lf 1237127) (lf 680003) (lf 139104127639781) (lf 123155503644696)) (node (lf 46732801122309) (lf 62127843385361) (lf 140754200477912) (lf 589891)) (node (lf 2214797329) (lf 6107586587) (lf 3490073) (lf 138553498501216)) (node (lf 128655344099490) (lf 15369789603) (lf 3424633) (lf 128655344099490))) (node (node (lf 139277) (lf 98531217785703672605851654) (lf 7584211053) (lf 123156577386536)) (node (lf 100615985504407) (lf 14430134419) (lf 2072701) (lf 16107724912)) (node (lf 11476983971) (lf 6510321749) (lf 3424565) (lf 11476983971)) (node (lf 3288670225) (lf 1108016365720846534) (lf 3441023) (lf 3288670225))) (node (node (lf 5436088337) (lf 1925325) (lf 1007667) (lf 125356405981236)) (node (lf 119307280507029) (lf 990910679573217428) (lf 141304224751841) (lf 14228774996)) (node (lf 125906229436579) (lf 1135030266232520908) (lf 3342667) (lf 125906229436579)) (node (lf 12282388627) (lf 8121098341) (lf 589831) (lf 12282388627))))) (node (node (node (node (lf 1204357) (lf 169328347856916) (lf 6778593321) (lf 14227767303)) (node (lf 11879587985) (lf 1925339) (lf 2056439) (lf 1523894)) (node (lf 972865490711117960) (lf 12618104422856248672326) (lf 141303889133792) (lf 15301640271)) (node (lf 810740302977712260) (lf 6376087639) (lf 3424597) (lf 810740302977712260))) (node (node (lf 11074084997) (lf 1126003273486450842) (lf 68726792478821) (lf 92369177608216)) (node (lf 46730922074131) (lf 647239) (lf 974935) (lf 1523784)) (node (lf 10805829783) (lf 136904298930391) (lf 3326223) (lf 138552693194836)) (node (lf 792726454291169416) (lf 9445746397716005191840) (lf 3424613) (lf 792726454291169416))) (node (node (lf 40133852209157) (lf 1859779) (lf 1080994218402152652) (lf 138548666662936)) (node (lf 117108257235077) (lf 1728595) (lf 2056315) (lf 14227767363)) (node (lf 88521290481808) (lf 14967070875) (lf 3391773) (lf 131956831289446)) (node (lf 1351139265060569100) (lf 130307497681093) (lf 3219847) (lf 1351139265060569100))) (node (node (lf 1302673) (lf 5436416071) (lf 141303419347121) (lf 138549740404776)) (node (lf 6715326495144419672198) (lf 1531274456545771540) (lf 141304224768237) (lf 647240)) (node (lf 3557072931) (lf 6241820749) (lf 3375425) (lf 3557072931)) (node (lf 97318457376912) (lf 9076870067985174806694) (lf 11274616839) (lf 97318457376912)))) (node (node (node (lf 1335443) (lf 103366241173668) (lf 8120770601) (lf 15033171975)) (node (lf 1204243) (lf 6241787981) (lf 2056419) (lf 1491023)) (node (lf 120407194820755) (lf 103367511432038389123694614) (lf 3326211) (lf 16107044943)) (node (lf 127004935774371) (lf 1008928926708908190) (lf 3408215) (lf 127004935774371))) (node (node (lf 13221666949) (lf 12685099188) (lf 68727060930637) (lf 10201096216)) (node (lf 1677893637) (lf 1695943) (lf 16712130743) (lf 14362820694)) (node (lf 14966579351) (lf 123709622493337) (lf 3227927) (lf 131955757547606)) (node (lf 96768365985928) (lf 1859683) (lf 3285391) (lf 96768365985928))) (node (node (lf 84122371432581) (lf 97926681079912863791333380) (lf 7449960551) (lf 11274838056)) (node (lf 954846693886673028) (lf 6107619411) (lf 1007723) (lf 15033172035)) (node (lf 1335331) (lf 53332555817045) (lf 3457321) (lf 138554572243056)) (node (lf 11745452199) (lf 125909249589412) (lf 3441021) (lf 11745452199))) (node (node (lf 927837191354318982) (lf 647245) (lf 1085498367919390896) (lf 13087703092)) (node (lf 10330320810210796666888) (lf 121510599237843) (lf 1153060609606779068) (lf 15033172040)) (node (lf 29139809902597) (lf 139103322218715) (lf 3522881) (lf 29139809902597)) (node (lf 3557187603) (lf 6913040425) (lf 1490951) (lf 3557187603)))) (node (node (node (lf 1089541) (lf 100617260679318) (lf 16040960235) (lf 15435874311)) (node (lf 3422740499) (lf 14027432133) (lf 1859763) (lf 15033876576)) (node (lf 119857371898002) (lf 8191327264458147414166) (lf 3514795) (lf 16912449615)) (node (lf 127005875364007) (lf 1585320401457348640) (lf 3211615) (lf 127005875364007))) (node (node (lf 188423) (lf 1597507) (lf 8389501005) (lf 13892780056)) (node (lf 46732801155093) (lf 53331750395977) (lf 2039929) (lf 16107651184)) (node (lf 270353) (lf 1008925627905638552) (lf 3408153) (lf 126458870415456)) (node (lf 129205167022243) (lf 6913024035) (lf 3252619) (lf 129205167022243))) (node (node (lf 684626317392527492) (lf 954875284410613892) (lf 1080995317913600174) (lf 13892911144)) (node (lf 1252047976952643590) (lf 14698586323) (lf 16980598971) (lf 15435874371)) (node (lf 11476967587) (lf 6241869909) (lf 3522861) (lf 11476967587)) (node (lf 401449) (lf 108203214782563297027211302) (lf 3359103) (lf 401449))) (node (node (lf 3288473609) (lf 1695949) (lf 974931) (lf 116560312827956)) (node (lf 1261025489527668744) (lf 119311307415701) (lf 909407) (lf 16643981384)) (node (lf 55528894275589) (lf 139103322218701) (lf 3227975) (lf 55528894275589)) (node (lf 12148170899) (lf 8121016393) (lf 1597447) (lf 12148170899)))) (node (node (node (lf 4630618117) (lf 135252212498582) (lf 15772442795) (lf 16643981319)) (node (lf 14161240211) (lf 15906611405) (lf 991351) (lf 16644489336)) (node (lf 1279072873855795220) (lf 9076798001593970114710) (lf 3162383) (lf 125358553464916)) (node (lf 26940786647049) (lf 141302345474257) (lf 3473761) (lf 26940786647049))) (node (node (lf 1368199) (lf 811075) (lf 139104396091621) (lf 125354526933016)) (node (lf 99516071190675) (lf 101553310987325458780586000) (lf 17181909238) (lf 1597512)) (node (lf 6509830169) (lf 14967087323) (lf 3522841) (lf 126459138850916)) (node (lf 3288637453) (lf 15772475619) (lf 3449251) (lf 3288637453))) (node (node (lf 5167521805) (lf 963883583311200390) (lf 13577312605488510795824) (lf 125355600674856)) (node (lf 118208171548823) (lf 14698569875) (lf 1711436586065690716) (lf 16643981379)) (node (lf 8338730055520019054755) (lf 68725987057741) (lf 3473717) (lf 8338730055520019054755)) (node (lf 7583703081) (lf 1108016365720846502) (lf 3506559) (lf 7583703081))) (node (node (lf 5436219409) (lf 1794255) (lf 811091) (lf 126455917625396)) (node (lf 119307280507017) (lf 972894631594852500) (lf 141304224686305) (lf 14362001487)) (node (lf 99517145063557) (lf 1826911) (lf 3178833) (lf 99517145063557)) (node (lf 12550824099) (lf 7584129097) (lf 1105992) (lf 12550824099))))) (node (node (node (node (lf 1335429) (lf 1387137825643986964) (lf 8121098313) (lf 14228185172)) (node (lf 14027071633) (lf 1053962173398220994) (lf 2023651) (lf 1491011)) (node (lf 1269787) (lf 12618104422856248672278) (lf 3195139) (lf 15302516836)) (node (lf 1026913085091496068) (lf 12913153249393756520526) (lf 3490133) (lf 1026913085091496068))) (node (node (lf 13221568645) (lf 9224218816401005428890) (lf 7315742821) (lf 98966247473176)) (node (lf 3556941843) (lf 778319) (lf 7986798679) (lf 1523791)) (node (lf 14966595743) (lf 123709622509721) (lf 3457297) (lf 123159664394326)) (node (lf 96768366002340) (lf 9445746397716005126304) (lf 3457381) (lf 96768366002340))) (node (node (lf 40133852274697) (lf 1613893) (lf 1135037413930598604) (lf 98967321215016)) (node (lf 117110136316053) (lf 5839167571) (lf 1024123) (lf 14228676692)) (node (lf 123156108132504) (lf 14698569883) (lf 3440925) (lf 136354877866086)) (node (lf 11879702699) (lf 130307497435301) (lf 3375485) (lf 11879702699))) (node (node (lf 1695889) (lf 44535120437257) (lf 132507057660081) (lf 12215287860)) (node (lf 7895918115861830975622) (lf 1531270608053633044) (lf 141304224522429) (lf 1695816)) (node (lf 55528894275619) (lf 8389369941) (lf 3408193) (lf 55528894275619)) (node (lf 131953275027600) (lf 7584145509) (lf 11275395112) (lf 131953275027600)))) (node (node (node (lf 1597587) (lf 103366241173652) (lf 1925227) (lf 15033491552)) (node (lf 1543675923) (lf 7315529805) (lf 2056403) (lf 1695926)) (node (lf 120409073901723) (lf 119311441649815) (lf 3350935) (lf 16107823216)) (node (lf 100617059377319) (lf 1004422578034032798) (lf 3424599) (lf 100617059377319))) (node (node (lf 13221798021) (lf 16912982202) (lf 8389533805) (lf 13087473688)) (node (lf 3556974613) (lf 1827023) (lf 16577781975) (lf 15033909344)) (node (lf 1318945) (lf 136903762026649) (lf 3277079) (lf 136353804124246)) (node (lf 163834346430498) (lf 7181475939) (lf 3457393) (lf 163834346430498))) (node (node (lf 92918464454789) (lf 125908377247941) (lf 13503521126143666995278) (lf 13087604776)) (node (lf 1237015) (lf 5839151123) (lf 1007707) (lf 15033983072)) (node (lf 2885984291) (lf 68725987057755) (lf 3244331) (lf 138555109113976)) (node (lf 16040452267) (lf 1062975421309026468) (lf 3473789) (lf 16040452267))) (node (node (lf 1187857) (lf 745551) (lf 1153054011731607728) (lf 12080185396)) (node (lf 1261025489527685140) (lf 119311307530437) (lf 1139548160517701820) (lf 15301640264)) (node (lf 55528894308389) (lf 139103053766869) (lf 3547567) (lf 55528894308389)) (node (lf 12282405043) (lf 8121098343) (lf 1491079) (lf 12282405043)))) (node (node (node (lf 2483101701) (lf 135252212596902) (lf 15906726059) (lf 15436144742)) (node (lf 10134659219) (lf 14832771277) (lf 1728691) (lf 15302312036)) (node (lf 2214764557) (lf 9076798002144061571222) (lf 3547567) (lf 16913129596)) (node (lf 6715398561535624495238) (lf 1585320401457250336) (lf 3375457) (lf 6715398561535624495238))) (node (node (lf 581639) (lf 565315) (lf 132507057873125) (lf 116558433779736)) (node (lf 3556941829) (lf 62128917192777) (lf 25233924214) (lf 16644522104)) (node (lf 6509830161) (lf 1117015867454570648) (lf 3424537) (lf 131956428636256)) (node (lf 128654538793122) (lf 15504023779) (lf 3375481) (lf 128654538793122))) (node (node (lf 756683911430455428) (lf 1026932878448541828) (lf 1076488969238724782) (lf 116559507521576)) (node (lf 87421443301523) (lf 14295916691) (lf 16846250171) (lf 15436636262)) (node (lf 12013838499) (lf 8389369947) (lf 3375413) (lf 12013838499)) (node (lf 401425) (lf 131407143526599) (lf 3383707) (lf 401425))) (node (node (lf 5435957257) (lf 1679555) (lf 974899) (lf 117659824472116)) (node (lf 88520954929301) (lf 121510330671253) (lf 1720442135784570974) (lf 16912449608)) (node (lf 99517145063587) (lf 139103053717709) (lf 3195211) (lf 99517145063587)) (node (lf 12550856883) (lf 8121016361) (lf 1105987) (lf 12550856883)))) (node (node (node (lf 4630683653) (lf 1107986125593821334) (lf 9224444023324234498218) (lf 16644104312)) (node (lf 7748434236364146507923) (lf 8707854109071898083468) (lf 8121147495) (lf 16912924796)) (node (lf 1279072873855795212) (lf 123709622509781) (lf 3211535) (lf 126458065109076)) (node (lf 10920688686960707141640) (lf 141302345474209) (lf 3490145) (lf 10920688686960707141640))) (node (node (lf 1630343) (lf 1614019) (lf 132507057823949) (lf 126454038577176)) (node (lf 117108257235091) (lf 101553901283135817486237712) (lf 140754200477912) (lf 1695811)) (node (lf 6509830161) (lf 14832853147) (lf 3195163) (lf 131956697071716)) (node (lf 7315267621) (lf 15504007331) (lf 3506553) (lf 7315267621))) (node (node (lf 9664831620) (lf 1035941177349128326) (lf 141303419363565) (lf 126455112319016)) (node (lf 118209782161559) (lf 8043744303020015894674) (lf 208915598884972) (lf 16644595832)) (node (lf 1351717) (lf 6510321741) (lf 3506485) (lf 1351717)) (node (lf 7583703057) (lf 1071983720075411622) (lf 3539327) (lf 7583703057))) (node (node (lf 82209907429036952849055752) (lf 1925327) (lf 811059) (lf 131953475846196)) (node (lf 720660063086346376) (lf 990909030104334484) (lf 141303956250849) (lf 14362992726)) (node (lf 125906229469349) (lf 53332690034775) (lf 3342673) (lf 125906229469349)) (node (lf 12550824083) (lf 7584129065) (lf 1695751) (lf 12550824083))))))
set_option maxRecDepth 524288 in
private def p2472505 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9ce1548272828f08fc0a34519806614623b1c2450ec5098612082608eb30b543ac441383ee104a069c03501a50b4611d82d0857f0a8c15f424d846e09321c3c2a7070d012e019804a84b700dc12d42bd85460af206ac03501a91e76256879c90570abc4154255847e095202bc03900ad015601c805485870aac16140e78076039a072c03b01c903a601d80e8832f00f40cb4199807a06621c6c2af07190b7e12182de84af08fc12b4455856211521c7c2af071d0976120825c88af0ac422b425f8482097a43ac1cf10e904ae157812a8f2b00ec3ca488f8d660fd435245238a46018a18dc3670635175e0f681eb02da1422283c507000516ae263849d0b9213722bbc0e10431120e2eb8482889f135c111427384e6113c2bb85c50b5522362ea85b6911712cc07182188fb31f6410245878b0e08222dec5bd09c121e643c806d03ee00ec01e821490f31aa443c487f8c4a05bc31e42638726098c182431b817221fa18ac31509120c6a2d6c4c709c1148e2d6852291131abc1c186ac910f0b1c17247fb8432085c06d87fa8297131c0a5488582e605a432e4883910610341fa865e910719441fb86f088df0ac4155846e91030b1c1844871876e0f6a2adc87108ee156a43fc14b040921c625b875b10e121f6263849d10f7172427048798be601b22adc20508e6052e2ad814b09c121de067837d062d21d620d81b690e706041e54871901a20ca437c2cd06fe0c12436c5cd09b915c62da85708b1f033c1844513872a144c2c7486b890a1104274486986320c6c16c838c8efb08142e5c77d05c9160e25b85b90b96160c05c87d910650cde17f830105a60cda433c36109c12196057885e8af715ec139486381e621863b3823290bf03d43c0c78104091d661b783488b9317243ac84b690bb216440884e090b702d407a485986b20b923ecc48105c916f640882e48a7b0c9425f453b8fb214ea29bc5bd0a6d145e28b853c8a3f147c03148578f0203d20e3c1c7037121560a982168a9716f42a54853816204ca428c4f90979213e15b83988af3038410d454d8af209ca29cc54d0b6214e2426c0df0631212e09e80ee909309243ea484784920baa099c133108b012407a4843866212fa420c0df043120fe05a82e6906720cc25b483d8316085a41dc5bf1073168429d4763891a0ee43b184e88ecf1d9c29b4821876e208241ac829030220d241bc1ef043520d60d483cb079a0a6c01382548b6705042d948338eae0812401c49904520b540948114828f051c2758299100520c609e87b509bd20be05a82088b17175c2c5482d830206a2415c127010a01b2414c18104a60f32413c49d096d209622883bd07b5208e1c482d9062520860bc83ca83c30784036481f886e0ee41e4481d83220f8240dc0c505f9200626384de829716f42e6414789e213b421c8441100101960a38065029504ae0958345071920661638306902f02d4102848105cd2056340816f0e81204e39084fd0e3520462e685858b7a1612407c44d09ed203623d84e090170b241a982e8901312cc10c480787760f2a402c57704e51ea60bf82108ed31da425b450f8a6209cc287857a8827063c10a41c58f52046a0d7c1c1038a104c0d7480389a2200626982868fff06ac0a981ac8ffb0d641cc47fb831e01b23fcc77d05cd1fde25684c08feb05e40d44261807e09823f9c3b7079115162e585448fe310f41e547ef894212da3f6c12702891fae14d829909d1156610485118a2215623d4c7730465098613084c08ed31da411945118a221ea23f4c4c70866137a3f3c35b02411f9623c84e084c312a425582608fc7121c1e547e1890a08922a9c1c50aa6137a3efc18b03f2086a3eec48b04391f6e0c581f904291f662d085d08a93145c2a445538b9e16c42a947d782ee08323e7c35b0f9d144e289859a8fab0b1c17347d386b60baa29fc5c50a7d15462e585508fa307d405e820e8f9f0e643d5c7ab0b051f363aa85668ee71dcc2a247cb89f2130a363c6c700251f26337817f0ddd1f1e16b809e8b4b16f42d246a38d4617cc00947c5895212ea3e1c12b02291f062558321097d1efe03182730a3e17142bb437b850a0dea3dec56d04651eee24982ef07991ee61b982fa8f6f12a425e47b58ee208ca3d9c56b0b3f16842cf47b1865e13023d7c3950f5b17243d5c5cb0b311ea62b382328f4f0b4c18c47a583ea030410747a383b208ca3d0c35b0f3f04e41ca45d58bae17523cec1ef04311e6e26a84988b7716f42dd479985ae12623cbc3b707b91e56094809b01c91e4e1c183948f2316ec28985690f1f07543c6c13104651e2e0f787898322085a3c3c5bd0b1d1e1616a84988ac3145c2b0478385a60c4a3c0c5590b9614d23bfc42109bd1df628a855e8ef702fc16b82fa8ef30d9c270477782be06b22d9c14300d9120e2d984828a33018c025851d0b861462292c0630a1e14923bac1690405161e3ae85cc8a2b14542c347738b96159a3b8c5670edf172c2e4476d865e12fa2d4c5d70b511dae002800d030d1da62dd87678b7a15a2285c00300c6141c2e2851e8a13000c28585088b4f16c42d3456d8a2e15b23b2c5cb0b051d8e1b68375050d1d8600182730a1216d42bc475f86e613a23aec5130ab51d6e2e487598b9616e23abc5b90eab172c2ac475382aa06dc141c28300251d461a8837f0729) (ReplayFast.packedGroup 6 0x14dc3aa8569041223bc46a47fd8ffa1ab2172c2e50b311ff625687fd12be1aba3fec9590c5612b4260813d043a1ae419086a50d560adc1ac87fd0b321dbc21784e292bf0c942604959895a25644aec3310981256610e86b90fee0cbc355832912b21a924adc08f01a5256635682c70d5e0d6444484c7094a13842e385cd0ba2162c2c2859f04c60b8a4abc4590a05255629680d292a70d842d6495183f212c40c9821e929f0adc1cb431386320c4c096809701c91ef63de85a290d30c6443484971115252e450893992720f224a4c0c705f524b624a8218843b087435248b783be08ca10ec8b7129213e449686b507fa0fc4205864b043a1aca3d5c30f07c1087635883b70be6252c1f0825d0d0a0c3c10e44cf8f560b8a266c4cd099d25361638304929706443424949925a13024a3c13f0465251616982f8899f133c3df494388fa0f0a14ac3c9052a250623884690396115a49fc1d5046524f624283c9079624ee3f58939805e095249bc0c7045924d6269836f09d90b963b282e4926704f4119493189a213aa497c4830aad24b62568684925713ec29e491d8d520dbc48e492987960f4424382f50981249e14c83d0924b05fc108848b0979248e098886183aa218442244e7895a07bc10784e7097d24861db83e0923f125c17d491d86ee1f8248dc2ff078e13ba48cc4ab06421e0a367c0b30ab208cc00b86ce83c707340ad81b683c3078c0f0491789fe12ea48ac7550eca205a489c6f71223211429b85691165211e423873a90ef20e42cf80ef10ee0e52423c8470ded243e09280e4921b0be417d80ad805a095a021c043015a03d2485c1f903f608fa484c0d10a15241e24982fc8f6b1ed42714905894a0e0c27b490389520f841ed81d183a2065a422c0b11089240647d84e091ff07bc10848fd911a12da47dc5cd0b0a0b8a47cc35910f51e362e9856d0f1923de0ea8830876315341d8850891eb0d9c43e48f389620efc0c983dc91e310a426f48ef83b623b609d8232885b0d8c21684dc91d708ec11b82e291d31c1436886110f7d1b8e371864a91cf127441948e582761432471c7170022002400785f691c3103437446e38dc6237e20686a491bb10f42744895912a236e21e84430e1e0044004800f0025225639f870708820044004889491b3033c10c48d78c36153246ac1eb03da05b428547918f22209a469c13707310d361a68394806700d401980f291a30a3414582ea919f090c122849885470a8c153839685230b9414882e6919b08ec11b82e691970e0c06a48c985520a9c27b46e38dc6192a45ec655117914f6255853c917b0024008800f0b411b8e37186b8908b04c442246e38dc622f2463c44b094613da462c0cf01dd230e164834d05c922f6321872303aa04c405888bc91831c4c27884ed087211042698758917b08cc2b48537117922fe252872e917b211437a48bb89a210ec27746e38dc61aaa3e6c7cd040522e60ee87750eaa159c3c648ab806a00cc07840e381c60c62429c1690ab11b8e45586e2908f02c41ad884710a51b8e31588b50dc5211e29a8765108d22de34288b5895a12f2459c1dd0f1922c6221843b112319cc44848af812e039a456c68f0022002400785c4915713e445386b49153162c29948a788161a92071c0e3071a0c4a452c0b106b60b92451c16b0e5122861db83ca913f02c4425489d83de083244dc3db07c2074422a4899827208ca3f0c0090fc11d660048758912f102c37a4895801e16ba449c2cb05c92246008800f0012170a402c0b504091f86008800f0d451d66008800f0be91b8e0ea8131046615a429b80b101ea012434546df895212ac39546db876e1b5e1e683cb0da70a6c12a46cf8ece03d2365c4a90d8f13e425d46c386c204e408e46c18ca6193428546bd891e0bea344c6cd0e021834285466d817e036406b80ff0826014c036411189b204441c48348862b0c5418b84af04bd193e1dc84988c5f07fc0fe82808c3707ac0f685088c07136430182248117013c045410b89161f8206bc1ff05ae035c085809e8c0f0cfc26c860703fa089a309c48f05f9182e24b82fe8c0f1364140860303fe089a1efc3df090e0f8a301c1110501180611f82fe8bfb12c43c54261855a0982009c61b002517e6307866c8bef188c32745e38bc618ba2fac61f0be917162f785c48b8717ac2e145e78c0e1b1a2dac60b0b6916c630b85b08b5f184c2d745a18bce16822c8c5fd0b2115d62698758850f180c14345638c0215d2018c0310ac5090601f8240846b17dc11a425d855a097212fc2ad04bd1606301858084b70a9411c825a850f17e4143401180220a1a004c009050d003e007828680271b6c009466d8d9e004a327c6e3002518be31780128beb1b7c00945c58d12004a2e1c66d002516d636580128b631b5c00945af8da6004a2d0c64f0025164635e80128b031b0c00945758d82004a2b1c5f500250a061408012848309040094235846a004a121c243002509de13b8012847f08fc0094245848a004a001c563000514c62b185308a37158c28d42d18b6a0b42296c5b50a5915be2da85748aab171440245078b8a141a031c5c300c514a62b785548a3b168428e45278b42164203fc5b100fd14862d885ae85a31604168407f8a4e01fa28ec52900fd018e28e80628a1b148403140038a1a000a41ac0091069)) (q (ReplayFast.packedGroup 6 0x290438984ab09fe12e437f8703106a06ac0d3806302f20f1c37d858105fa02fc02a4a4180f628d651a870a946f01ec3858a31146d28fe387807b0e1609f413f8a39112928f60f88222947707942374a3987d21c4c27c8a30946f1c4c51ac3f50dcd28ce27f870302720d843da4a31916a1a3a517c771100127de4fb873c945b261c4d84a2b864a26c2514c4b10f71289e2528676944b072c22a48eb91d602ac2834a2387fa19721f2c9b107c928863288a15942a197a50fca1f0e7a0fcc39f4a1f87da0ffc3a24a1d943a0ffc20586ee943b1cfc20286f2943702bc098855894330ca44d84a1789d60a742764a1587e21982406c7550ede2034102437b84f60dea509c36f06ee22b2449c0b70c35029605288928c17094c3054a1182e2186a0b5c43302d6154a507c17b0425283621b83ca889f105c2274a0b8a4614bc06a4a09832612a40fc821693530124079495d86ce0b1c2de48e3895a25723dcc193042d19b60b681630a110c4e21f843711c503961698783062604b44ef800501c9180e198896c8afb124c1e4425d8952097214ac43f052915be005866c8727002c30142a985a61ee2131c4b1135101ee15682b107bd018e1ac84c709c2171c2ea89050b160b1c2528383060a17342c282e30ba2167c1318819055200d41ca839300f614342b7825b0516018c2be844b057d0c36166830c929712cc4a5499585462652503c4b107c50dfe153837e921300d448440e38966038a360c5e50d8128162048896833322d40cc484d89662132088c2db022126ee25689ba87bb12cc1ee49ed896627b246dc43d0fe51f8621d88da8d531aa43f047598e261d62447c88f0d6d035e05f80d68763135c1d8425f807e097a35bc21d0d6d14e60798539033d0e3e19e838e9407121c36b4985830626141e44a01818605f410849ff82020206040805693fb122c10849fb86d60dc400847818f0203ba4fcc3f10cdd27de1f886ee93eb1c8c169872e8c0707fc00680050c0527ce0fd85f493e3064425889209297187c027825f13da17d2444c43b09d510660c0825307a109761db83db113609ec20a894a83530edc19a825d07b6226c20c84150792094c4444083810601540d4492583ee063c10b46d3809e06b20ccc4c3097a05fc492848700460f341e582f50da5008e003802312c200b40d683cd03920edc0cc49878956261a12bc25705fd1e663cc88ce93df028417249ed85b6038418e49eb804606b2187c4ad061e1302469c2b911a527a63df89e785720e5a4f2c4c709ed278e16b89e1092e08424f0c17702fa090a4efc2fd05f60a6412b49dd807600f410d49db834e00940d5483d83f220f24ecc4210791275e0c8821a825310bc400409b813604a24eac18103590b9609c835b05c91f5e0f987d693a7079c0d649d18162270a4e7c22b0439273626a81f1045608924e5c17f0fe1272639d84f90e6d271e09e8578938b1dbc43349c386ce16f228cc72509f21c82125c24b0a31270617d82f9018208fa4dfc58b10310b961728394937b08ac35b49bb89660e0c39741298252039a3dcc31f0f710e160fb8218861b162c252838501a60c324dcc1f9048126de00680050309020e0d38083035126a60c889a9136b085c10a8495007609741f049b3817202bc31b49b1807e09721ebc3d7134d26be1c189ad827226ae263857986c21eba1f1c1fb042d0f760fd8578861f06441f183dd061e125410d49a9898206444d3830f0429269e0c889a587c2125410b49a391ba0d2c3be47dd899e0e4a20dc1f709520edc1f0889b07b6064c26b84150836126445083c9045202740178242842b1f7410a49a185a60c7c1b9890c933f1c4c21d84430eb12676389844108721d621d8c4d509b2238a1a8c35107020e521d7c3af0761266e06f84b306461e9a265c357099526661ad8582932f06440d58105020604940f049958732264e03e850c9323087435b84010d49263e0c884b1042d26360538204931711441de83dc9313087435b84070d4901ce03b8073072d261e19084c0930b095413d829493070b4c19082fa91e313244784981886a1efa4bfc2330ace1dbc1ac85ac8fcb1dbc3b283590fca21624bec259061525ee2c5830a92cf08144b384e092f304f41ac839492ef0b4c19084ab12321e9c189812d05f60e3619e838c92eb13fc29e497386a61efa265c4cb09c125c627084df05260d3c2a6421d843a1a124b7c4a90981251e0ed894692db13fc261437f86fe1efa4b5c0af0262215e42b820892d312b43b6496781420d2c17d49658412080c059861a903b147c28685070c36028c10247fd86b2172a10ec21d1169172e05a85cb0ba617342b085850fb1172e05a880d09c2201423c85ca87ab06241ea47f98ac205cc417421d843a1a922f9c7f90411087610e86af09fe1ad43fe8303095a17cc12e89650c960fc41fe86b30d620edc40e4965843a1abc27f840b0d69258e19587f691130bbc4858498843b087435c83611111256621184c909bd175e10485d7040921761ac885c91130e443fe830312b218ac10e86b9111204f426387af8f5e13823d6c7ad09c12586011802b03511ff6352821d0d721ff435a84c712b218ac27f86af027a1ab42f886a70fee0c84355835909c2174c2e8856d0a2e167c119839900fa1434296826b01ea03cc05280d491ab02bc42f80f50a6a) (ReplayFast.packedGroup 6 0x16c251bc37506da1d62504c517019e03ca4fdc0110b2127ce0fc89f293d3103420486f2807f00ec01f831893b300ec01e8214934f01040d6499782a6065a4abc1d9126524a616a88bc81cb0b4c072831890cf11cc433405580aa27ea434c05510d122e602a899683c301540f0400980aa0022007c055001d15be02a856e8023015400847fb80aa1fea43cc05510f1051e02a81468ec701543b145b380aa16ca036c05500d91f7609583168e2702d442543dd8eba17343f440ed87ba127425187470dea1f743a7847508ee03b4402855f0a2a1bec389874081db12741ee87dd094a1cbc07684770e4627d418f80af040a1adc24e869d03ee1d3c251874709361d742e685ad06960be444987e90e81224e1db824f0932135c26c87588fbb127435b849d07ba1a743ee849b09461d1c252872f0dea11d423b81f709aa20142af8515107e1bec1238741076e1fcc24c82d9133d1f7624e83dd094a1cbc39180ed0936128c4fa869d0e8e0804449874b06e613f4460831f0fba08b2449c49d07ba1a7425289f509461bd43a386b7093607dc26a8499076e0ff43a040ed893a1adc24e83dd0d3a1ce40fb80af093a0f7407686630d3a04f42518747032211dc24d82050abe087c41c88c490bb0be401682fa8fbb07dc26a8499076e0ef4056846186de0ddc3ac40ad85f20bec3f580ac87bb0f743ee84610d3d1f761ee8893094a1a4c1908691016a0c943ee869488c30f7444984a50d260c9434a83210d22128c34c84770f6e13e445c869a87bb224c25284a307ba1cac19083250e3e1cd405a87dd08c21d223eec47508e62172230c4a307ba224c252872b064a1cd4190871f08ee126c25e84f9027a14443a243dd912603b4252849b07ba0c9451589a70cb10f761ee89e90fba224c24e849b13b2129439387fd0e610f764f481910fba224c3db895712520c8418783dd0e4211844ed8a090bcd24a64f48191094a126c494871892af255c3db49e98fba224c07684a508ea11cc32c865b0cca0c8432b80b510b9276635b89a383220c3c0fb83d70dfd1f7624d849d0fba1c5e0c88717042d24a651689a48fbb224c07684a508ea11dc32c865b0642195c32880b51252198427c864b09aa268c3ee492981da224c25286590642195c23b88b9827a14460ec85111009224e24d84c090cb13fc3e24713876e1c4a3eec65d0fba1bea1a1c343093120c623b814b8296080a0d4c3b712de261c51681a9102300f41f047ab82be228237fc7ab043503b624e86ff102202bc076481180921bd2076c477040a157c41c849d0dfe1a7424d813101da1adc06783848dff1bfc0248477026221923f1c5d30ac21dd2389c47508ee02d4402855f0eba14542e682e71002091c4ec46ff89461bc425286eb0dfe1bb419287c509fe1c4c37947dd8b12158440247cd855200b406547bd8e82101437a471783ee1ada389c47711711c3e17d802d12151c2e0ea87028dff05a437f470789e61eba37fc0af0dfd1c0e23b87cd04651bfe09e81d50ab10a361ca828d072d1bee124883e85570adc12482c705551b9e25487b08d7f0cc4347c4fb097d195625981f7108101ee067821480d7096418240558d1e01ac385805507e21b9a035c06b00f61952339c383103118d60638a348bff224c104406b80d61c4c20480548b0319b430d80ab04090f8e09e81dd0f7a253a158c2d704850abe163838305c90ab6124842b05c6204426e42ab86b61f720adc15b032d0a860ee827582d2286a035c05507e6015438583e307fe1c1a02ac2750e0e0154347807b0b021c2a033c04912d5015602a870f00d6019c15582b1147d09d603380550e1e0aac158846d00d607943878a3705620aac02a846909fe1c0c27c871708da074c13a82a10ce605fc3f183cb0c6a125449982110ace028449487e50df50a863878a3705620aac02a846909f21c5c23684ff0e06074c52186fb148a0ab415789190dfe0e0c26386bf0bfe0a84260832f0dce18d409e893310621ebc2b58429086a0d3c2cf89e8948b28dc256868e94871ff403186350dfe29062558a39865213023f1c17f07960f443f184950f6228e41084a3f83ca11b251dc49d097128de15882ab00aa1c3c236871300d6019c0f28a370dcd28e60618254946f1a3c03d83f50e1501ee0c8807a938b12dc4e285b8946b07bc1074a3382721da2518c4b3108111be03e87be888f08ac107427f827e149213ec36110f9015613e871300aa09fc201870684ff09f43898055055a0ac41fb868f0e1612c4438427d80aa1084387827d04fe111c38388950626066c035806703ca0754519846e888f015438783c104fe09d422384f9033601ac0338a3a8b030fac373405580aa19521e3c1d70f7d01561e380550e261a3c0c88a34897304c43b44055878e1c3c13e827f00aa1c5c44a84f90f6e28e438543e3855a0ac4254887080ab09fc13a84db088e1084518880108ca13fc2e987030a2e0f8c0d680550d1e062c2c08051004e18d41e6813d092a0106256804111b203ca02ac68f000a0ab403382af095a27b426086ff00c61bec197805487c7108440085c70b160ab415781530302160434786e7032212b44f681fb0e161bfc251838304b2236418543c78e1e09fc13a8a3f0e2e111c1e384b902f206042c083e30d1d12e65208713146211940d343c7946e1194244848700ce))) (q (q (ReplayFast.packedGroup 6 0x29e0f680a710652a964ad80d3012a20ca4a6c38312992a8e01a803711021822546c2ad151a2a8413e8664954309f420686f6951b0ab454782ad096e17042b0856d152e194c32685e502721da40eb81d90a1a19842ff815f151a22122ffc5ff04052a5e0ea8898951f191c2f9c40d0cdd0a6614c85f291f3131c47c45f391b610f412a802f11410ab625885f303de0ab40c883dd106e036407d884195120842156c5f3055a1ce409c81ef10821c8c19180c7041e1cbc1c189bd13561d3a420c1ef09620b844208332950702f406185f4855b0ab445a8a83065e286419484b1151e1c9c376871b0e760b1c263836709c217342c282e3048e092439983b70fe6117c1ed4a8f94322a0c1978329151e2a5c38c8a9f935e1c9254bc329099e196454b86ea899f0e0c16380630dee1d0c09c835b0492133c1ca4a8f916a12c444b81ef13ba0edc1ed845f11421fcc0c1823f05cb03643ce42ad94320cbc12e832903de0b9439386ed0e361ccc39b82c70e2e083c4e7873b098e0d9c1564717896202f406180fb0bf2064c41b42e5865e0ca40f787170dd61ba41c182c702720d6c172839501421664107876f139e16b437b471794320cbc12e8717143a195a38bca19065e09741948a25151e1c5c32c8a97880a1ca2547c1ef139e083a512c0fb0f391c5e031866508161d322f9c4b10e2e17ca4d2c1f7042d20660c884b113491eae1f083df077a28921eec19109620f722f9c4b1151e2a5c19785f30cf219dc33a838302720d6c1ca85970b16206406783850cd117ce1978a190f561c9c32d86ed0e360b1c05c85f30e661edc12e84f90e762a76263895c8be705bc12485f28f570cbc50c84b115322a744d787aa953b0cbc2588a9f10a22a7254fc73115221c9254ec32f143209741978a1d15312a6e1c18a949533196432b8a9187062a424dfc65900c6195a139c27309ed02461c186e10c421c5439280910aca162c46c8818812307541c18233027e086404880cf137d1eae26386090dfa1b24375871906b2101427087290ba20edc3db825d0b3e0f6c469845f0f5602ea54bc739151e1cbc34086630dea0e0c30e86dd0e222a5609c81d502d208cc2ac85670ad602dc3aa859f0eea0e5c30d82b90a192a4e340872315230b1c540409182d2155c048877490a70754429450b8172131c18d84810b7902ee263835909c2174c2b082030123082404881eb0176142a547c3290cc60ca434083290e720c8c3918a8b83aa05a45454a8d887a2282545c139017215624f6c2db01c2027c09589ec951305dc0be85f4950f08440be89de8e0f04f423983590e0d1f760fd82db01c21f7404f4a7b8fae083c53d820c912f0efc44b4a85894a1c62541c4f91169289e0768a2694a312540c8883514a12a0605c82e494ff0ddc539c009002229ca53ec02d079d03b624e80ec9037094c40d4a7b805617d23dcc9f30f7217d253cc4a50e5929de251874894eb12943984a73801e178a538c08908d529b61b88758912f064c1f047f583161fd20d4c64f148503b60d4869d08ee03b4314849b147120c634d840b0d1520ae251869888ef129434941a981da06a423b8643094612943a3872f102b064406f82148e17064410a4703865225ba23bc0ed08ee1c0c19487f68e0703b41318a6488ef126c53381910e0625bc1eeca19134906a610084770352198c385882b0e9e20c43a0881507ba080a418c1a90cc61c2c415874f02d211dc101875d0b9a200421084a30e8e0edc23983cb0fe600bc4f9883106361c8a418c4a50e5e128c3a3849b05a6224c35b482b8f7a03b432184a50e5e0c9c25187470c3e126c1db889710621d2c27e843d11b62284017825506ea0b0423883ab074211a40e5882a90630dcc387894509a2134c521470b8352198c39c870b0e9e0d840b488308e1706a439c870b0cc529ae20287408e1729ac3de84a30e8e10f41db83cb02be04e43854a6b8cc61f8e44b874a835306a43f18a6b066211cc23b84a314da29c43a4825f13360c6c38f4a238cc2288c3284a71835229ac537c33112dd29b64b78a6694d703b453284a50c720c944b747e3835203b424d84fb0a7a1a3c1988703894a18e20d4c49b097a03b424d8a6b093606a4281870314721f8a47dc8fb0b5921fe3a184050ded1f8e252849b0f621cc432c87270e320d643f1883102de1ca23f1c4a5093625bc1db832f14320f6c38c845f06b222840af88308e0703b4312863b0c8a129431c89870fc506a627c849b14de28e427c81a9094a1964393872d0e5207740b78702835313e4076849b14da25bc0d4887f14df03b4531862494db126c535ca6514ce0ca4534c0df04be21a2533c4a3094a1caa532c4a30c7d21fe50c825c835325bc19781a88fc718dc1ac883102be21fc450847708421f8c4004a638c82298620586308e0704e43814a5f94861fca2bbc9f30aee17d202ac36b00a9297641c80ee94b71ff43114a59892a06441f089db0f05295e1db882914a2126252ac377148d294e529873f08021bca529c40707f61bba528c1910f062482527c18f00d9293652183cc93730b6c24c478383f626e202ac371063e0154004800f04821e0a525c31f14862512524c009001e00442da470f86e60b4c18f84990e1e2512523c00f001200442fc4a4580120612521c253049e0a1c0078011047d28fe00780110012) (ReplayFast.packedGroup 6 0x1d02293c1ef09661f7c54189ed1081034e06985be840f023410381ef040202441568333018e143e108817f059f0b3c237c6f108021cf2167c3f507d21f22103c1ef1011034e2cf87a0811b0ab454f808d0d021c4436e861d0e8e1c8c19186f51592034c06780d784b20e0c18587870bb611ba069c72306462b241c18ad70e460c8c56482ad0e8e1bd404886b7012b0e0c12c861d0e2203ac287841303ee0fc43a583830c3e187436e871101d611bc3ed8219090e0254297852300de01b406b85f507d61d040c087f0812b09644ad80d3012a0b3c18285930ac2081c1f5815f0fe21d02237c13907060964237830a80bb0e0c12c805d0a1f1774293859f06160c1409b8ac480bb04e41c182590a1e0c2c437830508f20b3c48280d3089a14ac297853f0aaa148c084835f00ba0a3408f85490b45143e09c838308df162c2cb8351026e0a343df84cd089a2412046c2ad011a11bc06780df04ca0e0c56a446f811a2a7c04882ad15420ccc463800b81d611bc132800b135a1d22005c035082603ac207800b096e16dc2dc85bf0b1617543b7859f04722b3c552852d0a1e0284419847b090224144648305089a09644b886f68a1f12dc2df859f0fb627643cf805101fe04bc151839713261da2237c97d0d6619a425b85b70b72162c2ea876f04721ae440085ad098e27945528293069e2324226850e811b0ab404680cf01be09941c1888e84cb11bc378872b027212dc2db85bf0b16167c1858265072d11be25b85b70b7e162c2ea859f04722b3c01b8307061611e416682a509ee04e42268769072e0a342374acf8dd604e409b8ace92fb1acc25b85b70b161a944be86ac95b301f4266880f0f7d023654f82ad011a231e1c18aa1111f1cac093c3f50dd50236156808d0cfa185436a87090de21acc0fb84b70b8216fc2b0859f027204dc4a7850d0e8a17fc10c815f090e1fc40b9873c811b2a7c04882ad15420ccc447840f0826002c09380c50fb60fd42c8400b896e16dc2c582390b7e167c2ea80eb001602342b780d7025e01b4151806f072e0a345678037099a149428688c70afe14b415f80d312f92b3e14682a30c121334292835109ee11342bd440f87ea19ba093c1f701d612dc2db85bf0b16167c11c87db13b20864244879f00a203fc09782a3072a0e5c146834b05fe094c128802f159e00dc56c8149024e048c2ba8769001201f420785230a4a15ec29782cd15b72a941834ad9810a06b2567c3e90e511e7e300834b0f3d2a8619186550d551806121860091d70b8455f899911d527b60fd89ec949f27645278214953f2a7c0fb86b7133219a254fc2e114620cca41bc9990cf9024641b8aa10e76131c0488a9f055a0ca439386ed065e1c6c1b3873504b213842e3858b1102033c3ce4aa181222b3c54fc8370cb60ab439a83f70e7126fe1b385ac906f024441b8aa10cc60ca4256832f0d6e2a6c4df494d8cb228d41c1864b045626b4332483781220ab454f84b5065212b4197894d159220dc1c189cf135a1c924a6cacf15b20e0c03187490dee144e12c813906b6144c4a64ad986521cac1fc86ea959f12b4560c4b515361ada54fc091055a2a7c5678ac107062b4c56bc9ad0e9d2b4e54b882695832a7c56082ad01222a7c5678ad315ab09f43984ad381222b460f78a30959f220c39180c7159b26f451a4acb818e0fdc38f483783de083c10680bd0186031c07d85e702a620da560c72f06461c8a54fc2ad15822a7c56580630e9d2b2e47c83f70e912a7e560809103de2a7c04881ef11f228c43984ac1812207bc5608acb07060b1c4de89ef041d2b2e0f78a9f94621cba54dc1ef0456083c10680fb106e054c5564091855a024454d450b86ce142a54dc65b0e6a0fe4376409195420ab404886810cfa0ca4256832f0cee27e433a867f097a13e4475c0630d0502465508a9b012223ac194832f153e2b22475c7230e9e0c8c0b1c9af0e5d024617088eb065226fc47586b703ee0ca40b184ad05c2018c04841638c121bf436486eb0e620d640b185ac91d71c4436e861d0cc61d3c1ac85ad0dea058e2e685d10b0a167c46980bb0a3e14340b1816d0cda23ac165885895372a841568a9b0cc612b44288a2095372a845458acb06520cbc56486f90c0a1b1454d86e895971c4436e861d0e461bd41918a9b0e5d1f663aa87650fb12b26397832f0e312b1e13e8724958b0b3c4aac9550a1908e611c823b0d920e0c1824ac389de13b421e850492f709644bd4037806a00dc1854ac1952e12da55fc67713321c62446c88d104d2af60eb823295430ab44414a978b8215b454b49b58cd21c5e4cc86aa855b12c44da81ef0f120ab4550865b104e26d438b860d0d9a1c042e085b90ada1dbc55b873b1577131c26f84e105262ae626588f1127e15ec09a8524956f28d455ac22b0d5d2a861568aa1104d2abe4d786588af304e42bc4aa1855a26d42dc876f155e2a84559c9530cc919ce39886730e492abe2e0856d155e03ec51a822b02722ac649f864a955f07bc2588218955b07bc4ee822b09aa28d405e80c3119d26fe4df8664951b269435749b5951a12c40c888151369279e4c886b087cb0e0c0c884b109ee112410b849507c904de09b89e6951b0ab45468aab8cf21c04366860d0cb612dc2e08561014e2a9c554876903b7076c2864aa9826a1432553c66d0bfd)) (q (ReplayFast.packedGroup 6 0x58a005c0fd00f6025407e873701ae2b541c1800b019e099206bc8eb0cea26645634095811a03f404a881501ae1cbc1c1813915261cbc1c184b10322085406c80cf024e165c1ca834b042e1ee424b885c824f0e0c2c585d5060e11e41f240d781fa01ee40a807b032212c44d286ac80f70e0c07e88150322209c2db858b0baa0f9423c807b060d025607e834d0966049c34087470e5e26ec54986f50c3a1b7438880d7012a1ada297c50d02e617fa289c3e90e55049e1a68717096603ac41385bf0b3e049c30a87090e561bc41c1813704ca029c4aa41278966209c2db858b047216fc2cf8127070600dc49641278966049a1a6c6a301fa023412f837b10060d34289852f1321200e340877587d219f2351c0fd011a097c1bd834d0a261c5c29786a30d611c5e340840f0cf91a8e1a6852f0d6e1dd424b81fb03f2206c351452f83ee1dd438886dd0c3a1d1c37a80d7012b033c04a4513911e1cba1a6c34d07062a4c29785130eea07dc38b47758706236413244e786ce0d1e3a885d30b59089e25681ef13ba031c273821106020bec01782d710aa090a006c1ef095a0d1c556822b09aa20b4006889d02b20554113460f8bfe1432304c97d0cf90f6630286c50df20f6439240fd81fa0e06256808d09810dee06f8868835f15842b6860881fb023407e81af0e6a196c39c837b0702183c39d88270c1a1b3438085c10b7215b43b78aba8c1f031c55b454f8b76209a1c0c71b070223d439d4381868e1aba1bdc1af15561ce20d7c0fd011a0e043a381af0a9e1adc0f780c7041e26f410884b10432085c06c8195032617d40178301120e184c1bd81b71005153e568872f070607bc258872302720d6c16383950b2e162c46c8306868f07bc2588aad04561354106800d000e0efc0aa8837044f126411382df868e0b7a0d7c381035e198a1ecc3d912a506be3408139127e159c3aa861d0dba1c44307854f0eaa15440ea81690eea14340f5805b035d0f663a885d2870303f404683d901422b4c32f8381017a030c0638837109a195a1c0cad301fa197c1ec83810cae031405f85a103f228a21c0cad3070120de25880df10d22544120452f906e1c7a1eccad307b207bc518894c87b32b4c32383d90cb21fbc2df859f0b8215b42db858b07061794329808d01d625c409c8397072a08cc03e834b0a460bec29782c515b525c656983d91532191a1ecc4b715a603f432f85b90ede192c5598647011a26641ec86568c131bf430486c90d410f6625881f701be087c3d382d307b21e6a07ec0fd0e720fdc32d47518ada1584350c1db0c1f2a9c0f6898c83b72aa40ed82328a1f0a343a887be81fb183c35b860f01fa0f4c046850f0d411e0e26c84988c1f07dc518860f0f051f7e09c87de8c1f07dc51883f70ca619342f2860f0cb124b609c82a30c1d1cde046882c81fb03f405083d3011a20b439b872f055e1c8a39bc08d07a620b407e892d0cae1cdc5658674925b02341e9882d01fa02841fb884d855e1962416c4b314d104fe115820c81fb20b409f80fd125a1a04391874f03de28c4426492d936a07bc51886ab0d72018c356413f83ee28c449681f7146225c437c86050d8a1c6409f872492e307dc51884b701a623e4398492d8e46231e3a7884d80c61cba416c0fd105a2134566868090df26f4107484d87ee192a416c1f7088e1a040fb844707ee191a069c38301a503f6416871701fa1c8a416c20103ee28c439b872f07062a4a39bc20113322afc37c86050d8a183a2ecc7370bb11f7e2e9856d127d1e0e07587828f0f0fe437a47838e5e187436e871100ba1bd2350c6a70be21a8430786ac8e6f1dbc4a9450f81be143a307c13907061fbc3b485b70b7e17542cf8397051a1d4456c450f8966097c3d3413f87061fbc43e85b70b8216fc1ae834f0baa15b42cf89e5089a1efc09f8233099f01f41cb43819332191a1a6cabf0e5d0b961598398855b0e041a640fd9516198a048c4970f062132046c091055a023425682e50e6a1bb407e87df0a1e133c3c388fe899f05fc267450f811a12b417282ad0e6a0ca4393832f0e361bb433c850f01422a7439d885110dd143e046832f05ca1c6c04884ad055a1cd407e87df06521c9c05c8a9d0e76214439b83e70e66143c4c985f88a1f014407f84ad105a06040c7892d118d03f6376860f01b2036c07e850f03c221be1f887368a1f1ffc0d685f90302133e1f5873285cb023404882ad10de143c51288ff099e05dc0be82e50b61133e19788ff02fe133c37483eb0e39133e2568ac1099d143e25683290a1e02f406180fb0fbe16d2287c32911fe0b94287484f909e1f642cc486f90de0234197832901220ab44b880cf065e0ca428989ed15221ba437c86050d8a035a4f6c0fd01b6036401d84ad06521bac41e85b513da06b40f089f787e21cb24f6c6eb03020fac394499383f60862289c6770cde19d41c1851292fb27e433f49718cfa1c7c548872a90df0234437821c918f12f41e581ad010a11940f3486f811a12b41c2484187e2004a3e4c9f70e7d1e7e0bb817d0bf11e1e05e80c30bf1023604682ad06671cd4103c73907ea1bb2046c08d03de0244156820701b203ec19988408a1f05dc0be85b4866707bc100850e840f023404882ad040e0cca293ca8304210cce3a381ef04be1bd42938333018e08440bf85db87d6) (q (ReplayFast.packedGroup 6 0x17da0b6c7fd0e2a188405a835b0fb2159c29a81db0e2e1c4a05dc0d70c76191432080630c7212ac314816d13b2087441e80630c721784316863303ee249410c888b01c201b40f085e300de013c3bb80ba82db0d642d685d30ada178431686330c4a251c0b64511808208ec28c84590a061442420c755101a08141a988d68d13131c05a882f0ab21d7409d85cd0b5a10b44ac89728a3308ec020851908b2140c3fe88b50d3d16061f387488a33116428180d7116a18a20b6c0bb02da1602020c23b09b601043448519116a1a42344c0410e36035c31b820104761a24116813d12ae02bc3488569095a07dc29b87cb918a0862344c04101ae08ec10e871b0c6e1a4426a81f7044a041c11184ad015e04f40ec895710a6286c2b3865702e6151438e811d124a20f41a588bb036d010611d80d70f96136c31d80411392144645a86948533237414c88da8083116405a81d9043a04c450d851110a608cc0af816502e207a40f6865b0ad21a543448537095a01bc492804113a520fe4028a11105d1f2e420813d016a035c1ad87d90ace14d42cc82330f9620fa38bc52d15220d6c38b48418476035c31484ad136604e41ad88510c82213c318423b84761ce4391835b01ae08ec32187390e4602d409e861d0fb2159c29a8599046620fe4258395132a0e0c296871781aa07b438b423b81ae08ec31d87010d9a183438d80b5096e17042dc85610a2e1d944198209090220fc010861b02621da407a80750a1908ee06b84b70b8216e42df85610a2e1d942cf87cb046e266431b86f9027a1da411d80af106603d40f5882d80ea005c40e423b827a080c104896503d607b4059850d0a0e01d403c852b119603ca11bc23b046e1b1441f862c8f9700d430287130bc10f861df83e08d47125410840d781ae1a8a2d7c1f5017a08421c0c87304a9035e2d780d700161f2c4c3838081af002c3e5869f04fa1a7201dc0c701ae00ec16b821102fe2a1a3e5c7cb00ba002c41647cb8b5e002c420832f0dce1f2c434c6990d3621561f8868a908316bc005869d10d2215409c82d30d1a1a1c2f684b7014e1da42e085bf0ac215242cf8351111e075c0ec834b0a1a14bc34d82fb10ba17fc34b80bf0b8a057c420488f8732265403e85ff0a46150c08481bd023d21a6005869d0b5e0c8c42ac6930d160e0c25b85bf0b3e17042b0868d0d0e17b405381370a3e14342ff817102ca141a2d7c5af00161a42095c12b045116be42a85af00161a7c0318a410d2516962e682e38b4a16144a182e290ab16bc005869f11f21a72426c68311f21a02420c3bb0fe11e861db89ca8efb0ee421d83ca8e2f02ac38b45af80ba002c2d787a10cce1df410e47a18b5e002c348884d0f422102426c691065221065488692871b06041c643e1831a0f822d7c00b0b5e1a4241bc4010d1516be02e85af105b199c342877d845607c43eb8447140202f42e245af93321a721c6c1790b890c6630d816504050176005805d0d2904b6255898304be246418c812d07190cce0ff849880bb16bc3be8333001603ac2f686870d1a25bc34c89870d1601743494815877e07f43cd480386de290a3ffc75d0b9a254a3e4c34b10f91df600586490b5e0ccc00586910efa0e0c34987a1895613023c3c15504451df6005877d135a1a7a3beca8b0cce1a1426a81f10456111c111820d017a030c39bc1550b89001e4d880068b03131c1ac84e10ba61584286858101751c5e165877c8b5f002c2d786488db705ec0c185f48daf05ec0c185b0899f0dbc52a4333801619240058333065e133a199c3330d47002c34a43338016192400585af06520ccc1c0c69f135e1a4a199ca1906521a1434886930d1613541c182c70f422a042cc86670eca08ac0f88333041e0e0434b45af8016133e34e846f881a1a2a1a6c4d314860bfa003c4a9000d0cce34583330d320fc434d843d09f213aa199c4a910a20972158c1f1088d074644187870e8d05261f083db02a6074207ec1f10f35001e1db890307c2001c0a986da80f301e4267409f8d3a1a4447c869e811b060c0bd85a080f707643b4400b811a1fdc005403983de035c0b1803a8017002c0f780fd011a01ec01c805301ae027c25887fa81af014401c80c7042205dc0bf82b113bd027e07e807b00a6002c0f7808d08de122406b80bd01b2027c08081230291035e25986a30b5e035c199872e81af035c1f4834c8d4701440bf8a028bb3036410c446f81fa01ec237800a8b5f1ce439a851387d21cca237c053007207bc3fd40d781ae1cf203dc00b03de03f40468163007617f403d43818142212201dc0c702060844500803b02ee278411f82fc86670e0c0f78a890e46084416389ee80f703f4005833300f50dee37884070e890cce24381ef024e0ccc2378746869b1004378433381ae0fa4155c3eb0de9049e0bf821101861b5a03dc333011a03f412f837b13b2002c0b1812700f61f241a6838307021c7c37882ab0e890e061c083e587ce1bca1c0c3f107ea1d2a1a6c5130e5d01ee0f7817f0422030c41e807a824f058c0f78127035a1ffc0be817f151209962d883e90b5d058e05e80d90205049e0f080db0431035e3a083f50ddd01ee2c888410b61002e1c080fd001601ec0c884b1151902560b9820880f70ccc005c09501fa0234005874f098e01ec40a872f0bb20f9203dc74f105a) (ReplayFast.packedGroup 6 0x1fec02981430209016619d82cb0211012e00e80d70c760b84020867900961abc34a81f104561cec09884c706ce02c427085d30b9a145c2c2888707b21c9a025c01d05c2010433c86af0d2a07c4025873911ea0b8c39d404f82f6201a025c89d095a1e7451a82170056025c0a985f8803b0b8402080d7003a0164313813d00961a0425b85c10a921da40de80b10fcd012e06b82e10082016402786830096189a02cc04f003a035c02c80648117167c151406582be019431586b70d0a04f425b81ef0b8208442b68549014208cc0de87e680cb018c069864480c707c409f4059843a07c40af8211041a028411586450d3e04c43ce835b019e212c29a85370a8a15a409081bd0465013e1708041009e0d6402c887d0d0101661708041009e19a4333801d01ae189c02c864702be12b40fb813d09b612f428185eb06b2018c2d686770ba6222c28b81e1134d0166338813d06b2018c2d685d30b9a15b428b858511de24cc052819d006a03ca027c01d009e057c1ac887d00b1013e02784db01ae0aba027c01d02be12d40278059827a0d6426386b703e20a2c10882a312f20e6405083830fca16f42b38535059624cc425807d0069013e1ac801d02be035c2d685cd0ba216142cf863111a618a447f80a1118608741ac85ad0b9a16142e985490c6617840af81f10422028442c82cb0d8604242918542803b0b8400e809f0082035402781f10439013e170809f043a0d6c02782e1003a0624332809f01ae191409e86230d3e12b44928219107a033c03280b1109614cc29a85370b1615142b4859b0ce6048411983991116038402c81d3056601b404585f683130b84020801d013e035402780d70c8a1ae40f8869f095a085c0c48219019e04f437b804903aa14e201ac0351415013e1ac84c705c2027c020801d01aa12d406b86b703e20a3c1568629095a277410c8925107a018c27086390ba604e444580e10ada01b41e385e30466013c0e981ac851f0d64263813d05160e64147807d05690a3e4bc838306b204f415184c709c2174c2e685170b0a00cc052828e856b13843b88932855b007406b86450c4a0d643ef85ac81ab199c06a88b485170d6426387ac81ab087433381f7095a1a0c1ac84c701ae189c28180d50432249441e87ad08b204f4338866b0bd217ac4bc83830cee222c07081e100da170c037804f051606b40c0867a81ab1a0c1ac84c70f5a191c22c868306b216b42e985cd0a2e161405280d50ada23ba06ac13d06b20e644bc83830ce217a406a82b50cdd027e06b8041003a213415682af027a034c263835911f216b43d7809f118e1adc2e9837d137607bc445856d124a086410b883d10f208cc07081911296074c54481ac81a71d3c34f88270b82145c15f80d30e610afe0f784b30432033c44f42ad81ae007415782ad0cca23e433142ad827a07544bf81d5027a1da43a7428b8a4a15fc1ac84c7055a0e6414587bf057e109412485a509b90a2e218828b10d9035628685250a5a15fc06a89a9057d0abe32288f90c85007600e82af05c6111e34a8307843a07bc26a822b139a115c11142e3855e007455a82af0e720c1c41385c10ada007409886af03e224fc32d89cd0562083404c879e855f0074171822b043a00741718307045602c409e89bd0d0a12dc0f782af0b821ab428b83d989661f2a171c2e3060e04f400e821d139a041c058835b07b204740ec81d50a8e151429b85850b3203d422382ea88af28d404c84ad113a27640158155119d0b8e1ad8307003a0b8c34e86b7139a120c33181d508ad120e0f782b1013229ea22bc9cd020e04f405883d984661dcc08e42e3827a0f6417181d70ed10b8e09e84b70b7e167c15185b90eca170428b80a5072a0e0c147c50d0a5a035444f428b85160a3c17143d98c3a00cc41d84b6803b0c1c0208679003a012e333821d095a07dc42882190cfe033c05881d910961d9c499401d87b20c1c0208679027a1a0441385c10b7216fc28b85490eca167c3b480b106b61f4c09081d9003a012a223c0190095073e0e7845687b30c1c0208679027a0f6429b8569127d0f66422866e860f035c02086270176035c0208627060e18941ec86290c5607bc11589cd041a02641e343d981ae189c158862a878f05dc0be85e2860f035c32184b7152e18ea11dc4b30fb902ee314821d095a07bc3ce82170456111c106809702a600ac2f140778c5218ac0fb84d50456273427584ed142e0cfc2278a7280e729443c4404b85d60e6407a807711a2099c15f804b0a3615fa020c0d70476010405d86370e36181436286f9027a1a4410e84ad03ee01cc1ec8657124a0864067816502e21304183850d103a14242af80a314b90c1e10e81f700de21e4445833480e71c6c3928691043a07dc25683d90cae249410c80cf0ffe01ca168c8f1078d01ce34886370e3604f437c86c50c0a2594101850d090201bc43c888b0e320e0c18385930b16145c2cb807301e505b630d82d1090502ee020823b0a2202ec05a816d0e021b34306873b0d2a087425681f70da60864067816502e2172c1b187130a6a03bc09d851910391c4e3b788f110811b4e41785198eba17344df416d8476010428880bb0ffa04f452d821d0d3e12b40fb816d0cca249441e8219019e1c4c29985350a6e162c3aa85690ce620bc119888b01c2057c0e9806d0da6))))) (q (q (q (ReplayFast.packedGroup 6 0x22d40cc86668047012c1d4804b002a01bc0b383c700461a4c16383c70a721a7a011c3c705c218a40118666878f1fdc47186f70c620c9426383c682cf012c0b383250fee0a2a212c17f01060e3c351883482cf27dc163816707e214e43a643a98956257a0b3c01500de012c17081670c52008c1f8867e82cf012c471816680df012c03784fb0752166a20bc7f90b110ea603783a9009613ec209c7b7116a1a621d4c04b00de0fac27d86ae85d31744345804b0ba20a2e1f8869a82cf0fc4320406f8096059c03784ff0b3501be0b3806f0b32012a037c16700de104c263804b09fe12f41d486de80df059c0378518830f13fc3db417582be15841044167802a012c0b3873f05161d1409f869a82cf08740c380150096059c3a1867b02ea1c14368861107221a5c15e813f0e7905d631e804b06621fdc34b416782ce005434f84ad03ee085c0c8858082cf0ba41f3842b098e005402588010b8e174c2e685d50ada15842c288c902ce04fc333868b0492205a0b3c6150daa19f4417880502ea059c18dc61b103a239445b42e980960ba4322833112de1602174c3e700960ba44b783310a16189a174c4c7085620042e685850cfa0d9c18d80b909020ba412486f0830f061c39f801505161d142fe869a85170fac3794187830e00541458743052b07643c681288517105c1fe86f10bfa1a2a0c3c015009612d40c3829512de0a2c379873f07d61d12145c41705161a6220bc3f107ce1bba14ac6310c7a0fac31f85fd0c51061e198844a802b012c1708015030e0a54003c5cf000d0a5614a82e1009600540c3866109f619440268424830f0a5402580150cba151c0c38647016a105c2af85150ca2212449586588bd322140ec8a1a882f221441741878a8e03ac025801509f60b840c3804b002a13ec20b821c8a8f0a54025801509f618942a38648882f135411584eb142e105a222c4ad0d1d105e222841714790a5614a8131052a17a405a88528bd30a54025801505c2188c339866f000e17a2339c4fb0ce61abe45a868a8b9f13ec2e7467389f6273c10e84d509d613b41b689110fc1188e14a80eb0096005427d82e10c4619cc0c3866e8d5b003c00489fa8ce7012c00a86730d13101433d467385c213ec0758187843a135411581f109da13ac50b836d0872003c0048011030e033410946238c461a2c02585d10029188e14a801500961744488869a8bd71a1426a81f1139a088c27684eb142e0cfc20b88ac8bd3244433f45d189f622d22cdc8b50d2d0a56025801509f6166c14a83310a8e1b2c2d2c68b07f21a6214ac2e1009600542cd85a50402001c2e88630800f13ec21e89750ec626c41e583c9005e095413d8375052a21ac003889703091746202863c8b4b166c025801509f60b842d283310ba210f425d87631279174600a804b06621b2c27d85470d32012c27d85470d160fac34b45cf887a25d445a8763000e26141e545a58096005427d859b0c4e18ac26a822b09d613b450b843906da29ca2cdc04b002a13ec53185471061013602687c48897190431883fd0c79005602580150896166607d869e8aff13fc2a345778c3623922a3c4ad108514ee1638539898e2742225c44b002a01bc025852192ea131c1d486928a330fac345445d826202c4288877888970054209c04b09fe22d4301862880df03ec0254015802a012c209806f0cc9108e05c820886b7238c34f401588260054330804b00df0b8419d8a1c802b104c00a804b05c20d6a00ac45700290136515825c802b0054329840b0dc90056209804b08461894198864d0bca131c254821d0c9207dc4ec8219042e036c06c81950326168403685b3002a01bc026850d020a030c323861b0635108e209804b084629bc31444238096238c53042bd83b20af41b185ca857b02d415e813b0466159c3678518857b1a2422584c70a1a14942bf85390f7e108c4ac85cf07e2148415e845c8a7302d41a984e10ba617342b08585100a202c299c0210c35104e20986490826146e34d83f30d31104e2098a208a2314ec0774413882614443a484570e8914663b789591081144628883f90de5144620984dd9226115e26388b30ee21de2209c4130de21bcc218c3f30ca1104e2098a14884b0fc432f44138096238c32083f30c7d0f66259883d0aed0f1e37583a9858e27421c7c96101050d6e511833b84ba28ac4b742e382fe0352165c37509d10afe19389b110310ad60c884b112c227cc10b4025832a064c2d98187004a04120cec8c106ea0db43ac899d1261035627e819c80470cc40bf84c101aa008c4fe40d582fe0352159c485090e13f421e828f0fd60e02157c74707d60fc43a0874b09fa0ab621e828f0ec621cc12a827b05822502147c4fd087a1d8c1e4428b91c617f43a3420b898e079e1b38900835b08ac03187d1011906960bb85f6824f05fc1088a830776049a035c2c700d5067621e87630fe106261fa8630827f0644256896f14561eac52c821681f713fc45a40d594061302069c74f150613543c3409f84162764115866502ee05f404f85f6814b18ac32282b1045613544e6802b044602640aa85e2811307bc1158665042219544ec81ef018602f42fb818b107a1f6c24380fb01b603dc07c815d034a06c40f081e70a0202241d4838f0755027e06c82150826068c2d980fe811b05fc046406593b2) (ReplayFast.packedGroup 6 0xb7c2b387550a8a03b400a87110dba1874055c0ab016204c441f85410a1a016c08d812106a70d54084433b8d020054251866704c619f216fc2b70099005e02682ad016204c416f849d096e17042dc856d0a2e1d9401988cd127e191c329801685bf013415680b102620b6c00a80ed0c8e244433742db8d02214c33142b782621e8a04cc4b113ad00ae40484b3041a083c3eb89d901c200ac467406f89aa08ac0f88223139a01bc106820f0fae2764015809905050ab60ec804d1476007a037c1e30429007e037869d003e013400a847508ee24ac098868b056e1a52037c2ad003e01bc33186b706a6273215bc2b70f9e2292037c01f00de027634289cd03e2135411580630562088c01580990e6d01be453833b055a013400f809d081208ac26a84b103de03ac170806f076e0f8407e821305b60b64066899f14f90276204833b0962007c26a81ef05c2273404e8499076e115a04ec09d05bd115e156806e87ff002400888ce86770ab420483f30e8d0ab6183801f88b2007c07684a3093a0ab434086670cfa0ffc1318646855b116400f849d055a20ac23b869d0f6e0ea428142ad88b2007c24e84a3093607bc156874707fe1e2433142ad88b20b841ff82ad0bfa288c3db833b0a050ab61ff8459003e128c026865f116a0ab428143ff89ba013602684a3093a120c22b8483009a12741ff882b08ee1c0c34e43ff8906013424e83ff08972b4445f43ff809a126c24183ff093a0b8400686b687ff120c026849d01da0ffc45f868115a21a721ffc483009a128c076844b0906013422c83ff085a20aa1ffc483009a116421683fe8907013424e86290c8618c4532826308161892006ca9b0d1e003222dc3250d1d0f761ee896e88af03b4340844b8cfa1c0c513442d8f6e29bc28143ff83de28c453340bb8c8602ec31343e1895e0edc4dc86da809b116402643d789661c3a1d7c2a30a1d0e1e25883d686cf128425c436389661bfa0c3c0ed0b0504fe0c3813e86a708ac24140a781da029a11ec23d075d0c6e25887b8862712c452b419d89fa0672167c2cf11050c261db83cc80d7129c03542e98916294215ec4a907c107460cd81d0852b0dcc267425b8962225a0e6c43d0625056e0e6815a83bf12c43a340ab8156070e0f68204809b077c02682bc826b02e410285ed0d0e1a340e1850c814b1024324404d9312077c052820b03ee099432a898f05d216dc2e0858b0ada013409a898f05d216dc2ea80b90b821584102847b119216e43b2850d07de0a54395825b0fa90ba63f783ef0e550abe05c8561040a07b40f5820902d205c43604265881203c2105c4070c6102960ef801f0416029433481ef131e0fbc35940a583ee02944c7826507de19f2132c1f7131e066c11581ad14021f5c3e88264814b07dc05286268417077c10584090c95082e0ef801f041604542048646822b07dc26a822b139a28d411187d113b2018c06181550502045403487528417102431240a589b6029403141df8416005433186b70d3a07dc4c7801f05c2012c15786f4826b077c09a823284b717fc2998204803715842a485ff040a046c00d861a8417005450240d383ee136c4de8a3501a6083200bc0b5096e170428b85610ada04c442d8833105e005c1054237826202c40774023880e1bda00fc023003e1d3435c869f03ee263c3a483f10ded070e50885fe803f131c3bc8015003e17243a5401f803e131c17081c304b603ac05a88330b9612dc24083630b6e17042dc85d50ac2145c3b2876f119220bc455823705ce2564010884084b7008c00f81c304b60af6203868a84b71724400842b07de096c35986b100e712c4039425b8b920fbc2d6835310022564263842d00960e440fb84b70b6e162c2ea88c9052a15ec2aa85310ae61654203845b154a096c27b8881070d0a564c786d48387070c011420b83d60c6a0e1c6b7002a053e34e81f7131e1d1c1f886f4803f0a5400f40a98ba615b43d1404d8bc22a8c32a85f0803f23d400a86dd0c3a1c4434086430d3a2b4439782c703b204a421783670ba61ed42948aa906ce131c10585bd003e02a408b85090aa6053c0e14023802a008c332874f08121d32011c023009a1c3436c86610c32139a026c04d002a198c078c4070ca1013620480150dba187438884e68047008c332874d002a10243a740238046198400a89e90e95008e00a804d08ae0054026802301e2102400a86810c861d1c10ec6b70d3a07c42588219042e03640c986db0a4d03c6204801500df0ffc3a0404d91ea198a011c015004600541f983ef0cc5008e33083f70e950056025801509fe1edc025801509fe22d40118698802b008c037804b05c2005427d88b5009a1a6200ac0f100460054037804b05c20874156c13f07521d2429d872a81e30b84025806f004603c410ec33b0d3103c6471833b0c7d008e037801500960b841e9802309fe0ab402580230c0613fc45a86290d3e012c01184ff116a1482011c04b05d20874078802300961bcc1c886f70dca17ec35d82bc843b03c4025868b11c618c2078c04b0752112c01180b5043a0fc430c870d0db21a6c39684ad03ee0b1c12c8219019e0c242c9858d0ac2145c48a880501e203bc00c85768897012c1f883c78d36238c320402380960054037802302ce13fc45a866682cf13fc0cc4023802a01bc025802309f6)) (q (ReplayFast.packedGroup 6 0x17d43a3817901aa0fc43a540f980ca009c00687410c8600ec005868101da035c19686b709aa07dc07c898f0e960f9c3a34027801a198c005868101da190c06b806500760dcc01386b709aa1f8c08fc4fd11b901c61298070804f0194005800d0d021d04331803b01da190c06b86b703ee009a07cc37309fa02b43af82d51339009e1b9832d0ef6187c1f6874703be0c6c10b80c5032a0c042d98026816f266c06f870b04bd01c6062830080cb003437a820f0d6e190c34e86550e5e07dc4c7874704b2002c340874f01da035c01d832d0e22187436e822700e20d2c3bd8065018a17d43ed80f90fe90196196806509120bea038c5ad0296171c2e981eb03da15b42b08549041217fc05b85410a1a2aa428382330a5601c41868109023d089e00686f5041e1adc34e81f7131e176c3a3420f801a190c005868101da035c01d832d0d6e1a7410782270696096c0fb82d31336251425982ab9126097a12dc00b001a1a043a786630c3a1c4436e87510ba6200421082270c8600ec10780ed01ae0cb41a5877b0d3a187c4d881d1045f0edc45083c904b600be017823e844f003400586630d021d3c388861d0dba0d1a107c00d00d71ef4331403b801a01ac3a7803b0e46005c3a5800b0d0203b432180d709fa10f43b1822701aa0a3c43982b304aa09ec160847108d225040d0820f045e2482113c00d044e198a117c3271361089e006800b0d02190c07680d70e46005c3a5806b0e9e13f401d86b7043b135414c81d080d7003400586810a161c8a02ec2590b1616a4440806b019e13d41ea821480770034321800b0d0203b406b8723002e1d2c01d805d0cc61a743a3861f056a0afc0c888b9042a014406f80d91362096c2fa405d801a017437a420f89fa187c22884530b6628dc1d5405d801a29aa01dc00d05561d02006c00b0076017400686e709821fdc24d80d70c061a641e387f710a9079e4b6869a83b7123c26b84d90313290c17c417d89f60dcc3478489090a02b2006c00b0076017400680ed002a1fdc348410587ce1c82006c00b001a19d202ec3290662289c06b403b801600ec3fb8628807700ec312862701da005431b805d0c8a18a419089b1095a214441e8641031218fc0c887ab140e276c2f1405d8c4e03b400a817d0c6d00ee31484ad0982189c07680150c6e0cac190863b0c7218c41c186330c5a178454a40259022106a005c00b0d3a009400581db00ba0cbc01d820f01ad00ee19780c70c06079c33082df044e1db401d849705f608741cf8104844f0cbc11341e7818e08bc0f342df898205fc4fe422f8d0a07c43d48648844f122c01d421d80a2277a0f3c69707ce1b9c34c405d8016017404e869e80bb066c01281db065e002c0f3805d041f25bc41541e7804a136c005860303ce10b434c4027804e04120f3c00b07e61a6a0edc201001a002c34840258c52002e100800d004a076c0f387230cc600e4191832d117e002a0f3c4ad040200340ed80250f62195c1ee871f0946238c06b41db804a080400686370c861894256863103b61914428864104c60fc431f41db8fee05f6195832102fa18ea012c1ef0402003401281db03ce1c8c3a780c710dd079e0ed819b0402003425681e70d7e0174107832f044d083e5688a8483cf0804006802503b6066c39281e712d20d6c28141db804a190c1838644834b032406085e283130fc4318416386561112012c19b040200340b1818903be076c0f38723004a112c02e402583de031c10881df065a06943a381df13ba066c01241e78afe017425281e70fed077e25681de83b7062426d819b040200340ed805d0a06129422584bf03cf0ca456441db8312058c26d81ef040200340ed81e70e46031c0d2821083cf10b43d8871e83b707bc4ee818902c6066c100800d11c61c8c3a380c7065a0844012c025042d0626100800d0c6e190c53180fb0c76261c0bec9af0c71058e0cd81ef04020034251817d01ae06242bf8723018e0cb410881db09120bf401783ed02c61d020edc1ef018e08441f68741034b176436d4189831212b41f9874a82c71b6c06c89ff02c506260be84db03de080400689dd03120694107821102f6060c117838501b21b6c467823f0bce0cbc30941a587a6287a0c4c0c707e61c820bec3f90c6105ae05d88f50e9205ac201874282d712c40f78219042e03640c985f7024f030c0c18210817723d43224089801a02ec1fb808881a70fd41f486ee8113022404fc8f50d71022624e804b11ea1994044889d0fa205f40d24089896a027c04440bb8312003606984570d6e07dc00686271462289a006c6b703ee13cc252849b002e0b8405d8a3106aa22fc00682de817713cc25286b7002e02ec19d82de81a7005434086b7002a190c34e81f114621cbc069874f098e1de42e9856d024e263c10e86630e8207540b58233022e2572093c0150d6e1a7432180d30e9e131c0f88a310e5e1d1c09381db0cc5049e16386f505c2079c12481270e81076e26387790ba615b400a87110c3a076c26380150a5a1de42e3858b058e270c4ad888104b21bd222bc49b0c521a7451c847685bf07dc24d821905be11cc22b8a310af21c9a22bc4730af218ea1aac33b146222fc07d8a788677190407d864285bf1cc406f8644855b024c01a404d88f6232200bc04d002e04c424e807a802f0ab400b833b009a) (q (ReplayFast.packedGroup 6 0x22c35b81670d3e12ac3fb89a30199059e34f8a750e761cc44d886f7095a27c40fb874901e709641c1813d0432033c18585930b16145c2cb80f3029309ac1cb408b801a00ec013800b0cca022c35b86650d3e12ac39d86f703ee03341db81490e4a0c8416984bb0932140c26b84d9039a297a0a4c13d10c1033653b80150e4a0c8401f408b801a00ec01386b714ea005439289b102921d2434f83b7095203340fb802502ce1fcc04581cc82cf093c17783b1093105261fc86f68077003401d872506561fdc34f4141865625ba01ec1db056900ee00b80150e9a25d453a400d804e002c006803d00761adc4c3825b095a22d42818987145a27c40a080eb107a27640fb8219019e0524414879914ce135c26c8a430792108421f88011492003c2e383830b6225ec2c8414b815e14444a9414181d612b441e81f70282052624683b903ee086410b809b03c608a20a0c8290bf20b5c24c84d709b2290c523812d887e0f22071c0c9018217e201dc03d001a009c005803b01d61fdc07180fb84c225da071c7f71362050425483b70f8a0f6c0a4850308be228201fc4ad05a600fc0fb825f025a1e9c48c80e3012e0cf426c894510ba12641dd823e819b07dc25683b70f8a0f6c281845f08a21fcc521808b89b21e1201dc03d001a009c00586b7064226c401d8477011603ec0a586490d261a54066868a829700ec0a540fb89520edc1ed814912060f2c1e687bb03fa03ea0a5c32113621924333868b03e20fe434c84a9076e0f6c0a488a10f760f3407dc4150932015626c8a4280770154190803a819b131c09e83830f5e0d3c1ae80ed01ca03341fc86d4819b0e0c1f180ed098e03ec1fc85d30bbe079a01dc0ed0116089c01d89af12a619640d785d280771834376803b0cb50156190813100aa26bc4a986590dd619dc2e9804914121e7202ac6790cb61e7406781d5026208cc431856700921dbc4a986ec807b0034013803d019a1adc1db882906561f140a584a90fee042c4d8805503fe07f4120410b89520af444d85c509ae0662066c00d06561fdc0b3800b019a1adc19587f70d36245c09880af0bda1a1c34682010462042c083801b03ae016c0e2401b8a1a006c2e9880111e2132c4c0405585a6126426b81db07360152012c3b7095a009215fc6f30e1a1b6430c803b809200ea15ac2d31046193c52542b38566197c20586f085670fc42184167801a009c01e816706561fdc333419985ae0cca0b3c32b0fee059c4b78868819b215434c403d801a00f4066814b0283169432440cd90621922039c51b0c9100f64b1800d801a00f40768040807b0034013800b056601cc33a81990a061adc075817f084a00f434881f1042203ac3fb83350f3a222c07081e113d60332039c0150282005425180730e0e1cd2159c00d00160ad437486750e36195c34880490f3a04f415942b5802a1c1c37689230cb50036013800d0015097602486c50df2181401d40fb8ada1584477850d12ca19b405185d6807704c446a400d801a1a4400b801500761a6a006c00d116a04fc27f83a914ce0054374872107e21c7a006c00d0cae005c07d8660801b12b4006891704ba1c8449186f284bb005c20586e8801b0c9451580fb001a097400a871f07f21ba2139c1dd1435022e26388c90e02177409e808a841f2424286861b0f01079e482827308222002072c033115200da013c0270d3e009c07286650dee1d0c13183eb0e91039643f8027804e03940f3820f0d2d079e394802703ce26bc39942b3819e075443141e792c61a5a07cc85d13810396013800b01f2079c07580e504be0c844b741e781f2009c0f3825b065625bc34c41e783ce096e34989af0d29079e19583e703cd03e6013820f01f21bac263800b12c61bb41c189c681f303e401383eb12c6096c1318aaf0cb5096e39589af0e6903e61f684050de21a2c013820f00161bac07c89af0dd903e60a580f90de5089e36489af0d99083e19087f682970cac43240f9885628bc45940e5864212ac0724027804e03b400a871d01f2195c0a5871f0d2203b409f8040829703b400a83eb0dd103e600580ed002a1ba4032871c816f03b44b2861b125d01960b78066804f002c01380650cea1a0c33c8707002901960328027001603ac05b849b0946130419a80f90e3e17f434840f98946052c3a4869f03220c3c0f780f88297050425181ef0e0e1cd40c8830f01f30e1c1b140b780ca0054374871d0d2207bc2568015042e06441f5871e80cb009c05b8473001603e4392871d0cae019438d40f9801603e43a188470cc903e607c800a82831c1c34a40f988ea03e432e86510cb609241ac88fa81f303e4383873281f311cc20280650dd902de0058027002a1c9438e86570e36131c032c43311ed009e032802700760052032c0650936257c0064065802a1ba438e83fd0e4100ee27f80fb0a7a11da013c0fb0d210036542801714f1002e006814b0e96009c0af864300161a0407680d700760cb430f80b700ca05a40a780f907760f2c10781a708ca119c0f081410755083e006818b0d3905a61dc8a0c829f0dac536414b8d6e02dc006814e81f301c43bd85f4816f003400586810cc605a40134065804e0034005868102e61d02013c027001a1a72013c027001a190c01d800b0d0203b406b806506e60cb43bd86f5016e26c407c807113e2) (ReplayFast.packedGroup 6 0x36000801d0606001c30f800b01d601140ce874b002e1c8c4fa8373063e03e417c8027117600341dd8a4307ae0e242ba87950629016e24d84a30e8e1e2c34e4045808a000200ec01d0d6d007e24784d10699007603280070e5e22fc00084d5003e1ce400e872300b62b0c1a5800b027a0e0c1ca85a30a9215b434e81f7044a041c08e8233015e0754340803f0cc5016e003801f0e72002c09e88bf00ca1bd439789b10e22187436e800104561a04057869d05b627c43a3838300b60964057813d00ce08240b88165041d016e09e804703ae0ae402d813700fe1672033c3830aae157c2c585d50b3e0c141d78479101d007e003801f0d02002c00080af02621354032872f0dea1c4430e86dd05b6019c3a5828f087a035427e87eb03021d7c12a4067815e04c40ec8a1b04661b3c0b2856b041e011c15d805b0a39007e003800109aa0194115819d0e96007c391837309de267c1c986db00c5019600386f50e82002c39780670d02019439c813d011d019635b80070e821cbc033868100d61c8c00084d50016001c37a8173015e25ac104855d0b4e1a740fb80650e9613f43af8421133a0fac16a81df0f360eb413483c280d7002c00386f5058e105c37d40678036001c45f8001004e1ce400e8723007e011611586b6807f00fc34e4027804e1ada01fc1ef0115009e000801b000e07c4115819d0e96007c0458722804b1014331401b800e01aa00ac6e9002e1bca006c48f09a2134c0c440078002002c07586b7001a001c01380150956006c49582d3007e25dc12f83b7102a20a43cd81ff0481005626a8a27002a011401280670d161a4c0398695027a0e0c04e84f911ba0d2c50980af072a1df40ba85a2813b26c443483b71052042a039c4d509f60dcc0a088dd05161a62033c04509aa03ac25681f7107a249410c8131019e026c05780ef045214d40db87550efa057c10440258d22174402040078016000435b800d01d600942558027000e0c8401f845b01f500fe1698321095613540fb879b076e097c01f83730569001e26a800701da128c33a867d002e19fc27c8298804b002c00086b7001a13540138a27000e0094324868b0d26019c34a838307c61a6c27c843d11ba214426182f3090e0f22033c00b00021adc0138025001a289c00384fb065625b43e28072804b00340138a27000e019c26a84ad03ee009427c86c7087a23741bb836f05e60bb41e883c90086056452240259362009451082b3057d019e26a8667095a07dc03384f90d8e23741bb836f05da010c4484067936200943044007802a195c33a8041000e0a84390400d804e00344c3801a80cb07640b98a1a803712ac00d80ed08b6010200dc675002e214433f400d801a006c377868b095a098c42883e50de1006e0068027003601140328067026222d434b86930d2a023e0b98383015e215c104855f0b3e0522033c32b02f901960068027008a289c26d84fb09f2019439689c90d3612b40fb826301e61d12032c13103b208cc36785690a6e02bc50d80f501de05cc0b280470da21c144848728808b199c25681f710a2263c304401b804e289c00a86750d221c7402084ad027e2144082871e801b0034013801b0ca219bc37780ed02de005437487c109f209cc379401b801a009c03280cd110a0b4c19084ab09aa17a400d8661026202bc27c8209015a01142af834b10ed019606680ed12560102022c65b0cc20cac1b9875f015a110421c8928804f0c1c04e400d801a009c34b86490d1601943334027801a009c328866f03aa09d2013c00d144e009c047813d07060394066888500ce1974329864d015e286c4b5820903ae01142af855d1072167c2d380ef051a0e5c1a883af01a208f413384270785023e0478733080a196a047c00d144e058c04740cd8d12191a047c0150cae097433a40278cb219dc451801b83aa286a006c3070456192434586930bd613ec27c84470d3604f41c181dd12661ecc4a74001801a000434e40038672290a000c003004e00343a7800b0d6e07dc00083030966006c39189f5007a1ce409e808f02961a0205bc34f0091023e0bf80cd07b1006e35b81f7098e002c22e80cf101100060068027000626c44f887470dea002c397874f0e22187436e808f0e4604cc3408131015e000407a885f12d614dc0f581710ad22af41074001815e04c42638045008e1434291820f0036150c0008165076a042416680b68267009c006800300161adc0fb80eb02fe084406480c10bea04660c5838e811f002c29d874e8007000c35b4049886a10a42bd4003801a198c0b3802703ee003437a800b00921d3c38880eb03aa000c39c813d1266218c2b285690ad6175429b859f026602840478119060612cc169803511a607441a58893066d046626386f50e5e26c41fc89050e8e077c22488708007003401381f7000612cc01ec2d3007a053c021c4d70c9d00f618f82d3128a0aac01e400383aa003437a800b0e5e01243a787110c3a1b740988863046603442b385690aa21dbc29b854b01ea010c40085ad11e2132c21a81190af6000c0b0819f02a207020b3c00d0dea002c39189230cc5052e25989ab02960df4067831d0132097a066c0c90421009e01386b681171e9453d4027801a1a740068741004e07dc00686f5131e00ee1f58746804f003433187bd001b002c013800d0076)))) (q (q (ReplayFast.packedGroup 6 0x197a084c1090e921acc1158a34821302e43a387090daa185441385c10b7215b43b7803d90fa132c40082930079018e05c874700c609f43a4406380c6041605c88830e8d018e05c874707221274025871f020a032406085b102ee018c359410585621aca00dc1f700361cf207dc6b309b2135c07c848d00d60dea07cc4d909ae28fa05bc4e1016e137a07bc4030e7903ce38486d50c2a039609880af01da209c47387690b8207ac2b08517041220b407a40d58eb6138a051c0a30385025e07b8097121d034614380110012003c11f824305f1033624b82c50b1e086a02ac4d700a9015e10881010206060c0a180568177135c24c4027804e189c31880bb03e207bc34240bb80021034312898f0c51009e000863b0c5a178431988270b821584318849d027209f43b4802703ae183a003c0070c6d009e32280bb0722009c066862702e618f431584d50c5207dc068863f13e20c4c04c83111361034605c83f50c850336322815f00c618aa065c36f14fd02ee05c8643081a189205cc4b5000102d6115862a815707bc3d4409f904e000204ec48d077208940dd40938eae0822047c4d509d9022e18f89448113159c2b4876f0b76219c25b407f830605ec121407782a6055c10b40738286035a032c06502e22592035ca430259019e0bc81a680cb186c10280a3008900ae0fb82250056026c037405b88820b2a02cc7e1112a10e439f404d8fd6110c3f94047850e003c1ff403d91e20b4447687be80430d143e140178306084a00ac0170002005404f40178002005c47a8001093a12dc2db85d5002a00642dc87650b82145c2b0856d0c421a0c37080b5105e201401e81eb0042011c40e88e5046601d442d40478a6620ba00cc8c9098e1c5200bc1f1002a000424e84b70b721d942e085490a2e15b409880b111ea08dc119803301ea1c5406780750d3e143429185710a86005c0238665131e20243a487310faa0fd400c806b0499005e1b2829100b2047200ac01500b60134334401580b60054000849d096e170428b804b002e08dc35a80cf0d0a0b8c0f780990d620fa4359405d8a1a239455e405b80b6135400a8001093a12dc2dc87650b82152428b85610ada012c09880b1046e08cc01980f5019e01d402e806503ee02640338093009a19c428f82ad0a7e0d4c443406b80ea0fac125404d8002127425b85b90eca02c446685c10a2e04c401985490ac216dc2ea8805009a02aa033c0b1023604740de834b105e047c3ba867a80cb04d4333405d8002127425b85b90eca02c446685c10a2e04c401985490ac2005c38680ab0cfd016e11580150002127425b85c10a2e012c00b8237019e01bc34d84fd0bd50056000849d096e17042b6801502622ac200ac0150002127425b85c10a2e15b409880b1046603d403a8047055e191a023c7910001005611584d50002127425b85c10a9215b40258017026202c44e68107023a0d2c27684fd127e1982006c001002a27a4000801511be009c012800d09fa005400084b5043900ee49c83ca802b00940068007002e00ec00a80470cfe06b435a40478002127425b85b90eca17042b080170172108c01e815f048e0c241fa8744807700340008025004e00ec32584fd087a0b8c147822d028d00ee27e843d09aa047c275834b06ea08ac01d81870c8d00ee21e84fd0ec60e04147400d808e00ec33286210dc21c54000849d096e17043a8800d0d05011e000803b0d3e1ae40fb898f0dee0fd43a44007800e009400b8641004e13f400080770c56189c26a811f0696061a022c3190a110096012801d8d221aac00e871c804b009434b8837000100964f38025008a011c00e867b0dde000424e84b70b8215842db87050da218440fb80b90ea2081432e847f0caa263c394805d0e7900fe01f85c0803b007400040478002045435881ef00350116000863d00831004318403f8ac2025201ec2e70902239a01dc8f50001009e000849d01ae012c31b4025800200943a188f50e39009600084010d4a1a2c00ec1f700370fa420184010de2263c328400d84020004392869f03de02240b58749131e1992005c4010dd1001e05d80018d6e001c00580eb00020074006801b004a00ec39c813d09aa1a040138ac306de11844cf83b9015e13ac16d85050fe206040bc83c90bea0bcc17b823b0d3900ee26a82d306e60c7c15484ef05f2217414d89a1133e04440654025800e003434080ed0082000439180170e96067400dc00d045a001c01d8027004a000426a801d00360b4c37a869d096607dc189879b0c9e1d1c12f83bb07e21d2c21e803d01c210642fa403d83ee12cc10f831d03c604aa01dc0270016001c000801d00360b4c00680eb06e60c7c154885d019607fc01e84b30d39009e0128007001a1a0400580af02621bd43a081730412157c41c80ef0d3a033c0fb809900750096003800d0d02002c057813105b5006e006822d000e0004006868101da010439180170e9613f437a87110c3a1b7400584d500361d04147893b01a9006e05a8173049225ac10480470abe157428a85a70df60bac23e82c906ca0f0c21387be801b001c022801b007e006c00680070e46016c025401b800e0114012801b0d6e07c43d286db04190096003800d0002007437a84db001603ac391801700961d2c25187470d3a07bc0128741087a22841f084d50dc5) (ReplayFast.packedGroup 6 0x78600c827e83bf006429241dd803215320edc0190a1907461fa86e882c304440b04087810e135408486aa8127134c2688020810f021c26884d31486121424683c10792110c44a84e5117a12f4204899e810f13442698a43091a021c1e784430043003c00880090041021e0bf84d109aa247426884d31486135424782ff000219a4050815f0126209a031c011148901861a08342809705fc2d740198096000424e888d003101760e180870381012e00086e507ea1b9402584010001012e372804b0ce209c4137826d00c223a402d805d09a6018c0c1817b01fa0b740fa81d10931018e138806104da09bc47480630ca61b940d6840b0e19018e372804b0ce2058c386840700010176138806104da09bc474805b0dca012c33880630ca605fc1e68149053610ec02e406380c61b920e8c0f90d19045604584ec80d709e4035402b822a00aa0e7c39106f107261c88504838b0e441614083874e020a0e1c3a5010507061d08082836f0e2404141b586da020a0d7c36b0105066618f808281ef0c9c04140f5873a020a071c38b01050386160808281af0dc404140b386ea020a04cc32d0105022e1b9808280fb13f40414075853a249a006c4fd00190176008800f0012158a025c0630ca6017404180b90e22012c15382a501da080441385b70b16175400c868d119211e418286a70dfa07dc32a80990c66038400a86f90f9a022a031c0b9081a1c42025c04b000101761c8800c80970fd4372403d83b21c8201ac399072a01f41bf400d8002020c006813d01da12dc2df859f0546170428b85610b6e162c3b480a3009608e401e80af060603d403a80348097020c076800d027a12dc2e0856d0b7e167c151851700660174076813d0ed2075c25b85bf0b3e0a8c2e085170066158403180b306322072006c0ed01ae020c31685e10c6612dc2df859f0b8215242b0856d0b6e1754025800d02720d440538899111e0d7c0eb87bf0a1a133422683b30bfe24140b880f6818712dc43e85b9069e0d743b782d0810702e439c81af01c6030c0cc8679036a18ec00a871b03861ccc02d817f1052020a071c0b9040d030e0da863b002a1c6c0cc86790186196c0db80e303161a520dbc1990cf207040db88ff0d29070e05c873908021bb20e0c0c30cb6044434a40c38172030c39c41bb8392265a0dbc1990cf202e439c817f0a2506d605c8739093a035a0d9c4370772010c0b483c905ae05e401741b180b612620d7c65b0187103437640178186005a0d6c43d0291049e0f78126833f0eec4e5419d89a202f4095841e823f047c07c81f90931066605c873901da035c31d860d0d9a1c040724197818e04120cac2d301f6126203fc1fd03fe004a00dc01b00fd00be00d802e82df006c0b741938036278a0c8c01b0c01063600d89c08313006c485417d8036078208ec01b0c5d041e00d823e81fb006c14040ef8036090a06ac01b0c0d01b600d806c81a307240cb40cf86c2035425b408b86e6022a037c13501e500f6057884a8043006c01885e304ee0a04141817501ae034401040318002209c00d8031002a179c0be85bf0b3e1704121824504ee0a04141803d00de180414a813d0f2616d435485c5096603f2037c01b0a9209dc1408283014204c408e86a9020e273201ec01b002a179c0be85170ada09dc140828306961804050813101de1aa406785c500de24fc2d040318bee16e43b785c10ada158c01882350079061e115808e81a30e44196829501a105f62e18563006208d40724175893a0002013c3d3039d0036013800c809b01340064173904a00320b7c22f0019026604c800c82db263c006416b93e200320b3c2990019058e3d0800c82c31e5c006415985d200320abc31300190546385800c829f0f4c4a0414b931600320a4c8a10019051e46d800c828723cc006414187a6220a09fc821001904de0ca800c826b0634006413383260032096c453001904ae228800c823f0efc00641118322003207dc4af001903e6258800c81e70f7c00640bd877a003202dc3b7001900e61708108804304242f3401b93b217ba006c6b30072016c11880f301d600340008699096a03e407980bd0e6a0cb402d861703ee006c07d8111044608943bd83bb02aa06c401085b3074a0e8c2808463079503e607980bd0e6a185c1a5837106d603e451f80010d3207dc11181b3036a10742d9805b0e9200e433e80f30e121b5430a85ad0ba61d4432f856f003620a42d8411181e602f439a832d00e21dec2d8405b817a1cd4000805b09fa0dea02dc11100020dec35980bd0e6a13543af837301e60cb402d811f087228fc056c2d5015903ce01c867d01721d1c079863e823701444ea40678316019a082c2d306460bea07bc0ed02d902f600080390cfa0e4407687090daa185406b80e50c7d018e10281eb041203b409e80f5105a1da202bc36101da029c25b85c10b7216fc2b085490ede167c265888e80731a6405c8747020a00e400a871f0182015c055888280af041401c80150e3e030405c874703de084410082ce8073018c39a80b90e8e18fc02b8025065a00e407b4057820a18fc06c80bd00c61cd40f780ab001a0cb402b400d801a1c7a082c10502231c7c084c0150019041608480c9018e16c408281770217062c041410981721d1c031873503de042431f832d042200e436b80f781ee)) (q (ReplayFast.packedGroup 6 0x88c276822d021e00ec0e1805d028900ee0cc80c9080201fa014c07d003a06d40c3822313cd007603e8089014200740458093046e0384246848f09aa025c041808500da02cc01d80cf010a13c413d8081028a01a4091802905fe1f1c128805f020d036624e876880bf08b40e381e502ee04d40ae402985ea0a7c014805e819f1fb40e040b3814201f400e823709aa022c2788099126e1af2036c09701060214050801d011601f4049886b0102022410b8219026e01b2041c0a100fa007411b84c50116024c070808306fa11a4000849d089223f427b409780fa028400e809301c211c201dc125012e05f4074401d80fa00ec00e82470077022403e8223087a016c059808b0075022603e80cf0446022c044821c819f033c010844100fa03840a740cf80fa09ec21c8093048e0076000801d0cea181436280e500490326123871c811310e413d83b90075020624884e8807302e43404035800200e432b85e50c9a192c11586650102055c3128099064604e41b080890cb2226425080cf096e10d401a40818c921944325822b0cca07c401c8657080219740ab8625018e049c06480d90101055e2f2864d0262127443e88270ed204461ab8369021716e43b781fe8193023410840c182d606cc0ab4031818e030406480310349032e0478660816f00c42f140b58ed616ba047c0b90e96023c35a80130cfe07c40b6869a811f02e40f4874a80e70c8c16989450ef621740834041820e0bf2015c01d0ce9001e0f98a0e800718ac02086450006000425a80070056189c11f862903ee023c039863d016a06c2047c4d5011e13ac22780ca8057000400180410c8a08ac26a88270b8215b409c893f0c4a00ac31440a18872110401040418002131c00181751389006600088270b721dbc2e0856d098e05d400c80b703c208ca001c6290002010432288270b721dbc40084350b8215b42f0862d000607e431240038c5607dc02086450002209c2dc876f100210d421081290c821fa431e88f10b821584263817510f60d2c00385e10c5a044408586270c62000c0cc89b107ea05aa001c2f905f6259c05081ed03d608240af817102d2000c107410b82fe02ac064810b0349010602084d50c550106003808b008218f40d8807d11b901060208000837f0fec00041b385a626c20d8c64104160002039c001027205d42f0862d104e1da42e085610c5608ac0398626816b04e40008175087a02d4313800d025e209c3b4834b0b7e074c2cf82e508e106ae04582568347022c2774191802619fa0c7c1090e41040e0a382231006040a079c14b025603ec4d880f282cf0044004800f0481036e06d867a8207021c0b34093812608da080ca710389020608080810205006e24982d700360f2a0c5c4d1111105f6169819905f505460638300825f0034111411b810e06c2036c12500d9044624482d50afa06cc521410d81f204444d240bd935e026205dc0bd017502b61b784d3015903fe33d800101b71004337409581721a0433481f7081e05b2033c00100ce037c028815080cf00040338729136201440b5407383ae081a033c00100a710043754051893e0fbc1fa83e90de61bbc033805100a6164408d81d302fa036c03980ff025e1da2039c0c500fd014e1fa807f07ea0fa437780d903f60fbc3798051093e02fc3e380ff024605f40d5818f00e5014603380510b22036402981a30429014e02880670b2201fc06c81fb00a602fc3e38219149e121c086821a80ff042437440678316019c0be80db0429015e016818880271a6c02b874d032200e439081bf011601fc05080af05f6190424482d7019a17040f38a5300e220f4009407f8d6a06fc03f80ed096e17042b0809504121cfc0af814903d30fd437941bf832200e439086d90c320264072864080ff015c3a684d500721c840c8808b037e1cfc02c82d50de60be442e83c500fe126434d83f501f106fe1e08a52832303342e081e70de6064405380cd0b8215b444c86d90c32075c0b281710a12076a0c8c0cd0b821584101869b03d205361fa816c819b03b425b4057819a03b436c86190272015c3b440cd819a1904082c0ed015e04c425b85c10b7215b42b0876f04660824102847b037e137a066c0cd13d21982066c0390e42294c04c87c900e21dec06680130142053407686d90c3212dc2ad80a70b8216e41b483570ac21dbc10488f102e2083a066c0390e42294c379809901da01c43bd82fb020a064439684b70b6e162c34d8489047a062c12c80cc84930b5c07741e78ac215b436c861903ce1982123c0150049091604c808b0ef501be02d882900de03f2121c43d09dd01e61c18078847f00340e4423d81f205660888159042d00d62df859f0b721dbc27084c9006908ee0bf816880e701cc036404582e2011211bc08b09d10076000801d0e42101c3744163827a01ea00ec00103a2007411781630e4a104c391817f029208d621082319002153c2e6422f843e195a005c00b0e39089e34884d50055089630286c501c9088e04388dc843f2384000416181f2058210ec1b5016600820aac05b025605a440f843709ae107c4db8155005d086e0b48a4c818707bc07c84988033006406140b7803202da072c01901c9015e00c805680930064024420f80321d82103c0190a5d07fe00c82d083f3006455c41e780321a820f1c0190ea1) (q (ReplayFast.packedGroup 6 0x16c00a824900d200d441385b90ede2004210806700aa237a01ac1ef01f200d2029c27d000100d60568053006a083200ac06d00f201f2007c015001d0136026800e80d301a40074027804e003a058c60b001d00b6016800e800f001c00740af8182003a056c159001d02ae08d800e8153062c007401b8036003a043c087001d01be037800e814f086c00740a58476003a051c155001d028640f800e802f005c007409f833e003a04ec1ad001d016e02d800e813704fc00740978292003a04ac16f001d024e055800e80ab0154007407180e2003a046c38d001d013e027800e8113206c00740859486003a041c147001d007e00f800e810322c4007407f8876003a03ec3cd001d01ee0bc800e80f3060c007407782f6003a03ac443001d01b6129800e80cf0f24007405d87a2003a02bc17f001d014e00780350f4a023201cc009012a00e2025c2d500b900e632385f30071011616a805d0cd1002634f8667008a000c01f800100320024052869a8013003c063805f013200fc02d821b030605ec036800901e604ac0688010803317b400c403f801e031c02d882902fe012c1e6803f04210116022869e809305a400740458002199c41385c10ada1e3c00784c70b721dbc324817f0efe0522021c91f00ae2512014c6570c4a00d431a8648801f00040078029086608c201fc1f3020d00de31480130ccd002606b8008805300dc3a180290cf61b443088001013e21f405385c10b720da41ab85610ede23c40ee80450bfd00a600080c9001e00a401f80430c7a031c0cb8729032602f417d4043801e1b4430880430e520d9c43e8111104d010e007827d026200a4368861105a60664486887d00ea209c1448357021500fe24e865d03aa00fc25c863c807f1a5c0078029032e1ca405a89af018e23fc0248099005e00fc03b40298052022c3e48742805309f4007401585e2094c0c481a88017002c0148042801703ac02181f303ea02dc00a800b092a094c0c183cc8087004c334801303ee199a007c00f006f00a407f80370dde1b4430880010d62127425b85c103c6197434b81f7029900de0218001037e06444c88067001a13540098003000200dc029807909d20ddc1b7802108021bac1f482d301f601ac11080ba80a7003405080ad0646014a03cc4eb09e224d426883770041010e000800514a500de09c8001093a0c0c1c180cd00ea16dc2e085bf0b1615842cf8239006e01e41034029808601ec014865080f70004200840d0cb9010e00080430d16100434b4043800207bc069816c808317042b68131056e24fc0654011802211ac07a846c801f003c0004011800a000403d84590022010c0074011800210841a585aa801f1bdc2008742801306bc04c80c70012004400780ef008101ee0d7802480d3016c061404d800a021c081843d009a04ac034407581b2000200fc01f123501b6124818c80870f04021406b88720672033c247001501960d081ba809302640a8403f89122522016c06702d60c0c4d840138002041400986e10c420392009c06d002600b40768005025e04f425b834b0ed217042b08549015e04840de8208805b00b4368861101c900f60548128805b02bc076803f096d00ae00580150005009e13d806a804b0424005401d827201ea005c0010016007430286c5004a009c01581db03be01943ae85cd1002132c024401d804a009c09d86050d8a00ac100801d03ae08cc2ac856702e205943aa876f101a028c40084cb11e20a4c107402b845e1a4433a817f004a136c00084b500561404016814908be0582016c1d10001009e00180010052195c34880510479009639286ab043e195c0128005031e1a4400083ef02190096000802d004a009c03e402d80021b1430280e50cea1c94355822b043e089c32b402783a6087c32b87250d561354016803d000a10f4006812f08e211ac14b81cf050a0cfc0138179030221d408e8228804f13543f881ad092a009c114402d8e4a087c32b86ab03b219d40bf822b03e2084c01584d5031e204c21e89cb033e090c03a83d1039e00b406a833f013901f624e8a3280db03b4098807a80d30404234405f85aa02640d782fa80b310bc2c38800808701640e6874c80530004206840300521bba01dc2d509a6030a014c001005200041fb805b007603e40218303081a27a44d8817300d61ab416a86a500bb07dc3c140438076000420686eb0002100c20686ef00ba0b4c00083f700b603e420689e900d219bc06181ef0d4a010c02f406980b6066c10086a503ee05540ca805f80d61364356405d8052000201dc46f000100a608488e0803b02c40578674800b00a40028667003a01f401d81b50446017400180990159017600080050d0e17b4072403b800a01f400e81b50446091c348400580fa00740da8223000200a4002805f0049001602e80990006007403e81b504460004014806d003a01f40da822300760174002807f00d1001604c82d504f2026c00280e30ae901fe00e84d300fa045401481f70459001604c88af01ce00140d5406d8262209c2e085170066036c1f486d101c901a607c821880bb01f400e81b5044602b402e8029000201f400e81b50446017e12382250ce9017603e801d036a088c0568024807700740db82d9096600ec00180df01ee0c5a01dc0eb003a06d40db84d305b20d24014800100fa) (ReplayFast.packedGroup 5 0x40038141000e0fd4001800700a21a2a001c0070002000c1f781e9000d000e01580070002050400580050012015c001800d0d3d000e0038009014a015c0008003094612dc2e085b90a2e1dbc4008421086a0174027808500620ce404981310ed200cc34381fe801b024c08c80308017001c00480530006002c0a080008017002c02b800d013e00c4049801104250036003800107ea1bda004c0070002000c1fa803c800f009405c8001000e0034004801501f207bc00b801a801b00240038087002a03e4006800f010606440148264801b002400380150052021c00989b10019005e0438018801b003401a40138026016c19180430329005607c808700260b541b7811f015607ec07e80c5016100461158684800f00240038005002e26c400a8013011602640388005048a016c008800d012e026c017806680230a1407e806f026a01ec00840178026002412280990116021c02d80fb05a606540cb807303fa08b40d1800d036e0d2418b80dd0225003603a807f0041001e00686850026031c01f800903e208ac00b8213000e092400f836f06ee008405481c900d6056c079400d8012199c006819102ea0072008c4550396069a006c00d0099002602d801101f200040048201005200b435c804b004e008c0c8402780b6009c020402d801200a400a8029040200dc016805b004e00a407c80131336037c16983170112024403080a702ce0614099814a806f00a41008013064600b611889b1084200d2014c02d0025002600980eb05c2002401b803f007600a201bc66b001100d604b89b7012900463438010802702e4009401980ea01fc0234013806e00d436e8013010e02bc00c4013806a18b400980388077103435d4039806a1b74370866b104e16e43b78801084200e404b40358002000c0098037006a03e4043805b009201d403f804503de00ec0234045808a0202024c037010e02bc547801b810e006c03440418146018c05340378d0e000401a8037000a1a2c203869a807b004c3374037807a010402b80368083000c01a809d011e12740b1403980ae006635d840d0c99004634f80350012000400c8039002202fc046803d88de1922008c15f0002131c100805f00220644217803d03b2016408b85528023026402d8027115a0284079812b00da054c03285c500221dea01cc001046a025a01ac0090026000a00ac9e9019627a407840098172002401c80350e9e0054011874c802b016c0138049002a092403483b10d7100d61708001006a010401680eb13d200a2020c001000600d40208826806b00d4024c1ef01f2016c03b81330286057402480a7025a012c0dc40358002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472505 : (runProg 6 (evenMask 217) (s2472505,get4 s2472505 0) p2472505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h22 h28 h31 h32 h44 h52 h58 h63 h64 h92 h100 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u95 := (R u31 Z1553 31)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472505 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1288,(R u52 Z2661 52),Z3919⟩,⟨(R u71 Z365 71),(R u101 Z1898 101),(R u57 Z2928 57),Z4031⟩,⟨(R Z595 u92 92),(R Z2169 u122 122),(R (R Z3312 u96 96) u127 127),Z4118⟩,⟨Z906,(R u63 Z2385 63),Z3701,Z906⟩⟩,⟨⟨(R u1 Z45 1),Z1478,Z2753,Z3935⟩,⟨Z440,Z1958,(R u57 Z3002 57),(R Z4051 u29 29)⟩,⟨(R (R u14 Z678 14) u30 30),Z2252,Z3385,Z4136⟩,⟨Z997,Z2482,Z3763,Z997⟩⟩,⟨⟨Z141,(R u101 (R u65 Z1698 65) 101),Z2793,Z3956⟩,⟨Z476,Z2051,(R (R (R Z3102 u92 92) u116 116) u122 122),Z4083⟩,⟨Z791,(R u101 Z2313 101),Z3445,Z4155⟩,⟨(R (R u22 Z1097 22) u30 30),Z2541,Z3864,(R (R u22 Z1097 22) u30 30)⟩⟩,⟨⟨(R u7 Z306 7),Z1817,Z2894,Z3995⟩,⟨Z535,Z2117,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4099⟩,⟨(R u22 Z865 22),(R u14 Z2345 14),Z3570,(R u22 Z865 22)⟩,⟨Z1215,(R Z2644 u116 116),Z3895,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1314 u28 28) u30 30) u58 58),(R u52 Z2665 52),Z3923⟩,⟨(R u71 Z370 71),Z1905,(R u121 Z2937 121),(R Z4037 u27 27)⟩,⟨(R (R (R Z625 u5 5) u15 15) u29 29),(R Z2194 u44 44),Z3321,Z4122⟩,⟨Z917,Z2409,Z3715,Z917⟩⟩,⟨⟨(R u65 Z66 65),(R Z1499 u95 95),(R u22 Z2762 22),(R Z3943 u27 27)⟩,⟨(R u14 Z447 14),(R u37 (R u7 Z1974 7) 37),(R u121 Z3027 121),(R Z4055 u29 29)⟩,⟨(R u71 Z742 71),Z2259,Z3397,Z4141⟩,⟨(R (R Z1020 u92 92) u116 116),Z2486,Z3784,(R (R Z1020 u92 92) u116 116)⟩⟩,⟨⟨Z161,Z1726,Z2806,(R Z3982 u27 27)⟩,⟨Z486,(R u57 Z2070 57),(R u57 Z3110 57),Z4087⟩,⟨(R (R Z808 u78 78) u96 96),Z2325,Z3458,Z4160⟩,⟨(R u71 Z1161 71),(R (R Z2588 u116 116) u122 122),Z3874,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z330 71),(R u52 Z1834 52),(R Z2906 u116 116),(R Z4018 u29 29)⟩,⟨Z544,(R Z2142 u58 58),(R Z3205 u122 122),(R Z4105 u100 100)⟩,⟨(R u22 Z875 22),(R u14 Z2349 14),Z3616,(R u22 Z875 22)⟩,⟨Z1235,(R u52 Z2649 52),Z3903,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1338 u92 92) u122 122),(R u37 Z2703 37),Z3927⟩,⟨(R u1 Z395 1),(R u37 Z1910 37),(R u121 Z2941 121),(R Z4041 u27 27)⟩,⟨Z644,Z2211,Z3331,Z4126⟩,⟨Z952,Z2435,Z3722,Z952⟩⟩,⟨⟨Z88,(R (R (R Z1552 u78 78) u86 86) u96 96),Z2770,(R Z3948 u100 100)⟩,⟨(R u14 Z453 14),(R u101 (R u71 Z2000 71) 101),(R u121 Z3040 121),(R Z4059 u29 29)⟩,⟨(R u32 (R u14 Z770 14) 32),Z2268,Z3430,Z4145⟩,⟨Z1060,(R u57 Z2497 57),Z3830,Z1060⟩⟩,⟨⟨Z181,Z1756,Z2833,(R Z3987 u100 100)⟩,⟨Z497,Z2086,(R u121 Z3136 121),Z4091⟩,⟨(R u1 Z823 1),(R u14 Z2333 14),Z3528,(R u1 Z823 1)⟩,⟨(R u71 Z1174 71),(R (R Z2593 u116 116) u122 122),Z3878,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z337 7),(R u37 Z1880 37),(R Z2911 u116 116),Z4023⟩,⟨(R (R Z570 u28 28) u44 44),Z2148,(R Z3210 u122 122),(R Z4109 u100 100)⟩,⟨(R u22 Z881 22),Z2366,Z3635,(R u22 Z881 22)⟩,⟨(R u121 Z1268 121),(R u52 Z2653 52),(R Z3907 u29 29),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1390 u92 92) u95 95),(R u101 Z2740 101),Z3931⟩,⟨(R u65 Z418 65),(R u101 Z1936 101),(R (R u121 Z2945 121) u122 122),(R Z4045 u27 27)⟩,⟨(R u14 Z670 14),Z2220,Z3351,Z4132⟩,⟨Z969,(R (R Z2461 u44 44) u64 64),Z3759,Z969⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u37 (R u1 Z1672 1) 37),Z2781,Z3952⟩,⟨(R u14 Z459 14),Z2029,Z3084,(R Z4063 u29 29)⟩,⟨(R u32 (R u14 Z774 14) 32),Z2276,Z3436,Z4150⟩,⟨(R (R Z1073 u69 69) u86 86),(R u121 Z2519 121),Z3859,(R (R Z1073 u69 69) u86 86)⟩⟩,⟨⟨Z247,Z1773,Z2859,Z3991⟩,⟨Z522,(R u121 Z2102 121),(R u121 Z3150 121),Z4095⟩,⟨(R u65 Z847 65),Z2341,Z3564,(R u65 Z847 65)⟩,⟨(R u32 (R u22 Z1197 22) 32),Z2636,Z3882,(R u32 (R u22 Z1197 22) 32)⟩⟩,⟨⟨(R u7 Z342 7),(R u101 Z1891 101),(R u57 Z2924 57),Z4027⟩,⟨Z574,(R Z2164 u122 122),Z3301,Z4114⟩,⟨Z894,(R Z2377 u78 78),Z3665,Z894⟩,⟨(R u121 Z1276 121),(R u52 Z2657 52),Z3914,(R u121 Z1276 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u52 Z2662 52),Z3920⟩,⟨(R u71 Z366 71),(R u101 Z1899 101),(R (R u57 Z2929 57) u58 58),Z4032⟩,⟨(R Z596 u92 92),Z2170,(R (R Z3314 u96 96) u127 127),Z4119⟩,⟨Z910,(R u63 Z2388 63),Z3708,Z910⟩⟩,⟨⟨(R u65 Z63 65),(R Z1495 u95 95),Z2755,Z3936⟩,⟨Z443,(R u37 (R u7 Z1962 7) 37),(R u63 (R u57 Z3010 57) 63),(R Z4052 u29 29)⟩,⟨(R u71 Z733 71),Z2253,Z3386,Z4137⟩,⟨Z999,Z2483,Z3764,Z999⟩⟩,⟨⟨Z155,(R u101 (R u65 Z1703 65) 101),Z2796,Z3957⟩,⟨Z480,(R Z2059 u100 100),(R (R (R Z3104 u92 92) u116 116) u122 122),Z4084⟩,⟨Z802,(R u101 Z2316 101),Z3446,Z4156⟩,⟨(R (R u22 Z1100 22) u30 30),(R Z2566 u58 58),Z3866,(R (R u22 Z1100 22) u30 30)⟩⟩,⟨⟨(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23),Z1819,Z2899,Z3996⟩,⟨Z538,(R (R Z2138 u44 44) u58 58),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4100⟩,⟨Z866,Z2346,Z3613,Z866⟩,⟨Z1227,(R Z2645 u116 116),Z3896,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1331,(R u52 Z2666 52),Z3924⟩,⟨Z386,(R u37 Z1906 37),(R u121 Z2938 121),(R (R Z4038 u27 27) u100 100)⟩,⟨Z637,(R Z2195 u44 44),Z3322,Z4123⟩,⟨Z945,Z2412,Z3716,Z945⟩⟩,⟨⟨(R u65 Z69 65),Z1533,Z2764,(R Z3944 u29 29)⟩,⟨Z450,(R u101 (R u71 Z1988 71) 101),(R u121 Z3028 121),(R Z4056 u29 29)⟩,⟨(R u71 Z746 71),Z2261,Z3424,Z4142⟩,⟨(R (R Z1021 u92 92) u116 116),Z2487,Z3820,(R (R Z1021 u92 92) u116 116)⟩⟩,⟨⟨Z164,Z1732,(R u63 Z2811 63),(R Z3983 u29 29)⟩,⟨(R Z487 u78 78),(R u57 Z2074 57),(R u57 Z3111 57),Z4088⟩,⟨(R (R Z810 u78 78) u96 96),Z2329,Z3510,Z4162⟩,⟨(R u71 Z1165 71),(R (R Z2589 u116 116) u122 122),Z3875,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z332 71),(R u52 Z1837 52),(R Z2907 u116 116),Z4020⟩,⟨Z546,(R (R Z2143 u44 44) u58 58),(R Z3206 u122 122),(R Z4106 u100 100)⟩,⟨(R u22 Z877 22),Z2356,Z3618,(R u22 Z877 22)⟩,⟨(R u57 Z1244 57),(R u52 Z2650 52),Z3904,(R u57 Z1244 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1339 u122 122),(R u37 Z2710 37),Z3928⟩,⟨(R u1 Z398 1),(R u37 Z1913 37),(R u121 Z2942 121),(R Z4042 u27 27)⟩,⟨(R (R Z646 u69 69) u78 78),Z2217,Z3333,Z4127⟩,⟨Z958,(R (R Z2456 u44 44) u64 64),Z3724,Z958⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R u22 Z2771 22),Z3949⟩,⟨Z454,Z2011,(R u121 Z3041 121),(R Z4060 u29 29)⟩,⟨(R u14 Z771 14),(R Z2270 u100 100),Z3432,Z4147⟩,⟨Z1064,(R u57 Z2499 57),Z3833,Z1064⟩⟩,⟨⟨Z184,Z1758,Z2839,Z3988⟩,⟨(R (R Z514 u15 15) u27 27),(R u121 Z2093 121),(R u121 Z3137 121),Z4092⟩,⟨(R u65 Z840 65),Z2335,Z3531,(R u65 Z840 65)⟩,⟨Z1182,Z2594,Z3879,Z1182⟩⟩,⟨⟨(R u7 Z339 7),(R u37 (R Z1888 u5 5) 37),(R u57 Z2919 57),Z4024⟩,⟨(R (R Z571 u28 28) u44 44),Z2154,(R u63 (R u31 Z3230 31) 63),(R Z4110 u100 100)⟩,⟨(R u22 Z882 22),Z2367,Z3644,(R u22 Z882 22)⟩,⟨(R u121 Z1270 121),(R u52 Z2654 52),(R Z3908 u29 29),(R u121 Z1270 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1391 u92 92),(R u101 Z2742 101),Z3932⟩,⟨(R u65 Z424 65),(R u101 Z1937 101),Z2999,(R Z4046 u27 27)⟩,⟨(R (R u14 Z673 14) u30 30),Z2221,Z3359,Z4133⟩,⟨Z970,Z2464,Z3760,Z970⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u37 (R u1 Z1677 1) 37),Z2784,Z3953⟩,⟨Z460,Z2030,(R (R Z3099 u116 116) u122 122),(R Z4079 u100 100)⟩,⟨(R u32 Z775 32),(R u37 Z2294 37),Z3437,Z4151⟩,⟨(R (R Z1074 u69 69) u86 86),(R u121 Z2523 121),Z3860,(R (R Z1074 u69 69) u86 86)⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),Z1788,(R u52 Z2860 52),Z3992⟩,⟨Z525,(R u121 Z2106 121),Z3158,Z4096⟩,⟨(R u65 Z849 65),(R u14 Z2342 14),Z3566,(R u65 Z849 65)⟩,⟨(R u32 Z1199 32),(R Z2641 u116 116),Z3883,(R u32 Z1199 32)⟩⟩,⟨⟨(R u7 Z343 7),(R u101 Z1892 101),(R u57 Z2925 57),Z4028⟩,⟨Z576,(R Z2166 u122 122),Z3302,Z4115⟩,⟨Z899,(R Z2379 u78 78),Z3670,Z899⟩,⟨(R u121 Z1277 121),(R u52 Z2658 52),(R Z3915 u100 100),(R u121 Z1277 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u52 Z2663 52),Z3921⟩,⟨(R u71 Z368 71),(R u101 Z1901 101),(R u121 Z2935 121),(R (R Z4034 u27 27) u29 29)⟩,⟨(R Z598 u92 92),(R Z2191 u44 44),(R (R Z3315 u96 96) u127 127),Z4120⟩,⟨(R Z911 u86 86),(R u63 Z2394 63),Z3710,(R Z911 u86 86)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1496 u95 95),Z2758,Z3940⟩,⟨Z444,(R u37 (R u7 Z1971 7) 37),(R u63 (R u57 Z3011 57) 63),(R (R Z4053 u29 29) u100 100)⟩,⟨(R u71 Z736 71),Z2255,Z3390,Z4138⟩,⟨(R Z1017 u92 92),Z2484,Z3778,(R Z1017 u92 92)⟩⟩,⟨⟨Z156,(R u101 (R u65 Z1704 65) 101),(R Z2802 u86 86),Z3958⟩,⟨Z481,Z2064,Z3105,Z4085⟩,⟨(R (R Z805 u78 78) u96 96),(R u101 Z2317 101),Z3452,Z4158⟩,⟨(R (R u22 Z1102 22) u30 30),Z2573,Z3868,(R (R u22 Z1102 22) u30 30)⟩⟩,⟨⟨(R u71 Z320 71),(R u52 Z1824 52),Z2900,Z3997⟩,⟨Z540,(R (R Z2140 u44 44) u58 58),Z3186,(R Z4103 u100 100)⟩,⟨(R u22 Z869 22),(R u14 Z2347 14),Z3614,(R u22 Z869 22)⟩,⟨(R (R Z1229 u86 86) u96 96),Z2646,Z3899,(R (R Z1229 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1336 u92 92) u122 122),(R u52 Z2667 52),Z3925⟩,⟨Z387,(R u37 Z1907 37),(R u121 Z2939 121),(R Z4039 u27 27)⟩,⟨Z638,Z2196,Z3327,Z4124⟩,⟨Z947,(R Z2432 u127 127),Z3718,Z947⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1547 u78 78) u86 86) u96 96),Z2767,Z3946⟩,⟨(R u14 Z451 14),(R u101 (R u71 Z1997 71) 101),(R u121 Z3029 121),(R Z4057 u29 29)⟩,⟨(R u71 Z749 71),Z2262,Z3425,Z4143⟩,⟨(R (R Z1022 u92 92) u116 116),Z2488,Z3823,(R (R Z1022 u92 92) u116 116)⟩⟩,⟨⟨Z178,Z1735,(R u63 Z2817 63),Z3985⟩,⟨(R Z488 u78 78),(R u57 Z2076 57),(R u63 (R u57 Z3116 57) 63),Z4089⟩,⟨Z811,Z2330,Z3512,Z4163⟩,⟨(R u71 Z1167 71),(R (R Z2591 u116 116) u122 122),Z3876,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u37 Z1873 37),(R Z2908 u116 116),Z4021⟩,⟨(R Z567 u28 28),Z2144,(R Z3207 u122 122),(R Z4107 u100 100)⟩,⟨Z878,Z2358,Z3619,Z878⟩,⟨(R u57 Z1245 57),(R u52 Z2651 52),(R Z3905 u27 27),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1388 u92 92) u95 95),(R u101 Z2729 101),Z3929⟩,⟨(R u1 Z401 1),(R u101 Z1932 101),(R u121 Z2943 121),(R Z4043 u27 27)⟩,⟨(R (R Z647 u69 69) u78 78),Z2218,Z3337,Z4128⟩,⟨Z961,(R (R Z2458 u44 44) u64 64),Z3752,Z961⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1659,(R u22 Z2773 22),Z3950⟩,⟨Z456,Z2022,Z3052,(R Z4061 u29 29)⟩,⟨(R u32 (R u14 Z772 14) 32),(R Z2271 u100 100),Z3433,Z4148⟩,⟨Z1067,(R u57 Z2503 57),Z3854,Z1067⟩⟩,⟨⟨(R Z189 u100 100),(R Z1760 u100 100),(R Z2856 u127 127),Z3989⟩,⟨(R (R Z519 u15 15) u27 27),(R u121 Z2096 121),(R u121 Z3138 121),Z4093⟩,⟨(R u65 Z843 65),(R u14 Z2336 14),Z3534,(R u65 Z843 65)⟩,⟨(R u32 (R u22 Z1193 22) 32),Z2620,Z3880,(R u32 (R u22 Z1193 22) 32)⟩⟩,⟨⟨(R u7 Z340 7),(R u101 Z1889 101),(R u57 Z2921 57),Z4025⟩,⟨(R (R Z572 u28 28) u44 44),Z2158,(R u63 (R u31 Z3231 31) 63),(R Z4111 u100 100)⟩,⟨Z884,Z2369,Z3645,Z884⟩,⟨(R u121 Z1271 121),(R u52 Z2655 52),Z3912,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z1392 u92 92) u95 95),(R u101 Z2745 101),Z3933⟩,⟨(R u65 Z431 65),(R u101 Z1939 101),(R u63 (R u57 Z3000 57) 63),(R Z4047 u27 27)⟩,⟨(R (R u14 Z675 14) u30 30),Z2222,Z3382,Z4134⟩,⟨Z982,Z2475,Z3761,Z982⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u37 (R u1 Z1678 1) 37),Z2790,Z3954⟩,⟨Z469,Z2033,(R (R (R Z3100 u92 92) u116 116) u122 122),(R Z4080 u100 100)⟩,⟨(R u32 Z777 32),(R u101 Z2304 101),Z3439,Z4153⟩,⟨(R u22 Z1088 22),(R u121 Z2525 121),Z3861,(R u22 Z1088 22)⟩⟩,⟨⟨(R u14 Z262 14),(R Z1813 u100 100),(R Z2883 u64 64),Z3993⟩,⟨Z526,(R u121 Z2109 121),(R (R Z3179 u58 58) u64 64),Z4097⟩,⟨Z859,Z2343,Z3568,Z859⟩,⟨(R u32 Z1200 32),(R Z2642 u116 116),Z3885,(R u32 Z1200 32)⟩⟩,⟨⟨(R u7 Z344 7),(R u101 Z1895 101),(R u57 Z2926 57),Z4029⟩,⟨Z581,(R Z2167 u122 122),Z3304,Z4116⟩,⟨Z904,Z2382,Z3689,Z904⟩,⟨(R u121 Z1279 121),(R u52 Z2659 52),(R Z3916 u100 100),(R u121 Z1279 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1313 u30 30) u58 58),(R u52 Z2664 52),Z3922⟩,⟨(R u71 Z369 71),(R u101 (R Z1904 u69 69) 101),(R u121 Z2936 121),(R Z4036 u27 27)⟩,⟨Z599,(R Z2193 u44 44),Z3319,Z4121⟩,⟨(R Z913 u86 86),(R Z2404 u15 15),Z3713,(R Z913 u86 86)⟩⟩,⟨⟨(R u65 Z65 65),Z1498,(R u22 Z2760 22),Z3942⟩,⟨(R u14 Z446 14),(R u37 (R u7 Z1973 7) 37),(R u57 Z3013 57),(R Z4054 u29 29)⟩,⟨(R u71 Z740 71),Z2256,Z3395,Z4140⟩,⟨(R (R Z1018 u92 92) u116 116),Z2485,Z3780,(R (R Z1018 u92 92) u116 116)⟩⟩,⟨⟨Z159,Z1712,(R Z2804 u86 86),Z3981⟩,⟨Z482,(R u57 Z2067 57),(R u63 (R u57 Z3106 57) 63),Z4086⟩,⟨(R (R Z807 u78 78) u96 96),(R u101 Z2320 101),Z3454,Z4159⟩,⟨(R u71 Z1158 71),Z2586,Z3873,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z322 71),Z1831,Z2901,(R Z4017 u27 27)⟩,⟨Z541,(R (R Z2141 u44 44) u58 58),Z3200,(R Z4104 u100 100)⟩,⟨Z873,(R u14 Z2348 14),Z3615,Z873⟩,⟨(R (R Z1232 u86 86) u96 96),(R u52 Z2648 52),Z3900,(R (R Z1232 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1337 u92 92) u122 122),Z2700,Z3926⟩,⟨(R u1 Z389 1),(R u37 Z1908 37),(R u121 Z2940 121),(R Z4040 u27 27)⟩,⟨Z641,Z2205,Z3328,Z4125⟩,⟨Z948,(R Z2434 u127 127),Z3719,Z948⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1550 u78 78) u86 86) u96 96),(R u22 Z2768 22),Z3947⟩,⟨(R u14 Z452 14),(R u101 (R u71 Z1999 71) 101),(R u121 Z3039 121),(R Z4058 u29 29)⟩,⟨Z758,Z2265,Z3427,Z4144⟩,⟨(R (R (R Z1049 u5 5) u23 23) u29 29),(R u57 Z2493 57),Z3829,(R (R (R Z1049 u5 5) u23 23) u29 29)⟩⟩,⟨⟨Z179,Z1755,(R Z2829 u23 23),Z3986⟩,⟨Z493,(R u57 Z2080 57),(R u63 (R u57 Z3117 57) 63),Z4090⟩,⟨(R u1 Z817 1),Z2332,Z3521,Z4165⟩,⟨(R u71 Z1171 71),(R Z2592 u122 122),Z3877,(R u71 Z1171 71)⟩⟩,⟨⟨Z334,(R u37 Z1879 37),(R Z2910 u116 116),(R Z4022 u100 100)⟩,⟨(R (R Z569 u28 28) u44 44),Z2145,(R Z3209 u122 122),(R Z4108 u100 100)⟩,⟨Z879,Z2361,Z3620,Z879⟩,⟨(R u121 Z1265 121),(R u52 Z2652 52),(R Z3906 u27 27),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1389 u92 92) u95 95),(R u101 Z2736 101),Z3930⟩,⟨(R u65 Z415 65),(R u101 Z1933 101),(R u121 Z2944 121),(R Z4044 u27 27)⟩,⟨(R u14 Z663 14),Z2219,Z3339,Z4129⟩,⟨Z964,(R (R Z2460 u44 44) u64 64),Z3758,Z964⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u37 (R u1 Z1666 1) 37),Z2780,Z3951⟩,⟨(R u14 Z457 14),Z2028,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),(R Z4062 u29 29)⟩,⟨(R u14 Z773 14),(R Z2274 u100 100),Z3434,Z4149⟩,⟨(R (R Z1072 u69 69) u86 86),(R u121 Z2516 121),Z3858,(R (R Z1072 u69 69) u86 86)⟩⟩,⟨⟨(R Z190 u100 100),(R Z1761 u100 100),(R Z2858 u127 127),Z3990⟩,⟨Z520,(R u121 Z2100 121),(R u121 Z3149 121),Z4094⟩,⟨(R u65 Z845 65),(R u14 Z2339 14),Z3563,(R u65 Z845 65)⟩,⟨(R u32 (R u22 Z1196 22) 32),Z2632,Z3881,(R u32 (R u22 Z1196 22) 32)⟩⟩,⟨⟨(R u7 Z341 7),(R u101 Z1890 101),(R u57 Z2922 57),Z4026⟩,⟨Z573,Z2161,(R (R u63 Z3232 63) u64 64),(R Z4112 u100 100)⟩,⟨Z892,Z2372,Z3663,Z892⟩,⟨(R u121 Z1274 121),(R u52 Z2656 52),Z3913,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1393 u95 95),Z2748,Z3934⟩,⟨Z436,Z1957,(R u57 Z3001 57),(R Z4048 u27 27)⟩,⟨(R (R u14 Z676 14) u30 30),Z2250,Z3384,Z4135⟩,⟨(R Z991 u28 28),Z2477,Z3762,(R Z991 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u101 (R u65 Z1692 65) 101),Z2791,Z3955⟩,⟨Z470,Z2034,(R (R Z3101 u92 92) u122 122),Z4082⟩,⟨(R u32 Z778 32),(R u101 Z2311 101),Z3443,Z4154⟩,⟨(R u22 Z1089 22),(R u121 Z2529 121),Z3863,(R u22 Z1089 22)⟩⟩,⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),(R Z1814 u100 100),Z2887,Z3994⟩,⟨Z529,Z2112,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4098⟩,⟨Z864,(R u14 Z2344 14),Z3569,Z864⟩,⟨(R u32 Z1202 32),(R Z2643 u116 116),Z3886,(R u32 Z1202 32)⟩⟩,⟨⟨Z360,(R u101 Z1896 101),(R u57 Z2927 57),Z4030⟩,⟨(R Z593 u92 92),(R Z2168 u122 122),Z3307,Z4117⟩,⟨Z905,Z2383,Z3696,Z905⟩,⟨(R u121 Z1280 121),(R u52 Z2660 52),Z3918,(R u121 Z1280 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472505 ok2472505)
