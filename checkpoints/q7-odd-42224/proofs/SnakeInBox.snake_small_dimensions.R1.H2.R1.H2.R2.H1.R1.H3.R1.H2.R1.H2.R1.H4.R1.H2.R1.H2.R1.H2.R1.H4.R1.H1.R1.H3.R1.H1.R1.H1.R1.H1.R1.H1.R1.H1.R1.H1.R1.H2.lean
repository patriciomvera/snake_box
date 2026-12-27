import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1714455 : Store4 := (node (node (node (node (node (lf 286725) (lf 58827831861283) (lf 1008927827197329564) (lf 3506535)) (node (lf 3288604689) (lf 11437512780695877238806) (lf 1728691) (lf 13087473688)) (node (lf 1261021641035644936) (lf 140200686117047) (lf 3162383) (lf 12080242740)) (node (lf 106113677893777) (lf 5436448781) (lf 3522875) (lf 14228774996))) (node (node (lf 2483101701) (lf 7449468967) (lf 70925010329681) (lf 3416479)) (node (lf 46732801122323) (lf 9224227824150620029098) (lf 2056379) (lf 10469531676)) (node (lf 981886983952621714) (lf 70922862583841) (lf 3473689) (lf 123157516910646)) (node (lf 15235063971) (lf 6107619411) (lf 3227975) (lf 15033172054))) (node (node (lf 22541666164741) (lf 3691405347) (lf 15235301538) (lf 12080021511)) (node (lf 99516339658901) (lf 106115557187765) (lf 115457138711704186634747966) (lf 548904)) (node (lf 4228128799) (lf 680003) (lf 3391779) (lf 12885491776)) (node (lf 55528894341157) (lf 12618104422856248672278) (lf 3391829) (lf 55528894341157))) (node (node (lf 385055) (lf 1387141674136125476) (lf 69826438291503) (lf 15033171975)) (node (lf 47832447000599) (lf 69823350956079) (lf 3293443) (lf 1597484)) (node (lf 53328528793625) (lf 98530627489893313900199942) (lf 3244337) (lf 15033983072)) (node (lf 88859811120685952352403462) (lf 14967070875) (lf 3375457) (lf 88859811120685952352403462)))) (node (node (node (lf 1204357) (lf 33538393350187) (lf 69825498701911) (lf 3285391)) (node (lf 1812111379) (lf 104465887019158) (lf 8523800631) (lf 116558433779736)) (node (lf 10805780629) (lf 105015911309471) (lf 3293455) (lf 123157382692916)) (node (lf 123708011454617) (lf 647239) (lf 3277119) (lf 15034081376))) (node (node (lf 4630814725) (lf 35737416622125) (lf 12986944728738600452128) (lf 3441023)) (node (lf 29138736029701) (lf 1548349) (lf 2056413) (lf 13892812828)) (node (lf 51129237069837) (lf 11806492703664705601568) (lf 3244315) (lf 105565599039546)) (node (lf 1351717) (lf 1744981) (lf 3457353) (lf 15033204832))) (node (node (lf 40133852274697) (lf 12282405043) (lf 1603336999258325028) (lf 12483354682)) (node (lf 99516339626117) (lf 12685107357) (lf 115457101795695841518534718) (lf 1695784)) (node (lf 6375596055) (lf 1859779) (lf 3309863) (lf 12885606464)) (node (lf 11074289796) (lf 1745049) (lf 3539285) (lf 11074289796))) (node (node (lf 1695889) (lf 1387141674136010772) (lf 974947) (lf 835591)) (node (lf 84023517438318590189256710) (lf 69823216705591) (lf 3457285) (lf 14227767340)) (node (lf 53328528777241) (lf 44535120437257) (lf 3424565) (lf 1597542)) (node (lf 22542605918217) (lf 53332555816989) (lf 3514795) (lf 22542605918217)))) (node (node (node (lf 1335431) (lf 11068316686594672459788) (lf 105784551419033653416149022) (lf 3391859)) (node (lf 10134659219) (lf 1531963) (lf 2056315) (lf 10201382936)) (node (lf 32437539397651) (lf 140200551833759) (lf 3277077) (lf 102266795671606)) (node (lf 1335331) (lf 53331750395977) (lf 3440961) (lf 1695846))) (node (node (lf 11074183301) (lf 35737416572945) (lf 15101321437) (lf 10200743943)) (node (lf 46731190509573) (lf 33539064504365) (lf 2089087) (lf 10469802012)) (node (lf 85837127663781805736230924) (lf 12953567420) (lf 3391773) (lf 116560715481146)) (node (lf 55528357404707) (lf 1531274456545771540) (lf 3195211) (lf 17046683748))) (node (node (lf 79791760533807327459983364) (lf 12550856883) (lf 13208400238163494748198) (lf 1597575)) (node (lf 7822122132367603810436) (lf 12685058205) (lf 17114579134) (lf 819240)) (node (lf 12819095707) (lf 55531042054213) (lf 3457321) (lf 139650862661696)) (node (lf 56627600613411) (lf 6376104027) (lf 3473751) (lf 56627600613411))) (node (node (lf 1695903) (lf 99517749035156) (lf 1007699) (lf 85772107743256)) (node (lf 711652314142883974) (lf 69823216672799) (lf 3547567) (lf 835628)) (node (lf 35736342700049) (lf 630851) (lf 3359031) (lf 1695816)) (node (lf 1333091880732508196) (lf 51132995575837) (lf 3424613) (lf 1333091880732508196)))) (node (node (node (lf 873787397950718084) (lf 7449485359) (lf 1843297) (lf 3252619)) (node (lf 15944596496403) (lf 94905178124558541550665754) (lf 8255266875) (lf 98966515908636)) (node (lf 102815008792731) (lf 1581121) (lf 3326231) (lf 12214403126)) (node (lf 87650737709102135901454371) (lf 1728595) (lf 3547567) (lf 123159530176596))) (node (node (lf 581639) (lf 3959857203) (lf 7181475939) (lf 327687)) (node (lf 99516071190675) (lf 35738221977629) (lf 70927023726655) (lf 12080021544)) (node (lf 8117414157133615939724) (lf 12953551008) (lf 3440927) (lf 12483084346)) (node (lf 29139809902597) (lf 14295916693) (lf 3178833) (lf 29139809902597))) (node (node (lf 24740957888517) (lf 12550824083) (lf 7181459499) (lf 14227767303)) (node (lf 30238247673875) (lf 35738356244527) (lf 3227907) (lf 12214255660)) (node (lf 1318945) (lf 55531042021381) (lf 3391789) (lf 14228676692)) (node (lf 56628540137507) (lf 14967087323) (lf 3342685) (lf 56628540137507))) (node (node (lf 1140957193) (lf 34638307680279) (lf 679987) (lf 100065759117336)) (node (lf 18143619768329) (lf 106115691405471) (lf 3293449) (lf 105565196386356)) (node (lf 87045020344130017658339344) (lf 1794243) (lf 3506487) (lf 819272)) (node (lf 1400875) (lf 14832853149) (lf 3359079) (lf 1400875))))) (node (node (node (node (lf 548899) (lf 10994736874783114616866) (lf 1826911) (lf 3539303)) (node (lf 5436088337) (lf 11437512784544503480342) (lf 137454121795762) (lf 10201137176)) (node (lf 1261025489527685128) (lf 140200686117039) (lf 3211535) (lf 13893009460)) (node (lf 123705863938193) (lf 6241755205) (lf 3277117) (lf 704591))) (node (node (lf 4630585349) (lf 7449600047) (lf 70925010313249) (lf 3359103)) (node (lf 15944596496389) (lf 9224227824150620029082) (lf 17114816731) (lf 13087506460)) (node (lf 1286173) (lf 70922862469153) (lf 3490073) (lf 12214632502)) (node (lf 11476983971) (lf 5839151123) (lf 3342663) (lf 819286))) (node (node (lf 40133852209157) (lf 3691405331) (lf 195719848542276) (lf 12080701492)) (node (lf 117108525703317) (lf 106115557187741) (lf 115457138711704186634616894) (lf 1597480)) (node (lf 2080595991) (lf 811075) (lf 3522851) (lf 12885549120)) (node (lf 55528357404677) (lf 12618104419007622332438) (lf 3424597) (lf 55528357404677))) (node (node (lf 9961593105864873607174) (lf 1387141674136125460) (lf 13503516619794991923246) (lf 15033491552)) (node (lf 47832446984211) (lf 69823350956063) (lf 3326211) (lf 589868)) (node (lf 53330676293663) (lf 98531217785703672605851654) (lf 3309873) (lf 819267)) (node (lf 95668720124038) (lf 14698569883) (lf 3408225) (lf 95668720124038)))) (node (node (node (lf 1335429) (lf 26941055131661) (lf 53332690001951) (lf 3309935)) (node (lf 3422724115) (lf 100617260679318) (lf 7986798679) (lf 10201251864)) (node (lf 720660063086346376) (lf 140200551866551) (lf 3326223) (lf 12080414772)) (node (lf 123708011454609) (lf 778319) (lf 3350935) (lf 819279))) (node (node (lf 78582687194285503361908741) (lf 35737416622121) (lf 12987084341976450695200) (lf 3473791)) (node (lf 46730922074117) (lf 35738222026805) (lf 2056381) (lf 116558702215196)) (node (lf 51129505521677) (lf 96718788228421268288176160) (lf 3277083) (lf 13087752250)) (node (lf 24741763391523) (lf 46734814781461) (lf 3490121) (lf 15033221216))) (node (node (lf 40134926016521) (lf 12550840499) (lf 195719848296484) (lf 12885426183)) (node (lf 117108525670533) (lf 106115557138589) (lf 17114808542) (lf 14227767336)) (node (lf 6375858207) (lf 1613893) (lf 3375401) (lf 123158187999296)) (node (lf 12080947332) (lf 1843353) (lf 3359063) (lf 12080947332))) (node (node (lf 1302663) (lf 103915996995733) (lf 974931) (lf 1106022)) (node (lf 84023517546408279781031942) (lf 69823216705583) (lf 3482023) (lf 704556)) (node (lf 35736342732817) (lf 1477224663142154308) (lf 3473717) (lf 17046683715)) (node (lf 26940786663433) (lf 51133398294557) (lf 3539297) (lf 26940786663433)))) (node (node (node (lf 1335443) (lf 3288719403) (lf 105785658228184424664121374) (lf 3424627)) (node (lf 10403094675) (lf 67624193450027) (lf 8523833451) (lf 139648178307096)) (node (lf 50031738724379) (lf 9371810785588751483038) (lf 3211543) (lf 105565330604086)) (node (lf 2617548835) (lf 53331750363153) (lf 3473729) (lf 17046683727))) (node (node (lf 73735) (lf 11215841098488869093392) (lf 15101321377) (lf 10201653272)) (node (lf 46732801187861) (lf 33539064504349) (lf 70927023824959) (lf 10469818396)) (node (lf 121506572230805) (lf 106115624304800) (lf 3440925) (lf 12482953274)) (node (lf 55528894275619) (lf 1531270608053633044) (lf 3244363) (lf 17046683750))) (node (node (lf 79791760605864921497911300) (lf 12282388643) (lf 13208400242012120989734) (lf 589831)) (node (lf 7822230218758660702340) (lf 864795044787683484) (lf 70927023611969) (lf 835624)) (node (lf 14966579355) (lf 46734143692805) (lf 3506473) (lf 589891)) (node (lf 30239724216359) (lf 6241869851) (lf 3490135) (lf 30239724216359))) (node (node (lf 1695919) (lf 846776247694688404) (lf 1007667) (lf 10200875032)) (node (lf 1253401) (lf 96114251522628260181950494) (lf 3383707) (lf 17046683692)) (node (lf 53328528744465) (lf 876611) (lf 3408183) (lf 14227767368)) (node (lf 1333088032240467976) (lf 12839366271999406604316) (lf 3457381) (lf 1333088032240467976)))) (node (node (node (lf 1089541) (lf 4228243499) (lf 53332690051153) (lf 3449251)) (node (lf 29138736029715) (lf 94905178124558541550600218) (lf 8255135803) (lf 100066027552796)) (node (lf 102814874558611) (lf 35738356260913) (lf 3375385) (lf 13893025846)) (node (lf 11208532131) (lf 5839167571) (lf 3227973) (lf 14227898452))) (node (node (lf 1237127) (lf 3557187619) (lf 6778806307) (lf 1105960)) (node (lf 99516339626131) (lf 35738221912093) (lf 70927023595583) (lf 12214255656)) (node (lf 8117414157133615890572) (lf 1597507) (lf 3490079) (lf 139650460008506)) (node (lf 55528894308389) (lf 14832803989) (lf 3211601) (lf 55528894308389))) (node (node (lf 42334217805837) (lf 6863008549520194945170) (lf 69826438324327) (lf 14228185172)) (node (lf 47830433718291) (lf 69823350956091) (lf 3252619) (lf 12482723884)) (node (lf 35736342749213) (lf 97926681079912863791333380) (lf 3440941) (lf 704579)) (node (lf 56628540203047) (lf 16846135515) (lf 3277151) (lf 56628540203047))) (node (node (lf 2214731785) (lf 11437260579116744491030) (lf 13651140118577370775602) (lf 102264782405656)) (node (lf 18143619751945) (lf 140200686117051) (lf 3326217) (lf 12080144436)) (node (lf 106113677910169) (lf 14631420098) (lf 3522871) (lf 835656)) (node (lf 32438747504683) (lf 15101305045) (lf 3408231) (lf 32438747504683))))) (node (node (node (node (lf 9518817198302440767492) (lf 11678343330) (lf 53332690034775) (lf 3211631)) (node (lf 5436219409) (lf 93696104730988573316399126) (lf 8523800679) (lf 10201194520)) (node (lf 1261025489527668744) (lf 140200686117023) (lf 3244303) (lf 116560312827956)) (node (lf 123708011454621) (lf 5167947789) (lf 3211583) (lf 1695830))) (node (node (lf 4630618117) (lf 11745452199) (lf 70925010214945) (lf 3383707)) (node (lf 29139004497941) (lf 9224218816401005428890) (lf 17114816699) (lf 10469572636)) (node (lf 18143888236557) (lf 11806208975238779502624) (lf 3522841) (lf 12214648886)) (node (lf 15235080355) (lf 14698586323) (lf 3375433) (lf 835670))) (node (node (lf 40134925950981) (lf 3959840803) (lf 195719848542244) (lf 12214255623)) (node (lf 99516071190661) (lf 12953559227) (lf 115457138711704186097745982) (lf 589864)) (node (lf 4228112411) (lf 1614019) (lf 3211559) (lf 13893107776)) (node (lf 55528894275589) (lf 12618104422856248573974) (lf 3473749) (lf 55528894275589))) (node (node (lf 1187975) (lf 1387137825643986964) (lf 13503584176538449985582) (lf 819207)) (node (lf 47832447049751) (lf 34638576148527) (lf 3350935) (lf 647212)) (node (lf 18143888220177) (lf 44535120453701) (lf 3375413) (lf 1597540)) (node (lf 100067236438150) (lf 1810525) (lf 3440993) (lf 100067236438150)))) (node (node (node (lf 1597573) (lf 11068316686594672508964) (lf 69825498701855) (lf 3482023)) (node (lf 1812127763) (lf 104465886920854) (lf 7986798647) (lf 123155503644696)) (node (lf 1269787) (lf 140200551866543) (lf 3490065) (lf 12080431156)) (node (lf 8265006124671624773784) (lf 909391) (lf 3375425) (lf 1695844))) (node (node (lf 10000375941) (lf 35737416605737) (lf 12987084341976450596896) (lf 3506559)) (node (lf 46732801155093) (lf 35738222026797) (lf 1810621) (lf 10469687324)) (node (lf 85835946946058649289785356) (lf 11806492703664705503264) (lf 3326235) (lf 12482838586)) (node (lf 29139809902627) (lf 51132995510293) (lf 3539273) (lf 139653010145376))) (node (node (lf 40134926082057) (lf 12148170915) (lf 13208400242012121219142) (lf 12886007872)) (node (lf 117110136348821) (lf 12953559221) (lf 17114808510) (lf 704552)) (node (lf 86441664369572614550798358) (lf 46734412161093) (lf 3408169) (lf 12885721152)) (node (lf 1368103) (lf 15034122392) (lf 3408215) (lf 1368103))) (node (node (lf 1433735) (lf 103366241173668) (lf 974899) (lf 17046683655)) (node (lf 100615582834835) (lf 69823216705567) (lf 3514795) (lf 15033172012)) (node (lf 53328528777233) (lf 1477220814650114056) (lf 3506485) (lf 17047249022)) (node (lf 26940786647049) (lf 53332555767885) (lf 3375461) (lf 26940786647049)))) (node (node (node (lf 1597587) (lf 3288719399) (lf 140202833862875) (lf 3506547)) (node (lf 10403111059) (lf 94902964506261946789871642) (lf 8523833435) (lf 10469310492)) (node (lf 10404368998033204142098) (lf 9371810785588483047582) (lf 3227927) (lf 12214362166)) (node (lf 2885984291) (lf 12396576851988690042896) (lf 3506497) (lf 17047347326))) (node (node (lf 188423) (lf 1466419) (lf 123709958095008) (lf 10469212167)) (node (lf 46732801122309) (lf 33539064438813) (lf 70927023792191) (lf 139648446742556)) (node (lf 103914654638229) (lf 106115624304800) (lf 3490077) (lf 123157785346106)) (node (lf 29140078370853) (lf 12544200348022960848916) (lf 3260747) (lf 29140078370853))) (node (node (lf 1155085) (lf 12282388627) (lf 8255299691) (lf 1105992)) (node (lf 1237015) (lf 1564735) (lf 3187075) (lf 17046683688)) (node (lf 12819095703) (lf 55530236715013) (lf 3522857) (lf 1597512)) (node (lf 56628003282983) (lf 6376087579) (lf 3539287) (lf 56628003282983))) (node (node (lf 927837191354318982) (lf 103366241058964) (lf 811091) (lf 10200907800)) (node (lf 18143619768341) (lf 106115691405495) (lf 3178761) (lf 100067638165556)) (node (lf 53330676293657) (lf 12175328519692063703106) (lf 3424567) (lf 704584)) (node (lf 1333091880732508168) (lf 15101305051) (lf 3506533) (lf 1333091880732508168)))) (node (node (node (lf 872488965) (lf 7449468971) (lf 70925010329693) (lf 3187075)) (node (lf 46730922074131) (lf 94905178115550791936065562) (lf 2089211) (lf 102265050841116)) (node (lf 120409073885339) (lf 35738356162593) (lf 3408153) (lf 116560447045686)) (node (lf 11476967587) (lf 6107603027) (lf 3342661) (lf 14227914836))) (node (node (lf 1368199) (lf 3557187603) (lf 7181492323) (lf 360455)) (node (lf 117108525670547) (lf 33538661785629) (lf 69826438225983) (lf 12482723880)) (node (lf 1302559) (lf 565315) (lf 3178785) (lf 12885450816)) (node (lf 55528088969221) (lf 990909030104334484) (lf 3342673) (lf 55528088969221))) (node (node (lf 9887797112474236461060) (lf 1482805) (lf 61030076833839) (lf 704519)) (node (lf 30238650343447) (lf 35738356211743) (lf 3260675) (lf 12885426220)) (node (lf 53328528793629) (lf 13222035588) (lf 3457325) (lf 1597526)) (node (lf 88858040197222780681601030) (lf 14832853147) (lf 3318163) (lf 88858040197222780681601030))) (node (node (lf 3288473609) (lf 11437512784544503578662) (lf 2056403) (lf 105563317338136)) (node (lf 10330320810210796666888) (lf 106115691372719) (lf 3178765) (lf 13087703092)) (node (lf 123708011454623) (lf 5436448837) (lf 3359035) (lf 17046683720)) (node (lf 32438613270563) (lf 15101304989) (lf 3424615) (lf 32438613270563))))) (node (node (node (node (lf 1106053) (lf 12483674283) (lf 69825498701915) (lf 3260783)) (node (lf 82209907429036952849055752) (lf 104465887019174) (lf 8523800663) (lf 13892780056)) (node (lf 10268893333) (lf 105015911309487) (lf 3260687) (lf 12080300084)) (node (lf 106113677861009) (lf 663631) (lf 3244351) (lf 15033172047))) (node (node (lf 2483200005) (lf 12819226791) (lf 12987084341976450695248) (lf 3408255)) (node (lf 46731190542357) (lf 9224227823600260169882) (lf 16846119099) (lf 10469629980)) (node (lf 51129505521691) (lf 11806492703664705601584) (lf 3195163) (lf 139650191573046)) (node (lf 15235113123) (lf 981901281160872082) (lf 3408201) (lf 17046683734))) (node (node (lf 22541666230281) (lf 3959840787) (lf 1603336999258325028) (lf 12214919222)) (node (lf 117110136316053) (lf 12685107381) (lf 115457138711701987074490430) (lf 647208)) (node (lf 4228112407) (lf 1728707) (lf 3227943) (lf 116561118134336)) (node (lf 12080947362) (lf 1843413) (lf 3490133) (lf 12080947362))) (node (node (lf 1302673) (lf 11363464594523139899412) (lf 1007735) (lf 1106020)) (node (lf 84022336846697872777953286) (lf 34638576148511) (lf 3449251) (lf 1695788)) (node (lf 35736342732825) (lf 40136939708425) (lf 3391797) (lf 835651)) (node (lf 26940786663461) (lf 53332555817045) (lf 3490145) (lf 26940786663461)))) (node (node (node (lf 1204359) (lf 11068316686594672508940) (lf 69825364418591) (lf 3359091)) (node (lf 82814444134824463330082835) (lf 855784546461073558) (lf 7986667575) (lf 10201366552)) (node (lf 32437673631771) (lf 140200551833775) (lf 3490067) (lf 139650057355316)) (node (lf 8265006124671490523280) (lf 1827023) (lf 3408193) (lf 835663))) (node (node (lf 11074117765) (lf 26941055115281) (lf 12987084341976316379168) (lf 3539327)) (node (lf 29139004465157) (lf 35738222026781) (lf 16779018428) (lf 123155772080156)) (node (lf 85837127663781805736280084) (lf 11806492703664571285536) (lf 3375389) (lf 13893058618)) (node (lf 55528088969251) (lf 1531274456545771588) (lf 3162443) (lf 835684))) (node (node (lf 79790579942186610048679940) (lf 12148170899) (lf 13208400242012121219110) (lf 1105987)) (node (lf 117110136283269) (lf 12953559197) (lf 140204511576254) (lf 15033172008)) (node (lf 10671579287) (lf 55530505183301) (lf 3424553) (lf 12885737536)) (node (lf 30239321546787) (lf 1794139) (lf 3424599) (lf 30239321546787))) (node (node (lf 1433759) (lf 103366241173652) (lf 1007715) (lf 17046757502)) (node (lf 100615985504407) (lf 69823216672815) (lf 3522821) (lf 819244)) (node (lf 53330676293661) (lf 1477224663142154248) (lf 3522869) (lf 647240)) (node (lf 10920688686960707141640) (lf 53332555767837) (lf 3391845) (lf 10920688686960707141640)))) (node (node (node (lf 1597603) (lf 4228259887) (lf 1008928926708908190) (lf 3539315)) (node (lf 1220629) (lf 94905178124558541550665770) (lf 8523833403) (lf 10469343260)) (node (lf 10404369013426501148690) (lf 9371806279240076607646) (lf 3277079) (lf 13087719478)) (node (lf 2886000675) (lf 12396644407632502292496) (lf 3522881) (lf 14227783764))) (node (node (lf 319495) (lf 3691421747) (lf 6913040483) (lf 10470088732)) (node (lf 83417800140907063963435012) (lf 35738221977645) (lf 70927023726687) (lf 360488)) (node (lf 8117414157133615939732) (lf 12953567392) (lf 3522845) (lf 12483067962)) (node (lf 55528357437477) (lf 1531274456545656852) (lf 3342667) (lf 55528357437477))) (node (node (lf 24740957921293) (lf 12550824099) (lf 7449960491) (lf 1695879)) (node (lf 17044108140563) (lf 35738356244535) (lf 3195139) (lf 12080021548)) (node (lf 14966579351) (lf 55531042086981) (lf 3309867) (lf 14227767363)) (node (lf 56628540153895) (lf 6107586587) (lf 3277149) (lf 56628540153895))) (node (node (lf 1187857) (lf 1499191) (lf 811059) (lf 98966247473176)) (node (lf 13745439023113) (lf 106115691405487) (lf 3227913) (lf 102266661453876)) (node (lf 53330676293649) (lf 1794255) (lf 3473719) (lf 15033172040)) (node (lf 1333091880732491784) (lf 14832853205) (lf 3539301) (lf 1333091880732491784)))) (node (node (node (lf 1409359877) (lf 4228243495) (lf 53332690051105) (lf 3219847)) (node (lf 46731190509587) (lf 94905178124557991190806554) (lf 2056411) (lf 105563585773596)) (node (lf 981871590655615122) (lf 70922862583857) (lf 3424537) (lf 12214517814)) (node (lf 12013838499) (lf 5704933395) (lf 3211591) (lf 139652204838996))) (node (node (lf 1122313) (lf 3959873587) (lf 6913024035) (lf 1105964)) (node (lf 117110136283283) (lf 11658617006051033448476) (lf 115457138711704186634747998) (lf 12885426216)) (node (lf 2214846487) (lf 581699) (lf 3359011) (lf 13087801408)) (node (lf 29140078338053) (lf 12618104422856248672326) (lf 3375445) (lf 29140078338053))) (node (node (lf 9664831620) (lf 11363464594523139899412) (lf 69826438324271) (lf 1106006)) (node (lf 47830836387863) (lf 69823350956087) (lf 3285391) (lf 548908)) (node (lf 35736342749209) (lf 56630687899719) (lf 3522861) (lf 15033172035)) (node (lf 88859811084653856798556166) (lf 14967070931) (lf 3342687) (lf 88859811084653856798556166))) (node (node (lf 5435957257) (lf 11437512784544503578646) (lf 2056371) (lf 10201096216)) (node (lf 1261025489527685140) (lf 106115691372703) (lf 3195149) (lf 12080185396)) (node (lf 106113677893785) (lf 6241787981) (lf 3391803) (lf 14227767375)) (node (lf 58827831877675) (lf 14832803997) (lf 3457383) (lf 58827831877675))))))
set_option maxRecDepth 524288 in
private def p1714455 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7820eec03703b9039e01a80e683bf00dc0ef4465871a11921cac38707290d6e19e835a88c70e34231441187161042209c38b0825014e019805280a300cc028404f8066013a1b1c03906c50d8601c8360872f0e1c1cb40eb806a03aa074c03501d103c601d80f083cb00f40f241e3807a078a1d3c347074d0d761a2835c83430d240d044418692110220bc38f082d04ce099887892130c0419b4907873603841e045078a0e018a0c6c005031a144a26bc4d7000924161a8836c8b0316642c049038aca15f6312857c8c0b11dc132450b8c4a142a2d8c0a10fa1136608a800509b214a21bac37508c616c430f860487b70f6c1ec84ce905f20bc13148e58e5e2392480c67303761a3a47fc3ab075d14f62138365077d05e603181790a02187429e45078c12141a47ec1bb0ddd23ee11b888291f30f6c1ee82a291ef1cd439d84090e6523d6132855103e10eae23a83ab088d23ce1cd83b091e30bfc17e807491df07040da86d091db08dc3f948eb861e0c4403a48e988d60ec2473c39b078523963248074880b0e8420283be8b3718642cd48e381aa0f0a27bc61909ed173e2e585a489cf139c2e748e18f4e123c39348d991b21c3a46fc5f90a95237613187f50761236e3a888d9856e1bca46bc0a5119d235615d86f28b6f16dc1ba48d3815a233a468c43710fe228c22248cf820a159c13148cd84720aac13147c38eda1e543e148cb87260dba464c2ad0de517962f2842e918f0b2c13a48c587360d441d988c38be6110a460c43d087e1f0245fc2d7047e0c943ef88b2917b11c41d848bb81ba03643e848b9837620da45bc1cd0515208e1a88822916b0994417c47907611546417855091670384247827e8a4b0d7c228451f8c36147a278c4f10a49140e2818062916308e40dd825f115f159c08248ad819a09ba275c4eb0aa120560708167014e2052455c19b10211f6e23f801301221f6c145822705111f563ea81f68a9f186c2a748a9814e22523eac7d50a9d229e15788a68b6716cc1ba48a782ce0ca23fbc5510c1a14822e0c7f70b81229622588a38bde1532411c4370885183e21b839b09160ecc41185bf0c4a183a20fc41f01fd22860ba80fe913f02cc44ec3ef112d226e2238475076522661a8882c912f0d441db489582d2224e0268104912302b41d94819893a1db43ca88188b6b0ab419344df86ea137c2da488f83a60b9413e45238bd2148a446c28b050e035416a80ff11170c94444c7d50a3d221e15882390fe52216124828a910712340eb827c910300d401b828090ff075c0f8480988e611b4404487d83ae07ca438c3f710e121ee05682688b9718942e541cb84a20bd415141c7838e002c0e54879812621de1ee811e90eb0b04439c24b04d9162603182f30a0e18242c44871874a0ef2437c2cd095d188e31186250ac91aa624e84ca8b5f1aa4351837a89ab13542d7837490db08e41558260831f10dc222418d8c3e135a033c18d00ce063a435c39b0781131e1b6807f06d513162638467098921a624b829690cf11b423984c290cb11bc2398863888e21863e582608b87186c2e1485f89120ba413f47c38f8612ba184c2b10d6d046608c8309054514d62d8837489db13b429a485d855a1b5a41cc2d51071216e16482a290630bdc41848598812130a42bc2b70d2d215616484ae821705fc0854853893a12ba428c3ff059e12ba427c2b705561b6a426c303060a01d2425c2f50511212621b8832908f1fd41d9484586160a22421c7f504cd2106413832e8a631884298483f865e20f6413826890770c44144483989420a8a41bc23704c920d618084cc90671f2c223483185f201d22f9c5f30c1a1712417c4eb0ad514de27885368abb18342ae45ef8c4217ba273c4e70bc920b61cd83b28ad3144c293c61f0a4d156631085588ab7156c2b4482b859a09ba414c24f017209ba2adc61b0ab51fa63f485ee904f1ef42c748258fd214c23acc7590031208e1cd847a9043196c3c080748be3156c30d85f08e571cac324801890132024193481f8ff20caa3f0c2d70fc1207640285e090371f742a5415382a6047a40cc49f06f5205e1fd84ae89e70f042e584f30a3603fa40ac27f01fe15c62b886250a35204e03183750a06187c2d84811850e0a2c0aa80f0901f0ffc257480d8b2a179e2f485e69017093c05f826e901313043fcc7f90c4517f630d85fc8af713c42bd480787de05bc21548058c4a188a401c2490511200625084828fff18a42bac61b0ae91ff631487fb8c36173a3fcc6250b1915be278856e8acf159c3fbc6210a391fd62e3856c8a17183c23d44f580c6014c280861d09e9139603184e50a151fce0da82608fe3070413047ef837609823f6c1750651171e27685c68fd70ec41cd87748fd318842c747e7859a0cc23f2c48d086e06dc0eb8445089e1f8e2f685f98c4a17e23f0c48d045a075c192827d0fbf16343eec6250ae11f6e00c81e301220a2a3ecc0090faf004c0e441a1834211023eac61b0b211f4e098812f00b2044408787d1800a018c26b861f0a05136e00284d989b613623e7c2610f9b10dc22287cb8ad61f2630685f28f8f08dc131459789e2165a3e2c6210b811f0e1fa837a8f8300141ba84d90c3216ca3dfc4e70ad11ef631085668f770d441d747b9833a08123dbc0e508160b741e0847904fd1ed61f484050855) (ReplayFast.packedGroup 6 0x1b9c4894761883205a43b04915815a221c47e82649227003448b4769802a1772331c23f0dba221c2b287dd0cc51d661cf83b08eab1da41748819095e1d5432d82cf0eb21c123aac819095e1d1c3aa86f88ed31da432d8705121e0b3c3ac490f8e0612bc24f876d802e005400686088ed31d1c11f876911661d223b4c6dd0ae617bc3a0874d036e0d44225475585a21d62331c8830e9d06ae20487488273005c00a800d0c19034e33e865b01a60b541748693026f206426640d38cee19d4158823f0fe615943ee823f0ed100b616784af0922127c14c810d026e04e4016801501a500be017823703561cc433d884f0db6048411685650f7a172c2c7832705aa0b7c39d8819099e100c30b8732835708dc15582d70356198c09087f30dd1198e16b85650f7a1f742c788b30caf16d437541ab855619d42da813b8b1e1ef43f94121815a098a034c49709820a7c10e845700c6182c231405580aa041202fc24f017609ba02ac5210a760db2002c0050aae080a017c05500be01a401786f680d3244c03486d7005f0b44064813b005e09cc23f84ae80d30b5c11f85b50b1a1f74441806905a21c32034c2d70b6a1634402857d0fba12bc487881880bf017c36d87310eaa19ea02fc05f0cea1db4338405f80be06ac374405f8eaa195c35540558cc60154034807106ee1c0c02f82d1027604e405d812080ab015437b82d1095e127c4604055922a015433a491585ae08fc48a82d10dae16d42c687dd11061c32487c2d7055a193411f88830912125c42f84c10986036406e890e922b0b5c2578491093e206448a87dd0b1a16d448bc015002e16a248ac48905ae08fc441885f04fa036406e81d30de216d42c6857d100a130448784c2922719d433d80558cee08fc16b82d1095e124434781b700a9243e24b8123055a243c43483d503fe045429585a108c5244645181f680ab08b4156890f064e04342c781390ab20154108490f845a0ab419382990afe163a486c6ed0b6b08b42da466384ee198a485c883103607c2483c2e9091208fc42f86fd04f923a600b80150c25230600b80150e551d86053810501fe0104023876107de10bc1db8387067a1bf4474827c8ec31d7c3c387ad0dfa193a30ec0170c39198e33186b90d7a1aec34a86a30cb61afa331c6630ec21b5c33a86d90356196c36e41ab8d2e1b0c0d547618cc61d8437a86790e221a6c3ed87e18cb61c4a3edc2b5014e08b40b3832f0b22147c082804d0e311d863b0867b0cee19c43b6865b0cf91db616b823f056a08b4193858d0fba1da644186908ec3198c3aa87588dfb074c37e47598eba1d6434c865b0d3d1d76394865b0ded1d6605387590ed21d74070823f0dc2040440c851b095e1f742e582cd1166185c3b0870e8ed3038411f8741009a1b8408088190ea2146c3ee85cb0ecb22cc30b876185aa100c267475d809a196c37f47598e92196c3834755845a1b0c0d5869d047e0b5c193858d0e7f1f7445986ac8e2f07ec3e846fd839e22ea370c1010ae2217a2f2c51f0bc91b0e3618697055a1a72361c2af05761b6a351c673047e0b5c340c8a70b1a1f7445986cc8357029c0b381ab05ae1b6c396822d009a0cbc444810483570ca42c6858f0b221f742be851f01fe0414020804d008e1d4c3b786e30e5a193411f88bb039e06ac0fe827d08d21412331c7310e0a1a24365871d0d561ba432b87470cb70b3419c4657856a059c11688bf0f2d021e02b8393010d19460db81f68c9f122413e464d847e074c0fd827d08ce0a5a31bc6c70d821f42310c2370c42098c319c7bd0ae5189611d823d09b5188611b827e8c3f08dc13e461d802a18521a2c3450779186e00787da8c3308fc3f04617891e241a00cc6630031184e31986128c23191c308460d8c9a1832304c6430c11185632d87588c0f197c30345ff8cd617fa2f4c6370bd1177633385dc8ba719bc2e945ab8c7616aa2d4c63f0b51162e32a858a86f7195c1bd433b8c9e0cea1b1c38906c50d861c4836086c70cfc1b14361867e0d821bdc65106f5005e00b837a801b00341bd4015802a0dea00cc7610031184e34080188c231c5c00c460d8e7e0062304c6fd0031181e3ae80188bff1da400c45e98d4600622eec7650031174e3b680188b571b0c00c45a98dc200622c5c75500310de61bc801886770cec00c4347868e00621a2c34500310d261a4801889c7162c271452d8b1614b228cc58b0a3113ee2c584fa80c7177403140058bba001227cc5dd09f1137630484dc8b43182430345478c32151a28ac6190a29166630c85a08a6b187c29a44d78c3e135a27fc61f09fd13be30e84ee833316640cc402b8b3200aa2aac5990aa9157e2cc855e8a1f186c287450d8c421432282c6210a0915fe310857e8a0317a4280408f8bd2023a043c5e9010d150e2f485d28a8317a42d544e18c1a138229fc60d0bfd14ee30685a88a131894284447b8c2a11ea29cc61708f5143e309847a8a1b184423d41998a860662284c53f033114162a08198829b14e40a645018a760532047c50f011d021e286808680c7142403144ef8a02018a274c50500c500ae277802a89c313a4015400589c2001226ec4dd0009138e27180048fa70ad43e947db802a1f6a45dc03511751ede24787b686eb0e341ba4879868623023f0c2ad0fc113d601984f490bf08fc42f41e1806e)) (q (ReplayFast.packedGroup 6 0x2b4016869505660c2631080e10d9900b633986cb0d7202b4364830904c6240c016462b8c5614fc226494790be15c4450450f8a1e18a248dc48901c2102448d4941815a212615589408b431b2c33986bd0b421ae412488490d8a1b443698351086e230c4a2c3b307361b3248ac7c90885212604b80a704de0b4434a4841855a1ada2d0c6cb0b4219ca3e7c6cb0ce602b436288cd0ada171c366839b07660d44368461d801a005c00a85aa8b4308e405683090d6e1b4447786c50da60d4442482668b27079c223408f873a0f9c1d8405585da130a017c02f00aa1cc438e808f0e0a08e437481b505621e6c3e7879c8aaf003430e438585b6229a047c6890e621ba43b9879b009a06dc0478747059a1682047c6e9045a0ab40fb84eb0b260cbc193816705b61aac40c808185a212ba02ac02f0aae01541c2808f11fa02b4040872d0e6e1ce41a88437027f111c2fb85f50ade171c13284791121020611c89150aca15f42b685230ad613ac3e485c7015a251c4a2804d1126034c0f9810101021c8c332878b0ec61bbc0e6821501aa04fc158828b051a140c19c89090f5e095412982d5059e1ec40e885dd10821ac24a3c239122a15ac3e484eb03ee01344a2c779031e1dea420c49700360a6408884d6811f02b439486dd110e06d42b6856b0e8221043a6405b836a21ec2b5855d0ada082c108820d00b6016404744d58422083402e81ff09aa13f2420c5c70f92034a06bc1cd01aa0a3a047c0ad047207f40fd81ff0b6616dc26d84e5073e044406b808e82731d1409c4385815a213c47e887b0ada15ac2e387c9070a08b437780d30dc50e1642780ad11fa21ec3de858f0ad613ac42081f1064e057c0b88167043e23f443d856b09d607dc02688fd10f615ac2ae856d0b8e0e124a1c87b0ace224a4a0c8cd05b6250249dc4eb03ed23f60da88fc9083210449d44ff8aa207da1c2c6530eea1dbc3718503073606d410884ff112200941c2805c9083233415588409283209c194493f8b3218941b08265089a24f629f856a9277213c36d8939836a20fa49bc2e105c613a202ac02f0aae015436b870b036e1bfc386804d06a224ce21b84470bea15041b6835f0e0d192605383ef126622a202ac55700aa19242d082cd0dba1d343a78437036e1d243a0835f009a0d44498c36d088e1f6e2f785a68ebb17143e484468b430924257875504de127c018833903921d1400b40558aae1f6c2d082a905a21d7411686ef0dc61bac34b86f106a201340b380a706be01523aec93102ce1a5c35286b10d6601341a88437036e1f8432ac5f7088d168612484af0eaa1684137849f103206a416d89350caa08b4489465584920c9c2c8854f03ee07c402681cd0eba195405d8810926b0ab448949338a3a1f1444b493184920cbc2c8851f0a9e2494026875c925f1cbc19a47db8e2224bc16886d90fb61a6a497c4af125b127c48e47e18aaa13c449246498fc21bd22d0c2490c921d542d0826e925700c40e44929892e0b6c1ea476d8e061db2493c1b70889249612481f703ea06a40e682710516025c06a81008ebb1a943ae8167014e2232491c28705160554490c09101e1247e0ba81670d5d247638d8017001a0054308488d83e20734446491b873622841e089198b96146a48bc28b1183089c455c19b03c5216611381e28fd7125c1ea47618f4606dc375475d8ef206dc3714755849209b2331c0a1016a1f02326c4bf0c3f1ff41df45db86a2111a2d8c3e707da16da0d6c177035a06e42d845a18062072400988aa8aaf1a2c1cd84e10d1a1a0c348868f09160d7c1a884370822111c2f685cb077e100c21a44e188320f3220fc393072204a2208c1b70ce90f56243885885cb12340eb825e825703841cd85650ada172c29185c70255097e21b84508257185c20f83b081a70d4444d402f805e034c39487310cf61d7436d8237015a06d413285650ada15ac3ee85230b8e157412f86db05ca0aa4167812b0d390cd600688c0825704ac39942e585aa0cd212fc6db036a08dc05682650aca1f744598732840718cc13241eb80c6141c2ab852b0406045414f4129880e10344094125808e05cc08240d3805e034c3aa812505aa0ba440c8129099a1e7a094c2e9103212bc15482e505aa08fc05681210aca15b42b587dd0b96148c2e3855d04be0f540da8411025620642578129082104ae24780e102560a0408081eb042104a640c84af0552157410587dd047e1e9424681d7050204a4233c1fd087e1422231c04103e504a63ad812888230b3c40c84cd0d6904ae1cd80e1076204ac07f43d58de6133c20186170dd5097e2668750824b08fc33183d504be206425782cf055208fc05681210aca15b42b587dd0afa148c2e3855d1166220c20881b50c9a1acc092846708e2188430f83b3039e0cf4094820b845e015c108412981ba036409480590f0622ea092c55d05320a5c087811103fa0494117820b02531d6c3c1865d0eea13a402684db06a61382092c211024a04a444987ea882322cc37543d5847e0f5412fc6e9036a097c2b988b30f2d097e37482b10f0209743de857f04be00b405286aa87ab125c244823f122a15942b687dd0afa201429185c70bce22cc26184c10dd6122430f81d310be037406c823f110622cc24b84b1056221a414c81ff08c616841ea85db0a5610443b081149227) (q (ReplayFast.packedGroup 6 0x16ca302c605088d285640c84ae9427085c217842b010a052c2744a118a8e13a2096c12d02620f4c08b4a0f843208542274a0d8376112a505c1c10e6d282642786f6940f26241df4a059106075c23b844e940708dc1304a018ff21fb24ffc1d3039e1f424fec1e9020127ee24680e106be27ec1e1847908ea0a044d8845093f712342ea85d10af614fc140847708a127e6126824f0e5527de4ee88f293eb05d41ea810309e218ba4f6c47907852076261881d085527ae24680e106be239a4f2c2370b2e15bc2bd89e5064d1f6e22187db06d5279613e81e704c1139e24681d710fa0d9c228442789ce109a4e2c53f0b8922be0528167107722bc1344157906a134423f8157107525ce26884a3082d17962f28104908f211c134488986522224081496393ca178a29ec5e70a7a0eba273c4e7077d257e3de82689223272c1e2426384c61fb227ec5790aea150c31489ea80bb13bc27e805c916f08d445b472d87360efa2fec0c104dd0cd61df8475089904fe07088b308f20f0207bc0f70e6a17f433d83350e6225cc394895f0d7a1a7439b872d0e720d4421b804d027e1bdc16889630db606a411689110889257e35e87370c921cb219ac9730e5217f433d80f7066a257c15486f70db61cd439981750d7a1cb4026822d0e6e06dc4e249e985aa0c924afc3350e5a257c35e873913da27a439d495f92e61ca42fe867b055203dc39a81751032134c35e8737009a06ec4af49f18bf211324f4c9e912e61ca407b87350bfa19ec0ba84cd05aa27c42fb86db0b2e08b41924943815a250a4afc95f138527ce052889493db25cc39480f70e6a134c4f485fd0cf605d44f6832f0b1e17bc4f8c73713df06ec0c749ed92e6257c39449eb878211c41ea466387ce0fb433148f7886e23da4f4c973109e1ca2406c80d0659279e20184ca89c70d6c271859c84c7209c13147ef846e1fba4f2c7c50761278e0ba832c92e7278c07b85fd079a0cd6397833512e5278e2fe867b01ee1cd415482cd059e1bdc34e86db014a1af4477872d04d2159c44a45fd8e6e1ce41e487310e5a0d4435e87330736122c1af84370bfa0efc47bc5cd0ba217bc29d853f088e0db40f484508bfb03dc20186a911ed12fe22686010bfa150c31483bf08e212fa4f0c3ef13bf0e6c1d883bf13bb1f142e6412b815a04ac45c40f78e6e1ccc1e387310e5a03dc39c49db809a04024ecc351027d275e056862093ab08b44d349d3888623162f983ae81ef0d7c245839b086e0d4446284430bda17d42e5854107860db407b83cb0cf525ce4b984ae827f02b409f45c18b8203fa4e8c50b0ac90cd63978334939f127424149cd82d203fa4d2c35f1349272e2a186009393164419249c7809a1fde0fb87f7020527160fb85530a9e148c2c88103064a035407082d510061c4219ac3f70669270e3ea832e9383058c19449bf8fea098a4dec17511a526ee11384cc937311ac1cd839f08a2135c2cf8360844b17cc22541a3844a068a4dac0a904b2041428e87bd0f8a0994014889084b3008401189b48237096408d82a2936f22cc4cd86168347068c10247ed89a61fb2425c251109504fe0dd813f08ee11d44dac84704c904fe0dd813e922f245c40149b383ae220c22989b18a7e15da4d7c041014604124d6c3a107461f0214fc1fd053d26ae06f80db0fa126a6120824309ad269e0db88d0934b12344d2847708ea220c4cd83be934b12340eb84510c0618042bd8543110611e41df45cf8b9e0dba25fc487081212fa4d1c3b7011e0d3440949a1859609ba4cfc3b30b8204024cec0a702ce224a4cdc5430af1264635980c91321266634d80c90c21265e064858a932b0924138499385d208fc3f587ff11650cce180833293231acc05d85fe931f0e7c1d9498d8872249a4c5c21906e9223e11f888e85cf08fc06e82e6931311d422845b38b6610ec26d498784560b84193496384da09d4127824d12c526162f787c506b206f444d4983847e220a22fc45f09812606165869692ff1abc05d80c9003125f6127861092f70d0419e83ae853f051c0a1829e8c8b22043224965887625924bcc78b0ec6199440948418b2e210419449778cb621ba37ec27d0dfa09fa06bc0d702051e0602081bd03ed035e06b81f485cf0b9c13f45578f02155a4bac4af11d3127c343800d11d125ce24f833492e3127c09c496f893e1da24b6c0d5116d1da63c68017001a1da24b5c49f0ed925a611c812092cf0bc4177850292cb06bc222496381921caa4b0c4db126d257e11686da92bb011c0b8810491d31a1c24f88e892b7165c4a7867492b30abc4abc16f0651255618483b112a70e0c26f495183e200840fa494f85b616d24a6c3e70855252e01a803302052526124826e92070dfc1be83b68f9f0b4434b4765868e0d2424146a3870e0e2c216438387620e0c1d944df89be175c1f94681910601a22d0c341067a0eca1e8c52302090c261ce83d10761063605688cc80ab0634075402f892e103402a402d805e1af436585a10d7600b41848819095e1a0416886a30d291a063e786b886131aec16b823f0ce60c24340869505a212bc32dc49f0c3b1b2430e43098d76122416b86730d7202b41558308805b1af436585a10d7608fc33986bf0cb61ae401680ad0daa206425782a904c615943ee85cb0eca1b32016c2e909121b2c11f86730d72) (ReplayFast.packedGroup 6 0x1e5a546c71d091a1e7253eca7d15192a763a4848b0e9d2a6e356848b0d652a663bd848b0ee92a5e251861c952b1b4c24586cc95271eac548c48b0f412a3e3d1848b0f5d29f62468a7c951b1c9424787a495131bac24586f094fb122c38f4a1991de23f435b407180e22862006c071001900560388014802f01c400b48f180e223c2475c07111d52136038884c906301c4418407580e201d2508c6dd057a1a7c09cc3f90271275e1fc891293731c4c246874e8b5f12bc54383f50b5d269e1548751093a12bc09c83db07f20c2c34f82b301ed255e3fa812091af02b445047f58fea1dc2468c2c914f91f9e23680ad0fce11ac53848a38a460402404c485090e1e923f3c7f504c915a604681150ad203aa3cac7970eea27643d147919146111a2a8c46d0aa207da1bfc42b06fe10b23c6c3ff07ee16ba3c4c4a1095d1d1616d87448f0b0944145477186a222423a2c2ab065113f620484fc8e5f0d341d746c985a21b2238dc0e113ad1c0e1af83be85ef0bdc15145198a3216c2373ca1103c11b2606089488d0f025c4ca464f873610244b145f185a217f227bc1cb01ed12ae15b880902760c9a1bbc16911ad0c5e06a83c4862b06d413441f98572255a0f2c2c704dd014602884f709d1071e116887e812b075c13d4073847e193a038c78d0d9207e41bb807300e21b9c3b885f10f2a071c04a824903ca0c5416684ab06260a1c0f18013034a066c241827107720e9a18ac24900e21d5413780310392066c14581071241081e2f7882283cb128416384af040e0a9204ac791036e1c0c4f785f70b2e15bc2aa888701ee025416a82f50e8a08b415b832703ee134c026878907961a1a04ac25109420ddc039807105420a9c164811f012a004c0f1828e838f1e44373871b062a071c397823f03ca1c0c104c2b110c1079637389a7045a1f9c3a241c780e6079438d87710f221b9c03881c7134e2a241168744838f123437381b70e06071c4f7823711a2218415482090f090c5638d85f10f2201cc03882d5062a0c5c5448703137227ba544c2cd0942092c25782a5026620aa4d3c71b134e1b9a512c1bb03e517c624e8a24871f059c45f4207826609ba0fcc37700e607e44898769040e08140d1819d0d9212843c8838f090a1dc42f88a890f0b10dc2f685f70bf22a343a28a530e36075c228835f0f092a362aa855f036e08b443f820d0e360adc3aa87028be30aa416282c70e8a1c0c4f785f1151708b40da820c951327bc439870293ef06ec4f787cb10d921860dd886113dd185e4fb8616950f0ff4257438f871e132c3ca4a85828e03fa141c269016a189213dc28308da09ea2b3c56701fd2a0e2438706950311dc234827c927f121421b81f70f02011c49f893694ff0ecc3fa88b892f725ec05084d694fb12844074a7b846e22ca4dcc2371372220a53cc0a502ce20fa53bc04b1195193e174864e94eb092c1374a7387ee2472538c0ad0761261605589848eb302743ac4a6f87fa28524ccc27504da09344cc4a6b925a29aa0dfc1bf0c4925f6126897c94db05cc02381028c17018c30548b58f8a22d2253c4a7023a0a8a535c86f14d30fe448e4a678f620b7c39149c98a9e2722497c2d505ae24bc2674a6590ce220a531c1030ae20a0a273c1bb086e08dc24681d7050215cc2bb85ef09d614fc273844694ab1f244f749b98af617da49ec437091a075c45c893d08a125561f780b3073623722d0c5a112a9268e1a089b8925f1294251892e863b0c744d1405b857a016a4aac38b12a926e623a89b894271a8c509450f890e143a524c33d1491107e1c5841e948f121c52349ff806e27fa09fc48f027d28162468a04935700d44d549b3891a26ca094c38b025122be15c88ae935b0d044d6408782da021a31bc6390c6d0a7e122829e88cf0914233461b8012186a142c489050924a626989289303260436b49f9849627e229cc795001a2952101c237015a080c14042598af614e200fc01f04b115462a88260938b10dc1cd835f06a211444e283b294c306dc3794a5f86d6106c1d74a5d8bf2097a52dc2ab05ae18824e6c0e1139929660eb89fa8fa3012c02287d094af0d540e2844694ab1e5400b80150ba51ee62c8832c85ef0bdc3dc82a494a70bd4128828683970bd425081ca902328ec40841cb858a09440e5814f05112946053889c949f06842414a4d8b960efa525c3930859149621b852494930d3c1aa87c0948f10245108471077d207e269881e948b1f8c2264a43894a0c2c266447b8a8611ea520c1c10db928fe2a185f4947b16cc2854a3b807600f41454a39891611bc238845113960f0a4c4c9890785053e04a814e946f121417084610981258e0b783ef12c5207e15482c701ee24a416d881e946b128412582c70545143e2698497125208fc2874a3387ca12ba518c5cb10d528be17a8330945b0c0c2664a2b8912259c281840d0985258e4b1842a94530b141984a2787de2072512c38f09950a1611f82e90509288e163826c863b0d0419e83b4832b05dc18e8297032a084c3e84a2189a60f5250fc5070a56204c08a84990531053e0a780f0943b02a402181049437105425184ce8c9b02cc0528688897f0d7c2438409097e11bc23a864c862f01c403983169433005c00a800d06f6096c3b249fd93fa0a0250bc1bb047a026c13243e987d2101c21545b38872)))) (q (q (ReplayFast.packedGroup 6 0x1dac3c986d50f660f243d3877d0f3e0e6c1af828301ee0c1c3d8866306a217342d3836b08420efa183c35f0de608b444381b50aca15ac3df85cb09d6164447381f1155a16d2141c7b306be094414186b505720fbc0598955011611dc2fd85cd08a225b4473428390320b24103cacb095d022604486d307921b3436286cb08120e6c1af83bf0b9a081c368408981120a0c18383c9032a1dfc32c87570ee61ba42048392860f0f24355428389a6215c54a82830752134c204839b0dce1acc1af8ad5159a1732141c6ad07de02cc045858f15d5022e3de87c5105d0226269831b0116065414180f7125218bc2cb856f0b020f240444283832a102426984a105922bdc57a82d5023106561e4879681170c6c0454119845a0c9c19f858c8117134c04580f705b6065408c80350ffa19720cac4d3129e1bc208cc4d3129e1bac11c82db092e134c494839b0c5e189c28685970ade16041a184370e8a0c9c466886d0f160652045c4a105922bd416a808b006a00e401b86690cba2b443fd862914722882045c25114760b24250811915ea0c1c03a807705aa134c14187670f1e1e9437884091462022c19fc58f100a1ef443387f28507094451d82c90942046457a830700ea01dc16a84d3067e08b419384ab0b1a163c23088050f7a1fcc2398867144210341414af584a20a840d18286867f0cfc3a9876f15e90cfe37584d306be12fc56a838d15ea0cf447b86ee86370adc57b833f0de200d401c8033006e197456885d50ff615543148a3903ea0c6c5104af787921ba219fc2b709a61bc419f86eb071a12fc3b7433f856e2bd419f833d0ea62bcc47b876295eb1bac371835f15aa173433186ee95e70cfc1a0875b08120efa073c51701cd2bc6359835f0d492bbe01a803907892bae38386ad0dd605bc15c8ae295170adc5454acd8d321a8431a86a70d562b343524ae195c22bac576c6d705761a62575cae715d30ae434b4ae7856e08b41934ae5845a1bb2571c22d065d2b861938329045a05bc34b4adf849228ec16384a1129202e4062876494970fbc05988f282db05b45254add8cc61d3256dc231126d056e0ad816b09d12b66215837f15af0f9c29a49c185c6270256ac4090e590a0e3ad87830dd613a40da82830fe52b4e40285cb067e291c3ad4ad1806a00e4473865c8d3b1ab4494869c959f13a449b822b0659215e15c8856959b198c35840898d961dfc3ab86590e6208e424b82db0e8a21b44668299064e06e40444abf823a244a331c3510bde1f140dd8662835b06b44664ab9957e1822331c44711fe034c21c843b0cc523fe1a885ef0f8a23fc44b4ab382c610aa504c3f90c39217650482ab10b910ce21986b88ffb10243f587fd10d52a8615c8a9981661ea4423c1bb06a2211a54ac4d30eea25843524a9389a61b34365869512c310244b04827904e21b229ec39b0c4e18b43e285430a79065605080b5032928c6116840909a60c9c19782d502ee0a2404580d5146120fe4ac87f912510e4e0b782b909a608b40da832f107e16342c78595015e20143de85e70fe610b44338625072624da4b0c39b0dcd022e0da822d0aca16343f98269064e022c11d80b512c124e61168938929f06d44368827129d2a0e15c826891871e7c243879690c71df424387748f7702fc0678764898f0ccc541870e809f0db4263804e8dcf02cc4b14089811206522f9c00d002e17ca236c0370dcd11a60c3817b00e90cce19983cb08da0ccc5498aaf07922a8454c8469093a218c547835111861eea431c3e507de2ae425743338666218a2f9c0150c2511ae35d848f0d99110e24e84cc876b11ac23484430be60ed2236caaf153a0ccc4318a95093a0f245508a99151e06ec1a8846d05520adc55948638d16122c348446d88d211b4431419582c606523ddc46b0f752b2e1fc853891c3238424484870e3d2b263a884870e912b1e34984850d212b1624e883495870adc3764ac1856e1bc255fc2ab0e552af63a382ab0e612aee1858251051d2ade1fc84ae9437286c554c00d002a005c3034a8d802a003400b801891a7005400b800d0bfd211612888448aa312942a846bd802e162a2a8c251090510ce15586bc86ef2adc3be433390120ddc5548a930aa22a7453e83330552234a199c301066610cc26849a78076269a1bbc41901e60ddc1e647e79376078a1bbca99151a1f9c4048a95009a0ddc54d82cf12ad0dde236837695730b3c54d4a8d8aa22a724d3c03d05191f9e4048551134e2ae415487e69373208c2f987708fcf202440c84af07ca2abc55988ef106a1f9c54649a7934e26e255cc2a90aa220240798957153a2a6c15980f7039629f255bc6d515631ec44ec879e92af2064407455192ae1544469c46b15322ac4469856d0b8e2a843b88a8e95630f1c5494aa78f52208c3d54aa58f320ff4355495790120aac07b84a105520adc2a882b9095e2acc3d683fd0d69234e236812104c22a9c3cd4551955e2ac455b846b08da2a942a886d112ae1b2a2a8c17508da013446985510dd12a962368aa50d892ade15482b7156b1274559c4af12260f642654ab1955e2a5454c8a8f009a06ec4578a9b156215445444ab1855212744074aaf90122aa655487b2955b0354555c1cd05aa0a32554c48b0f4d2a9e0e086e8954b1dec551c8610ef115460da822d0aa12a863ce8a9f8916) (ReplayFast.packedGroup 6 0x792074c0b70112134c0bc80e905be274438e871f0e3210241cd88070dce178c37a87c5058e092c137896d0e4503a60d6816f09a603a43ab877f0f2e1dcc204879b023216342c785950fba172c40285ef0bce1edc5108a4710ce05b42168a3108de0d940de8446823305bc3fe832c81d305bc26980f303a616342c885950fba2b4c2a785e70232201c20484d30d4603a43d2424181661f1a0e9c16f09a6256419480f705522b84125826f012e193c25541ad82de134c38a871d0e3e1c641f78409073610ac40e85e10bd6178c24984950b9620142cb87c515aa131419683af06be0d344c541798d361ab435282df081226943594119806a00dc13d40b78792022405b874b0eee1e8439086cf05be04643d589a506be12dc4d98235046e17c438441198e421b3c16f81790e120304168811904de163411a87dd11061eaa0bcc7210d9e0b7c11b813b0dd90466060824104de092c19340b7811202dc35f86bb0d960b7c29e40b7811202dc38980f302321be406082d104de11fc09c808082331d043a487470c961cf43a181230e9e05e42cf40b782320b7c269812301e606b412e80c105a209bc11a847f049603dc0e986e509fa24a4317862d0b2e15ec2a185b511062bcc56a8389087202dc3bc443989a610e20e9c2df09a61d6c3cb86570eea16342c787dd100a1e8c375888303a506b616f81ad0f2e1dcc20489a50f3906b616f84d30a220b2407b8733125218bc31685970a8616d457981ac8e671c1c4a786ea8a230b7c269851108121fe4399849109420f5407b862f055627923fcc6ff134a1c32399c2df09a608dc09d86e309a60b7c11b813b087113f601a84fd110110e621c86ee8a230b7c2698707046e04ec37541198e3a1c7c1cd87190232274416484a114ce144437a80c114e914461a8851682331c7c269811901820b44137824b01ee24a428886d88233102426986f502321b620f2c24b03c91b9616886e504de1634125880512521cc232bc2d104de092c32b87328dcb0b44137824b144e1cc209dc2b702762b9a28bc4af07ca231450645138352111a193c90d0e69090615483268293092c40040e98bf21f7416f81d71106278404a8a050482090c0a4846101d2144c28b895109ad05e617782f10812075c1af8ad50ba2172c29d853f0bc229dc229817912ce12e422d8ad88b3f0d7c47d899b15a914f636286cd09a61b4c1af8ad50ff618a449483d501ee1244164850f941212ba0d6c2c901ee1b5c31e86e5035910e61a8839b081212bc1f2853d075e0f542e2846f1229046615b811886c729a425741d386a217bc0db898d11fe111c1f683e708de2a040e984c0816f0e6c20489290a1e18bc313862d08721f142a18ad506c615ec05b859f07da2b5a288c7f90b6902de1cd80b706b20eba05bc27d04fe073c07184d709ba167c2888363016e277a518c27d04fe038c4ff4a278b6a1ba2094c457025127c637783510dc5074e0e9837493c31f744028a6493a30b7c16d871092a3141c118895093830704134498788360daa4b6c0971131253600b87648f0b00ec01e806b00da269c3c2831288ef08e423b49178492200c14380d5039a24422c0c5cb062e1602488c52506be244247bc2b7036a20f457348c18dee24a4383415b930e056c1948adb065d1ed61bf87b5102506b626982ab125218bc2cb856f0e8a261c4e081ad10d92166203894c905f0adc5714827904e1d123f4c0b313c1151626b854503b9160640285808cbb031413845818b9617e41df847108ea130c5558450868b0d1c1a2416b89a6130451b845b02510226044816b0f5a1ecc36a877d07921e7c3d3839b0d921ad41f787b114c2107a0b5c16b0d7e1d2c3a783c90e921d043a3840f88120e6c1af83bf060e1d320cac859110905ae0ca87a107921e641cd87ab0eee0d7c36786ed02d61ea421b8351036e23dc22383bf0bda12dc4f8416b832a1b3c04486ed045a108407b86c90d5e1eac3d0877707921e642c083eb07e205ac32e899482d71eac1af81a902d618b42a188e701aa0cae40188c1110905ae15782db092e19843af8787146e130c260840f08b6204c3d4816b086e0d4419587e9088d160604481950f420f243cc839b0f561ddc2c0865d812e041c44281cd138a1ea22c0c777132a06a43d4841f886e0d444628446864f2b9419341958112065436983c90d9a1b14365840907360d7c1df87fb0c5224a421080f6832b02241e4841f032a20bc36486ab0dd205bc116881e883f134c364842101ee125c16d841f081224a4316854315aa2bc40b78a26883f108407b82db092e1b2426985810cba1d6c3d287750d5a05bc1f7881d0dd608b4195858d0b2a20142f38a37098210bc22d841e905f0924137826d0172031406381070c2a066c44247fd845a1ba2210c249058e09bc13681070841160612482a90a1b09bc1368107122d12ae35682bb0dd51086442819b15bd022604486f90e861cf432587510d7e1d2c3a783c90e921d043a3840907360d7c1df8add0b99022604487090f5a0f243cc87a107361b3c3d5842101ee125c11c87a9037610dc23bc9d110d9108636787770f420f243cc839b15860cfc54c86ae867f128416484af06370fe4546408981121c3c38686b907921c1c37f870508120e6c1af83bf0e0a1c2c183c35111ed0a0e128878510b20a22044c0890cda)) (q (ReplayFast.packedGroup 6 0x19dc339868d02f219c409c8097038a1a2a10ec4a101ed0716269864e82f30b440e241398d1a134c09c82d1058e019c256802c827304e434684d30cfe252433c868f038a19c40b781790d150716474883e835708b433a413985aa0b6c33d84a1058e28d425783dd0be50236020802a800b00143ef808c8253087c227408d800a1afc002808d00961d2c3a3867d015a192c39e874302721a7c0948729092e08e417582ed04ca15942b685230b8e179c092808f09ca16742de81c507ca0fb40d58423112603fc08280410e920e6c41680db06b506ae33e8125005a05644498395035610b209cc0ad07de06fc43d87490ada171c4794129800a04e2046c0050fbe0232029c3b7085e041403f890306d20e5402984fb0b7902360028747009619f43a580ad0e7a1d0c09481bf10f615942b6857d100a148c2e3808f043a0f9421183ef083a03fc34f83650e52125c11c88690532132422b8143011a1cca10ec04b0cfa06fc43d823b0ad9071605681c4837f25c41548a11095d04a6002804b0cfa1d2c3a381bf10f615942b6857d100a1afc29180ad0c961cf4092823b07ca0fbc1f6869f06ca1ca424b823910d2130c260821d02510d962508854847702b42e381c591e61d220dfc2a9000a012c33e874b0e8e02b43a48409037e09942b2856d100a171c1ea88f3092228ca0dfc23910ce1ca431384a11466203202ac041020900a629f8520800b012c01486890f3205d4269805501ee2af424b82db04721d142c6858f0afa20143de88690982087422b87570cb21e6c466886d0366071404d81c1000901563cc84390d560ae405284d302ea1ba449c86ca8053012c01480550d1a0aa405686610ebe1e1c37681bf0d5e247c1b282e10d9e06d449c894304d212cc2b2856d0a46171c3d089af01fe25741cd88f3105a26ac06d893707060fac11d859b06b728f41ad43f3845a06d441e8324873b0e741cf811480ab012c01486ed0d1a06fc48f83f305aa0b7c16d872101ee09442508055095d0fce5618365815a1ea40e082690f7e1644192822d0d9d06fe091833f0e6a0b6c11c84970d1a2b0c05687a9038209a42b2857d053221a40fd86cf158602b40e082690f7e16442b685c70a4619843c3822d12ba0c940af84e50bb21e841cd88f301170e0c1e983f2811304840df887a8053012c26986e5015a05d44a080f700520b7c171836505520b24045858f0a3a178c197808911420414351807d126e145432b869712721a52045c0ad0f7a022c43d83ef0d2e0704358436580520b8c16f86e509a605d44a080f7094202b402583651466022c2c7851d0bc60cbc04488a1100210aa32bc65707de1ff245ac4a106c612841288abf10b5015647c840080531b94025802905520d92014c175015a134c19482630b1a163c2c8847308f208dc11d823d100a1ef43e2851f1442130c448887b06820224450840d005201521b2c2b9056e1a5c1b286e491030d5c1db4365856e134c0ba894101ee12841b246e580961b9445a82db01ee134c44082c9118a19d2440c4d30cea2204462c6710c9a05bc49c867291030b6c44080f6916b012c33a88c50ce222d416488da916b012c33a88b511b719ec269894f0ce52316269864d11ee19ca45ac04b0dca134c44086710c9a0fbc0fc808b0b1d2206250883f895e20e61fc85f2901b1ef445a48078b1a201443348019426102428a87fd81d60c9e11e83268dcb0adc025867486830d0419e8757112219fa044c0350cb2235c318404b811202dc39387510f5a012c38786e50ff30f243cf46e58daa1fe416882c70d6a1bcc39d816f0dc91fe640c87b1095e0f943d3877d0de61ecc1cd87f3836e107a372c6190f65047641c811d0a71012e1e480b701121eb43f9804a892b02844df86e485bb20cc501404b8ea21c9c3fc82dd0de61b543cf87a707361df439382370f261dac336822d0b3e15b42e387b1092a0d44372804a8ff31b54393879f0f4e1e4c3b586f3073608dc116859f027615943df87dd0b9616443db8325084605dc46e80b514611fce05b88da809706ec331854d03ee07c402589fe8173093c05c82708fbf29043a64733822a14b42d841df812e09d20c9c19303bd1b9e2068ab2864f028419346e58142263a311c86d0c4624a2262c38d0716131232bc4d312c118b60b782bb0651167e15b87f28af717bc223456386be281a08fc2a1023e0a9212bc257100114f6269883e8a23005c0e44243848627fa27ec3f70c3912ae1fb876882730b242508139095d05462df83ae823f054408f4495816a0d6453f44398592128425783f90aad103e16886d686eb12bc1fc876c86cb275c2574327873e23720e9c1d700e506b60318563046505e62048179101a08ac1f782df02de201c40e85e10bc611c42498495100a27843e284c5075e0d5c1ba41798812201a0b6c07f085d02de1e480b682330fdc54640e983ae149205bc0b7011203a439086cf0e961e6435787a10eee046416f87ab134a075c1af84b708a617ec2f78aa682331c843cc87a10736046438486cf0f561ddc3d082df03ae05b43d489c50a4a025c301826f0af608d4441416d85be0b1c39a86ed0b6a1f7c03941198eee1b3c550879881d303a435f87470e921d04207874e81d302dc04484d301d21aec365869505be0fbc0b78a930d9a1ae4204839b103a125c4b180f7012e) (q (ReplayFast.packedGroup 6 0x1b3c001802f0dda06dc3d4402f805e12c418c83a90389010624f8016805f000c0d4802f00a609b413a824f049a010406485aa80830c64258804b01f603dc017867300821a52029c0fb01ee00bc18c84b10096014c339402f81f603dc1418041005e03ec141813501ee01040f68003035209b413a824f049a025c4cc806912360174064860680bb05d4269845f00ba1a8c04b808500060c64258804b0752019c068802d00360f9448380ab07a215e209ac1ed000606a426983190962012c1d48755132a0aa404b87ed010a08641f2802d026a019a141c3190962012c141800281f703ec00141ed83da000a141c4110d1d07b616d813882db092c511413981ee03ee12581a9144502ae269808503da08644f1400389620c641d4800280bb05d426985e10bd61f74402859709e2278c02a84d3046208ac02e40558156015204ec5310a39000e09c81c50006027407d82d505be0b6c390811b81ee03ae12484a1058e28d407582a081f71b3c05381670dda0aec11683250b22147c449877681f300c43eb80d0813b000c0e286af013a0b4416a82df05b61c8407b82491292128408d816d0541027600186cf038a1abc3af87870272012c376822d01f61c8419f8735055a08fc141817102be027414d80f910be15cc2bf87c50f4221a41cd89b703fe168214dc6e101c21e82141c8bf0f4107be4738919020103ee35782d1049225243aa805f011a25fa04ec0ab013a03ec07a89ff04f6206c0f7424792a622f2001c1c50272000c16380f700a700bc020c3ef014e0b6c0ba84d30082229a017c2d1058e03dc16d82a902ea134c194858d100a1a72001c13902ea134c0e28003005e0b5416f82db01ee28d40868247014e0fbc15d832f025e08b429985310a3e170c2f1810500a60eda123c4a1049628d415080bb01d72524049816c805f05d4269802f014e0fbc316804180820862017c17509a60a0c07b8497055a0ca42c6858f0b2216542be88050f8a147c2f384c5005e1fac42c833b04ee09244a48755012e03fc06a856905160a6414d819b08f2091c0ff806907621464075433b82ea134c15683290b2a179c42c85910a3e252c24b858d100a13043f5802f098a15f43ee80bb047e217c0398869053208840ff833b01b20454295852d0a0e01043ad85b0867705d426982ad065216342be80bb047e21a43ee8073032e125c40282990b2a179c42c85910a3e252c3f5802f0156027408a85290eb6136a05dc92d01750a0e26984a103ca025c0d6808502ea1284269822d065a28cc10cc5950bce05d4269828306b5017626286fd00ba11cc51541ad8a1e1a5205dc3630d35000e0e2800305aa0b7c16d80f7049612841508a350176024c36c816d8eaa1e14018819d0ec902ee4a486d8810b05d4092823100ff147c3dc40698d4202ec064833a8007012c0028139038a000c011c3e5081e12ba001c023000501062c885950a3e179c0b681048047134c0ba86b7008e08c43ea832c800718f403f80f709a605d4042832d092e2074204840d0716000c02085e10bd6178c3ee880509e21f14260810501fe0edc10c8023067a13a428a8069035a241c36c406984ee1d64075404182ea134c217807f000603dc042832d092e2074206838b057e010435d81ad0432085426087ff00e501062698175010a125c40e840d0716134c0ba832d0456141c2958385080e1b6411f894701b204540348041020a146c3ee857d100a1a0215fc755129207ae124816b9256004c046c19b1021000e07b84d302ea02141c28497103a1034203838b012e02ac04e808d0bc21f742be880500061302046c17509a610bc04b8949013a02ac07b8085092e2074034c6b70dbe134c0ba832d0db20e142068407071608ac56785070a0614ac08a8599047e1024206838b092e134c21589ff09b615cc2bb85750afe14fc314806902d610fc1c8836108a1021624b881d081a101c1c5858d0b2216543ee857d100a147c2f384c112960d6c04b80a701560274001c949092e1b6411f80730442140c215800306e607aa03fc17509a601fc22b82830c7a0234042807d0bc90a0e269840d0dce20742f187c51179023603f845705220a0c0ba84d3011a17842f585e30fba201427887c5020a1b7c1db88bd0046130410c844e811b05d426986a3085e0d6c3f686b70456139428385030b7a160c15f86ef0c920e541b8890306fa0e042df85c9011a1f74215428380fe25243aa803108ae134c24985e10bd6178c40285970f8a13143f688bd09820a0c10c81ac892725243aa803108ae05d426986a306b61fb435b8283852208ac2838583057e048c068801301220a0a1adc42f10b216342c78591100a1f1428f835a88af092c22b445f806a00cc01b8a6280ff092c0ba84d3065a16342c785910b2a20143e2851f0bce1b9c217845f00fe115c082445f885e2164125845706b5113e262844e86b7252c2628105076e240c19e835a88af025c137444f8a0610ae36c86b700bb26a437e401d803a0172197c2bb065e2094097435b86d20d6a207c49f12250dd61a1833d08921d8a1adc3950b7616e429a84ef0926117a176c22d0ca1071600281c50d71014e0118052838b04e4002870905da071426982c9081e03dc16d85b50b1a201446042ed8272001438482ed038b1a6405381c50e0d0bb6002823b92d60dd209cc04b000a) (ReplayFast.packedGroup 6 0x68e17182d501e6068c36286ff045a23f40a783fb0d49068e07982d505c612c42638003062e053c0d18175081212241b988ef085e1b443638695014a22bc13480430ada15ac29185e70f9203fc1bf842d07d2036c1a18369089110be026842e86e71ae4385804d05c1068e07982d5029e12543d486cf009a247c170414f84a2128416483730542053c0d1828e892b0b8c25884c7078e000c25883190d961c1432c877f0eae01340ad800504321aaa18bc7970d9a1c1c3b0822d07f6234435642e385be046c163829a85c306dc21740d785c20b8c16a835f009a0c5c28d854b0b4a0db41b7834f072e08c40b880d6872f13bc2dc8396862f0b541af84370b9617e41be844d039a12f418b828e8727059c0528848837303843ee85cb0725056e0b380a5115e233c08281b90a3e18942c8815a8913252c48c8aee88e3059c052883d065101fe03f8102885f08b44e1439393da22ca189c69b0d4a1abc026825985be038423840e789ba039a0d5ca550ad502de0d583c9016d04f631988fa816f06ac05b833309620c6409e40b7816e125438242578796131c02541ab816e19cc33b833300061a241e3868d0d161a0c26981ab1252256c31741ab88121a1433f86310cf6234433883930ce905e605e80cb0c2502fe21b8259110502de05f83c9092a02fc05b84b106321c74244813c817f02dc33986910cf21a3c4ea8674816f02fc05b849507921b2a05fc673016f02fc24a84b106320f2c05b83c9118504f61e5804a817f12543448691078e1a34269867f0c6209242588319090a05e434186710d1e1a2c0b7840906be12fc48b858108b611842d285e114ee10bc09e80bf04de06ac40f40bf8492033c05f83b91246184c0d2822704ae0c4a24ac8090005046e258831905aa0b6c08d449382b200b223bc00d129911ce164869688e3134c4fa402b814600aa22fc0b512f50076019801c88af0ccc3f4444f893a2142217c6a30f6900ae1aa802a87e70adc1f9442b8916158a208c33308ed0176245805c80f30b2445a401d80f200721a1c3430b65103615b8938880f122c48843fb857229e21eec3330c4108f611e849487af234421c43d185b614f21cfc48715a903a624780e8872b123c38d438f855e0e3a1c2c33314b50e0624589c484070ccc10141178916045a1bec48b0a490dce250885a86e30fec08c435b849225f219fc2c70dad0cf608682a28507059c05380fe848f11c4123425f815a1c7c44c85c90ade21ec0e086d8843b059c05385c1113107b61688a8683cf0e6c1a88437026a048404b85ed0a26265209ac39b113216fc090c35f0b96238c09a4069846e0482001c06900061b440f381ed0d7202b410e856d0b8e1b1444c86cc843b087450c887a83db01a4001825f0d2a079c36286d103da1b3212fc2d10cb62a1a0f6c35102ce029c4a285c909e203fc06a80e10d76092414586d3039a27120f3c06900060f2c33941e1886e0782034c1e703da1de403480f713ee1dea034c1ed000601a410c86a502ce1b8c0f6800300d2079c3bc81bb043a21ec2b584eb0aca172c056822d07e624e425d84b905c206ec32987530ede02b43bd878103ee07c449f804703a20e6c4d583c083db01a400181e7043a02b402689d90752097c07b8239119e056407981670d620ff40168a1903d9097e10c86b1143222ba0f3c06901e6000c1d481e70dfe09cc07b82db04be0ab4371425f875203cc13980f70ef2097c14186a5150e127c19d42838dc603cc13980f705060afc38c433b802a003435e4283845a0a0a197c94902d61d5212fc2d10d4a1b8c0b380a7045a06dc19285910a9e097c38c8283871e1dd212fc2491119079e00181e70e161b5c1a8804d065d079e07983a904e603dc0f382ad05521b0c2078a8683cf0ea4079827301ee0b6c12f81e7067a25bc14141e7847e0b6c026835103ce0d6c19f833b150d0cfe34b804d067d0d6e02682d10f9e0cfe11686510e7e152a12fc0f304be1c8c124833d050625243aa861b124600c40cd85dc867b0b4435886ef02ce2674116888a84bf0134079835104be0cf405d824912921d5449181a9039a066c0f989910a9a10dc2bd425f85a20cf434d825f0d2d0cf61a880a7133a14743e285ef11321d8444d427389420b1c1258219095e0fd400a800d002e072406882728677127c489832f845a06dc452865083cf0b7c0b380a7133a146c28e851f0fba1f142f7859100e6034c0f3832485370b544e884a1146a12bc1ee891c84bf0d44026822d036e1f842fb844a80d3000c1e58068838723ec31987ee80d301a4341800307521a3c4808351038615ac3e48a0c83870874134886d0c9a097c07b4069838601a2141c4af07ea1da20e1c3cb000501a600186750d061a3c1a880690cf21a44042c437045a06dc3c8887e80d31a3c34186770386092434880690d160354042421d8556087415482b90b5d097e338821987fa0d920f6c04d10f6250c2b583231275077e52c872280b301642c841c383860f2c33b41c38796200c34880d500d1016628f854f124900ae02c81c3008600ac32a41c58b8a1f2441141358bf210dc12f88b70a15045e1cd870281f706a40ef40ab8062024406840858516089c0e681e3138a066c34340698d061a2c347835f00cf0c1c473405d86be239c4e5845280a710dc493402f87ae0e7c08b4003805e))))) (q (q (q (ReplayFast.packedGroup 6 0x4dc46a813700b2007446c813700b21ad400e82a900b60f6c35a82490239016e00e82a906fd007600e812306320274055805b05220b4a02dc059026e0bcc00e809d0e1e029c1cd84c702961bcc075831f0daa0bcc0b3806900b204dc3b587930cda0da402d821b07d60c9c04440eb82ce103436a40ab826e016404e870f003a029c179839b10320b5425783e514e223742e48235047214dc39d833d06e5027600e805905e604dc16a809d058e1cec16b8727100603543be821d0f61027600e812300b204dc40c82d5075203cc04e87ad042202aa04ec01d024604dc16a8059075203cc04e80ab8e760b5c39388030eaa02ac4a4409d803a0bcc02c813705aa0c6451a80eb021a1c9c070809c803b04dc02c86b505e60e6c40c876b0f2619b41f0870f098e02b40a58207059212b439d86f305b2063411c856d0ad6148c2e3855d11220e0c1fd8321063e233c4da80ff003a036c107812d03fa065a1fdc059026e1cec0c687bf0b220ea4079849300b220bc36a42079032081a1f4c23911b90f86565808087b7232439d437f826e016416a872705ae1cec125837e86e7059c053812e85e704dc02c87a680b702b402c81370ed61e4c33681b500b60da443d88af043615b4023852306e5084616387c2825b0aac12e831905a6048c00e812d041e08440fe81c109c504b603e822d09e9022605682f30b12161c2c280570112149c2b684ed02590eee39a82d70e410a0e02c881905050e4e25783db06f50a0e04083f906f502760ba80a7050602741c9437b86f60eea1efc013034a0e9e24183df074d0f7616a84cc87a30b44537413785aa016409b43bb802a11da1c9c3ef025d0e060e6838086ff129c29c4373828216221b4c1b51516156c43d432f87160c8a0a5c14b065d05060a08a8486bb22644ee8116867f0a3412981e2865f05040a384f280d302b4034832d81c2159a194c7070f2a1b320f3caaf0efa1ecc0f387b086470e24396878283cf079c3d3431783f21a920a9c3e102a50c4e1a1844685c71bdc43d8a0b0db50b8612281fd10d10b7e15b86e885b702cc541427f84fa09fc0ed81d91175071e0db81c6855f01f41f9822909e9089e124892300de089c4908802853703841ee4263809a01fa0cbc0491355053e1cd87f50319035e3d087a90e4222cc376857303821ef450140b7858e07941dd84ae80ff0ab40ad4079836a20ea02cc079016e12c403f80f700b2131c001814f0d8a1bfc3bc87750ee606ec31180d6829f12c402c84c7000601fc0a786cd0d9610cc1e386cf140224a20a7c059009a053c0cb84d30e121ea45728230832f065c0ba8709129e1bb20cbc1970e8a16342c788050f7a09643d189290f51065e36b82ad06e5053e2588059098e000c24b807f029e0f1c0cb4231837613fc12c4197809a0c64382879b0f2e1dfc3ab8abd047206ec12c85650ada15ac2be852309d60a5c0fb81f3042608c41918197143a26ac081414f883212c402c84c7000601fc1e3814e84b306ec436414f81e61c143cd839303762a94249882680b3053c02c8775078e1ddc269899307a21c64352824905a222b202cc14f0536016436686cf02ea134c49488410c5d016624b804d04b2247c02c84d30f521abc157815b0dd9096609182d1019a203c4a4849f01762a3412c8aa880b3013424b891f00b2098c18982af07a22224070872084c71ab4157826280b3247c02c822d0dda1a5c1e886ea80b30164196429b878e053a131c7a302b61baa0fcc6ad0d36296435941ed801a0d720a7c0f303da053c1e641ed8962218c0018772829f12c455780030d961e6c02686e9055a056c0b3814f0d55056e11689c90ca1053e0f6811b893e155a03fc11b075201fc1e383d7029e1b1437f87790eee1a940dd84d302b5053e08d807f078e0ea41eb891f029e134c36787090f521abc561804d0376068e052883a829f046c03f83c707520f5c48f814f03461b3414d869508120ae405281f9100e098a0d1c3a907ae12840d184af11fa056c3c641a3809a0aa419488fd0b2211c42a786b105da11ca0a7c4a1029e12bc1fb876c82b70ae4238414f85520dcc19f407f82360ea425080f309620c64163824b102e053c0ad83d7095e247c1fb8371002a003430e80171552244c269858b009a0384116807e82b71c8c35d87190e4201340ba84d301761b6415d82e0829f1d544a487851246066c3dd411b8962046c26380030d961c140d18772823703cc258811b11c2000c36587970e3a1dcc52c879c8237092c163832e80f302dc16d80f70236056c26984b5000601e43b980d7878e1dda03cc11b02b60b8c25a832109a60b7c16a814f01ae1adc03c804d0d2e029447e883a83471e6c0dd81a281af046c0ad84d3096a0b8c0a78003063e0c8425d82df11de068c468829b009a20ec052869b04a2035a14dc3c70d9d035e026829b091220ec05286b10d4e035c359429b809a1e8c3568651014a257c2a641a389620c643658005009a086445786aa829f0b7c37a86b90e161c04320870704a2035c386411b85be0b54154811b01e6053c0d1807915d1068e07986d7029f0adc15d86f5029e1a6208dc2df02360a6a0adc2df05aa0b8c0d186e30dae01e435b8697009a22bc0dd86650ec61e2c0ad41a385c6128416f81a30e461aec38c86f50382013417088af02ea1a6c39082c9150d) (ReplayFast.packedGroup 6 0xf3209bc6bf0e8206ec0a5404b80960f243a3404b8e9a1d040b383cb00961d043a5835103ca1ca424e8749073605c4389823f03060ebc09b85be83070f941f780810d3d04de1d4813682e31d241cd87410e961b244ca869f03520fbc20f874e80972b2402541678e9a025c060869f07961d2c44e85c50f92208c3a74093894a092c0ce876501260a8c1868204823f092c13688290bfa1294152811f07c6293a0afca590f2d056e20483c482a708e40e082b104c1053e1fb85f2800b0ccc40c849d0009052e026883a811309240448922826f172c3ee849d0e8e1d3c08b8403099e0b5444186be825b01643cf801d0d25047616b898281d7066c0cf828681b706ec0fb40d9871a182c23240a98026069c0a982a6813717543018334813329742d240618152026403086950d6e0aec06c86b9014a2864134856b0f921ae43688a190135036624e863b01e602de00480ab8492004c408819b034a26541dc89ce801309243dd8995039200243f3881081530074365409980c2026434a40a3893a02da04cc6bb0d9a11ac369801d0d960f1c36781670d8a03841af80a90a3603fc05286b90206012404c80a3093a27ec05b81db03b203dc31b83dd05ce043c20585010af102a607085cb01d60f14201892e80c30074030849d01ae02ac07b885d0d7208e43688a1904c215ac3e4809b831e1b4a030c123003a127405580d90dd21b6431e86df0dae2344427823701ee0b5c37786eb01c229ec1c285730af202a404d87bd0afe148c50181b309b615841e386ed02ea22fc489810300fa08cc1e780610426136414a40d9803a127405584b101b6036435d40db85520adc4ab870481b3036446880f705ae036c368809d0aca1b343ee8a7a81b7007424e80ab0d71036600e849d01561c1406c879b013a15943ee8a7b0f2d036616b843901ed02ae04083ff0d9502760e08a02811f07040c74055865a1f1a00fc3ed07ce0eb4189401d803a007c047885700a9023e00f86c30039015600f801d15da0ea407983cd01e60ea4139401f80b2206400e82a9095e0fe400f80591032007415484af07f2015449a80f680ab016440c801d055212bc1fc876d04960dea00fc2b71225007600f8059003a015438783a906ed01560f387b308de1df436a87a70f620d7c026835106da16942d685a70bf21f842f7859306f9007602c801f003a1c9c02a870f072a1e9a02ac059003e1c9c3b58793003a023c3d681750daa1bcc11683250b1a16443ee85cb0a3e015405587a6811f016400f87270efa1e9c07087b1043a0f4435a407f83a2142200fc0f30752007c1e64043814e071444e401f811e01fc021801f148603dc04e877b0d8a1de44fb86fe813b029c04e899d0a3a1ef43e2818d11321c2a04ec6b9029e1b42047c07f07520ca203fc04300b2007c09183a901e601fc40c84cd06222484078808b8fb2265203fc24910060a2c18781e30026002c0cd80d11329010e00f807f02ce0074021808b0dea1c6412f87228117007407083950dfe0874385404394fa029c38f87830eb61c1c3ba87a50086090203fca7d014e0ea4079827301ee01fc04586bb0e32267428e87c511321c8a045c01d047e205203fc6cd003a1c7c3d28775047e26742b88882803f01fc04e801f123e0074056869507e61a5a00fc0591032007c06b809d00fe03dc07983a9031a15b42e383410aca172c199832f15a21efc2c885230afa08e4056801d011605d446b89bd011e0c9403e80d90736036c06f8383143e08a411586b681b31bac1f986cc811703cc1d4818d0ada171c1a085230aca15f4056801d0dda1b3c4ae83f302be022a06bc2c9061609441c9409d813a01fc34a86a513b21ac2045c23901b20a5c14c81fb0a0e14ac2eb839d0116237204ec219003e01fc00e809d0aca15b42b585c70f92086407b82390b9615f420c80ad0666035c50c839b11e60dd41c1832f01b2142c14b829908b20f4c26f40d98932126c12340d787fa197c5548a1b11d610540c18434813b09740c682e2803f01fc00e801f0d360e54356401f80fe007400f83f90239007e00e8059103201fc04e80ad06660ea4079836501ee04340c685650ada1efc3ee857d0b96148c2e385910c8a0cbc1a080d702ea26f446b808f064a01f406c839b072a20b406f801f0db21c8c1a882ae81b3007438f86eb0f46037406c8229143e0fb4440409d84ba027208ec91d072a2aa2086c23704721c4204ec219013a01c203fc07f021a1c240ba86d70d72007411683250b1e17bc38580530e19043603f876d013b1054354407f80fe027400e891f0d2a1ac4352804d02b61f3c55a40f587f21da204ec09d04920a0a04ec05910320272075c48f03710276168836310a60fe430e800d0ed2005400b891313aa17fa03fc05907a218d400e83a901e61a54352804d01d61ab43598a9b0d6209cc15f80f70f9e01fc116809c81d70c5c34a409d82e201341af809d070e173c197409d86be013420c805902be04343e280eb03aa07d42a585cb013903ae245835f073603ac27285a50bbe172c08b83c3082603d4184410d8a9a169c0fa81d501d70db41b7834d072d010e11b8565119e1f74024804304fd02ae07088b30f6e09ec5368242813b05641cd848b06be045c1e1840301ea23cc1f284348113089c0f14069910626c4172405b86160a1a00ec01d00b2)) (q (ReplayFast.packedGroup 6 0xacc130856d0b8e148c4f9889f0d220f243ce401f803e1d3c16780c701e212ba069c2c30672060441883308127024c00f874f058a1acc046870d0f5e1b4c0dd801f0e9e19ac5178331034e1c9416a8691046e029413285650fba29ec3d240a383fe0832048c2390539007e3d7808d0e1a0244051879d0da606ec00f86b302de1dec06283c90d21031602681a28147007c3598091011a1c3405987af0f4a1b4c1cd88470ef5007e04680a30f3a024c39c80910e1a1e3c33487af0da61dec1a881bb047a21b42b6856b0b8e1f2406980b50756007c1d740a387921b4c378822d011a1c343bd80930e721a440c987ae812703c41b24091811a2b04386408d811a02443a7866b00b21ecc051879d003a1a4416381e502da047c0628092814702443a780590f66028c046c109011a0f1c3d5408d8de202443a780590f6604241e480ff045a1a4439c82ad011a1c940ba88bf0f4904263ce87af01221d3c02c87b3003a1a441e587ab093a05043bd87a507360d441d785c50f92112c08486d282830f941f780810d6504260db86f081e30fe44694091859a1ebc04887ab03b2042404887ab0ef6023439287a501c2050435980a71132172427889db0da5024637881090da606dc04687250ef61064079878f0ece1e9453e83cd01221ecc07886b302ab03340c640918122214a099c24b03ca05b417c813305ed05061fe80c710dd0426198869107961eac3d786f10da606dc16a83c902361dec19c817f0d660fbc47f85cd0bc619ac1988187109a1ecc0d38739092e0234392823f11c220a41e587ab02fe1acc1f781590f5e0d443c78669021209bc3d2847f049a10241cd886f0bfe21ac21483af0802006c07183910b7e0f3c1a1850a81db10ec0e781fd0a11031e24f88d2816f0b343aa409187ee234a009c249002603b40ca8288811b02dc046879d01221d3c00e81410d2102460468249016e09b413780310282031c09180d101220caa063c0b7049209bc136866b0d66264407588f103020ce2046c249016e09b413780311016031c04685fe816f02dc3d5815503b30f1c3ce4155816e1eac1e58691003a0b343a740b7816e1e741668154816f19ac166874f00b21ecc24e83c9016d0556124874f003a1a443d2839b0be21acc3bd86f10f5e0d4436981b707de08941d7414184921432060c47f0182268207fc0610d21018e0b481a2804303840568237066616fc2e487dd0b9615bc2788a7b0502239c132810101fe050410f89fd004201ec27a806306be15240aa41c5866608e424b850a834f0ce41988187106106960d284c908ea187a087c497053221a408781110e2d046e1e4879b0d96046c38287730f3a1e5c16683390212252413a871d0352075c0d341bf8bde014c37441978602269c1e5890902f611a44b98a2c82371b2c08d871d046e1dcc3cb879d00d30d7c034411b8f3a1b2c077c6e901de06fc08d82c5032e1cc208dc11b095d06fe15482b10f121cc2077c0ef030e12b419c407f84720d7c21b81bb0666099c0cf856503fa01fa077c0ef05fa12b419840ef904203bc17f833f051106e620481b38aee15e429f85430855069e1be87e3031d069631584c8833f070415e818304ce0d3c1aa8565135a29320cdc2b1032f08e44304193809a08c20c6c2cf07fe203c23e849f03da0ef20b3c2cf12de203a0aac1e9032504fe240839911c60a2a078c40901c201340b489c7020608bc28d85210fba172c275813f078207cc1788475074600ac4ff4067886e0d443c8887c809702944e6400b8e82059c025867d0e9a1d3c35f800b0e922a741af8a590e26265419580d501e20f1c033874681e31d040b386bf0e9e012c33e874914b21c4c005899506562a743a6874b01e2245c201840909a21d42078c04b02aa1f64078414d8816043c1e287fb0299059e3a6874f0d7e192c3a1873d0df206ec3a481670cfa276452c87470e260f1c3a587cd031a11e40df8260831b06ec026817303a207543e68a1706be0ccc21b818d089a27bc2f685f50b9604842a0840508aa29241b6418d866617ec30085ef0a82150c52b8a7713560f0a0b9c37d11be07ca0b3c35f03760ccc32587430e7a0f241e587470e960e6c1a883070cc6107c1df85a7130d052e1af81d7046e0ccc13085650ad61f742fc84eb11060a04228887d05e20bbc071843f0fa104de1998437148a27ba005c00b0e8100a63ae889880171d340b3809700161d1c1a88749113217242e2856f0f92052c37c86bf03761812005c18d079219f435f804d02ce1d2c13b800b012e192c3a1873d0e9200a437c81bf037604dc134816102d205cc2b6856b0d3e148c27587c9017a040406d81f30c1a08540c884e91356151c0f08a5680531d240c686bf079219f40b3874b012e092406689230d3e1d3c0e6889500520df20c6c18d0df21d2435f804b0cfa1c4c52c874e831b025c38986bf02e21d3a0b3c3cb02cd05c645c856b0f9213ac0dd8437127a21f41b3844682cf0f1c3a3874d012e06340cb826b0e9205c40b34197831a1d241e387470e9a025c0b381eb0ea906361e387470cfa1d3437c89d90d7d05c649183810e9d002e04b874d001605c437c41839066099a0b8c1bf0d7e06ec134856b0f9227bc3a7400b8e9a002c02580cf0e8e02243a080970e92059e025867d0e260d441cd80e1133e013435f414b8096) (q (ReplayFast.packedGroup 6 0x127426581850aad084e16f8746842328bc3a3420f8596081e0a383388327064c558877c832706d41d487b10efa0134103822d03261cec1eb88af0d69081e40c8751040e214415e86b4840f1df40268819036a1d44428814900c61ad202fc2cb00bd069e24e886e8297136c0d341198d0618c433f86710cf21a2c159814a800b0464002410582320412023c119008d052e08c814a840b046423640218232008202ac11900a9080e08c87c083eb04642d841ed823226b20f5c119063907a608c89aa83cf04644b341e18232204a0edc11909a9076608c85b6839f046427241c78232141a0d8c1190a05069e08c84e8834b046443c419f823216220aec1190fa5050e11f82e903ae242a073c81b011900d601a814301cd047e33a801d0db9046600f878309161e2c21b81190c02150c0ae877f0ede047c363415d87160e2439641218242067a069c48b01a5041615a8104826b122c09a414d82ba053205fc48d017d037624580dc81570f2405540ed836203b20d1c0370a89026e245809a832b122c381415b890e056a04ec2b70139062e20c84168007062c001417d82fa000a0c4c3f50005061e0c48002830b1054001418187fa000a0bfc431000505ae1e5800282930f1c0014147830a000a090c01f02421dfc363838b07120ccc191876f060e1e2a08fc11f07921a12090c33307921a143b787830d8e047e1c58389070e01341b785a50b9617e41df847502330e241c6844c800b1fbc2b584eb0aca1f740dd84370232001416e4119886e06ec1a882dc80e30ce4198818700e103461a8860e800703443a5805910321eb43d486cf00061a341e4801f0f421e643bb8a9106be002618389e70e59000e068874b00b2206400187090dda1ea43d680f3003a1e6408c82c7023e02ac004411f81ee03443a5805900061c241e4868d01b6247c36783bb04c61dda06dc2d112ad034600f80d10f421ea4367812107ca0f243cc877707361fcc37640d180061c2434681470eee1e6409083e5023e1abc166875f0f0e1b3c0a4816b04da21cc3aa824f01ee1c84068801b0f5201340538351076e0ed42df85c90b8a1f7427887c9111e259406d416b8d1a051c3bb86cf0292047c07c4149809a1e640018709059a252413a872103521ea4033801e828f0dc40904141859a09b40b5882a823f000c384831b023e0202090c0030e120b340a041198f5a0464429410585c2015206dc1050202059445d40d784720acc130407f86720cc417e810880a30af44e0400586b20142001c6ed00fe1e6406d8319000a1ea436781c1056e0ccc00187ad0242027406b87208243070415b83330aca15ac0a387a10eee0e6c1a888650242007a0a3c4eb0e42071c00f40d785b621b435780d701ed036e03f87990e961ea43d080db012603dc11c877702820aa416786ed0d5e0704059884311310506257811f893e2a3206dc7a907ca036c37641038566099a06dc7a1073607043bb841f003d01fe03f87a90d9e01643a58371012603dc37682b10472218400f407f8f5a0f24346881901b603dc376807f0e960184116877703261ea203fc2b10d1a113c03f86af099e0294081407f88061a34158844f0d5e029411c86610f0e1ea43f8856b0f921e843bb86cf131a01fc00f410385aa0c04390829b0f41036e3d680c70e961eb41e4868d00c2234435780a50dda1ddc3d4822d007601342b584eb01b5037624b82eb08c20692024c0491195034e1248803050e03540e681030a3601f62e585f9131101460eb823706660a0447d814710fe289410b807d00a1011e0eb8437046e0ccc0568203106e24f447a80e101ba15942b583610bf213ac2d18a0f144a011c2724007800e034a087c007034d002600380088213001c23440ff800e1eea078c0070ec901e600388f080eb001c4754071800e2132036c00700e9015615a810e80770af418a4019800e007430a8347069201642e9806100da182401d80550c2215443958ab900320dc40ba858b009a22c42ee4055800e007430a806d0c1200ec02c85d3093a0de413b807111a20f1c30385e9123e0ae402a406d800e01642e9806106920d1c4e7801d0c2a05244fc835b00321e34303838f045a16a2032c2c70f110066003849d068e0d2400c886f0c1a007430a8345139e09ac4294019800e0d1c1a48609139e214c12d82a9158a183400e80610c2a00ec1e3858b003201340ba80790b5100ee0038097014a1e341a2401185d208fc3ee88b30c0d003e18184d0800f003c00380110b160044007800700ca00ec1e486128077004400780070c0e16ac01d806b94b2007a032c011001e001c032806d00d620842c586070022003c00380f1003216ac01d848f0736007c1af85dd06a203a418385fb0c02045c3e2854114bd03c601d806d00d601940088007001e0f1c1e586071042162c30980e1003a0e6c30685ab009a17741a889d9133e182404b80a70bd2072446340c785f6031a046c04d10f900ee01d808d0c8608e400f863f0cce286415887cd0fe10236323800706b628ea01ec2d5053100ee323806d00d60194472803b007a2aec3378011001e001c128828f05ea0164306401f811a007c1e587aa818f1294266408d803e1eac0ec86910ef6023438686d313b21eba03dc07b06dd024e25082c5095d007e3bd808d0e1a1ebc36981bb01261ce411c801f0d66) (ReplayFast.packedGroup 6 0x134499401b80361c1a04cc0991209006e03c86770dfe1ae4026870b086e01ac387848500b21be437d8641081229641af86f501d60654202815b08f20e8c06a80df0036212c1be86f70c06180406e854100920db40e781b106aa0d3c0ec84d7040206bc0cc40eb80d61c3c02c86f90dfe01e433b86b914b21bd438585d10a7e0df40e68a530dee125c1af801b009a14ec1b7836d06961fec31485d509e2138407580fd012e21c43b640eb82b2109419b82d507a901e635c806b0e1e121438586ff02d60f24383870506be0c1c1cf4077809a030c033401b81aa1bec0e681d103aa0a2c146825504a601e43048077003607a2066c5cb0469032e2688229099901ae38580eb0df21bfc066849d0cee28b435c80cb000601ac48486f481d71bfc38580cd0cee007438280cb02910366026806680d71bfc0358706819b1ae424e870b07921bfc3828707003e00261af848b0011032e35c80cb0e0a007437c8023036e007c10885f50b8e294434c82cf0475032e06586f9003e12743838a59106a1bd2065c01f086e0134258864102ea1db41fb890f0e0e0aa40118a5909160d7c11682ed036e152c2a685530a9e1fdc0b985f90ab215042c880df03aa11341068049064a03640cf40c3836e008a04ac40901c2075c1408095037a1754278855514da04fc4d481e68127054c01140418a7614fc020408d82c605dc0d8404f844604a2020c08d009e13e42a4401181260044020800a817b2a8c3624041831a032c05e80410b150046008809380761d1a008c011059e002a008c0cd0022014e1ff8155121d0046066818d019a05241ff8a15012603dc428849f002e0042020c04110a1004611c8023056202f406580c3012e05e42ee81c10fe215942b6856b0c3a004429184eb0f92014c0268893024a07cc328896502c2085410240d789421cda066c971101d032626584cd060a062a046c44d08a208840ee407d843603aa011c6e3011a1b5c03e80230dba1adc02c80f3023e1ba40268a19115e1a5c06b8956811b007c03e82070dc6008c36e86b7009a0164079811f0dd220643798175011a092437580ab06be03fc0698271061e22ac3ec8810811b01f435b86e30db2296437540238d6e1b8c011869702561b5c16686ef040e01f400f808d095e244c1fb80430dd1023609586d7059a01f4079847f093a128440c826d0282238436d81a90db20ba4046402382561b5c16686ef00be1b8c1188097019a032437485a9049a09b40d4801f042217d42e38023112d08c609586d7059a09bc23f80ef122504ae371812b0d6e1bbc03e89d9046504ae03e86b7143204ac36c820701e61a5c0b486e3018a0acc27b412b84621a5c03e86ef040e1adc375812b04671ba42078850846301f43778207014a1adc45c856d0a46012c375420782921ba437582310d6e01f4371804d01e61bbc4f889d90dae081c36c814184920502010c0210ee1081e1cd80e1133e029c34b8981040d08c603e80f3023e0524374407d80fa08c437486b7003e1bac3718a8906be08cc379881900121bba11ac9e7022d08ce37186eb06be2a241cf83070ddd01f60b58674808b0d7c0eb848f07360ebc2df85c50b9617e403e853b080a1144071836b06da10fc21e8391008a080a06bc6b7003e1bbc25682a913de17dc2b780d708e61a5c36d82cf13ee1b7206bc8fd01ae03dc04986dd05b609a437480a504630f2433a40d791fa035a115c301106a1344114c4a30315060e15881c10305089e1668948844b292c05988428237046c4ca421f86fa17ec2f7808e842f1ec41e4879f0efa1e9c10f81a90656035400f8aaf042d087e1248271012e041c1458381003d08761a787da820708e4081421786be239c51f8211886e176a104c3d9031507fe1d180e3078106fe162878911f21da20dec47904f20f020c9c2c50d12053c3c44187830e0cda0bec6f514d61a6a0afc2a1054a0be443b413f837a118a040c6d515962064040870f0de6064c2578693059e095a077c3f9010103660ff80d881470b3403f40758f361ba401d87470d9606dc116801f0f2e1dcc03a871d03ae044a03ac24900761d1c02c879f01de1dcc00f8a9f0f2e1ba4365822d0f36196440c84210d921cc435586c300ea26ec0f183df099501d6124801f06be10dc0b581b705160a1c06a810705aa01d40a6899500ee04fc2ea85d10abe14fc1be844d03aa028c06c413f827e046e0d089ce822707c446f837c81df00ec3a386e90d961a2400f879b0ee6013417681bf0a9901b608881130405000e0be800300d9039e3de88868077007c10b879f0076046c16a80e70e3a0ba4514873081cf057c01d86cb01de1e6a01dc0e70d12057c10b879f0d96082438e82e90e62001c355864d0dd2075c11b8333007615943ee828101c21e5a104c6cb02be1e6c10886ab000e0822108c6cb02be1dcc0e5821d05661cc2073c6cb0d12057c18c8773043e1e6c0dd80e70e3a0844104c2090e61039e07388fa841308e410486e8843f0aa410e82cf0d550876344815f0c9a1e5c026815f0eae0d7c3cd81bb086e24c4134817310760d542b681d503a205940f488a282bf1c1416687730d96007c198833905aa046c344821b02be1c7210dc07909c2000a046c1d7047e023440d827c842f086c10b810902360b5419b421789c2085a10dc303088508660af8772842f)))) (q (q (ReplayFast.packedGroup 6 0x17dc2b7825904c20b6c07b84790a2e0b243564033807200cc01b80990ca5001600186c5001a194c00f802f003a03cc00589f701ee008c15b800514861c62017c6d1007a00bc11b8a430e4500be01e80610006002c007801d007a008c15b822d0b3e1efc2c8807107ca15b427685650bf20a44332833302de02cc0978325026201bc0a2805708ea00bc00f852b009e071a038c3650d6225543d1406f807a007400780030016008c15b88dd07ca0fbc1b286b080c31ac407a8364807b007400787790cca000c00580f704720aac368803d0932008c2cf822d0ada15ac3df85c70aba164454581fd03f60a4c09d832502c605dc211808d08be07aa01ec0f7001e1e8c00e800300161b44041839b05561de43b1803d07d223341f683e70ada15ac01185410b8e1574477822d0766007c1a9835f14ee076a01ec00300161b4400e87a30736003c07b82390ef21d8c33280b3016a02843b483cf004623bc2cf84110aca15b42e585c7007a007c08b841d0e5e069201ec49d0556007c1af839b04720ccc0d2843f07220d341f684db084e0ebc2948403081616fc08a84cf0afa00f202dc9e70365007600e83c900190076084800300161b2c00e80f70f3627dc00f401d8006042436582130f36007400f81090e3a08dc430401d894a1dcc00f830b04a2211402d8797099e03540e68403080d0036001800b00e203dc0118087058e01ac00680010cf21a3c04e81c10ad61f240c7801e801b000c005807101ee0074049800d074a021c163806b0552008c24e800f02ea007c477806101120c2c128855100de133a044c151018a1c6411b80bc801b000c006800a810f000c005809310a60fdc006401d85920f5c00e812480f705b407c81e480e3021c0078089010e000c005800100f601ac001800b003e0aac11c8023017a013403840878006002c043806b003e0aac05482d701860184347802302a6023a061c1c3019502a633c872313ee0182043c4b10126003c001800b0046007c06d807b045a05440b786190e3219e439187150e3e01340db82ed138e098c089855305b207442918087135e07a2049c4e1001d01c60da822d03ee039c2a6406f81521102034c2b7004500560dd8090801f003c0a4806b0006002c0b58015003e01a400e80610432030c52189f701ed01a60b580d0801f05ac001800b01a200740a4807480071274516800f018e20d426680f705aa1c64034801f001e1b14001806f026e0ce2034c00f0d8a007c26680c701ee0b54034806b106a003c38c806f91f615cc3de809300dd01a6266830509960824437400f80d201ac03884a309960614007806900d601c427083f7034d01c624e807081771e8c0ef868e80f306dc048407180d201ac26580c902fe21ba034c06f00e206ec00f806900f20f2401d8091032e1c7a048c2110bea15042f685cb06a20d7c1cd811702d60dac20d841e80f301e40348071003e10dc0dd868b0cf202444848149028e00ec33880b3005101e60348071003e0c6407989d900760524048871f00f20624052815080d301c400f827702e201a4066868b014a02ec3ca40cd80e2007c0348171012e139c06a81bb079200ec033803f816600fc08586ac80d308dc07480690c060b542b7833105521fba05dc44f02a101e61af81bb086e0134498835502e607540e8871501760aa4134883b0ada148c2a0810100f207a205dc0bb0046031c15e810d10c101c6366801f019a1aec03886730122052401d839b1371033600f86cd019a01c433940cd86be0ccc070844305aa29ec2bc8543078a100c54b84ca80430e6c01040718d9a007c1e4803b00e205ac24e82cf019a0fbc34a4047815a24f401c81bb008d01be368806f158a055c39140cb8e461a3c3bc8a590f4501be00f8071055201bc16a83010da21c8c0658137859a01aa065c13d02a901be09b818700de032a0abc68f0f46007c52c877881230c040ab822a802f08e4199857d0a161164048400d802e00320c4c3a90021017e02f899681871c4c38e801d0cf1006602c82170e4d0056061879a801b0054006801882a31a940fc86708033006430940cd87360d4406681508187030c3a6402986a200a20c1c6930e4e007c52c87a682f70d7c2e585f9022e12dc2294179893e2ada0aac8ed0045003e166800f0671042603a870481ff1d3407f8736801f04240bd800f0412214a09bc109066d04862f988e910de0fdc27080d08003007c474800081170b3c41f4001811619f401180d1158a2b1c349868f086e1a0c33986310d1613840e5835f0812214433d86710282125c33b82390156087c0e880af0002116c09b4001800207b2057c3910439000600080af024102ae23d83be8117034402c869302aa19dc044c443061e092427080ab03c60224045881082ab055402c8a430d250556347867313ee19ea0a7c14f0305054e3e5815281a305e434980590cfa05540c48683030619dc162867b0472125c1678671003e052434586890c9a0344347418982aa25d20c1c8e910dd05e624e85f3030a132a0b0c823019a17b20aac1890be504ae0e08022825308e40c141259072214a08fc5bf076103fe385824b037d03f63d880590e9903ae15e895481870074347408384720acc4aa407b80c219ca03cc08300f5006e00f801b00f2052438240798d721c2c06186ff0e160d4403c86770d72) (q (ReplayFast.packedGroup 6 0xd7c01281cb003603dc1598239092e07bc1f48969119e037c1f283f107d6049c2b2815902ca005c016897903aa05ea003c0070da2001c00880090016005435880050d1e00ec00f800d0ef2008c007801b0026009439181d30ae222a200ac2cf02f21da2008c0070da200240058167000a005401187690d621a3c3bc849f10de004200ac0070955004600d800f836a003a003c00d002a009c0038009001600ec366801f000a1b141af802f0d76072c00880f70d2a13f41af840901ba125c31c86c1090a10dc0118977003602940e08239015e02ac015810307460e842b2856d0ade087c2be85cb0a82026c0d1815b0092116c14f81e0805f03840ad85d509e2196c42886950096006c27e886e800f00240058015004e001c00d82cd001a25dc1f284a9035a029c01286bb0d9a102430b4007804602b400f84370012002c0e086c506a2084409485f501ee171c0038a510d29009e00a80050ce5005600680090016001400a88e90116007c0118671036e1a0c0138689032603dc0a7801b00020462013c2110bea171c090889f00350076004800b0d4a001c07b82cf003e194c01d80050036008c00c817d016e089c19c807d00bd00660db8497086e075c0e982e9047e15cc2bb80bf130a14fc4d181fd0a090056004801f0032006c00a80050046007435280110752138200ec0a50356014200cc015001a002400580050046007c00e81230ca61d4c3ba801901ee009c0a08718804f12140db81d7012a0ba40a1823f0ae615dc117857f09d604fc0824025800a050200ec015000a138400483a900221a9200ac0090016001400a801b003a0b34012805302820542012c00509c10076004800b002a006c00281410012002c00a801f00360b34021803b003a11fc24f882b04da033c288401d895e0fdc5398a5915510066160824b10ea29d43ec803100ca12840e4819d02bd0056004800b000a007c01189d9037600440078151033613da007c169057a0312006c00900160014001869301021ec436a80230d6a1df402681b7001a006c15e8062801b000c3be86d5000a05040c140098006016436a800900060164002812d0efa0c6407e8693009a052400f808102ea060c35a87a706be003400d802301a608b415d89e8801b000c02c80810d6a001434981bb00d2018a004c003063203f402c80050efa1a4c2c8854f0daa01341768022800b0f240028009003e12340b58003007600343d887790cca1d8c36887a303ae10241af81b9022e174429d853f14ee1144229843f087a11840078013050a039407181b1039e135c0fa83530089004e00d82cd063203dc06b80ff02660192007c0030f62102422b80730d62001c07b400d801200ec00f816b000a000c006801b046e003c009877d0eea0e6c00a80f7000e008c07586a4802b0ba424b80be802706ec00a84e702e2019c06a8097007d003e36686c5012223bc35b400d803e00ec00182cd001a1b3436a86c508120d7407d8090801b008c01d801f086e1234001803303ae06dc006877d0ea61dd4204839b001e21bc1f2833b088a1f944e983cf0bda17d422d835906ae172c2e381ff0762080c04b846703ca03da007c47f09221284060882b01ee1a9404b823f07de142c08f400d804606dc00f8003042201e42fa87a70b8e003423f80c110561ab404b889c801b06dc10885f50b8e17dc2af85ed0afa1d6c43783e5083e225c5548479012e03bc0f286ad01ee02c407682b505d2082c02a4009800a000c00580fd00b21df436a83c90f3e0d440118085003d00160b5801f01e6000c002800f01ee0024006872711c21c8c38c8497086e0f2401d871f06a20e6c204835f0122045c1ae80ab004e17441228040801b01fc00686d10d8a1b3404882cd004623bc00d4009800a000c004400f800a000c00780098016016436a4005801203dc00280590016003e162810e800b003c002801a801f000c0098019001e1df2004c0050036002400cc003001a002c02c87f8801b0f2401d40098012003400980590016008c3d1871f086e0d4403f8129059e02cc356401380061e9a006c003001a003e00a87b0801b0d7c199805908120e7c0058457060e1ac439182cf00fd002611c80030efa1de438c80590376002c3ba807f05520b3c11286a4800b000c1e4801900ea002c00280a30e310016001801900160014051871e800b000c00c800b004601e405187228007000c005800f001a0074002806b0046007c0048a8f0ef219943b186d10f460d7c24e802f0a5e152c2d285bf14ee00e439186c90842110c35880f705aa05bc36183ef06be004c0e681d103aa22140ae80d50162027c0a6814a8027004c12483a9004a00dc2654025849203cc4ca865d012e03c41db812f02620644012834d022200d4036815d08ba017201cc49d004608b40eb805b03e2047409c402f8736172c4f383be80130014035800d001e007c011801d0752000c0058009005e1274265803902de1a94077833a807300e4124824b0e32186407b4039806e02e432e827102da03c408380f707be18644428718806f1f640d083a6805f008c0db83510422024404285f50e3e171c12486c90d5a0fbc44e841f012e0e6408d4009803e007436686c5093a0582002c01d000a1b14017801f001a1b340958090800b000c005849d00d200bc00f801d037600141a880090422) (ReplayFast.packedGroup 3 0xec00680050006034400f81cb014e1b5436680f7092e04d2000c0090016001c0a4803b001a0014008800113b2009400d4011801a003c004800b000e052401d800501a2007c0538437004606dc06c80290e3d003e004800b000e052401d800f0012002c003800d00220014068801f13b201dc0be4011800a03444ec81410035003e00f800f0012002c003814900760034002800301a2072c36a86cd0d2a03dc1078497003602b409a400f8012002c00381490076003400280d10c721b3434a86bb030200844bb801a801b001c3bc80090016007c00a86b10da20014347804d00061ec4242814900761e8c05d80a70736))) (q (ReplayFast.packedGroup 2 0x2400581490d8a00ec3ba81cb073603dc00780110d4a009400d81bb038a15940814011859e05e419d400f8012002c00381490076000436280030efa0014341800d014e02b400e4001801a001c004800b000a052401d800f00020044068801f014e1b3435d889913ba27aa008c001001e002400580070292) (q (ReplayFast.packedGroup 1 0x4003800f0e320014091801f00061df400680090016052401d86530d061b14023801b004601ec00c80f6801f00340038001003e10dc001877d000a) (ReplayFast.packedGroup 0 0x12002c00080110d4a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1714455 : (runProg 6 (evenMask 217) (s1714455,get4 s1714455 0) p1714455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h44 h58 h60 h92 h107 h118 h120 h122 h123 h124 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2793 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u120 (R u116 Z2678 116) 120) 124)
  have u100 := (R u124 (R u120 (R u116 Z2690 116) 120) 124)
  have u84 := (R u124 (R u120 (R u116 Z2691 116) 120) 124)
  have u119 := (R u120 (R u118 (R u116 Z2886 116) 118) 120)
  have u104 := (R u120 (R u118 (R u116 Z2897 116) 118) 120)
  have u88 := (R u120 (R u118 (R u116 Z2898 116) 118) 120)
  have good : Claims4 f s1714455 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1041,(R Z2377 u102 102),Z3791⟩,⟨(R u7 Z342 7),(R Z1365 u28 28),(R u121 Z2944 121),Z3947⟩,⟨(R (R Z570 u28 28) u44 44),Z1586,Z3382,Z4023⟩,⟨Z798,(R u37 Z1909 37),Z3596,Z4115⟩⟩,⟨⟨(R u1 Z38 1),(R u7 Z1148 7),Z2443,Z3875⟩,⟨Z450,Z1495,(R u126 (R u121 Z3138 121) 126),Z3966⟩,⟨(R Z651 u69 69),Z1616,Z3436,Z4043⟩,⟨(R u65 Z847 65),(R u57 Z2076 57),Z3645,(R Z4140 u107 107)⟩⟩,⟨⟨Z155,(R u57 Z1250 57),(R (R (R Z2537 u114 114) u115 115) u117 117),Z3903⟩,⟨Z478,Z1527,Z3233,(R Z3985 u84 84)⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1677 1) 37),Z3479,(R Z4067 u100 100)⟩,⟨Z882,(R Z2193 u44 44),Z3708,Z882⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z1310 u28 28) u58 58),Z2824,Z3925⟩,⟨Z503,Z1562,Z3325,(R Z4004 u86 86)⟩,⟨Z765,Z1787,Z3547,Z4090⟩,⟨Z943,(R u101 Z2317 101),Z3758,Z943⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1078,Z2388,Z3823⟩,⟨(R u1 Z392 1),(R (R Z1390 u92 92) u123 123),(R u57 Z3012 57),Z3951⟩,⟨(R u108 Z585 108),Z1591,Z3388,Z4027⟩,⟨Z803,(R u37 (R u7 Z1971 7) 37),Z3610,Z4119⟩⟩,⟨⟨(R u1 Z45 1),Z1184,(R Z2457 u44 44),Z3883⟩,⟨Z454,Z1500,(R u126 (R u118 Z3192 118) 126),Z3970⟩,⟨Z661,(R Z1629 u28 28),Z3445,Z4050⟩,⟨Z864,Z2117,Z3656,(R Z4147 u114 114)⟩⟩,⟨⟨Z159,(R u121 Z1265 121),(R (R Z2566 u54 54) u58 58),Z3908⟩,⟨Z483,(R u126 Z1536 126),Z3237,(R Z3989 u84 84)⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1704 65) 101),Z3505,(R Z4071 u107 107)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R u124 (R u108 Z2265 108) 124),Z3715,(R (R (R Z913 u84 84) u86 86) u114 114)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1314 u28 28) u58 58),(R u57 Z2920 57),(R Z3929 u115 115)⟩,⟨Z515,Z1566,Z3334,(R Z4008 u86 86)⟩,⟨Z771,Z1831,Z3566,(R Z4094 u115 115)⟩,⟨Z973,Z2333,Z3763,Z973⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1102 u54 54),Z2404,Z3835⟩,⟨(R u65 Z415 65),Z1447,Z3105,(R Z3955 u115 115)⟩,⟨Z605,Z1598,Z3417,Z4034⟩,⟨Z811,Z2022,Z3616,(R Z4123 u115 115)⟩⟩,⟨⟨(R u65 Z69 65),Z1199,(R u108 Z2462 108),Z3895⟩,⟨Z458,Z1505,Z3211,(R Z3974 u114 114)⟩,⟨Z678,(R (R (R Z1654 u88 88) u92 92) u128 128),Z3452,Z4056⟩,⟨Z871,(R (R Z2140 u44 44) u58 58),Z3663,(R Z4157 u114 114)⟩⟩,⟨⟨Z163,(R u121 Z1274 121),(R Z2618 u52 52),Z3914⟩,⟨Z488,(R u126 Z1545 126),(R (R (R Z3262 u119 119) u123 123) u128 128),(R (R Z3993 u84 84) u114 114)⟩,⟨(R u71 Z745 71),Z1726,Z3512,Z4078⟩,⟨Z921,(R u37 Z2278 37),Z3721,Z921⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1338 u92 92) u122 122),(R u57 Z2924 57),Z3939⟩,⟨(R Z541 u107 107),Z1572,Z3339,(R (R Z4012 u86 86) u115 115)⟩,⟨Z775,(R u37 Z1874 37),Z3572,(R Z4104 u100 100)⟩,⟨(R (R Z992 u28 28) u52 52),Z2347,Z3778,(R (R Z992 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u7 Z1139 7),Z2435,Z3854⟩,⟨Z441,Z1470,(R u57 Z3123 57),Z3962⟩,⟨Z628,Z1606,Z3430,(R Z4038 u100 100)⟩,⟨Z833,Z2064,Z3620,Z4133⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z1242 57),(R u57 Z2493 57),(R Z3899 u84 84)⟩,⟨Z469,Z1512,Z3220,(R Z3981 u84 84)⟩,⟨Z702,(R (R (R Z1658 u88 88) u92 92) u128 128),Z3463,(R Z4060 u115 115)⟩,⟨Z878,(R u108 Z2147 108),Z3689,Z878⟩⟩,⟨⟨Z264,(R u121 Z1280 121),(R u37 Z2719 37),Z3921⟩,⟨Z496,Z1555,Z3321,(R Z4000 u86 86)⟩,⟨Z758,Z1732,Z3528,Z4086⟩,⟨Z932,(R u101 Z2304 101),Z3749,Z932⟩⟩,⟨⟨(R u7 Z335 7),Z1353,(R u57 Z2928 57),Z3943⟩,⟨Z551,Z1582,Z3357,Z4019⟩,⟨Z779,(R u101 Z1898 101),Z3578,(R (R Z4108 u100 100) u114 114)⟩,⟨Z1023,(R u126 Z2365 126),Z3784,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z1046 u5 5),Z2382,Z3792⟩,⟨(R u7 Z343 7),(R Z1366 u28 28),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3948 u100 100)⟩,⟨(R (R Z571 u28 28) u44 44),Z1588,Z3384,Z4024⟩,⟨Z799,(R u37 Z1910 37),Z3602,(R Z4116 u107 107)⟩⟩,⟨⟨(R u1 Z39 1),(R u7 Z1149 7),Z2451,Z3880⟩,⟨Z451,Z1496,(R u121 Z3143 121),Z3967⟩,⟨Z652,Z1626,Z3437,(R Z4044 u114 114)⟩,⟨(R u65 Z849 65),(R u57 Z2080 57),Z3651,(R (R Z4141 u107 107) u114 114)⟩⟩,⟨⟨Z156,(R u57 Z1251 57),(R (R (R Z2562 u52 52) u54 54) u58 58),Z3904⟩,⟨Z479,Z1529,Z3234,(R Z3986 u84 84)⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1678 1) 37),Z3486,Z4068⟩,⟨Z883,(R Z2194 u44 44),Z3710,Z883⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1311 u28 28) u58 58),(R Z2829 u56 56),Z3926⟩,⟨Z509,Z1563,Z3327,(R (R Z4005 u86 86) u100 100)⟩,⟨Z768,Z1788,Z3550,(R Z4091 u114 114)⟩,⟨(R (R Z966 u84 84) u115 115),(R u101 Z2320 101),Z3759,(R (R Z966 u84 84) u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1079,Z2389,Z3824⟩,⟨(R u1 Z395 1),(R (R Z1391 u92 92) u123 123),(R u57 Z3013 57),(R Z3952 u107 107)⟩,⟨(R Z593 u92 92),Z1592,Z3390,(R Z4028 u114 114)⟩,⟨Z804,(R u37 (R u7 Z1973 7) 37),Z3613,(R Z4120 u114 114)⟩⟩,⟨⟨Z61,Z1187,(R Z2458 u44 44),Z3884⟩,⟨Z455,Z1501,(R u126 (R u118 Z3193 118) 126),Z3971⟩,⟨Z667,Z1630,Z3446,Z4052⟩,⟨Z865,Z2126,Z3658,(R Z4148 u115 115)⟩⟩,⟨⟨Z160,(R u121 Z1268 121),(R (R (R Z2567 u52 52) u54 54) u58 58),Z3909⟩,⟨Z484,Z1538,(R (R (R Z3258 u119 119) u123 123) u128 128),(R Z3990 u84 84)⟩,⟨(R u7 Z725 7),Z1712,Z3508,Z4072⟩,⟨(R (R (R Z916 u84 84) u86 86) u114 114),(R u124 (R u108 Z2268 108) 124),Z3716,(R (R (R Z916 u84 84) u86 86) u114 114)⟩⟩,⟨⟨(R u71 Z327 71),Z1320,(R u57 Z2921 57),(R Z3930 u115 115)⟩,⟨Z519,Z1568,Z3335,(R (R Z4009 u86 86) u107 107)⟩,⟨Z772,(R (R Z1839 u44 44) u52 52),Z3568,Z4101⟩,⟨Z976,Z2336,Z3764,Z976⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1132 7),Z2406,Z3837⟩,⟨(R u65 Z418 65),Z1462,(R u57 Z3116 57),Z3959⟩,⟨Z609,Z1603,Z3424,Z4035⟩,⟨(R u1 Z814 1),Z2029,Z3617,Z4130⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1205 u56 56),(R u108 Z2468 108),Z3896⟩,⟨Z459,Z1506,Z3215,(R Z3975 u115 115)⟩,⟨Z685,(R (R Z1655 u92 92) u128 128),Z3454,(R Z4057 u107 107)⟩,⟨Z873,(R (R Z2141 u44 44) u58 58),Z3665,(R Z4161 u115 115)⟩⟩,⟨⟨Z164,(R u121 Z1276 121),(R Z2619 u52 52),(R Z3915 u100 100)⟩,⟨Z490,(R Z1547 u86 86),Z3274,(R (R Z3994 u84 84) u115 115)⟩,⟨(R u71 Z746 71),Z1727,Z3514,(R Z4079 u100 100)⟩,⟨Z922,(R u37 Z2285 37),Z3722,Z922⟩⟩,⟨⟨(R u71 Z332 71),(R Z1339 u122 122),(R u57 Z2925 57),(R Z3940 u84 84)⟩,⟨Z546,Z1579,Z3341,(R Z4016 u86 86)⟩,⟨Z776,(R u37 Z1883 37),Z3574,(R Z4105 u100 100)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z2353 u62 62),Z3780,(R (R Z994 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨Z35,(R u7 Z1143 7),Z2437,Z3861⟩,⟨Z443,Z1471,(R u57 Z3124 57),Z3963⟩,⟨Z631,Z1608,Z3432,Z4040⟩,⟨(R u65 Z840 65),(R u57 Z2067 57),Z3635,(R Z4134 u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z1244 57),(R u57 Z2497 57),(R Z3900 u84 84)⟩,⟨Z472,Z1514,Z3221,(R Z3982 u84 84)⟩,⟨Z704,Z1659,Z3465,Z4064⟩,⟨Z879,(R u108 Z2156 108),Z3690,Z879⟩⟩,⟨⟨Z267,Z1282,Z2817,Z3922⟩,⟨Z497,Z1557,Z3322,(R Z4001 u86 86)⟩,⟨Z761,Z1735,Z3530,(R Z4087 u107 107)⟩,⟨Z935,(R u101 Z2310 101),Z3754,Z935⟩⟩,⟨⟨(R u7 Z339 7),(R Z1362 u28 28),(R (R u57 Z2929 57) u58 58),Z3944⟩,⟨Z557,Z1583,Z3359,Z4020⟩,⟨Z790,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),Z3579,(R (R Z4109 u100 100) u115 115)⟩,⟨Z1025,(R u126 Z2367 126),Z3786,Z1025⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1072 u69 69) u86 86) u117 117),Z2383,Z3820⟩,⟨(R u7 Z344 7),Z1367,(R u57 Z3010 57),Z3949⟩,⟨(R (R Z572 u28 28) u44 44),Z1589,Z3385,Z4025⟩,⟨Z800,(R u37 Z1912 37),Z3608,(R Z4117 u107 107)⟩⟩,⟨⟨(R u1 Z42 1),(R u71 Z1167 71),Z2455,Z3881⟩,⟨Z452,Z1498,(R u121 Z3144 121),(R Z3968 u100 100)⟩,⟨Z654,(R Z1627 u28 28),Z3439,(R Z4045 u115 115)⟩,⟨(R u65 Z853 65),(R u121 Z2096 121),Z3652,(R (R Z4142 u107 107) u115 115)⟩⟩,⟨⟨Z157,(R u57 Z1253 57),(R (R (R Z2563 u52 52) u54 54) u58 58),Z3905⟩,⟨Z480,(R u126 Z1530 126),Z3235,(R (R Z3987 u84 84) u100 100)⟩,⟨(R u7 Z719 7),(R u101 (R u65 Z1692 65) 101),Z3500,Z4069⟩,⟨Z884,(R Z2195 u44 44),Z3712,Z884⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1312 u28 28) u58 58),(R Z2830 u56 56),(R Z3927 u114 114)⟩,⟨Z512,Z1564,Z3328,(R Z4006 u86 86)⟩,⟨Z769,Z1819,Z3563,(R Z4092 u114 114)⟩,⟨(R (R Z968 u84 84) u115 115),Z2329,Z3760,(R (R Z968 u84 84) u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1098 u54 54),Z2392,Z3830⟩,⟨(R u1 Z398 1),(R (R Z1392 u92 92) u123 123),(R u57 Z3014 57),Z3953⟩,⟨Z599,Z1594,Z3397,(R Z4029 u115 115)⟩,⟨Z807,(R u37 (R u7 Z1974 7) 37),Z3614,(R Z4121 u114 114)⟩⟩,⟨⟨(R u65 Z66 65),Z1193,(R Z2460 u44 44),Z3885⟩,⟨Z456,Z1502,(R u126 (R u118 Z3204 118) 126),(R Z3972 u107 107)⟩,⟨Z673,(R Z1631 u28 28),Z3449,(R Z4053 u100 100)⟩,⟨Z866,Z2135,Z3660,Z4152⟩⟩,⟨⟨Z161,(R u121 Z1270 121),(R Z2615 u52 52),Z3910⟩,⟨Z485,(R u126 Z1539 126),(R (R (R Z3259 u119 119) u123 123) u128 128),(R (R Z3991 u84 84) u107 107)⟩,⟨Z728,Z1723,Z3509,(R Z4073 u114 114)⟩,⟨Z917,(R u108 (R (R Z2271 u100 100) u107 107) 108),Z3718,Z917⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1336 u92 92) u122 122),(R u57 Z2922 57),Z3937⟩,⟨Z522,Z1569,Z3337,(R Z4010 u86 86)⟩,⟨Z773,(R (R Z1842 u44 44) u52 52),Z3569,Z4102⟩,⟨Z982,Z2340,Z3775,Z982⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u7 Z1135 7),Z2411,Z3840⟩,⟨(R u65 Z424 65),Z1468,(R u57 Z3117 57),(R Z3960 u84 84)⟩,⟨(R Z621 u5 5),Z1604,Z3425,Z4036⟩,⟨(R u1 Z817 1),(R Z2034 u56 56),Z3618,Z4131⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1235,(R (R Z2485 u104 104) u128 128),Z3897⟩,⟨Z460,Z1508,Z3218,Z3979⟩,⟨Z690,(R (R Z1656 u88 88) u128 128),Z3456,Z4058⟩,⟨Z875,(R Z2142 u58 58),Z3666,Z875⟩⟩,⟨⟨Z247,(R u121 Z1277 121),(R u37 Z2714 37),(R Z3916 u100 100)⟩,⟨Z493,Z1553,Z3318,(R Z3998 u84 84)⟩,⟨(R u71 Z748 71),Z1728,Z3515,(R Z4080 u100 100)⟩,⟨Z924,(R u37 Z2291 37),Z3724,Z924⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1340 u92 92) u122 122),(R u57 Z2926 57),(R Z3941 u86 86)⟩,⟨Z547,Z1580,Z3351,Z4017⟩,⟨Z777,(R u37 (R Z1888 u5 5) 37),Z3575,(R (R Z4106 u100 100) u107 107)⟩,⟨(R (R Z995 u28 28) u52 52),(R u126 Z2358 126),Z3782,(R (R Z995 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u7 Z1145 7),Z2438,Z3866⟩,⟨Z444,Z1472,(R u126 (R u121 Z3132 121) 126),Z3964⟩,⟨Z635,Z1614,Z3433,Z4041⟩,⟨(R u65 Z843 65),(R u57 Z2070 57),Z3641,(R Z4135 u115 115)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z1245 57),(R u57 Z2499 57),(R Z3901 u86 86)⟩,⟨Z473,Z1517,Z3231,(R Z3983 u84 84)⟩,⟨Z705,(R u37 (R u1 Z1666 1) 37),Z3469,Z4065⟩,⟨Z880,(R Z2168 u122 122),Z3696,Z880⟩⟩,⟨⟨(R Z269 u5 5),Z1288,Z2819,(R Z3923 u107 107)⟩,⟨Z499,Z1559,Z3323,(R Z4002 u86 86)⟩,⟨Z762,(R (R (R Z1761 u100 100) u102 102) u114 114),Z3531,(R Z4088 u107 107)⟩,⟨Z938,(R u101 Z2311 101),Z3756,Z938⟩⟩,⟨⟨(R u7 Z340 7),(R Z1363 u28 28),(R u121 Z2940 121),Z3945⟩,⟨(R Z568 u44 44),Z1584,Z3372,Z4021⟩,⟨Z794,(R u37 Z1906 37),Z3589,(R Z4113 u100 100)⟩,⟨Z1028,(R u126 Z2371 126),Z3787,Z1028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1073 u69 69) u86 86) u117 117),Z2385,Z3822⟩,⟨Z360,(R (R Z1389 u92 92) u123 123),(R u57 Z3011 57),Z3950⟩,⟨(R u108 Z576 108),Z1590,Z3386,(R Z4026 u107 107)⟩,⟨Z801,(R u37 (R u7 Z1962 7) 37),Z3609,Z4118⟩⟩,⟨⟨(R u1 Z43 1),(R u71 Z1172 71),(R Z2456 u44 44),Z3882⟩,⟨Z453,Z1499,(R u121 Z3150 121),Z3969⟩,⟨Z656,(R Z1628 u28 28),Z3443,Z4049⟩,⟨(R u65 Z856 65),(R Z2112 u107 107),Z3653,(R Z4146 u107 107)⟩⟩,⟨⟨Z158,(R u57 Z1254 57),(R (R Z2565 u52 52) u58 58),Z3906⟩,⟨Z482,(R u126 Z1533 126),Z3236,(R Z3988 u84 84)⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1703 65) 101),Z3501,Z4070⟩,⟨(R (R (R Z912 u84 84) u86 86) u114 114),(R u124 (R u108 Z2261 108) 124),Z3713,(R (R (R Z912 u84 84) u86 86) u114 114)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1313 u58 58),(R u57 Z2919 57),(R Z3928 u114 114)⟩,⟨Z514,Z1565,Z3333,(R Z4007 u86 86)⟩,⟨Z770,Z1822,Z3564,(R Z4093 u115 115)⟩,⟨Z971,Z2330,Z3762,Z971⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1100 u54 54),Z2401,Z3833⟩,⟨Z410,(R Z1393 u123 123),(R u57 Z3015 57),(R Z3954 u114 114)⟩,⟨Z602,Z1597,Z3408,Z4033⟩,⟨Z810,(R u101 (R u71 Z1999 71) 101),Z3615,(R Z4122 u115 115)⟩⟩,⟨⟨(R u65 Z67 65),Z1194,(R Z2461 u44 44),Z3886⟩,⟨Z457,Z1503,(R (R u126 (R Z3207 u122 122) 126) u128 128),Z3973⟩,⟨Z675,(R Z1632 u28 28),Z3451,Z4055⟩,⟨Z868,(R (R Z2138 u44 44) u58 58),Z3661,(R (R Z4153 u114 114) u115 115)⟩⟩,⟨⟨Z162,(R u121 Z1271 121),(R Z2616 u52 52),Z3913⟩,⟨Z486,(R u126 Z1542 126),(R (R Z3260 u123 123) u128 128),(R Z3992 u84 84)⟩,⟨(R u71 Z742 71),Z1724,Z3510,(R Z4074 u115 115)⟩,⟨Z919,Z2276,Z3719,Z919⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1337 u92 92) u122 122),(R u57 Z2923 57),Z3938⟩,⟨Z525,Z1571,Z3338,(R (R Z4011 u86 86) u114 114)⟩,⟨Z774,(R (R Z1843 u44 44) u52 52),Z3570,(R Z4103 u100 100)⟩,⟨(R Z991 u28 28),Z2342,Z3776,(R Z991 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1137 7),(R Z2430 u107 107),Z3841⟩,⟨Z440,Z1469,(R u57 Z3118 57),(R Z3961 u86 86)⟩,⟨(R Z625 u5 5),Z1605,Z3427,Z4037⟩,⟨(R u1 Z823 1),(R Z2035 u56 56),Z3619,(R Z4132 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z1239 57),(R u57 Z2490 57),Z3898⟩,⟨Z461,Z1511,Z3219,(R (R Z3980 u84 84) u86 86)⟩,⟨Z701,(R (R (R Z1657 u88 88) u92 92) u128 128),Z3458,(R Z4059 u114 114)⟩,⟨Z877,(R (R Z2143 u44 44) u58 58),Z3670,Z877⟩⟩,⟨⟨Z261,(R u121 Z1279 121),(R u37 Z2716 37),Z3920⟩,⟨Z494,Z1554,Z3319,(R Z3999 u86 86)⟩,⟨(R u71 Z749 71),Z1729,Z3524,Z4085⟩,⟨Z926,(R u37 Z2294 37),Z3746,Z926⟩⟩,⟨⟨Z334,Z1341,(R u57 Z2927 57),Z3942⟩,⟨Z548,Z1581,Z3353,Z4018⟩,⟨Z778,(R u101 Z1895 101),Z3577,(R Z4107 u100 100)⟩,⟨(R (R Z996 u28 28) u52 52),(R u126 Z2361 126),Z3783,(R (R Z996 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u7 Z1146 7),Z2439,Z3868⟩,⟨Z447,Z1473,(R u126 (R u121 Z3137 121) 126),Z3965⟩,⟨(R Z647 u69 69),Z1615,Z3434,(R Z4042 u107 107)⟩,⟨(R u65 Z845 65),(R u57 Z2074 57),Z3644,Z4139⟩⟩,⟨⟨Z141,(R u57 Z1248 57),(R u57 Z2503 57),(R Z3902 u86 86)⟩,⟨Z476,(R Z1525 u62 62),Z3232,(R Z3984 u84 84)⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1672 1) 37),Z3477,Z4066⟩,⟨Z881,(R Z2191 u44 44),Z3707,Z881⟩⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),(R Z1309 u28 28),Z2821,(R Z3924 u107 107)⟩,⟨Z500,Z1560,Z3324,(R Z4003 u86 86)⟩,⟨Z764,Z1773,Z3534,Z4089⟩,⟨Z940,(R u101 Z2313 101),Z3757,Z940⟩⟩,⟨⟨(R u7 Z341 7),(R Z1364 u28 28),(R u121 Z2941 121),Z3946⟩,⟨(R (R Z569 u28 28) u44 44),Z1585,Z3373,(R Z4022 u100 100)⟩,⟨Z796,(R u37 Z1907 37),Z3591,Z4114⟩,⟨Z1032,(R u126 Z2374 126),Z3789,Z1032⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1714455 ok1714455)
