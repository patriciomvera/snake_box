import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 141841429446662) (lf 1736783) (lf 141841429446662) (lf 141841429446662)) (lf 91880723694654925561987088) (lf 15101206689) (lf 3424567)) (node (lf 11879587985) (lf 69823216705591) (lf 68726792478765) (lf 3457383)) (node (lf 53330676293649) (lf 1794253) (lf 2089209) (lf 2031751)) (node (lf 6789194545579406164104) (lf 189121973370952) (lf 1144052859925168320) (lf 126456051843126))) (node (node (node (lf 188423) (lf 17046683727) (lf 188423) (lf 188423)) (lf 483379) (lf 129757943210180) (lf 3178821)) (node (lf 7896026205551422750854) (lf 175926223028256) (lf 139104127639725) (lf 3359091)) (node (lf 1351717) (lf 13758931085) (lf 16711884985) (lf 14362542166)) (node (lf 129205167055019) (lf 6376104027) (lf 3178761) (lf 16644522042))) (node (node (node (lf 110511187435657) (lf 139652339056726) (lf 110511187435657) (lf 110511187435657)) (lf 136901614297241) (lf 136904835916005) (lf 3293515)) (node (lf 102815008776339) (lf 1613893) (lf 69826572574827) (lf 3408255)) (node (lf 125905424130181) (lf 62128917192781) (lf 16980484317) (lf 14228455464)) (node (lf 3288719399) (lf 139103053766869) (lf 3391773) (lf 139650862661696))) (node (node (node (lf 1433735) (lf 16644964464) (lf 1433735) (lf 1433735)) (lf 104466155389082) (lf 136904835670185) (lf 3375457)) (node (lf 4228112407) (lf 7896134315035445444742) (lf 1657386792662171728) (lf 13422878792)) (node (lf 127004935774371) (lf 14497259716) (lf 17114800321) (lf 125355869110316)) (node (lf 1450033) (lf 69825364418591) (lf 3244331) (lf 2031683)))) (node (node (node (node (lf 1204359) (lf 15033172047) (lf 1204359) (lf 1204359)) (lf 106114751783085) (lf 6778806307) (lf 3359035)) (node (lf 10403111059) (lf 69823216672799) (lf 68727060930637) (lf 3309933)) (node (lf 123705863905425) (lf 1794243) (lf 2089191) (lf 17046757502)) (node (lf 8560118009301034123400) (lf 136903762043033) (lf 3219847) (lf 139650191573046))) (node (node (node (lf 1237127) (lf 15302557796) (lf 1237127) (lf 1237127)) (lf 1499191) (lf 1062977070777794724) (lf 3227975)) (node (lf 101715631349897) (lf 12953575609) (lf 139104396091597) (lf 3449251)) (node (lf 3020202019) (lf 1695823) (lf 8389615675) (lf 16107372656)) (node (lf 11068262641749675245580) (lf 104576584825608357357961242) (lf 3162383) (lf 13087801408))) (node (node (node (lf 7379454313395251101828) (lf 16644833376) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 136901614182553) (lf 136904835915977) (lf 3359063)) (node (lf 119857371898002) (lf 117111747322053) (lf 69826438324327) (lf 3539327)) (node (lf 1368103) (lf 62127843385361) (lf 2089087) (lf 126455112319016)) (node (lf 4228243499) (lf 1135030266232520916) (lf 3522847) (lf 1695939))) (node (node (node (lf 1187857) (lf 17047683198) (lf 1187857) (lf 1187857)) (lf 139101174472877) (lf 7449976939) (lf 3490145)) (node (lf 10805829787) (lf 44535120453701) (lf 1657386792527724592) (lf 1736839)) (node (lf 8486285992611741450374) (lf 48934106488855) (lf 16980582641) (lf 138550008840236)) (node (lf 35737416622121) (lf 9371954918370892693662) (lf 3457325) (lf 17046683715)))) (node (node (node (node (lf 1597603) (lf 15435874383) (lf 1597603) (lf 1597603)) (lf 106114751766697) (lf 59930162520101) (lf 3350935)) (node (lf 1252030385236402182) (lf 106115691405471) (lf 68726792429613) (lf 3342703)) (node (lf 2617548835) (lf 7315529805) (lf 1892535) (lf 12483493946)) (node (lf 10994736874783114616866) (lf 119311307448473) (lf 3285391) (lf 12482895930))) (node (node (node (lf 40134926016521) (lf 16913170556) (lf 40134926016521) (lf 40134926016521)) (lf 1396149973036613654) (lf 1612349146651181126) (lf 3424585)) (node (lf 972878685320454294) (lf 12953526449) (lf 139104127590573) (lf 3391869)) (node (lf 6778331173) (lf 909391) (lf 8255266875) (lf 94569274638376)) (node (lf 130304812884139) (lf 68725987057755) (lf 3326223) (lf 14228652096))) (node (node (node (lf 1207006484530069517) (lf 131956697071716) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 11585104751532957909034) (lf 132506789388489) (lf 3490135)) (node (lf 761883) (lf 125908377247941) (lf 132507192090855) (lf 11275395112)) (node (lf 56628003282983) (lf 8265082710607389065360) (lf 1720444884831944766) (lf 139649252048936)) (node (lf 7449600047) (lf 53332690034775) (lf 3227943) (lf 14362894422))) (node (node (lf 3288604689) (lf 35738356244535) (lf 16040960235) (lf 3391845)) (node (lf 12819095703) (lf 12101424440460528091144) (lf 8892402629997261095088) (lf 15033491552)) (node (lf 1333091880732508196) (lf 12617996333166656897094) (lf 16980517057) (lf 12214362166)) (node (lf 62125695672361) (lf 53332690018385) (lf 3375413) (lf 14228717640)))) (node (node (node (node (lf 11074117765) (lf 2031695) (lf 11074117765) (lf 11074117765)) (lf 106114751733905) (lf 1603340847750348836) (lf 3473729)) (node (lf 118207768879251) (lf 105015911309487) (lf 132507057873125) (lf 3457393)) (node (lf 11208532131) (lf 14027432133) (lf 2039993) (lf 13423018056)) (node (lf 102815948431523) (lf 136904298930329) (lf 3449251) (lf 123157785346106))) (node (node (node (lf 84122371432581) (lf 126458199326806) (lf 84122371432581) (lf 84122371432581)) (lf 855785096552431766) (lf 13208364209366475784230) (lf 3162443)) (node (lf 1269787) (lf 680003) (lf 9298240007368015970476) (lf 3506557)) (node (lf 125905424130211) (lf 1958095) (lf 208915598884972) (lf 11274838056)) (node (lf 8707655931444491223180) (lf 6510321741) (lf 3277079) (lf 126456722931776))) (node (node (node (lf 1187975) (lf 131956831289446) (lf 1187975) (lf 1187975)) (lf 104466222637226) (lf 128108474212521) (lf 3359067)) (node (lf 2214846487) (lf 8412670172895966150788) (lf 1974385) (lf 12483354682)) (node (lf 88858040197222780681601030) (lf 121510599237829) (lf 17114833121) (lf 13892943916)) (node (lf 12819226795) (lf 53332690001951) (lf 3408169) (lf 15302418532))) (node (node (lf 10805715085) (lf 69823350956087) (lf 62129722712165) (lf 3539301)) (node (lf 53330676293663) (lf 8560262138234951729288) (lf 811091) (lf 15436144742)) (node (lf 92919941079177) (lf 12617996332616565440534) (lf 16711950529) (lf 14228570166)) (node (lf 35737416572945) (lf 12986944728738600452128) (lf 3506485) (lf 131954818023496))))) (node (node (node (node (node (lf 1106053) (lf 1736911) (lf 1106053) (lf 1106053)) (lf 91882494649641645491191848) (lf 8302034753247350751392) (lf 3473719)) (node (lf 14027071633) (lf 69823216705583) (lf 68727060930661) (lf 3506535)) (node (lf 106113677910169) (lf 1925325) (lf 2040039) (lf 16912449543)) (node (lf 8560118009301034123428) (lf 119311441764553) (lf 3162371) (lf 131953610063926))) (node (node (node (lf 319495) (lf 17047347326) (lf 319495) (lf 319495)) (lf 417827) (lf 129757943210148) (lf 3227973)) (node (lf 88520954929289) (lf 1441187619047604256) (lf 139104396091621) (lf 3391859)) (node (lf 24741763391523) (lf 15906611405) (lf 8523849851) (lf 15033630816)) (node (lf 129205167022243) (lf 6241869851) (lf 3211529) (lf 138550948364346))) (node (node (node (lf 110512261177481) (lf 125359358771296) (lf 110512261177481) (lf 110512261177481)) (lf 106115288604825) (lf 128108608659657) (lf 3342667)) (node (lf 120407194820755) (lf 55530505183301) (lf 69826572574823) (lf 3441023)) (node (lf 125905692565637) (lf 53331750395921) (lf 16980353213) (lf 117659019165736)) (node (lf 4228259887) (lf 123709890928845) (lf 3473693) (lf 13422362691))) (node (node (node (lf 1433759) (lf 138554572243056) (lf 1433759) (lf 1433759)) (lf 106115557187757) (lf 9150666052579048063176) (lf 3408225)) (node (lf 6375596055) (lf 8486430125394151096454) (lf 1657386792662171696) (lf 1695751)) (node (lf 100617059377319) (lf 14765695172) (lf 17114734817) (lf 126455380754476)) (node (lf 26941189365801) (lf 105784551419033653416149022) (lf 3309867) (lf 2031811)))) (node (node (node (node (lf 1335431) (lf 15034081376) (lf 1335431) (lf 1335431)) (lf 106114751783081) (lf 7181492323) (lf 3391803)) (node (lf 10335994003) (lf 96114251527134608856825886) (lf 68727060930605) (lf 3211631)) (node (lf 123708011454617) (lf 1925339) (lf 2089175) (lf 11275534376)) (node (lf 8560118009301034107016) (lf 136904298930389) (lf 3227907) (lf 105565599039546))) (node (node (node (lf 1368199) (lf 15436775526) (lf 1368199) (lf 1368199)) (lf 1396149973036711974) (lf 1892455) (lf 3342663)) (node (lf 119307817394313) (lf 12953575601) (lf 139104396091565) (lf 3187075)) (node (lf 6778298403) (lf 663631) (lf 8523833451) (lf 2031768)) (node (lf 11068532859376786292772) (lf 14832853147) (lf 3211535) (lf 109964048269376))) (node (node (node (lf 3020038157) (lf 138553498501216) (lf 3020038157) (lf 3020038157)) (lf 1116998273120780456) (lf 136904835915945) (lf 3408215)) (node (lf 270363) (lf 125907840344261) (lf 69826438291503) (lf 1245191)) (node (lf 30239321546787) (lf 62128917192721) (lf 69827243663423) (lf 131952670539816)) (node (lf 7449468971) (lf 1135030266232520908) (lf 3178789) (lf 1736771))) (node (node (node (lf 3288473613) (lf 139654889193596) (lf 3288473613) (lf 3288473613)) (lf 138551150198956) (lf 8255283307) (lf 3514795)) (node (lf 10805829783) (lf 40136939708425) (lf 16175177961) (lf 14362001415)) (node (lf 8486322024707295297670) (lf 52232641470487) (lf 16980582625) (lf 139649520484396)) (node (lf 62125695688745) (lf 1843297) (lf 3522861) (lf 17047249022)))) (node (node (node (node (lf 873787397950718084) (lf 15436734566) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318390276241) (lf 1603340847750594628) (lf 3375425)) (node (lf 1252047977422446598) (lf 140200686117051) (lf 68726792233005) (lf 3375473)) (node (lf 2885984291) (lf 7315497029) (lf 1761463) (lf 12886147136)) (node (lf 10994736881380318601250) (lf 136903762026649) (lf 3293443) (lf 13893058618))) (node (node (node (lf 1188972292932182022) (lf 17047388286) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 11437260579116744491030) (lf 1612349146651181094) (lf 3457353)) (node (lf 972878684850667656) (lf 7121298999747529801888) (lf 130307497500845) (lf 3416479)) (node (lf 6778363941) (lf 1712335) (lf 8255135803) (lf 100066832859176)) (node (lf 130304812916909) (lf 6510321755) (lf 3490065) (lf 117660629778496))) (node (node (node (lf 112159850864772) (lf 16644866148) (lf 112159850864772) (lf 112159850864772)) (lf 11585104751532957909018) (lf 132506789388457) (lf 3539287)) (node (lf 761889) (lf 125908377182341) (lf 9372026984762365821102) (lf 12214255623)) (node (lf 56628540153895) (lf 8855446076609906966672) (lf 1720444884026638398) (lf 100067101294636)) (node (lf 11879702695) (lf 69825498701915) (lf 3309863) (lf 15033172035))) (node (node (lf 5436219409) (lf 69823350956091) (lf 15906726059) (lf 3424613)) (node (lf 1318945) (lf 12101460469257547055112) (lf 1007715) (lf 15301640199)) (node (lf 1333088032240467976) (lf 12617996333166656897046) (lf 16980385985) (lf 109963377180726)) (node (lf 35737416605713) (lf 53332689952801) (lf 3391797) (lf 117661166649416)))) (node (node (node (node (lf 13221601413) (lf 2031823) (lf 13221601413) (lf 13221601413)) (lf 132504104607913) (lf 130307766132933) (lf 3506497)) (node (lf 100615985504407) (lf 140200551866543) (lf 132507057873069) (lf 3482023)) (node (lf 11476967587) (lf 14832771277) (lf 16712016057) (lf 1245263)) (node (lf 129204227498147) (lf 136903761928345) (lf 3482023) (lf 125356808634426))) (node (node (node (lf 92919001325701) (lf 131955757547606) (lf 92919001325701) (lf 92919001325701)) (lf 106115288719529) (lf 16040927463) (lf 3195211)) (node (lf 3959676955) (lf 811075) (lf 9298226494919463764140) (lf 3539325)) (node (lf 125905692565667) (lf 1712209) (lf 208915598884956) (lf 13087604776)) (node (lf 8707709976289488486540) (lf 8389402717) (lf 3195163) (lf 131954281152576))) (node (node (node (lf 1302673) (lf 16644882534) (lf 1302673) (lf 1302673)) (lf 104466222637210) (lf 136905372803273) (lf 3244383)) (node (lf 4228128799) (lf 1630279) (lf 62129856946225) (lf 12885426183)) (node (lf 88859811084653856798556166) (lf 120960776315076) (lf 17114833089) (lf 14228488236)) (node (lf 16040452267) (lf 69825498701855) (lf 3424553) (lf 15435874371))) (node (node (lf 10805715081) (lf 69823350956079) (lf 68727060930667) (lf 3359079)) (node (lf 4362346513) (lf 8560262142083443769480) (lf 811059) (lf 16107044871)) (node (lf 101716168335497) (lf 999917878962077846) (lf 16175079617) (lf 117659958689846)) (node (lf 62126769446953) (lf 12986944728738332016672) (lf 3522869) (lf 16644636744))))) (node (node (node (node (node (lf 1204357) (lf 14362001487) (lf 1204357) (lf 1204357)) (lf 91882494582086001678942224) (lf 6913040483) (lf 3506487)) (node (lf 14027202705) (lf 69823216705567) (lf 62129722662989) (lf 3539303)) (node (lf 123705863954585) (lf 1794255) (lf 2040023) (lf 16912539772)) (node (lf 8560081976655523119240) (lf 136903762043093) (lf 3187075) (lf 16644489270))) (node (node (node (lf 581639) (lf 14363033686) (lf 581639) (lf 581639)) (lf 3959873587) (lf 127558718357668) (lf 3342661)) (node (lf 119307817394327) (lf 1441187619047604256) (lf 132507057823949) (lf 3424627)) (node (lf 2751766563) (lf 14832738445) (lf 8389615723) (lf 15302066276)) (node (lf 1053937981860438178) (lf 6376087635) (lf 3227913) (lf 139650460008506))) (node (node (node (lf 110512261243017) (lf 126458870415456) (lf 110512261243017) (lf 110512261243017)) (lf 136902151184553) (lf 128108608659625) (lf 3195219)) (node (lf 120409073901723) (lf 1459208065542299714) (lf 62129856897071) (lf 3473791)) (node (lf 774711505958748292) (lf 62128917192777) (lf 139104127525053) (lf 123156577386536)) (node (lf 7449485359) (lf 139103322218709) (lf 3490077) (lf 13423370312))) (node (node (node (lf 1695919) (lf 139654083887216) (lf 1695919) (lf 1695919)) (lf 139101174472891) (lf 9150666052579047833768) (lf 3440993)) (node (lf 6375858207) (lf 8486466157489704943750) (lf 13577312605488510795824) (lf 1695879)) (node (lf 127005338443943) (lf 1761367) (lf 17114734785) (lf 131952938975276)) (node (lf 35737416622125) (lf 105785658223678075989245982) (lf 3391789) (lf 16912449603)))) (node (node (node (node (lf 1335443) (lf 15301640271) (lf 1335443) (lf 1335443)) (lf 132503030849705) (lf 6913024035) (lf 3522875)) (node (lf 1237015) (lf 106115691405495) (lf 62129722466349) (lf 3285391)) (node (lf 1008911880453079184) (lf 1053962173398220994) (lf 2089143) (lf 11543969836)) (node (lf 1400875) (lf 123709622493337) (lf 3252619) (lf 12482797626))) (node (node (node (lf 1630343) (lf 16107864176) (lf 1630343) (lf 1630343)) (lf 1396149973036711958) (lf 61029808365607) (lf 3375433)) (node (lf 828750302635278472) (lf 12953575585) (lf 132507057627309) (lf 3219847)) (node (lf 3020234789) (lf 647239) (lf 8523833435) (lf 16912679036)) (node (lf 11068532859376786243596) (lf 122060556427418) (lf 3244303) (lf 12885549120))) (node (node (node (lf 5167521805) (lf 139653010145376) (lf 5167521805) (lf 5167521805)) (lf 1531963) (lf 128108608430249) (lf 3424599)) (node (lf 6241394715) (lf 125908377215173) (lf 110620845065368920025317422) (lf 1245319)) (node (lf 56627600613411) (lf 132506252353737) (lf 1720444884832075870) (lf 16644374568)) (node (lf 4228243495) (lf 1135030266232471756) (lf 3326245) (lf 1736899))) (node (node (lf 3288473609) (lf 138551351550124) (lf 7315742763) (lf 3539297)) (node (lf 12819112095) (lf 48933166948361) (lf 16175177905) (lf 14362402902)) (node (lf 1384489) (lf 47834326425623) (lf 16980582593) (lf 102266795671606)) (node (lf 62126769446959) (lf 53332690051153) (lf 3178801) (lf 13422420040)))) (node (node (node (node (lf 11074084997) (lf 16107044943) (lf 11074084997) (lf 11074084997)) (lf 132503030833321) (lf 1603340847750594596) (lf 3408193)) (node (lf 87421443301523) (lf 106115691372719) (lf 110016382146554406048989228) (lf 3408241)) (node (lf 6644080675) (lf 7315628109) (lf 2040041) (lf 1245251)) (node (lf 96218878664867) (lf 136904298930377) (lf 3326211) (lf 14228602938))) (node (node (node (lf 1188989885118226438) (lf 123159664394326) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 105015642742935) (lf 1612345298024710182) (lf 3490121)) (node (lf 7969822190145161576584) (lf 565315) (lf 139104127393965) (lf 3441021)) (node (lf 10773348923201055662114) (lf 1695943) (lf 2072701) (lf 102265856147496)) (node (lf 6936768500368374268044) (lf 8389369947) (lf 3211543) (lf 123158187999296))) (node (node (node (lf 112161729912964) (lf 138553766936676) (lf 112161729912964) (lf 112161729912964)) (lf 11585104751532957843482) (lf 136904835899593) (lf 3211609)) (node (lf 1279072873855795212) (lf 7822338331541218279556) (lf 9372026984762097385646) (lf 12214919222)) (node (lf 56628540137507) (lf 6107619411) (lf 17114833145) (lf 105564659515436)) (node (lf 12819243183) (lf 53332690034719) (lf 3326247) (lf 15033983072))) (node (node (lf 82209907429036952849055752) (lf 35738356211759) (lf 130857723322538) (lf 3457381)) (node (lf 4362346527) (lf 12101460473106039095304) (lf 1007699) (lf 15301927012)) (node (lf 1333091880732508168) (lf 12617969311018801217558) (lf 16712081633) (lf 12214460470)) (node (lf 62126769446957) (lf 12986944728738600517712) (lf 3424565) (lf 123158724870216)))) (node (node (node (node (lf 13221798021) (lf 16912449615) (lf 13221798021) (lf 13221798021)) (lf 132503030800529) (lf 128108474179749) (lf 3522881)) (node (lf 118208171548823) (lf 1581121) (lf 139104127639781) (lf 3506545)) (node (lf 11476983971) (lf 14832738501) (lf 16712016089) (lf 1695896)) (node (lf 129205167038635) (lf 9150593986187843240136) (lf 3514795) (lf 126456320278586))) (node (node (node (lf 110511187370117) (lf 16644751446) (lf 110511187370117) (lf 110511187370117)) (lf 106115288719513) (lf 1071984270166769830) (lf 3244363)) (node (lf 6107389979) (lf 1614019) (lf 1957999) (lf 3359103)) (node (lf 95119098552453) (lf 53331750395977) (lf 1711436586065690716) (lf 11274936360)) (node (lf 8707709974640019669132) (lf 8389369933) (lf 3244315) (lf 16644571200))) (node (node (node (lf 1433745) (lf 138553901154406) (lf 1433745) (lf 1433745)) (lf 855787295844155546) (lf 136905372803241) (lf 3277151)) (node (lf 6375612447) (lf 56630687899719) (lf 62129856716849) (lf 12886007872)) (node (lf 96218610196643) (lf 120960776315076) (lf 17114800369) (lf 117659287601196)) (node (lf 12819226791) (lf 69825364451415) (lf 3457321) (lf 16107044931))) (node (node (lf 11879456905) (lf 69823350956063) (lf 62129722712109) (lf 3408231)) (node (lf 6509830161) (lf 12175328519692063703106) (lf 679987) (lf 16107233392)) (node (lf 128104447402121) (lf 1777753) (lf 1144052860462170336) (lf 123157516910646)) (node (lf 62125695639569) (lf 12986944727638820388896) (lf 3359031) (lf 138551887888456))))) (node (node (node (node (node (lf 1597573) (lf 14362992726) (lf 1597573) (lf 1597573)) (lf 97318524526761) (lf 7181475939) (lf 3522871)) (node (lf 7674638256168252833928) (lf 69823216672815) (lf 62129722662957) (lf 3178861)) (node (lf 106113677861009) (lf 1925327) (lf 2039991) (lf 17046683655)) (node (lf 8560118005452542083208) (lf 119311441764505) (lf 3195139) (lf 138550679928886))) (node (node (node (lf 1122439) (lf 15034122336) (lf 1122439) (lf 1122439)) (lf 20669939748) (lf 129757741613220) (lf 3211591)) (node (lf 119307280507017) (lf 175926222913568) (lf 132507057823917) (lf 3252619)) (node (lf 55528088969251) (lf 15906480269) (lf 8389615707) (lf 15436284006)) (node (lf 1417261) (lf 6376087579) (lf 3326221) (lf 12885450816))) (node (node (node (lf 6198790635083801870468) (lf 131956428636256) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 136902151184537) (lf 132506789404841) (lf 3277139)) (node (lf 120409073868947) (lf 1459221259950268482) (lf 69826572574767) (lf 3506559)) (node (lf 1026913085091496068) (lf 53331750363153) (lf 139104060407996) (lf 125355600674856)) (node (lf 3154468903) (lf 139103053717709) (lf 3522845) (lf 1695811))) (node (node (node (lf 927837191354318982) (lf 16913465468) (lf 927837191354318982) (lf 927837191354318982)) (lf 139100906021037) (lf 1925227) (lf 3473761)) (node (lf 86441664369572614550798358) (lf 1646665) (lf 1657386792661942320) (lf 1736711)) (node (lf 127005875314855) (lf 52232775720983) (lf 17114603713) (lf 16644407340)) (node (lf 62125695688749) (lf 9371954918371161129118) (lf 3440941) (lf 16913031292)))) (node (node (node (node (lf 1597587) (lf 15302516836) (lf 1597587) (lf 1597587)) (lf 132504104607919) (lf 1876069) (lf 3277119)) (node (lf 47832447049751) (lf 106115691405487) (lf 68726792429645) (lf 3309935)) (node (lf 1335331) (lf 6241787981) (lf 1892567) (lf 12215058486)) (node (lf 32438747504683) (lf 136903762026697) (lf 3260675) (lf 109963645616186))) (node (node (node (lf 1122313) (lf 2031828) (lf 1122313) (lf 1122313)) (lf 1396146124410372118) (lf 61029808136231) (lf 3408201)) (node (lf 972865490711134344) (lf 12953559201) (lf 139104127590605) (lf 3375485)) (node (lf 55528357437477) (lf 778319) (lf 8523833403) (lf 17046896766)) (node (lf 130304007577771) (lf 1810525) (lf 3260687) (lf 13893107776))) (node (node (node (lf 5167751181) (lf 126459138850916) (lf 5167751181) (lf 5167751181)) (lf 11584834533905444192282) (lf 136905372803301) (lf 3473751)) (node (lf 221197) (lf 117111478853765) (lf 110621361574202983892762670) (lf 11274616839)) (node (lf 30239724216359) (lf 8855446076609906966728) (lf 1720444884832075838) (lf 138549740404776)) (node (lf 7449468967) (lf 1826911) (lf 3211559) (lf 14362001475))) (node (node (lf 5435957257) (lf 1564735) (lf 7449960491) (lf 3375461)) (node (lf 10671579287) (lf 12101460473106039095364) (lf 16174948529) (lf 15033171975)) (node (lf 26940786663461) (lf 52232641372183) (lf 16980517089) (lf 105565330604086)) (node (lf 35737416605737) (lf 53332690051105) (lf 3211569) (lf 13893173320)))) (node (node (node (node (lf 13221568645) (lf 16107823216) (lf 13221568645) (lf 13221568645)) (lf 106114751766673) (lf 1603336999258325028) (lf 3440961)) (node (lf 100615582834835) (lf 106115691372703) (lf 110016824868412175078228012) (lf 3441009)) (node (lf 2886000675) (lf 7315496973) (lf 2040025) (lf 1597592)) (node (lf 102816082665643) (lf 123709622395033) (lf 3350935) (lf 117660227125306))) (node (node (node (lf 1188989886728839174) (lf 125358687682646) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 12282290327) (lf 1612349146650951718) (lf 3539273)) (node (lf 972878685320454280) (lf 581699) (lf 9298240007368016167116) (lf 3473789)) (node (lf 95119098552483) (lf 1827023) (lf 1711436586065690716) (lf 105564391079976)) (node (lf 8707709976289488486564) (lf 68725987057741) (lf 3227927) (lf 125357211287616))) (node (node (node (lf 9961593105864873607174) (lf 139653278580836) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11585104749883086422042) (lf 136904835899561) (lf 3342681)) (node (lf 1302559) (lf 8412634141899923931268) (lf 9372022478413690945710) (lf 12482723847)) (node (lf 56628540203047) (lf 1522266157846519874) (lf 17114833137) (lf 109962706092076)) (node (lf 11745452199) (lf 69825498701911) (lf 3375401) (lf 15301640259))) (node (node (lf 9731940489) (lf 35738356211743) (lf 1941613) (lf 3506533)) (node (lf 6509830175) (lf 8560262142083443769540) (lf 1007667) (lf 15435874311)) (node (lf 1333091880732491784) (lf 12617996333166656798742) (lf 16712081601) (lf 13893025846)) (node (lf 62125695672337) (lf 12986944728738600517664) (lf 3473717) (lf 126457259802696)))) (node (node (node (node (lf 73735) (lf 16913129596) (lf 73735) (lf 73735)) (lf 450611) (lf 130307497435301) (lf 3547567)) (node (lf 118209782161559) (lf 175926223028272) (lf 130307900350637) (lf 3539313)) (node (lf 93469629776035) (lf 15906480325) (lf 16712016057) (lf 1736856)) (node (lf 102816082649251) (lf 1794139) (lf 3547567) (lf 131953878499386))) (node (node (node (lf 92919001391241) (lf 138552827412566) (lf 92919001391241) (lf 92919001391241)) (lf 101717107875993) (lf 132506789404901) (lf 3260747)) (node (lf 1270064576834289691) (lf 1630403) (lf 62129856929895) (lf 3383707)) (node (lf 125905692598437) (lf 62127843418185) (lf 208915598770268) (lf 13892911144)) (node (lf 8707709976289488437388) (lf 123709890978005) (lf 3277083) (lf 138551351017536))) (node (node (node (lf 1302663) (lf 139653412798566) (lf 1302663) (lf 1302663)) (lf 103366643761306) (lf 132506789159081) (lf 3318163)) (node (lf 4228112411) (lf 98530627489893313900199942) (lf 62129722499121) (lf 1597575)) (node (lf 100616656707747) (lf 14765719765) (lf 17114800353) (lf 123156845821996)) (node (lf 16040452263) (lf 52232909938719) (lf 3522857) (lf 16107724912))) (node (node (lf 14026940553) (lf 34638576148527) (lf 68726792478821) (lf 3424615)) (node (lf 6510092321) (lf 1695949) (lf 1666398938913718322) (lf 2031623)) (node (lf 97318121808009) (lf 53332287348809) (lf 1144052860462039232) (lf 125356540198966)) (node (lf 62126769446929) (lf 15101304993) (lf 3408183) (lf 139651399532616))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12400b8361106511b644d85d6815302ac4c9802f01e6176c43483af08da0fac054866888db1ffc22e844b10ca217c1a283fd0cca1aa431882f505ba05fe2828840815300ec054829d01d203b4075817f0b02150c48f417f90d202ac1d7803b053a176c031807b0e121fac411856902fe265c19183cd06c20b5c28384a70f1209b4138846d0f4905fe434856910d605fc27682150ed6141c211878910ae087c358c133092216644554669875e0fac43485db00c601ec079866908ba15a44ca899910d607840bf821505461dac30a86b30d6214fc248842310ad19a63ff8865068a0ff4334866b0c360a824ccc82308ba15a44ca899793320c0c18d899693330f2c1a8830b132f13c428184d6932b15a443583af08ee228c29f499386be20ca48fc7090fd6247c3c488ff0116004a48fc271123e1e924c8c529131f0eec29d46438c860bf24c2c7a50d6a24322edc8690bb617f63e081030e5d176e2ed85030a0e217c3c4898f130a1d4414e886b01d203b4075806300f603cc38487eb1046011c45a808b109a004c1dd89910c26185435f86b30bfa1ac4493895b04e21e942368261033209b24c8c2a7054207bc138876b0f4a0664130498f808a1cba4c6c8990541259e0988176820b2134082872e92c710144a789670829176e01788690e5e011408187510f8215a443281fb12c6185c35485db02ee048409681310ed6215c22a891693171afc2fe822e9313087c1174987859a20ca4c2c03d0e5d0eb61e083ac930713dc27d853d130319d420a497f8736118402282f891f7102c20688848bbb23ec2ee497d8a7225ee46684e892170b7421a487f842e08240334201840221fc02b4675921619d24bcc4830a7116ae2d5805692ef0b744bac40508610bce1b182c105e525ce124872e92e3185c300895a8b37166c2ee40998132022a2c6c58d02ed25be35485da92db10fc211496b8ad621322c6c58d0bb525a61a283fc8c7b18f417e4967863217624b2c1f5054d258e2b582a701fe213231fc4450845028e05181808b230bf42c8863e92c3053c13f822a8b3317d42fb85990b361ad433a895f8a7a13cc20a4943888a250a45ac105116925761a282f492b7054c115495983ea122c4abc52904e214e44aac8a1053d254e0108023045d254620a84f30a71253e0a98170917b13dc45e494d87820d8a324c6bf0c91252e146825a81930eac064460f8b5e1a343074949859a110c212494782820b4c212494584f20a7a45cc8b90c11250e09c84229283225c357420d841a019a31cc03d059e0be22c2c5850c720bf249fc4c307ae154a49ec405082921f643e822a927707fc1a584e89273148c29c49378d521ad243dc279098621ea49ac2f300de0bba499c405086524c62978250925f13dc2a8492d89e613dc20b8895912a089a495c13110a51006075840092530a04116492789ee14ea14cc197053107760ee8188924b0b342104923898613822e2c63b05f90a6614c82588b3b16742e249218f6e128c3dd491f84de096a148c28f0521246e1eb855088db03a412d825f01da246a0d4c163053208e20c9c1a9035a11b40c943a3874e0e8c1fc491d918a1aba472c1890232062a33dc8e50cf5246e0ec8066923300b448349178962108a2e0c6b30b81245625184229227063423a491182ce061a165c5c705f20bec1658352921f148c2488538921b14a429d49078a06141417242d9920e0b62200c4010219242e34d86b692130b34212490785f60be41648352920b101420b49038026240615e82bf05f10c9e0da81b7064e014a148c29100cd23f60b188fc91ff057c11c41d583aa03b403348fd852a08e2105c20b02c6062247dc59b0bed171e199833505f5167e2cf85c691f3082c03346718d2a0c66359867085b30bec17c831905b123de2cc86648bd3042c05745c38bd21a6c2e145bb8d5a16ea2f2c6b30bc923d62f9861491e70e4405947cd8f9a004a1a6c34d05f523c61cd8391105d23be12482430f7923b6374880300cd19ce354867291d7209c419855f105d22f645e829e91d31534473c8c50cc1239635f869291c70a042a848e1898a12fc46fc05705fa16ac356863a91bb0c2c1e548db871623661e2835e91af228415348d58c36234e335866891a30fdc467c6b10d66198a466c89f0d29232e4628692917b153c35ec8bd0d7919fe354867e8c0f167c30348c988ae108a463c66f118b1afc35e48c38d861806354860091831b0c45fc6a90c9922f635f86128bf7167c2fd48bb88ee14e2350c4ff0a761a8445cc6bf0d5d22de090818a916b042403348b38d4213fa2d8c62b0b2f015c2cb85b091630eec1fb48af8242089a456c12d044d22ae0998226823b04740b548a9843e08aa453c131044d229644486b491470a84450c615113f1acc358489d8cde226e35f867a9133184c44bc6bf0bf9163635486168b1700042c6858a912b17dc449c69b0ce922461108226911f087c113461d8b3e1872446c0ff0541222e1218107007e02b2444c5990be9221e1df835e910b0bf432185958002165c2ca48838a5214e22f9c6b30be5220602b820510ff16a435585ec90fb055c0aa858980ae16ac2c3c5890b0e000243dc153086621e627d822a90ef055c262843290eb023c1ec827706e613f4116487386820ee41fe487187660f441fb486f859a0d6a436c1f5053d) (ReplayFast.packedGroup 6 0x16c6219843102a216c416f49f7886e27d62e4860293e70d5444243df86ee162c31e83df0b25258e09781f1090e258a4f0c9f309f613e44ad89e106e127ce0a984350d0a1a0c303864112b613f41b848d791ae14fa4f8c54d1197232c27049ef9272233427149ed91261adc29c49eb87ae15324f4c539119a13824f3c4830262279629c88a5044d278e452890c93c3190430248e991d20fd2470c4e909c60d2c1a088e093bf0894140895b11861f9a4e7c809139d2776203841292c308944b049db89f210d24ecc63d0812162a4d9c5c5138a26cc46f49d783d209ec14f49d58b56274e09285868d1311a446f44958502153a17ec49505fa1a224e8c6fb0fba237a4e7c6ef0fa6237a4e6c4c10a9d049e20481268247048c0a581709397207c0088007001e1a324e4c273138f07ec14f44a9938e12a23e2c4ab096a1f124e3c4a3095e1f1640b8011000e003c00944a990a2203c2548011000e1f124e2c289050e16aa093c1270829270e07e83fc93830cac19884e6937f0cac19783fa937b12c42a349bb81b603742a849b986620cbc2a649b785720aec45949b58a5e0a0c4d9c4c70a9d26c627f86c2935f121431e49ad84e61f9a460c8c109cd26ae1e789a9898615324d3c479080e10524d2c8cb09c5268e47a82268f13140428387889343184c4628552932b17242fb492984f609f42c949198a5e09cc48d4907825e1052480c67109c52306469869c8fd714bc48d44418882108a3f3c52f0fa91f8e2a688c106e11f7e14f86bd0fa91f6622089168fab130c2a747d182a61f3620284348de3001c37847c987a60f6c46f47c5801e191a3d4c56d0aaa1f0239dc14f098e08ac461854e8e2f006433547058c2a17cc45646fd8682237a2f1c46f032300042f181908deb07bc14f43e38cba0f8a378c011001e19aa376c56d0ad61ed2374c73d0e721622077c0ef01120282372c1ed08f6237a0bdc149045e0234057817b01611b860cc813702be047a104c0970d4e02b40d4803f00cd05a61468263047a1b7c159820910fe026c0b446df8422090c15941698472144412c819902d11b764c1800e8da317cc2ff46bf86f6143c17146b38446162a356c6ab132a06ec19083628d570c8c18f836286130c2412d46a987a60f5c321859106ae165420488b28d4f0254060808a8d4b14fc29c83b5077a149431e46a38756097a34dc21f04590c2606383088baf0f5c2fe45cb8036014a16cc5d70b16172c31e848f02690b2e16582d8857f0cd415f40138dfa004a34cc6f10d311a36382868c8d031b34340466b8e0219aa32fc6dd0cbd196637487cc8ca31bb432c46478dea1942322c7090c8d18a6368864486a71b84314430d8dca0c3208ec33506a500ae015811c85cb0cd417242e1866a0b82171c33505c51846372861085bf0cb415b82de861b1b7c186401180220c32003c0070619003e007830c80271f7c00946998faa004a346c7e700251a0638b80128cd71f8c009465f8f52004a32cc7d1002519463ec80128c8f1fac00946458e76004a314c7c5002518463e4801286130c2400942bd857a004a2eac6110ba9173630885cc8b4f18442d342fd8cbe0bf2000c65f0001163e346858e8ba31a9c2e845b78d4e16da30fc6a70c5116a635685a88b8b1ab42e240578d56015a073c61f01cd177e30f85de8bd7187c2f544ff8d5213fa318c6a90c6116b635985ac80eb19ac03a46418cd6194231ac66b0c6918ce34d86988b931a6c34045b38d3618ca1d4c6bf075113fe35284fe8b5b1a8c27f43a98cb20ea21abc64706ad16a6322835685fb190417e40e78b92039a03ac5b300e9015e2d480568b2716b402b40018b2600022c7c58f00010ba61bf82e885b3240416c463b866218ea47dc2bb11f50afe15f89188c730e4431c44018106100211dc2251251082e11d820a82b3008c0ac4091804202420adc02302b50d5e15c8356899b0cc426644cf8662133a1f2c32f07c90f8e19783e2858f0ad416342c5856a0b1201ac01f006900de00f80368067007c01942df804a0b7a049c02101250d4e15f890685ab0af416a4049804e0122023c027008d0d461998350869f0ccc1a941d786660d3a050c029014104760eb811c82d300ac0b4416b805605aa1f3c33707cd0b5e15e82d689a70ce426944d5867213521f4c33707d10b9615f82e485c30afc17044d78672135a171c2bf05c5183619b83330c19267e26189328b5f16bc02b460b8c161acc360460d8806202a304c61f0c19075635f8608810302040ea499d89f610522c1c001026a160c35585ca91671afc459499b833209624ccc095011518ee17e84cd0c761ab43454997807e02da4cac323064a06ea4c9c045016d260e0ce8258926f1c2c098872487c30f841ee88de85d30fd41748370923f04fc21448fd82a6130c21b460f8a4614ea145c28b0c1e015a2d7c68d0b5d23e610f895a91ef0eac12d45f58f321e941eb87968637148c2fa4297863a0c6c17b4295852e0a54033466993061664113464d843e22b2311c21911f1021e01f8086879b0d1427443c9879a0c041e445f58bea24dc29d462186aa0f441b845fd8a4615422edc2c50c42175e35585830001169635386228a8701140c4417f8d4e1692082c8f70c9902ae11d88fc8153176c3ff8869015204141bf817e815317f4082872f0bb601ec38480ab0152)) (q (ReplayFast.packedGroup 6 0x13241d082fc82df087c30e85fb0c0e05bc14f41358d121cd4283876d0bea1e2c09a878f0a2a1e8c36b878d0f221c4423b87970f3611542af855d0f321e7c1dd81fb091211ec10f891d111222ba48ec6170d6a297c51547978e2214543d184830f2d1c4638887978aba1e7a388c5070eda087c2fa878b0a2a1e8c344873503f61b5c3c687910abe1e641dd853f11ae1aec08080f90c3a17ec14f822704ea27522faca250d121cd409a878f0a0e1db428a87a30bea116c22a84490f3e1e6c3ce848302a6130c2028433141e19f22fac5790f3215dc3cf85070eda14543d185230a921a2439a86d70f1a1e4428185050f3a1e5c2fa8153098627ac36486c10d8a17ec303889f0b9210cc27d840508161e6c454828705121c4423b88ae8e23148c29b89f107621b62344c91d0a2a1e8c28087a50a4614ec38881350f1e0e6c28087a50d5e1aec462861d131e1a243c5491d946204d43c787110736141c3b685150f461b5c3c687910abe15e43d2878b0a4609e4344821f0c26185444b88c50be6227c113853b123a14e2474c8c50fa904d6388895d0e6a04d428088e8942b149c3108a530a7523a63d28a150d1223a43c5498f8f4a14543d18523131e15342bc85050be9263e2bb879f0986284a48ec3150a4622a42fe854f02220e8423488848d130924283876d0a2a1e8c29186d70f1a1e4413c829f05421a2422e8457131e1e7c3cd891d0a9d1a26079807103c2087c2918a590a7624e418a8a630be2089c090818302f6180436185fd0a9e26ec1d081c50d11298e18a8523112e231445485fd0a9e26ec0e783a10d11296610f86af0d76225c2fd88a9044e0524090818291d31e9428a87a30a4615dc2bc85030a0a1e7c3cc83bb0f3a1e5c2fa834509860dfc47448cd868a0eec466498f889611743ce84c30f3d04d6283876d0c26225c4ae81351152263c3c582790a021e924c7c615113e14543d185610af21e943cc85cd8a46263a09ac5070eda087c30a85150f461e343c885cd0f1615842bb85790f4a1e7c3cc8523113e17cc1138939148214ec08883b102691736283876d043e185444f85f30a2a1e8c36b878d0f22089c0888a5904ea09e413b87a50abe15743cc879f0b9a29861d88a5f8a4e14ea2e6c615113e290408886190c6604d429f83b71276237a09ac4830916122409a85cd0c85296630a889f0a2a1e8c36b878d0f22162c2ca8a590f4a157c2ae87990f3e290452d85270c8629761db84890a7d296e29d8539062a0ec431e4a598c2a227c30988c50a4617f42a789390a760e8423483150c85257628c895c82df08ac0b7822692bb1c444ae85050f2d295613780f3056523362918537119a248a515c29f054e27f413a810111bd25764ae8a138a061e724aeca1512b927860fc8101054d257628a87a314261e2c283876d02a60b7452a89e10f4a157c3cc837f0dae1e343c8855d0f3e0d140fd897b091211ec4ae853b1456295e35784f9140525761a2837f05ba13cc27a84350cf61a0c31a895c94ab14543d189e10f4a157c1dd879893c3284c3c585070eda278445e85750f3d22f613c8971098607ec45e49e184f2152416e83650f3217d41bf89e0942714543d185790f320eec2bc85610f320dfc1b285150f461e942fa85230aee1e7c1a28a1294a7227c325495d85ba0d144ae84c50062294c082c10507e9294e1ec83d111bd29461dd897a949f0ebc1af499d933a089a526c483143925ee4bd853e949711fc31e4a4984f609f446f4a4785820d8a522c4c509cd290623d8a40948707b437288df1483149429c4a3f898e130446f48d191a214ea51ec8cf0a7528ee00b801d030d28e622b813f030528de1a28922946b052421b491d8906247449c42f585ba0bd2519c537119e0fd2082c10506e128ae29d86af0d6a1ae4324863111a60dd417a83fd011a00bc5154a318f3214541dd87a28b6f16dc0484a2f826205c24bac4c312e928b6098841892ef130c4bb4a2b81e602d2514c93904f2228a513c4c313dd28962b087a4944710d4279853a941328241bb4a21868a0fea50fc7d509e610c228ac5190a290dce30286010c821b0c1b948b78a5622da28ac56b0ada1e2c2b485550a2926be23c89ae91830d2c08081ff11820fea45bc52d11bd21ee1b0801701651e561e0835e8f2714b42a646fd859e0d8236cc34b0df914563d2879f0f321e4c36c85070a06141408e85150a2e1db43ce87970bea09e449f86c90d821b1430383190b9221ec39a8711143e0dfc3ca878f12fe011431c82c1059a0bec165879b010a101445b8416943f1e643cf893f0d92181c36386410e221b1431985c90986087c1158a1f06e213e42184a1f82920b743c7804505f6062419d81e109cd2876098893c86e70dcc27a891a915f22bc2114a1b81fe0fe233dc67b09cd226644c869a94330d142734a17843e229a483c4e90d3e1a542fd8319120e13ec4564a0f8632283a33dc67b086128561c987949427130c4744a1188621a0c33f86410d860dc427a89ea941f04c420a4a0d8262105a4b8c1fb04f225c44a249f582a6130c11789f50865282e16e89e0941319043414a0791861f524d2c9a513d528162d986669407226c21a458d8b1a0a9a48ac453122928061c8836093ff09dc4fe8899115127f613b821d81f20a82106c21d041927ee10f8279045927e616f861f0c79) (ReplayFast.packedGroup 6 0x23c0d9c90d051506be2808017109a1d4406287c10f12087c281885f02a606bc2f88897045e1cbc123808d00d20eec03e836101660124166885714f204c42418598835f01a42808017109a1d4406287c10f12140c42f8505108201f40a9821f142e215c1b0872f05820b3412387ff00920b741bf80b3126a02344c5862c818b0eec28087890a06217c03e8153043e208438387e901fe27fc06280f104ea06bc0fc82a711ae185423b85f3113e285c1138689131e215c090812508d6108c2ca8643089e122443241af8b5e165c2d585bf033617e4444859d0d6a14fc29d898f08d602fc321831701a9066e4e9822681e3263445440c58a5209c452c407d87261cba00bc07d0a0217ac4be87ff0e5e1e2410f838b0a02208c281836106be236c1d7895710d606cc06280170ea206bc456844f083a106c3b5819b08ea047c0ef84d4802f1404435800d0f1214142838457027215e400b84230f821dac136857507fe11cc43280b112b20284078825902690316280850310be141442082dd0f12222435a80c50ea2115c09c842308ee14fa062c153018906ce280850310be141442082dd0f12087c28d82490ea2054c0d94987914a14fa4bec38b12e70b341b045eb8a0217aa4abc3bf0786004203ec50100fa17ae42b850111b621ac281885f080a0e2c2ba886509062a6a03ec5010c8a01f428087510c8a0e2c2f589130f121404281885f02a6087c11785ff0c06227c2e487890a02140c42f815307161414420836106be236c16683af10d61ffc16e8a2292271404046872f110f02c41b080b300f60b3402445eb8f1214043a8850310be054c1c585051082208c28d836106be236c10f82cd05a20ebc1df886b0ffe003c16e81b3818a06be45682270ed604840d5c49f084503162f8888911361ad4511407d8a0225cc280838b08ae15e43e088230f121414283856b10d615d400b88650ed62aec0fa872f06c20d7c16883af077e0ffc29f800f01621aec35b80ef0bd618cc27184bd00fa108c239826d04be255c3d2407d8242107c48981aa802f005c2808972802f005c2808457027e108c253886512fa1f0424f8425063e11dc38488230f122ae451c807d1476255c10381af0366280c09a80c500cd005e3c4850108ae04fc21184a710ca25f43e0849f084a0c7c23b87091046140c283802b002e07840e982130366255c033816b026a0044062c0c504bd005e2808457027e108c24f8425063e062c00b8a03130e005c16a838b110d280e4118011001e19124bec457027e10942808abb0a0a2104281885f042228e40a4897d0af221324bec457031600bc16089870ffe0d1416e837f12fa0bc42798a02957711dc2458423027e1daa55cc1e103ea28e43b54ab786fe2ad6289883c834b031c006800506160c240d2825e956712c40df49f987ae0f4c4fc4ab185a6109a557c67f0d861f9a491c487155a19c449142e1805a0b82556c133090e24f2555c4c30fc52aa61a3810107f92a9e1a383fa954b10144854aa3831613b42114aa18586221254fc3d7123613d41b84a9d8a46153254bc3bb01fe2a5a54dc36106be0b041d784130cea14fa54cc36106be0c7416b4a9787fa233e467853e92fb25f429c81e10d6a062c318802f05e92a5624189ed14652a4e0c1801503112a4609e818a9407280c3164a8f891624e24d2c4c313492a3608b8158951709ec265854e951305040c54a8785021faa542c48313dd2a0e418856910592a063d981f50eb929fe3b485550ed529f63dc81f50ec51e3e241878f146529ee53d85770ada218a53dc7bb0ad21efa53cca6d0f8215743dd4a778aea15e43dd4a758f6615dc41d4a738f6215b44184a7185021f9a537c65f0aee004a376c6ed109506960ec81a49467120c49e44df938a16ac1ed855089bb23940b544db8a460f5c26f89eb09ba136c51944df8d821b1c44f88d30a6e137c1fa4a658906148c5324a6d8ac215dc4324a6b8f6a15dc4234a698f62299e2bb882c94cb14dc26186af113624ca531c461008a062a52fc50d0a2621a41eb883c94b308944ad89410a750fc635b86330d5e2314261892307e215321bcc8c50c92148c1ee83a906f217f406f8090828f0014006814680fb060c03e818694a70f5c525c0ff1423148c468c3bb11a11f8e16e837f07ae284427984f90fc512be40d849d095e1bc2518c52508fe14e2512c3b307a60fda4ecc34507e9101e20389d89427130c2194a0f812e23ca334c1330cd10b6609582d893ab18f44c7c3b514bd249e11384f70446249c2c58539076a0ef4525497187660f4c1fa495d882e0b041ae4911847e2442075c0b701d602ca48ec1c307fa0fdc03980e50b2522be0e281c108651e8e09585868f43089c27d84168f3f089c3cdc12b0b1501be036806f09d11e5e09a87a08f23276c1b846e5898213922f6c5ff112e227c3098057054108161c2835e80af09d413b859700ae17b437283b1076e290c32182050a4a120429c46e580ae17b429d853f0a4a149c37288df092608123c7c67512711e360ff86e589121b9239ac14f02961622388c64906ed1a26527853a8beb194c32786070b9208bc27d84348a2b154447383f6826b284c28a87a30bea1e2c09a87a50a0e1db434487350f1a1e4436bc15304f2148c10f88a912e205bc2ff86bb0d9217cc29c853b0a9e17f450b88ad062a))) (q (q (ReplayFast.packedGroup 6 0xfda182c4771271077e40d841f08ee205c182830703be203c25484a70bb61d6424d87770aba24d4411449b8a06204c3ac88030aee1ebc2ba855d1016208c0f787c70dc60ca409689390d5e1aec462861d0bf62a2c14f82a7044e09f408082230b11077e40b81df081e0c1c17f85690975077e20f8817060a077c24d88dd1203140c40948dd88ee23720b9c13102e5237646e855d104523762918900883f11dc40b83050e7e107c0ef849b103615742bb88230f5e237449c86af112e05244b1851691bb157441185770f5e15d440589591026141c3bb852312721abc4628a8b0d76187444b87c70dc60ca44a08963145227f40aa80710b11200e291850d1045171e321812b0b29107e39f841f103513b602285c6883f107c40b84ed0c2315a440f44ed8aee1ebc46e855d104611740a48477127213b435788971006062c4ab89630eee057c308803b0e39258e10f82790455255e032800d0a0e140c0b5480388ee24e435d85fb0242146644785178a0e1dda20fc817060e0bfc4ab84bb09da114c40d85190a2e060c20f8361100525862e281e503e616aa4abc957102d256e44a841492b3111c19a49578ad2206a4a8c133127925064a288a1127124d649c86bb123b17ec32649138a0a201a480c9ed143923864c0853891bb092438e48db83ea215a464c5551045224e10f887b955a04cc44a4857890e240455647ff827223223f4c131109d1f262fb888911261ad44a847c58732100a3e0c4c315091ea642988610906219a3d2c6d70f051e263da87bb0f561f0455587b88ea312d425080108e6b20343eb877f109e1b5c3db470989061062383c21f13462512378c29f11ea285a374c7c10abe1ed22b1c8691092158c43046d9850208aa354c30311b918be1c7886e8c5b07f40f5841c851f15440e8854c83430a3c0d082588beb126421141b5832e06d22f6c85704f21dfa2f5c48f076e14fa2eec1250b15176e25284991395172e497895a895b027c396449b895a126c4e544d1833a126c26884748b8726dc2e142098012082220dc2b708350cd619a83390879170e19786a88b7f07fc5214599937226ca1bcc35506f115164e088e08a3726fc48e44d7856a2a82239c331147d11ae19586d888b7008c39a43e1865e0f82104c23f0411107619787c88597171c165441b865e27e2200c2b50bb50ffe15c89f2862f20544e843098d9e1ba2172c1eb14890b8e1248a62859f141c52f41e394ee29aa0efc4a10f89069640d86f083470c842e5411d805a0b92062c02d05c5005e28080171065020e04680f3016101f61c980c4802f140403e850101061d4400b872f018b001428285070076092443d80a981d60282041c5010106215c281885f080a005c28288410f12054c098807d06c20b0416784170ffe19bc16e809591361f32041c0170a020b4c03e836080f701ec02440178a021c2408e85051082208c41087070fd21e242818017109a087c062816d0106219422e81a3072609241b0835f14da15a418e83af14f221ac1e580ff061606bc3ff8a9906fe077c01f80a90162069404a86450272108c23b84ed152e235c0c183470bda05ea0d2c249016214042b4886b08ba1e2410f870910461414283820d01420694211818308ee05ec4a0853e834b21ac3848121027e089c13681a511122612054c0a90219077e05b8aa3016603ac20f8401041a0434278805d09ad06be02280b705f6100405941a38a021cba041c5010e5e13640628501002e2134384811d0a0a2104281885f10460e4c1b0835f05820ebc04187ff15320b741bf8457034618bc318889f0cca06bc4358abb0a7d020e1248461008a02dc165808305f506be2b682cd0f821ffc07f814586fe25a2062c1450c0616cc2ff85f30a02031443587890a06217c28288410ea201f410f8017109a0d8418482c1115a089c50b876b0242215c2508423059a113c3ff886505ba0dfc0d1c34505dd051628080c510d61e24281885f0a0a21043a8807d02a6087c00b884d10421c1c3f488a9045e09bc04787a901fe09d4138813503be1dac09681ef035e078c1af8309075e15140d181450846215c50b85dd129d068e08785870b16068c2d585e104c2012c05c81930b8603520f1c5010f12140c42f850510821d4403e80c510d6054c454826f043e08bc39787a904e204d40ef876b035e023412c81e303460c261b0835f063a0f0450141e384b2140403e81df0e12208c3228309028a1a9c1b0835f063a280c23981a10846019c54c8519008223ca0efc70904ce09640cc819d0612280c1e3835e835f054c10f812d035e215c227886503e206ce0b885d90be6089a0d7c153080a285c4b185f110ca226c22d843505ba1ffa062c5010f12140c42f850510821d440a9821f002e21344108707077603140d783170be217dc44488970b361ad4454822f011e077c09681b302a6078c0b841df8f1214043a8850310be054c18b85f1112e22a4137821f045e06bc00b884d018a1f041dd8505108201f43b583ff03be25843d243ff8a021cbc123870904c609640cc819d0612244c501836105922a6218bc501002e21343a880c50f821e24281885f0a0a210403e8153043e285c42b83610e5e0b3412387ff05ba0dfc18b808d016202cc0838048862f08bc2fa860306ea17244ed41df843e208438385f11112225c35a88a9045e) (ReplayFast.packedGroup 6 0x207c03386610d4e226c33587cd10a6050448a42f381fe0f5c16e87e11032154454f852b0a5a193c32485b30cc2207c1fb830f075e00ce2c285a100660bca073c0ff07ae0b741bb86530c921984512881f07ee0c3c073827d1201039e2a885530a56132c46f80d101cd087607f83d705ba16ec36486c70c3a190446982a1043a0ddc40f85b68b7703fc1eb82dd12260ddc3108371153e13d413e827b13d6024426485b50b7216ec2e285af017e0ee4026830f01aa167c336491381fe0f5c32986490c3a1984150821d144a207c187890184f6237c45b84c913d5041650a8371020a192c1a2833d113e14ec29f852505f9237619e83f491ab0e4c41948d1907a0e4c41248c983de0a7c3098615118a17cc49788ac916b067423a45b78b6e24a2457c2b705721f3c1eb837090ff03fc468482383de0a9a40fc0fd154d206e0fc8928902f03d407d85929027099c4de421d84fa08723bbc8c50c920adc54f87ce83bf07bc16a40f981f20fda0d6c1ad03be0e4c3d8839310660e4c413839306fa1ddc52988248eef0e4c418856906fa0e4c3a0839b104a1fc441683d701fe07ec3bb473f939223d444841df835a0df442487bd10d21d3441e83d703be03fc4178a110722219c3fd873f0ece099c40941df909221a40d6883d07ae1ef43a6837d01fe20bc1c887fb14221cfc0ef88138f2e09cc35ec88d0d7a246239fc3d70dfe1f8440c873e83bf203c30d88d307ee28841d781de901f1d9c43382a1054e09bc0fd8983072a077a39fc0ff03de0a9c30986150c3623142f988d3115a0fec49786b3068e24a20d6c3890e7d013e246804f0359202e169836082870b4c0a184269007041c08180668083010405a4499894a12640d247ff828204e433547ef827e245a259c4b3093e06923e4c0b1016e027401f80668f8f09d40f6829e8f8b15742af88468d1f133c000868e8f5f0f0c0d2478d884e12cc24f81a5077e0d6a3bbca2111aa0a9a2edc4a10bb51d660fd8a188ea300ec059473f870e20ba38ec5750e51183630686ba8e0f12840d24011861a1092003c007001e004432845db8bb6003c0038646861b0b4c168830d001e004415e46e985a212cc21446e38f92089a36ec6e90db315e4338c5611099188e311896b10d5188e2aa855f109518362fd88ac80cb019431145db80ca1d42106c0650419001e0328006801f0194007452180ca1b72104c065041113b6032887e80230194008416980ca05a214ac0650529020603280808957019445a429180ca0a42033c06500cd113e1338766872b0f041e381a486e701fc042818886370c6c113430f87ee0c3c1fd41df90ce1d9c43084ab0a8d019640d8065103e077c2b5880a83bf077c480433387ae0dca0efc913072a077c55587ef0e3a0ccc230839b09d9112e33884e087df099c2a3439580ca232440f43378ba224a2080c10103fe0a9a194c34b1385019640d890100ca1ebc0ef85611046148c19489390d5e23144d4833710160f5c489433780ca15e43d7432986660ca4407845703be11dc2458759066b04fc211432980ca1ebc194856110450ca60ef84050906019422786e30652148c49c84c30f1e1f0435789e90266226c4628073115e26a43ea80e504010cce227873e85ff07d424589ee85ab03fc153416785ba0dc2032c7071046019413c85db0eed019638388230a46077c227873f00ca0b543ea881302ce1ddc51480f109060524199880e82cf059c40d42d58d92187415040658e0e01920b3c44f0e7e059c225833480cb01943bb88230a46077c227873f05fe120c16a880f0c1e1abc46287d51026059c199c44506690bfe29181df12721abc46287d50db2204a16ac3af01e6208c0ef87c70dc60ca424482d501f204041f783b10f1a11cc4d0829e85ab0ccc19b880b10361f1438e406581e6208c29181df089e1cfc03282ff0452205c405881b100614e429d84770906122c1d7880f0eb2183409f84570a061ffc2908395071610a40b58a3b05a9200e29181df0d5e1aec44b88c50c3a17ec454854f128a223c0e781ff1005205e0ef829d0a6a1364403c3eb0b01200e3e386e306520a8434d88a901b2162608885888e0f152400b881a889f113c40d46118c7a17762ee85c78d66089a28cc489077a14fa28bca0711f1113e227881f0a2e1ebc2b088230af2202c1dd860f0d5e231429181df0a06204c26189eb1225145e227881f03be1f1c371832903f6145c28c88230abe202c1dd80ff054e235c30a847b0912227c4c785dd0c7914662818813089e171c40f451783be07ec227881f06660cdc38e85170c2e1ad415380f301fe202c2af87c510460ebc307451791121462227c9010ada1ebc2b5880b01fe077c0fd82a70c3218cc30988c50aaa208c3e386e30986139c2828807127e27ac13d827d0a5614b4235433991f2230c49f41df902e206c0ef85770f5d077e227880f1036077c40b83330672184422e84f103c208542b4855d0eb2207c41184911282145a308c81b102e184439f881b102e1f1c19485db0eee157441186d90dae204a36cc5031035176e283881a8b8f1f1c19486d70a2d113e40b881b06720ccc0ef844f0aee1ebc278855d1046078428384230eee048438344bb8bbe259a0bfc271111900d601a817f0b2512a62e382fc8937227c2e6441f844a1b620b8c12d02e10c1e1eb891b14aa)) (q (ReplayFast.packedGroup 6 0x4d40a7824d043e1ecc1b082c106121edc0d6c131080a105c3378897113606b4117836d0fa10c261b082cd0ad21e22126c76f0e6e140c3d983d70f72054c19c88f90bfe180c30283190b92190415287ab06c216cc160824c854b0dfc16e879084970f5c1bf89d8835b101444d88b30a9608720a7c505026b001c3de404b87ce1afa003c0330096001c01987cd04f200cc00387cd043e092c44686130c2a225c2f9889f142e23e445682271046168409086210882129c2c040078066001c025c24b0a0a1d0c1eb873304f21b3c39c873d01fe223407886130c2a186c44b88c50be6234c4fd891b0aa6023c295852d039e223c088858b061218f41dc834307f1001e443824b0de208240258007026a14bc13c816f0d9224642a786530ad220ea003c21f04f206b407f888d01e205bc30986150046053c0a9866d0d92225c2f989fb044e285c090835f075e0f041e382a5000e12c42ed42a587b60f5c04987cf033616d2003c5510aa60fe41fb852b0a5a12f41988007011e0dfc23587c30fb625243eb4007916a001a0d6c21f04f215fc446875d0c260f5c0d6810d8a061d8a025c887049600cc3bd83d7054a03fc31d86150c32186c31988d30ad21e0c0fd85f301fe043413987750ee21b4c2ee892900960d2c3a983f904ce0ebc1d983b90a8e18f423b86e48c770a9c0fd863a854b1dec15287810ef60f5c07f87d8854b0f5c2b4878301fe0a92443c505049521d622a89248fb323243ab8753024204c43ec877e8c7715a43c1442f839e10bc235c46b099a18ec34883430b2d1c1607f83bb0e091f3636987710eea07bc3c3424b8e9a092c019878504f203fc15086150be624ac447424b84121bc440580330f0a09e412580ff0542184c44b89fb011a221a378c6f10f6118363df87550c1a14ea199c3330d351bc63a0882f0c721f3437883d70edb141441246f184f203fc44686130c2a23140d685f3125e20ac2b4882d03f609e445686f10eae1d6c41481210fb10a960fd84c313420a9239fc52f083e230c2a8473b84f205bc36485fc8ca714bc13c821f0afe272439f873b0982184c092889703aa26dc118819104a1172e2e586ea843b054c499420984120e4c424820907261ef410483930e9a00cc1be820907260e1c1c887850ff620f413c83d7141603fc0b780f10ca619b4364814f115e2884512830f043a246a104c8270f621d04019882f07360e241be820904f21de2104c7790f96200441287f107ae2234309861b112e192446288d310ea24bc40f82088e0b228c30742318042008c118463980661de200dc01b05ad172e010833312a515fe38286f4843b154c295863a8413116c11541ad912e23142e5410d84f209cc3b640e7953200741b040338a0e00cc4344091821a02d2019c507006501a623081ae806721242bf87bd0a22087411f80910a260474104870110b620f441780330ff601140348097013608dc073886109861bf433581ad11b61d9a073c0450c7101a6022823f11e500ce37f87e1103208a455b806901ce00cc3cb463988be083431c88d4920300ec54c42098a26047410e809110b6214c41e882f101608243fd84a3808a2402104c7010dfe1f8440c823f04522adc555806901ce21843cb808d08a6128c48a842102720af410486a7016600fc0864901859a116417c48ff804e02ca068c6c90c12034412948d591ca240a019c08d006522fe27b84f312b511b62368436843b141c10e482390aa203437987d703dd206e552837f05ba2822407c11702811d5e15086130c2a23142f9892f044d17963ae875715561d9210ec21d0bc3144442d41ef8b9a064e2e786ba809717842f985e503de04b446488ad04f624a4111804b0325188642e8621101d1f3641887cd101f1aec2e647cd8bf6187440086e70f9616ea310c5fb0c3a1bdc3ed88110b75087610e88488b9f18742fd85bb8bba275c40b82a110360a9a2d9c7bb0f6e24842d945b7861e21c446f421d8f7a08743cb8273111a184c46289191569113e24d86c0843b144c10e857e849b1014506421d849a20bc3a6809101fe113c30a861b0be60c64469821c8b671144492421d907a20bc37f8229043a2adc3fd897310a624ac2028a1d044e105c1aec2230626100210ec0ff07ae1bfc3f08819043a0fdc3fd83af06ba0b04166885312562412227c5351046113c40745af826222422d0c5cd0ed110e6228890886e307e42c9409181222354048886885e7044421a41ad826e0604103821300cd02460488393104e02441c987b101220e4c288882b01fe06b2151caab105906b61c9839b07120df446883d70fe22aac5088a828123024442441418b0e173c0ac40918f7a14441be88190fc21bfc42d882f11e20e1c3fd88d101220234073c2dd07ae0ddc45f86c301cd0246417838711a20f5c1be80911496219a048c82f070e2344288885b11e21fec37f87e1103206b41be822900d200cc3cb406981fe0f5c16e852f04e6246411085150d921b1c36283b907661874304864111a61724151825306ee0dc440f80bb09f20242019c0ff07ae0b7403486c70c6a19044698621103e0fdc18783af05ba1f8440c816d0fc613240194091812216d42dc85c50b5e13240e0843880d308fc0d48aab10c20f5c16e87010dfe1f8440c816d0452039c179826f04fa09ec47f8239029202442dc85af00d2) (ReplayFast.packedGroup 6 0x1874187886d0e190da60da872d0e4a152c283870f0e361c542b587230a0a1c8428a83d7043e09e4261893f0d921b1430385c90d3625d40478369118208c20dac1b50e3e141c38785050e420214041854a810b148c04241b58e3e1c6c38a86cb06fa0e2c1c2838f0e461c8438c8507036a1c3a0f7c1ef0e5a141c281856906d5152e281872683df1c6c38a86cb0a9607bc391454b8a061c7c2a885750e52152c2c4862f0e31162639385230e361c5436581d30b03130c2bfc1fb13de11ec24485cf0d3e1aec273898f069229222a8c16d0e4a24dc296871c8a97148c38d87150d96064e1d781930a7514b629189e7090613ec4c089388a2b15a439444f1808a2402277c54904f217b40ac85030f0113363908aab0e3110d628385e0882f101420b86750a75009601280230869045e112889703aa231420f89310a9e073c2378117099a175434844dd891e104a256c4ad107d036606c89bb09ee08b208bc2250a5e045c20f4231846221f2255c3b11429101e140873e85770aec203426d84ce09b2190c3910df9006e190801a894300fc0c0446d83fe11ae07d82a688b7130c17f442f83ea2554547442d89862a140fd815887cf141c3c143718a46120c49c86af118a26e435d86f70fb61e04195c279035b18742fd829f054207fc0f681ac82b3130c241852312721e3c3e089e90d5e07fc0f6832b113623144cf854f0046044413c815886db21744a0878086d71ca438788bd0e4d0cde1978336822f094408b815a869b0ad415d8412866f1cec3ba420d804a007c011846d02e9012e06c804a82b30cdc0ac41d383f61f7a0c3c11d0671027622f8045072e061c0c581d3041a12ac04e80b48673117c1a64333856e0aec218431d8916289a187c4570962247a0e6c1cd08650c2625e84f084db12840ce81b6841312d42a341c18a5a0f4c2a841b1802e21a205fc0bf01a901f64fe89611455001e003801700f906be4fe808f07b21c4430941358062116a03ec00710d1012e14f82a1115201c40e08588806718742fd82a70bba0dc2003c07d0096001c42585230f6a00cc3be88490726140c2828845106a020c042c6af0d11020e2918279112e2314041869b06d617f2041c21f04f2225c46288b312c610b42a7400780fa012c3da80330efa09e437787d31012001c04185030ad20afc2828845108e021441a87f505ba035c2f8861310da1d7c09a8843053e0a843e38071035b03d412640d78986226c4628a1e8107012c424407d904e012e003820900961ef447785050a0604741c980690412012c019876f01ae001c3de88ef0a0a1ecc28183930f7e148c10f87ab0f120dfc22e807d06be0d8454c83af063a020c13782810f160f2c18d83ab11ee0484130826d0362108a041c3d70a2a020c19940f99156229448740d780960824003803301f21ecc06b85030ad20afc042878881f3141406bc7bd0097082406b80070096141401980f904f21c14281811d04920e4c0d6804508c2021417d84ef05c606240908149111e1b444b141ad907e207438187e50ffa0dfc0da40f98412035c00385030066012c1248505023a0e4c2c0845d035e1dec1eb87870a461dcc1bf887e81af00cc025878504f21c14433404b8412001c019804b0a0615a415f8505010a035c13c80ff111a03c4309861b0046231446980f907ae246c295852d0eae04440d6837f0fee24fc3fc41ad918a06b43bb830f110903e613c888d0c2623140d686190c6618542f980230ad21f3c41c883b0fe6055c26183450aa6139c1ed8a8103fe04d4126883681af1e043c1877b15561dca042c24907260136022846112fe0bec164808480970c2413c804b10321f8437f883d07ae03fc35e888d01e2184c30a8897118a17044fd891b0aa6023c295852d039e1d5c08885870b1616ac2de863d017e0ee402680d4809703e419c830904f208243f086ff0e0203fc44680f10c26185444b85f313f602341b2888f02220d7c2c383c10b6a1954049838101ae0b9c02540f986720c2410f8279041203e42e588190fc220f41eb8333011e03fc44680f10c26186c32488c511a6246c54f855310e20fec295842e81f309e41b287e10dfe03fc0788279111a184c44b89fb0c36234c30a85f3111e04442c3835f0b6a0ebc07c809286730c2410f827904120df41c383910b9620643f088d10ff606d613c81b4861300cc3c2424d8b56164c3d185c684131ec4019877904f208243828830841320bc104837d0ad220b4281882b09860afc31c87b104f222343098897118a27ec2a9893f011a0f3c1bd8824841318e43d88279105e08242b4882d0a0620ac261888d0c26225c46289fb0aa624fc04683cf104a0afc1bd42098f6209e440087cb0dce0e241cd88250fe206d61eb8333011e03fc44680f10c26186c46288d31236154c40f852b039e16da042c34f00ba021426e837281f30f6c07c41ad86620cbc2a9414f8986215a09ac4570fdd041610381b4800f041400387b50e8a00cc3be81350a06211209ac2790dde1f4c40488f90bfe225c2f986130b7504164248007826a140c003873700661dbc3dc8153029e1efc37881350412087c28287b3049a0d8416081ad0f6e0f5c3df85230f4e1eb41af8361075e0b3430687ab034e0dfc16e860f14ae0412126c5d7118623e20a7c1350a06001c39b80330ede1ee40a982090de2)))) (q (q (q (ReplayFast.packedGroup 6 0x12c2a4829d0e56001c43380d7013a01a4090885302661d9c05f8861042a10141c6885306be0d8454d83bf0786006c23b81a5033a06e206bc04b0e9a012c395809d0a920a74003838d03260d7a05fc04b0a921cac04e80bf01ae1364034812100961cac04e88190dfe1f8443380fb0e9a01140c388530f52056449c885b01ba11344888784830f116448440fb81ae01a4090804b0e56152414e8007013a0e34495812d059a1e343b340d780961cac04e8549053a001c1c688d9013a03ec03481210096152414e872b000e219c06b81870f2e09cc0da83af077e183c35788c5135a06a20c3c0d70096219c291809d01f601a40908549053a1cac0038187036a0ebc1df860f0d5e23143ea81a990b6111421184b3035106d6025872b013a15240e941a9885e1d9a0c3c04b10ce0a7426c85490e56001c04e838d04de09e43c2823f0a22216c22d87670dc20d7c1df83c3096606940ce880b08ea098433584d5011206a206bc04b01f61d34433840f10321bfc3f080d704f2061c3c241938096219c40c86ff0fc2064a0c3c04b0ff6206437f87e10a22160442d40fb80961cac2a4829d000e02741c688d9009601a4429892b09b2206437f87e110ce1ea40ac893910b60374288878481bb0cac35d40bf853a02fc0034069809602742a4829d0e56001c03480bf878a061a034c04b10321bfc3f088670a4601a43c2827901f501a605f80dd00d2012c3958549053a001c04e838d0946144c288811c80d3012c433885300961cac0b68549053a001c034851110c2056442d40dd80961d3405f88670a461cac2a4829d000e02741c688190dfe1f842e786bb0d9224e429d898f062a0ebc06e886f10a5037651889271112185c4eb81b51492237c2fe80dd054106d60fc846a817f02fc02588670a46206437f87e1036a1e1407dc21f111e0c6c2f88889076a0ef444b88c50c2e1ad445489fb0bfa153c1508939039e038c23480fa836b027405f804b10ce148c395854910321bfc3f0851110b606d429d83af03a70a740c38006836b1abc35d88c50c3a17ec54582a10b8e205a07dc0fb11bd02fe02587fb0e5609e43c28513107a144442d82dd10ce152414e8007013a206437f87e1017e0ebc0c3c38d06bd02fe13d827d04f209cc307831b0d5e1aec111861d0bf6167c2e385bd1252205c2c382a70b6a01ac1bc80be821b130c21840d78a46173c35d86c9127214ec4c7854f062a11a431e85dd1112185c4e386f505f9007600e82bc813b012c4174085872e011419c823f1222027408e4069872e01142898511030d012e2a4829d036a07bc182804b00d209242818457057e141c00385750ad6128c06b878110b2217413c8085112e10bc454810d029204fc51c842303c211dc4a040d78a0a035c1f3883b03a6218a06bc5070a0a130c10287870ffa20fc13c82dd01ae184c43689450ed2078451c814913ee22a2102c5070a0a148c102827911d20212102c4c308ae1dcc3bd82dd05fe1d4c09f842308ee24e44f786af03c2226c51a8a3880d30c140da80690a0e145414e8549000e15d414e8549000e15ac1c581fb040a0dac1d78369128a2284307420586d60814281833703f61bdc3ed878106da1cec4a2847b09120f74106c52d0c2908161028503107101a60da8549053a001c2b581b50a920a7400380690e9e141c3c388bd0aea218a034c0690a0e0e12034c1b5060a012c2a4829d000e141c03441d381060212034c0690aea0cdc3ee87a480d30cdc29184c303f622f40e9820d0ee20da4317857f0ee5012e03481b50a920a74003804b0ad62152034c04b036a152414e800703de0c3c281856b10ba141c3c38549053a001c2ba886304f21c0c3f2881d049206b4342897505b6141441f897700d21ff2187c1b500960c3c2a4829d000e15ac1b5c50310b90c3e0da8549053a001c283830f06d615d43a5436b853a1524003836b0aea1e0c50b86d111f10dae13c85750f050c3e14e81b50096141c2a48007061e15ac3a7430f917a15ac3c3404b836a152414e80070a460c3c0b685030aea0dac37987d7101a213c42885070efe13bc3ea86c90c3a17ec30382a1111e012c34d436b836a152414e8007061e15d4281836b10b2141c1b8436b8a920a74003857502da0564283878304f214141b5883a85b3148c216860f075e24e42478a31121e0884202898f0c7a17442a582d90cde25722a5c1d5113623141288aa515162a32216c2210d5e075444d88c504a22a94545880e861f0c3c2168503109d14b62f98610885b1d1c14e842b0a0e1cd2187c1b50a920a74003830f0aea10b428ac5030e9110b6098852d0717140c42c430f836a152414e80070aea0c3a1c2c73304f214143a1836b8106034e30986af0542034c30743698da61dc419b81938a46064a187c42d102a1f743a586d707cd0c1614e8549036a001c2838779061e0da413c8549053a001c291836b0e8215d42818457105a20ac21787d50eb61b0409f889f060a108a1b5c52304f21f2c40086e70e7605bc35d86c91272183c2a7857508d20c541d0882d0c7a271c47a85dc861f0a742a4800710520c3c1b4c56b10610c3e2838779061e140c415430f8f9620042a4829d000e1b5c2ba8159105907be1cc8006836b07bc38581b50e5a0da42a585050e42141c38782790ad61c8c28a871f155624fc38c86c9059a) (ReplayFast.packedGroup 6 0x1534264816881e71984458872901e60e4c058416987760dfc1eb8a1105fe173425580db01fa1ae418b88d311b900d60a9821f045e23e4070894f02e6070c036803481af067c06b40878432021a052c067010e009c36f4003800605a2040c00301490076001801c80cf000c401406580061f22030c00300c9017e00184ec80b3000c15e402d80060a52014c0030101009e00182908027000c033400b82c210ea004c3db13760fda001c0090006002c340870100c2017c02c8013072623b2009c0130e0209240dc4013870a1c0402c802d004e002c001800906ea0f241a9838f0052012c32f8013087a15dc16540138016002400180290096197c1c2869906ea118c32883d70e020f241a9838f06da18a402c802d004e054c009856d0aee130c34682cb153a115436286470b92267a014c00b00060024340800b0006002432283c906a60dd41c287010ac200a42ae851f07b90f261e480138e02002c0018009002629bc2ae804b0c890f26001800b0012118c3288701070a1a641e4865f0ac21914232caab088d118e2828700836707c40d943258c7e0c9222dc96d06491106220832488b3250c192416582ca0c920b0c1610649113628483248893143c19244478a060c92222c4470649110e2228324887f1134192443d88920c92215c443064900ae215802a82d710ac0b5443b887a0c9221cc43b064910be21584d4823b10ac08e442d8856118a062c42b01890fee21f8324812310ac23240298e02017c02c802700520e4c04843dd8e02016401680270016000c00482cb071e19621c2c7010016000c00483850cbe012c2af864487930ce4380438580c2017c02c8027005223b4366838d0bd10dd60058003001219621b6c6d50a0e1c020b7c16f138e1aec30a898f1482146429643698266124415b43558b16205a192c32510b5044e0ea88c50bf6044c4484325864a21142bc855f06e90c9619284350f010c961c28859064a1d241b487b903f60fec1d788110fb61bdc1aa885d01fe235c23d8489076a18542f9889f0bba27521b4c21f10b61c9c1f5836910b60fec1d7885d06da222435a860f0ac2217a1b6c38510b2217419283dd109e216c1fd83af044e04841b683370ac21fdc42f860f0d72234c216436d87f60fac1e4416984d205a414c8802864b0c9442e83558e4e0fac1b4885a864b20ac192879d07f60ebc48686b911a61c9c1aa885b085e1ee2192c32507f60ebc1c288590ec6122c29f86b911a61aec30e85350e4e0fac1e4836d10b610be12183fb075e0e1442c83eb0ac2217c1d587f7085b1414125883887570afc026436d870a21643dc8a7d05a90c9619283550f710c961c288590a6a1c9c2168325024204fc1b6884e864b0844131824307f60fac37c81bf036e0c941e581970756200c4a586df00561284148442d8422098c39382430a6a0fec1c283eb06460f2c35483ab096e252c42d8a3900561a8a20fc34b03fa13a21fdc3fb0e4d0f7642c848307b90fee42d882b07cf0e4c1af43dd881e1d243f482b683df0d144b8824b07ae0ee41fd881f01ee11cc0f784e6814b200c05280aa878b09a44de43b583f60b521b4c56d06d10e8601d8a8887170e1c1af4385870a1ee42bb885a870b216c025855d10bd0de629788e286eb217c02587b886e3094c45c853886db120c15b436b8ada15ac1b4c555000d0d5642d83398096005a19bc45512110cae18c889f12bd0c3e14f87bc84c30eec1304305853a29ec0f183050a0a29d2182c29d14f20bfe22785d6809b140c1c9850700990b6e1aa83ff09ae1372115caa5113a24f2049c22f045603840494113839624c42a7846f0226064216cc1cb0502107c498854f0222178a15cca41131e146446f85bf08d50ade37188bf09f623820a8c4c502a210da0bac03103fa05d2152c5550ad609f2150c52f09290a7e3dd8a770aba09f6003871284f72294455427383fa07ac46f4261891614fa11dc3d706ed06ce096821f02a606ca102c04b0ada1c4a038c4bf00e103d64c7829f054203d42df41cb850609440e5854e83df15342a981c3116d074e02587670ada1d52054c0a9016506e601488fe836b19d420c40e381c61a6a0d4c2b705720dd20c9c4b50e0d020e186808282bb18f42938a5a82b304cc44741178922254207dc89905410376259876681af057408f40d38b1602fe3598129044d011e1c78455059a0be417b807f008e0054484409d8a4625e2042c4930902190a041c4a5084101c6205843080d30f5c152404b8a920a74025872b000e02fc430856f009602fc43080690242027404184390106012c4338523017e218403481210a920a7439580070e02206437f87e110a624ac099874d0ece011422f8215030a02140a4878504f2258c07885ff112e180444f86130d8624e429d8a31128a17f42a789bb091e01c41d081c511bd020e02580bf10c201a4090872b0a920a74003809d071a035c04184530bea03ec1af408381ae05b402588670a4602fc3958549053a001c04e838d0e0203743cb827302b21e140698897118a045c11d85fd010602341e786bf1079034e13980d282b303743cb82730096214c06b816d0ff6219c3958549053a001c04e838d10321bfc3f082290a2610d416c883c81bb012c05f886100d2214c0998767013a152414e872b000e037442d84d1036a03ee1df87ae81bb)) (q (ReplayFast.packedGroup 6 0x22e033823f043205bc0584005847e05cc0c0803f005a08e404d8013012e141c00282b3086a144c286803b008a1fec41e88690cd6035c08f81950116219c2b881a315562182045c53504d5020613c8860802323c411f8011005a0aac01f81b90301004621e8237087a057c0b18149047e144c2158081086a143428388690ff60af441e82dd155602b44458861007605f400985710cd6219c04580c30b9a0044357809510a510ae124842a887b08fc0b98239014e060221bc3bb0a7d10ce12d80b68857096c417431384b60862188c31306220bba0f2c1f303ca0cb2141c2831325083e1078243088a05940c14403808a0e4405b41f9806207e44b343e386a60f8a086c2b708fe17cc44f82270d6604321ffc21108ae091409f81b7030600ac22040c18386030400941158776233c4584111822a044448543eb804e09620ecc4c311961f9a076c0bd079501e60df81b700f203b40ec40e981d209720ecc1d900250fa611788eb00961ec21f3c3bb063500462fa801087c301dc0c0415d858a1694197410d821a05721efc10d095100d6086803483df04340f74355821a0d5216dc10d05b50f7608689ae84e7043413942b9821a0ae207ac10d01e9021608680848797043444241ad821a06b209ac10d02690936086824c87930434440407d821a01f2019c10d00650aee08682ba8787043440b4201821a08021dfc10d124d0eae08684de873b04342df4399821a28aa02bc10d00ad0e5e08683fe871b04341ef428b821a0a2a1c2c10d0b610dd608689c486e3043446f42fd821a0bf21b6c10d0b090d4e086859086a304342e2434f821a190a19bc10d0b2d0cc608685aa865f043431e432d821a164a18bc10d0d4908c60868230860b0f5c4d442ff821602c2178c42b124904360868818839714a41b840db8a5e072a06cc0db01b10506011814081070c0404140058486001216cc39112e503ce22f80f28433090c10c4087820e021a003c571000d0b2e1f5857c857b0fac1ce429987d60f2a14ac3eb06a10a3e1f5834e83af0fac0eb428787d60fa2000c403000104260848000850b0efc000410b82160002141c397000109f61e1800084f315ec000425b871a0002124c399000108d62ac8000845f15e4000420d8ace0002103c55f0001068e2b98000800f155c2b78006830f15542b6856b000d043622388190e36043439e8505100a068c3d68577030d068e19c8818830f205412485790ac200044108aab0fda0eac40041698aea15dc2ae80068227285c4ca821c821b043440c832f06620cb40898821153a1b142e4843702a6141c3ba41138a022062086c819103a04342b58000821b206440e83eb0ada155400340f38436056a068c33d076e0ff2003c27d0096001c39740c98a9e153414383e08003000411a40a3890604c415b4001821a212439180a30f6a00043a281690ac22134064884302621e3a064c0a30f6a209c2b0884d098605a407980d1075e183c357889b086610dc27d831b0a0a048441a8337019103ce000874502a609e2068c3e7104d028e05180d081930b743fa40a380021d140b488090fa61bbc079406d8426081c009400580ce058c05180aa80032124000828f0ac21ed2000c22f109a05a400287990002069c3e986ef108e01b4064828101a303443be410d888e2122068c507109101b60b480050f32000440487d3121a220c4c785191482027423b863d1086169409f832501a20a0414282830efa273c2618001108604fc41388090dde0b1c47d81870a261fd441a834905ba043433d868300da18d417840d1844214a406887e68193088429486af02261aea002c28f0f6a00041318295000a0a3406481a30532004a0d1c0e904b5032614787b5020e1c8a002c2950efa21243918169051e1ed400082630422040c0338107055a083436e81970a46097400288890d6a25e449c884308ee04fc0db40058002065c14787b504c6087c1088227104e04840828327034600140648362852b212414787b50002098c10882450566009c413872307260862148c2210a52243418d86af112e075446282d8837b067424f81bc8003212400082798a0e1df2000c001045f212426c820c80031c8c42481690ebe211c24588090fa61bbc00087450c9a222435a893901e61b72000c001045e09e400b422f82d21d7c423848b043e14d43da822f10861b6422b89390d7617ec1138121104e0e4c211835f0d561aa425c422f826605a442387b5088e1e3c338415b8486150a000c22f1152087c3af88490002222430b815b10da08320adc7b50ebe08bc424821f1152000444486b50db205a449c848b04190006424814902d21f4c37788ab044e22b4421812102521d1422b80010ba60a3c3da82450db2060c291821b108e122c49c86af118a153c3ea84c702b50a3e19c8848845f225c309875f045e1ed44368235841a2122117c75f0bfe227c1178305109108be0b4848b12721b64424420d83c61f141064219820e265a0b4c1691091083614e80070e45070e013825a837308d4445417183e205c20b9c2430556018404d823882df026c00941698c46012c37640f382de09dc13a80f30d7629044c78519041a0ae2079c5fb0066177440b404d905a0914282844710760a7453d8a7914ee078c1b2811d01e6013439440f387ae148c04687f905ba0dfc07988c5051e) (ReplayFast.packedGroup 6 0xeec29b8a650d5e1adc35c83f10046226c462863311a6043c00484310a9a1f540ca84e10a8a0b7c1f9861f0a350a9e24188cc84ef0f0c15340f58c2e1ad43e38519057209dc07a40b18d5e1aec44b85fb016104662f98118809f07c4096804e860b16bc3cb4217839a06641f58217036d09ee291830484eb0b3c22d41bf90160c841b080e7003606fa0efc27704ea087c1e4827b00ad057e1678420811f023c0af4189825a089c444861703bd0536202802505ba2a94218814d08d20e5a0b5c16b03110dce081874a86db114c2fa432393d60a843bd431f8f5615b43fe4107863e0c8c1ad40b5820e02d2024c04901690af615e80b4802b005405a40a7814e02d204fc09f0169082610480b48287050c05a407980f202d20dec1bd016901b603680b4814b029405a4003800602d2082c1050169064e0c980b4835706ac05a435d902602d21aac3ef016909b613680b4869f1ba405a4335933602d2193c52101690c7636f80b480bf017c05a41a78d5a02d202ac1a700a906760ce80b485eb069c25c4199833202d2108c211016906ee0dd80b4836f06dc05a41bf837e02d2135c1a704d50a7e25880b484cf099c05a413d827a02d2109c2130169085610a80b4842f085c05a410390c201360268501053d01365368a670a0a20ec11783d7053a01343948447023a040c11c86af0ff2192416e837f06ed040e53d85cd14d90196557899e80c7090c031810300c901be270835106e21a2c03782f5099d065e0cb80b4833f09940cf83ea85ff04ac0c84107848622a44c4826f011a1b7c0838751064d0bbe0c08183008a10b20e8c1cf03a222a2071c0e501c5070e1b68687092d028629589cc80b703bc050805b03850876177872c8163087c05840498286012201ac21d02621a1430385df0069081639582050aaa1cba102c2050e550bee1e280b485df08d40d1872f00961c4a16dc53101d902fe1aa80bf0785059e1dd80ff02cd0b3e25380b482cf21fc1fb84f50cc219240b3427f84fe225c0ea88a9038e00ea164c447058f112441e41c589d2071427042bd88a60cd20a8c4c3068a0d2c1a083d707b60e14205841d08360542155c2c705dd0a8e2f8888e853f2194025829e852b0a3439640f9843e03e2146c21f07cd09a624589e484c70b8421d413b827602d206bc48b01ad09564f18890849f141400b804b0f6508fe1b2811d053a15dc117856114f621ac55588310ffa1cb411cc38f08c225fc02282c905f608641474237880a26c44d4422d83e20c7209fc13f0169043e241810e84570a541b9805d00fe05ae472816a845308941408930841710340a68a12840311dc24583ff016901ee046807a83a728f41fa41cd84c602d20dcc3bb1435014602885a7069d058e3e381630c2506b61dd80ff11ad066e13480b4832b0f4c3c9417d83a20732058c19b0b6a024a03dc0b100f602ca0b2c165030105e604a878482b705940ad417387da13820b7c4f905b5058e44d889710ee055c13a887882bf09dc1164141948e28b209bc5fb0c3a06b423687c704ee093208dc4e309c201cc1004119913e14644c785dd14820cba08bc2270f420d744ce410f8a46136c4d2410982a6262205ac75b0e1a1d9c05a801681af261c44740b581ae1d940848767016a012c3aa822f0a460e4c3988447022e19bc52687610a0a0d84166810e822f130c46289eb0a0a1d72084c7670ed2074c53f40d781ae1d9a05ac767021202d422e84570eca1d8408b8a7f0a3a1d6c24184051535045e0848767016a118422e804b0eaa08bc28285e4816b1d9c05a855503a61daa05ac767016a04243b4811702321d542b0876b0a461d6c1c98505057e15dc3ae810f0eca0f5c0228483098627c419d82fa82330ce43b341178ec204243b380b5002e012c3aa8505021e0b643ad410f8aee15842f2876a8213111c3b340b58ece081c11780b481af15742bb80b58ed6012c3aa40ab84b60bfa053c13f07c2027e1348ab2812b0254395409b8f7a012c2b140958e9a00143de804b0a1a21a2045c0bd01760dc201dc24f09ee095200ec513003900b601f81090169007628680050f66012c420401580762a42008c10b08650016283801d0f2e20bc00887fb0722001400a87ff10a610d411f84030116042c0b180f310c20c84335850d026e21a416787670a5e2ab446389a8803b005400887fb000a00b400e8a01105d00b61468005002a1ffc42980110ff6048421a811b02320964079850d04ca2184434878f10cd005600887fb008a08fc507882e802308fc008809f015600b403380ac80230b9c0028435047e08a40b68095011a025c04d8061002a0df405380110fc220f416e87ff10a61014417825b01ae19ac08788e5085a159443483d70476206c32785c90862132c0a040d78022025404b80050ffe214c41e809b00c20b9c0908435047e04f43b380d710d21594430842d090e2a4c0a4822a81af0044002813d0ece005421a8095011a0df441e80970ffe214c417825b05ba2aac11d88610c960c6408b857110cd004600a8577086a158412483930022234400ac507002a035c033820b0216001421a883d05ce14344348aab105e218422980e6802b025404b82e7000a0054283866b02722a6441740d7847e02da04ac0ab00ce08fc056802d800a08fc0bc803f005a08e2008c2a310650016008800502c6))) (q (q (ReplayFast.packedGroup 6 0xbe026816d02f2093c11f82490206085415b812102560eec29f802f0d5e1aec35c825f112e1874469804508be06140a480ff035a22344c481df0f361654039851b0cae06e41b38380805f01340b68179049e08fc29f86bb0d7218742cf88d313fa03fc0d6888d03be1e6c554834700d6196c1bf81b901aa0e9c1f2401d84ee026c00f82f7003a008e00b872a803b120c1dd853f0d6a19cc1a686bb0d5e225c0d681e1056e04840b6801d0046005c04a4023805e008c09b401d89060eec29f86bb0c3a223435c88d30bf61abc44b81ad03fe07b407f8345028a06e400e80e500460932017c16d02f20b8c3b9401f803e00bc0a8874c81bf00ec07688730702023c1b3823106960fe2059c3a301a9007e17b802f013609dc028813101fe07ec1da858d0c2a185c30c861b003e17cc18c896f064218cc46987a1114e269c08b8a2f090a0ad411186b3079607e43ac82ed1442073c1ea832c80a305440c78860805f00bc00b874c805f0bdc15c805104ee026c06f872d10ce05a41c9824110c607ec098872d0e0603fc16a858d0c26185430b8619005e19242f9831912de0c8431980b3114e1e8408b89a7145e121404684ad04460bb417581f91432073c0d440df8f0e285c444861710ce05a41da886280a30bdc13b80a3049e08fc04d827b077604c415b847f091e014435786bb0c3a17ec4f0888d05aa229c2ee81e909ee13f4196832f01be03941d4405182620adc247847f01fe0eec53083bf0bf222242ce861713c2223416a81e906e2037c02880d4813706c404d427b86d209da04dc201013609ec395409b853605b413b8009012a219c04d878485370a6c13d874c86c309ec2b1429b853609ec1008866853709dc13d80a30ac509de3928277015a214a13bc277002e214a0f9c6170d6a0b5444681f300ad09de02587b682ef07ec07a8119111218542ee87c704ed04d609a8176832f0a6c0cb4019803206ea0cbc19704b1056e0ad8066867b0a040454321911219cc4ce40c3801e030c4cc42f9871620f217bc28f0f790a96098889514590a3e38982a50641010e17c82f700860a3a064c4c30d5e1adc44d88c50c6621dc4d480c90fa90c8e2258418864300240b48321002d01be0e2806e8597152416543218a92201a143c549050d0c5e2a4842e841b152426941b1841a06c214dc29b03610a4e14981b0860715940d842ff8ab606c2179c56103610b4e22681b0857f142c0d842bd8a1a06c20d4c1a90719059e1bf8166842f04cc17f40a584220292053c211014d057609d821680f30ad40ae4029805201e2103c1690931067e16782bc80bb01740cf4009840e0022026c16900990ae60b987b0854f127423a427b840e06c212fc7fb02d21fe2127c6ff02d21bea124c72b02d21ca211fc7e102d21f7211dc04b036215543954209878e082211ac23d04861e14326874c81070c0c04140238042008c4c486d2803306dc00c8052840308d40d841e3876a046430a418f8aae06c2028c98f146217ac028417d82560f2a0b9c339105d05462aa81b0827b067423a40ad8ac20022054c25b050a0d7a01ec66b007a02a203bc077015903060d080c08237148c0968268821f22ec22d4107881a0bca04dc7bd0136218429a840f0f52087c37f87e1020e1aec07a831711121e7a083c6ff0fc204da04dc16909b209e404d408b84a2094c0c7808a820b04f408240ef80961ef206cc74d00ff05a41b94071870625ca01ac0e301b22882004c00901de15b401a800901de08bc0b481b110c6111c5558070806b046c1c9800902d200d4077856d0ffa2154166845510ea0afc08382f705f201fc11740ef8362012c15287be806b00d4223407b81de097a01ac1b10096002403d8035021e00242b685070f0d00d6202821f02a2130c4fa8021006905460258a7a823700240d8804b14e501ee00481b1009601ec087c36b0f7d01ee2b680090e9e111c004823f00e3141441f4009836205a4004839b07260e2412487f1105a119446840098362012c004807b021e1ec40d8804b0a4601c43db8483013a1abc35a86b71136231433986330146012c36d8447098610144d487d5155a05f4064c0e5023501c60d8804b0db61e9c29181510e6e141c223845705b21dbc261824f0f560b740b9893913d21abc1a4833f1136231403880c882e711dc245813f084505460d8804b0db61e9c29181190bfe19f43608447009626a412781510a0e1dba0a8c10906de23f2087c009045d01ee02581e2801306c4004804b14d2111c2e686af118a09ec3b6400980f600240b481b10a0e1e0c0b4837302620a32004c07b03620024223407b8a0a14d40b48807021e091c0d8815102e62144223836105a60b343fc837f05ba080403d823a80ff01fc1474239867a0dc2100c49b0c9505ce0d885cd03621abc462827b088d0546291804b14ea1d0c2238151089e26a20a8c44709861bac3e7852302e60eec29b86af0d6e226c319815109c105ce37587cf091211ec31685cd09861abc35b889b0c660544273410f82d206c429180050206111c26180090776043c24585cd0d5e231413d8505064620dc3cb81cd0401043e2918537088e05a408186af0d6e2314319827b146e14142238169023a08e43f940098986148c24184050012104c3378673118a1ad434b854d02e614da004c2a7080a120c2618523056a) (ReplayFast.packedGroup 6 0x9dc00b80a10012148c1dd85cd0d5e1aec35c88c50bf6234c50b80bb088e1cac3a680610f2e2a1c1634061802e028401282110012073403c87fb00c202f641e80b386fe0c1a030c017014201e403040ab853a02ca051c2530c162a1a04ec6ff015a1b2a04dc785015a1c3a018c277001207f420f803109761a7a004c00907d220ba004c0170142026c056800900e60274040407d891e01f204ec0a304ed026e04d8248810308bc040409b84ee0024051821c80e7068c4334009802e0024039804b0e6d025e04b80aa80e7002403980e480130274072809b0011028602582f6813b039404e8009801203bc00b409d81be13640728009002e09dc0d187a90fc21bfc0bc87fb10ce087c291809d0d5e1ad40ea88c50ce6039c3cb8281045226d40e580a1017a085c03e82bb0829039e012810b039a0c74189802681cb005c02582f7045e1caa06fc07f002e03bc13c8372816b1c7c0b982f7015a20ba059c31f0ff5026e08582430505009613b8369002e009402582f7015a1cb40128057802e012c2b682f6804b009402b8277014602cc012c01700960bdc43381a304ee015c24380250ff60d1404d81f1120d026e43380170136012c0d182f6813700943fd8057068a005c3a6882f0dfe012c17b8277090e04cc49180bb0e56026c20c84150586023c05a83b3057502d600b82770266015c243824b0642199204dc0170e9a1fec37f87e10cde19dc33988c511a61a5c047837f03dd023e00b804b05ee018441e404f9236239c1254025802e015c13b804f004a148c04d4025809e005c02582f7015a08740278447002e09dc02b840509860b9c2438133155a248c0a7866f06960d040f3889b118a00944ba8333032a023c16f88bf13d502ce0598178809f02d402b81f104ee005c0a782e70dfe013c21a8784809f09dc02b81f1025e121c326821f06420a942fb85e70b36013c0918400816b20bc3a68179016a005c02582f7017601e439540b580ae087c43d82768167005c07c8276815f076c106409b82662a54223408f8c4e18ac1a883370a560f6c4d4407d877a0b0c0da853c80af005c025805700fa0c3a02bc01700960c3c4308057011e09e202bc01700960c3c02b807d815a092202bc0b3002e012c187802f8ae2218200fc2b305e608443a64017805e005c0578017016a02b413b8057090604c404d83bb0a7e1ad4339841509e6049c3848a4d069a0cac34a86ff0b2a189400f82e7058a0d044f481c500f9007e37f827700ae120c098809b077614fc35a8673082a13cc526834d0a6a1fec00f834503d601f44f440b5802e02b40118016805f005c01780af85e61caa017c017017600bc03980af002e02d43cb8293039a0c7406ac19700cd02d600b80af0136015c1dd82770a52088417980b501aa0b4a03ec483134e01f420a40d580ae026c13b84830a7e1adc31987fb068a138437f86b50ce6101451984bf0d4204ac0b7806a816b20bc0bc82110776120c29f86b50ce61abc44b804511e2100c15780d5000a084451981210302052401580b481ab10fc0ad40bb80de1c2c122872a80af015c00b80b790ce02b439640b390ce05a44314061870e039c2788063016e01840b28066815f005c179805710ce026c047c3bb04ee1244334407d88121a3a03cc045087e23c420180eb00c2056a039c0ad0e9901be12182470e99015e17f8016809b13c4073818a80770e1c10c402f86060dca011c30310c100860468028802f005c17b401f8ff6219c1a28a50803b07740b540178046007400f816d013609dc01780210076005c0bc403b83ea121c44981ad088e219a010c16d009a08fc1278867004205e2017c13301fe05b41b58179111e222430b896500a100a60a482328043056410f88890d62185c35a83b7076228c403e401d803e0074010818f0205008600e801f004208140b6836b02f1008617b809b003a09dc01482670f2e089413880ff111a03ec07882b90c26185430c802104760dac44b81d50be618cc3f0888f02561e6c01d8395071620f4047802f00ae07b40e8827f038e1394128834105b500ee07f827101f6008444686150be6223c07884670076055c169403b911a18542f9879b0c3218cc30981d5042e00ec05e80bb07ba015e49d824c80530bdc00e823b05ee026c07f801d003e09dc10f82d302c60ae41b587e10dfe04dc31b866d0cf21a7c02b8547075e0e54233806d05ce00a43cb817f04e2184c07d80f1112e07540aa85950322195c06f402986d6151c014839480db1fec0a2806b857e20f2014c19d07220114014826f04b100a60ce80ff111a03ec30a808d0be602bc447812104da00a4074806c80af0dac04d80ff08ee064c2a0839f0dfe1f8404d827707161e544a6883d06fa23c416088730ff627741a28a2107b201ba017c479090a10441ee83970a6616b200ec01d002e219a00ec2f7003e026c13b801d0776015c017848f08fe01340b68179049e08fc03c86bb0d7218742fd859f11a6223c09580ff05aa22341e581df00e601aa03cc48f08fe093c11f8a610a760f7c03c892c80af0eec017848f08fe01340b68179049e08fc02b86bb0d7218742fd859f11a6223c09580ff05aa22341e581df068e01ae03580b280af123c23f8179049e08fc530805702fa043202bca6106a6197430a866313fa0e64446805715520d1c1bf83e50371)) (q (ReplayFast.packedGroup 6 0xf0402c883d07ae002c3a681f1006a286427484c108ee12342a382650f2e101c0a583ca806b07c4096837f0d261a7c34e8897118a177c4698035026a05c2005c07f009a012c170830b0006001c10f802100be0584022800b015e047a02fc83d06160c0433580c3050e0eb405c80c70f2e14bc14080a280b3000c1e0838b0041012e0448020807b01fc0268265004201e42a3806707820d6402c806104320302007c43505a603bc00180e5014a15c417f80bb03460ebc3c288610ff6003c3cb852f0502013c164400f800602ec1e383c101ca066c06d802101f219ac22486a7064e003c02f802705520ab40ce81bb00f601da001c00305a500de29482210776264408c82550d5e198c09281d506520ff42c580cb01ee095c12981c90659000e21a87e100050086223872a803b0074081401586720a3a001c0a110ce1cac001878500ca042c12d8861043e0054245811b020a24e43a681210d5e01fc044807d112e012c01e82f502f611c42248262802b096c10f80150242293c18d401584b61bfc05480dd004200dc030835f075e0a4400a879680cb000c16540218096019403040038e561e140018278801b181c01040038a46000c090828c800703b400186bb0bf6193411a874d043601d40268083001a012c0c1818b041e058401f80590186004a082c52304d1000e08780028107020c00140fb854e000a07cc15d000503ce1b6800281db09d400140eb82be000a038c07100050126024800281d304fc00140e7840e000a072c29f0005037606e80028013002415540df833e000a06dc1430005033e1a78002819b00240e140c98276000a05ec35d000502ee17d8002816f25cc00140a7814e000a055c7ff0005027e04f8002814b0bc4001409d8012160a04dc1bd0005023e1d0800281130b64001407f8886000a03ec325000501e622c800280eb0fec00140678842000a032c1ab0005011e023800280c30c34001405d9562000a02dc4af0005015e00482fc809b251c001404b884a000a022c139000501062288002807b0b44001403b8846000a01bc427000500c62148002804b0b3c001401d88a6000a00dc2cd0005006622a8002802f0ebc4864015887204f2006c00307f617d2004c40f0007000c00b80a10fc202b438a4003816a005c05080030ada005c0508003015a006413b800d002a04c400b80a104ee09243c780b680070064006801b10ce1cac00b8025014200bc26180090dfe09dc00a813100061e5c29782210a2620f41eb89eb046e1b0436283190b9228744d3820b090a0e5a00dc01904ee005c00680150262002429183bb0b9a105c35786b50d72192444d867311a62874247801b0ff6144c41e83d7029a0ba200dc00d0032005c00a872b001209dc09883bb0a46105c1608a00803310d400640158a0e0252006c0b5002e028404d800d002e028400a80ad003215b400b800904ee04c414a4019802e02842b6827700fe005c00484050142012c01280b7013a148c2e684830191005613b800d002e0284004801502620a34433802f0986044a00ac00d002e028400480250e9a084400a802f000e02ec39580190ff610b4555883d070e013200cc72b002e028405d800d004a00540cd802f0986001c3a6821104ee23c400d879705020a8403286c90d820524304831905de08a4090818d127a08640d384770031006e4788025002e02840cd8209003608640138335007a1e54193401b804a005c050819b041208441c583950a82067401d8018802b1d3437f821f04ee003400b80a10012219c29185cd0d5e1ae40ea88c511a602ec39580150ff6006c3cb80db04520a841bc84c9042e01f42e1401b8ff6002443383bb002e148c05080250422073416580bd070e005c0508025039a005c05080250422013454c84eb037d005643382770012005c2e6872b014202ec35788c503aa1ae410f83bb0a46003420286a10e9a1bfc025802505ce00543cb828101b61fac15087d504a6070426485a906ae168c2f783ab06a6032c067803704060d0c03a4015808a005c0508025042200240e682cb08be03cc00a801d11ca00ac335825d011223ca006c0170142026c00b80a100c2015c00d8017001209dc00683050f2e17c42978281118a246c163400d8e56006c13b806110ce04c40b68449107a00343fd82a300120dfc012801701420184433802f068a0f5c13b86ff02622314018824b0cc6199c02083190c660e542a089a7027a12f42a9819509c2139c144848504e501063318319004a09dc1aa8477028100c6462889700120d14012801704ee04c41d783b907660d5423b803106c60b0451683230cee11cc4698034801b009400b80a1033623c403c808f001a01740cc805b00ce01041f5408f80f223c400b80a1004a00f41af81470d4e0e5402f826c80f323c401280170142066c10482b105520cd41af8795072a1504193819d04da1c5c0dd401b802e0184050801b030e02da00dc01700361e5c140852f00c2087c05080090e9a219c01780bb0e56112441e83d7150e1b24363860911a6094c03c80ab009e0dfc0668a2080f3005c03c80a08037005c03080a10036015e05680570e59006e00b80a1004a073403080090e9a219c1088571041202ec3958079011e075c1b2801b129a064c0d2819d00f6222c00c401b802e028401281cd00360b5c08280a480c3) (ReplayFast.packedGroup 6 0x16a000c00080a1000e0802001c0030002028415e40038002000c00280090f7a219c00587e10dfe001c12d8785001a07d4245816306be0ebc07a88d7111202fa006c001000a000c10f80090f7a219c00587e10dfe0284003825b016e03d40bb87fb111219fc00682bf044e044441e400d8002087c00487bd10ce1f8437f80f51112003a005c001000e02841b04007800a000c00080090f7a03fc006800703ea1f8405080890ff60b541a286170c32186c318863311a6139c1e6806d097e12341d783b3065e1694008837f00150046002800905f1001e00080050006003400480070fc21ef4050808901fe1fec00883b503f6186430d863311a61d641e6806d097e0c541d980cc80230004004800710ce1ef43f086ff0e9a05e400980110f2d004e07480e5001202f41338395078e017404d826d0426014a008c003043e03fc138817f01e218540aa85f3001f0274113400d80020024003886701420142004c0010029001e00087e10dfe1ef400381e3000200143de87e10dfe001c0bc80890ff600341bf800305ba058c25581af00121abc35d889b0c3a17ec080888f0662041c2c34009868a290452e839d065e0e642d286170c620022005c003068a0082003c001000e003c05087bd10c2004400587fb06fe0032007c001000e02843de800f0023062410f8024801f000400187bd10c21f8437f800b0ff603fc006816705ba0f441ec800f0d76187401981e905a9003e1dd80ff086e14ec292805706222814068400d800202840354007800a000400380a101121fec1bf806a800f0dcc003800d01fe1bfc3f080d902f2007410f81f31112180411381210252034c079859500320e7c04281ad022a038c0f2400d86e6037c06c400780021ef2002c00506721caa002c713000300041798001015a00041178003001e00040b48505099a1ca2000c001000e06c2000c0070e56000404a8029000a068c0118866800b000c007800509b2024411e882f012e003c054801101ba012401c80130cd50006003800f0ff61cac08587850052003403980030986148c00d8349067e20bc00186ff0a462a3c35788c50faa0dd414484c30a9a1ad410f87e104b6000413e8285034a119c2cc83a509fe10342c3400d8006130c3c2800f0ff61f8437f81a310ce148c00681530232145c33e86c1051223f42a682dd0162007a006c21f105e000c3a6806f0346219c29184c304b600343cb82a10d82227c00b835e801b000c07482110216073418e826f004e1f5401f802d0d9200340c04029800e0202011c22d0005007e4c78a410a320f8a000c0030986148c245801b12720cec3578001118a26aa003c00705fe1cac0118007003e009615e8784803f219c1dd800f0ff60d143f086ff053a009400f82610916035c35786b912f604a444b88d303ce07dc2c3833101ee038c1fc40258006219c1a287e10dfe054c08c85ff0bb21a5408488f902ea0b94070828b006e0dfc012401f80060eec00787fb0fc21bfc00f879713220954357889b013a041c16e806a803f01bc14981cd01aa007a012c00302a61f8437f80b11321008e00380228033039c0308030800f000c00c8007001e144c3fd883d155600ba00cc0070006003c28986ff0fc2219c3fd883d0a462adc16e83d70fc6132c26483bb1422074c25580fd01ee08e2009c0c90075001e4178003004a1cac003801309b21e143a689df03661e5c0cd80bb072a06740d0831701f5004e0178024800f000c00782430032130c37f87e10ff620bc3c28aab068a00a410f883d00261e5c140852f000e076436486c5091a11f43048633067a07dc273401384ca0e1c1c5806304320e540d080128053000c072819b04120844074809f00ba06dc029802b014d0096001800f004a1bfc3f088670ff61e143a685cd02a61abc0588649113601a2012c82f004a1364165402580061cac121800f0206007410d802910ce1e142e686af118a00d41358797004a03a406782a104560c2201ac785001e1fec43387e10dfe040c10d801d048607342e686b911a61abc44b821f051a048409481830b1e161c0a485b91152024c1ba837f07ae207a014c0030e56007412181030436023c00780c510ce1fec3c285230b9a0eec10f86af0d72225c0ea88c511a602cc41e8387006a1e5c140822906f2094c0c683cf01720dec04c808d015619ac014811e806b000c1218103003a086c01a808f001e0e2c041805504560a64043802711ed00d6001802501d206dc015818280430b74004401b891627a200cc5710205003e00c822f001d006600780ad001e1c7c001801900e2047200cc047071e006c00c816900860a5c1ad400f801e1caa005c01b0015003e044882e80170104075400794e2000e223882f0042000c0568014800710d400180070402000c00381a301dd001e169804b0ff6000c0038861068a003c3c287e10dfe03bc005805b007a1d340f88449107a00d450c84e909821234022879704ca151c1d7824b123a19b2022c3d70a5e0a04203804f02960ecc1e5403d800603bc02d804b000e218410f87fb0fc21bfc007807f00ce01842248467107a00f41eb837f0f2e14bc1408a87009e1b2436383b90c12234c40f808a8017000c025800710c203bc3fd83450f0a1f8437f800f073e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h26 h28 h30 h52 h58 h59 h60 h64 h123 h128
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),(R Z4114 u42 42),(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9)⟩,Z1203,(R u128 Z2481 128),Z3575⟩,⟨(R u71 Z368 71),Z1566,Z2762,Z3789⟩,⟨Z778,(R u101 Z1891 101),(R u123 (R u121 Z3026 121) 123),(R Z3934 u60 60)⟩,⟨Z1017,(R (R (R Z2247 u12 12) u42 42) u60 60),(R u128 Z3314 128),Z4045⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4130,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 (R u26 Z1242 26) 57),(R (R Z2588 u113 113) u122 122),Z3632⟩,⟨Z545,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2788,Z3833⟩,⟨Z864,(R u101 Z1938 101),(R u128 Z3097 128),(R Z3952 u12 12)⟩,⟨Z1064,(R u37 Z2278 37),Z3351,(R Z4062 u60 60)⟩⟩,⟨⟨⟨Z185,Z4146,Z185,Z185⟩,Z1430,Z2675,Z3668⟩,⟨Z637,Z1712,Z2808,Z3882⟩,⟨Z906,Z2025,(R u128 Z3198 128),(R Z3990 u42 42)⟩,⟨(R u7 Z1135 7),Z2361,Z3452,Z4078⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4162 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1499 u89 89) u125 125),Z2693,Z3758⟩,⟨(R u7 Z722 7),Z1813,(R (R Z2880 u52 52) u64 64),Z3916⟩,⟨Z947,(R (R (R Z2167 u74 74) u105 105) u122 122),(R u128 Z3297 128),Z4011⟩,⟨Z1182,Z2401,Z3521,(R Z4097 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4118,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1210,(R u57 Z2497 57),Z3589⟩,⟨(R u65 Z424 65),Z1572,Z2767,Z3816⟩,⟨Z802,(R u101 Z1898 101),(R u123 (R u121 Z3036 121) 123),Z3938⟩,⟨Z1021,Z2259,Z3320,Z4049⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4134 u42 42),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1341,(R Z2593 u122 122),Z3645⟩,⟨Z589,(R u128 Z1639 128),Z2793,Z3861⟩,⟨(R u26 Z869 26),Z1958,(R u57 Z3112 57),(R Z3956 u12 12)⟩,⟨(R Z1097 u30 30),Z2299,Z3382,Z4066⟩⟩,⟨⟨⟨Z190,(R Z4150 u60 60),Z190,Z190⟩,Z1440,Z2681,Z3716⟩,⟨(R (R Z647 u69 69) u78 78),Z1749,Z2817,Z3886⟩,⟨Z917,Z2030,Z3211,Z3994⟩,⟨(R u7 Z1143 7),(R Z2378 u78 78),Z3467,Z4084⟩⟩,⟨⟨⟨Z334,(R Z4166 u60 60),Z334,Z334⟩,Z1541,(R u37 Z2703 37),Z3762⟩,⟨(R u71 Z733 71),Z1819,(R (R Z2885 u52 52) u64 64),(R Z3922 u42 42)⟩,⟨Z966,Z2179,(R u128 Z3301 128),Z4015⟩,⟨Z1187,Z2433,Z3531,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4122,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1219,Z2548,Z3613⟩,⟨(R (R Z514 u9 9) u12 12),Z1582,Z2771,Z3825⟩,⟨(R u1 Z814 1),(R u37 Z1908 37),(R u123 (R u121 Z3040 121) 123),(R Z3944 u12 12)⟩,⟨(R Z1046 u5 5),Z2264,Z3324,Z4054⟩⟩,⟨⟨⟨Z160,(R Z4138 u42 42),Z160,Z160⟩,(R (R Z1366 u28 28) u59 59),(R (R Z2615 u52 52) u59 59),Z3654⟩,⟨(R Z595 u74 74),(R u128 Z1650 128),Z2797,Z3874⟩,⟨(R u26 Z879 26),(R u37 (R u7 Z1974 7) 37),(R u57 Z3123 57),Z3980⟩,⟨Z1111,Z2332,Z3390,(R Z4070 u42 42)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4154,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R Z1469 u30 30),Z2685,Z3722⟩,⟨(R u14 (R u10 Z659 10) 14),Z1755,Z2833,Z3900⟩,⟨Z924,Z2059,(R (R Z3234 u59 59) u64 64),Z3998⟩,⟨(R u7 Z1149 7),Z2383,Z3501,Z4088⟩⟩,⟨⟨(R u7 Z342 7),Z1554,(R u101 Z2729 101),Z3776⟩,⟨(R u71 Z748 71),(R Z1841 u52 52),Z2908,Z3926⟩,⟨(R (R Z992 u28 28) u52 52),(R Z2191 u59 59),(R u128 Z3305 128),Z4036⟩,⟨Z1195,Z2440,Z3563,(R Z4105 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z4126 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1225,(R (R Z2567 u52 52) u58 58),Z3617⟩,⟨Z523,Z1590,Z2780,Z3829⟩,⟨(R u65 Z840 65),(R u101 Z1932 101),(R u128 (R u123 Z3085 123) 128),(R Z3948 u12 12)⟩,⟨Z1054,Z2268,Z3333,Z4058⟩⟩,⟨⟨⟨Z178,Z4142,Z178,Z178⟩,(R Z1388 u89 89),(R Z2620 u59 59),Z3661⟩,⟨Z599,(R u37 (R u1 Z1677 1) 37),Z2803,Z3878⟩,⟨Z894,(R u101 (R u71 Z2000 71) 101),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3985⟩,⟨Z1125,(R u14 Z2344 14),Z3427,Z4074⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4158,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1495 u89 89) u125 125),Z2689,Z3733⟩,⟨(R u7 Z710 7),Z1763,Z2859,Z3908⟩,⟨Z938,Z2154,(R u128 Z3293 128),Z4007⟩,⟨(R u71 Z1169 71),Z2389,Z3509,Z4092⟩⟩,⟨⟨(R u71 Z362 71),Z1560,Z2754,Z3783⟩,⟨Z768,Z1868,(R u57 Z2926 57),Z3930⟩,⟨Z999,(R Z2196 u59 59),(R u128 Z3309 128),(R Z4041 u42 42)⟩,⟨Z1199,(R Z2459 u64 64),Z3569,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4115 u42 42),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1204,Z2483,Z3577⟩,⟨(R u71 Z369 71),Z1568,Z2764,Z3791⟩,⟨Z790,(R u101 Z1892 101),(R u123 (R u121 Z3027 121) 123),Z3935⟩,⟨Z1018,Z2251,Z3317,Z4046⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4131,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 (R u26 Z1244 26) 57),(R (R Z2589 u113 113) u122 122),Z3635⟩,⟨Z577,(R (R Z1630 u30 30) u64 64),Z2790,Z3835⟩,⟨Z865,(R u101 Z1939 101),(R u57 Z3106 57),(R Z3953 u12 12)⟩,⟨Z1067,(R u37 Z2285 37),Z3352,Z4063⟩⟩,⟨⟨⟨Z186,Z4147,Z186,Z186⟩,Z1437,Z2676,Z3670⟩,⟨Z638,Z1724,Z2811,Z3883⟩,⟨Z909,Z2026,(R u128 Z3200 128),Z3991⟩,⟨(R u7 Z1137 7),Z2366,Z3455,Z4079⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4163,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1528,Z2694,Z3759⟩,⟨(R u7 Z723 7),Z1814,(R (R Z2881 u52 52) u64 64),Z3918⟩,⟨Z948,(R (R (R Z2168 u74 74) u105 105) u122 122),(R u128 Z3298 128),Z4012⟩,⟨Z1183,Z2404,Z3524,(R Z4098 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4119,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1213,(R u57 Z2499 57),Z3591⟩,⟨(R (R (R Z436 u74 74) u89 89) u105 105),Z1577,Z2768,Z3820⟩,⟨Z803,(R u101 Z1901 101),(R u123 (R u121 Z3037 121) 123),(R Z3940 u12 12)⟩,⟨Z1022,Z2261,Z3321,Z4050⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4135 u42 42),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1363 u28 28) u59 59),Z2594,Z3651⟩,⟨Z590,(R u128 Z1641 128),Z2794,Z3866⟩,⟨(R u26 Z873 26),(R u37 (R u7 Z1962 7) 37),(R u57 Z3116 57),(R (R Z3957 u12 12) u60 60)⟩,⟨(R Z1098 u30 30),(R u101 Z2311 101),Z3384,Z4067⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4151,(R u14 Z261 14),(R u14 Z261 14)⟩,(R Z1442 u90 90),Z2682,Z3718⟩,⟨(R u14 (R u10 Z653 10) 14),Z1750,Z2824,(R Z3895 u12 12)⟩,⟨Z919,Z2031,Z3226,Z3995⟩,⟨(R u7 Z1145 7),(R Z2379 u78 78),Z3488,(R Z4085 u42 42)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4167,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1551 u78 78) u90 90),(R u37 Z2708 37),Z3763⟩,⟨(R u71 Z736 71),Z1822,(R u128 Z2896 128),Z3923⟩,⟨Z969,Z2183,(R u128 Z3302 128),Z4016⟩,⟨Z1189,Z2435,Z3534,Z4102⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4123,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1220,(R (R Z2562 u52 52) u58 58),Z3614⟩,⟨(R (R Z515 u9 9) u12 12),Z1583,Z2773,Z3826⟩,⟨(R u1 Z817 1),(R u37 Z1911 37),(R u123 (R u121 Z3041 121) 123),(R Z3945 u12 12)⟩,⟨(R Z1049 u5 5),Z2265,Z3325,Z4055⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u12 12),(R Z4139 u42 42),(R (R Z162 u2 2) u12 12),(R (R Z162 u2 2) u12 12)⟩,(R Z1367 u59 59),(R (R Z2616 u52 52) u59 59),Z3656⟩,⟨(R Z596 u74 74),Z1653,Z2798,Z3875⟩,⟨(R u26 Z882 26),(R u101 (R u71 Z1988 71) 101),(R u57 Z3124 57),Z3982⟩,⟨Z1117,(R u14 Z2333 14),Z3397,Z4071⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),(R Z4155 u60 60),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R Z1470 u30 30),Z2686,Z3724⟩,⟨(R u14 (R u10 Z665 10) 14),Z1758,Z2856,Z3905⟩,⟨Z926,Z2061,(R (R Z3236 u59 59) u64 64),Z4000⟩,⟨(R u71 Z1161 71),Z2385,Z3505,Z4089⟩⟩,⟨⟨(R u7 Z344 7),Z1557,(R u101 Z2736 101),Z3778⟩,⟨Z758,(R Z1842 u52 52),(R u57 Z2923 57),Z3927⟩,⟨(R (R Z994 u28 28) u52 52),(R Z2193 u59 59),(R u128 Z3306 128),Z4038⟩,⟨Z1196,Z2444,Z3564,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z4127 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1226,Z2579,Z3618⟩,⟨Z525,Z1594,Z2783,Z3830⟩,⟨(R u65 Z843 65),(R u101 Z1933 101),(R u123 Z3087 123),(R Z3949 u12 12)⟩,⟨Z1056,Z2269,Z3335,Z4059⟩⟩,⟨⟨⟨Z181,Z4143,Z181,Z181⟩,Z1425,(R u123 Z2625 123),Z3663⟩,⟨(R u14 Z602 14),(R u37 (R u1 Z1678 1) 37),Z2804,Z3879⟩,⟨Z897,Z2011,(R (R (R Z3181 u30 30) u58 58) u64 64),Z3986⟩,⟨Z1126,(R u14 Z2345 14),Z3443,Z4075⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4159 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1496 u89 89) u125 125),Z2690,Z3753⟩,⟨(R u7 Z713 7),Z1765,Z2863,Z3909⟩,⟨Z940,(R (R Z2164 u105 105) u122 122),(R u128 Z3294 128),(R Z4008 u42 42)⟩,⟨(R u71 Z1171 71),Z2392,Z3510,Z4093⟩⟩,⟨⟨(R u71 Z365 71),Z1562,Z2755,Z3784⟩,⟨(R u14 Z772 14),Z1869,(R u57 Z2927 57),Z3931⟩,⟨Z1004,(R Z2218 u105 105),(R u128 Z3310 128),Z4042⟩,⟨Z1200,(R Z2460 u64 64),Z3570,(R Z4111 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4116,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1205,(R u57 Z2490 57),Z3578⟩,⟨(R u71 Z370 71),Z1569,Z2765,Z3792⟩,⟨Z791,(R u101 Z1895 101),(R u123 (R u121 Z3028 121) 123),Z3936⟩,⟨Z1019,Z2252,Z3318,(R Z4047 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4132 u42 42),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1248 57),(R (R Z2591 u113 113) u122 122),Z3641⟩,⟨Z579,(R (R Z1631 u28 28) u64 64),Z2791,Z3837⟩,⟨(R u26 Z866 26),(R u101 Z1940 101),(R u57 Z3110 57),(R Z3954 u12 12)⟩,⟨(R Z1072 u69 69),(R u37 Z2287 37),Z3353,Z4064⟩⟩,⟨⟨⟨Z187,Z4148,Z187,Z187⟩,Z1438,Z2677,Z3699⟩,⟨Z641,(R (R Z1734 u2 2) u42 42),Z2813,Z3884⟩,⟨(R Z911 u90 90),Z2028,Z3204,Z3992⟩,⟨(R u7 Z1139 7),Z2367,Z3456,Z4080⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4164,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1530,Z2698,Z3760⟩,⟨(R u7 Z725 7),Z1817,(R Z2883 u64 64),Z3920⟩,⟨Z950,Z2170,(R u128 Z3299 128),Z4013⟩,⟨Z1184,Z2408,Z3528,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4120,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1215,(R u57 Z2503 57),Z3596⟩,⟨Z493,Z1580,Z2769,Z3823⟩,⟨(R Z808 u78 78),(R u101 (R Z1904 u69 69) 101),(R u123 (R u121 Z3038 121) 123),(R Z3941 u12 12)⟩,⟨Z1023,Z2262,Z3322,Z4051⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4136 u42 42),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1364 u28 28) u59 59),Z2607,Z3652⟩,⟨(R Z593 u74 74),(R u128 Z1642 128),Z2795,Z3868⟩,⟨(R u26 Z875 26),(R u37 (R u7 Z1971 7) 37),(R u57 Z3117 57),(R Z3958 u12 12)⟩,⟨(R Z1102 u30 30),(R (R Z2325 u105 105) u125 125),Z3385,Z4068⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4152,(R u14 Z262 14),(R u14 Z262 14)⟩,Z1447,Z2683,Z3719⟩,⟨(R u14 Z656 14),Z1752,Z2829,(R Z3896 u12 12)⟩,⟨Z921,Z2054,(R (R Z3232 u59 59) u64 64),(R Z3996 u60 60)⟩,⟨(R u7 Z1146 7),(R Z2381 u78 78),Z3496,(R Z4086 u42 42)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1552 u78 78) u90 90),(R u37 Z2710 37),Z3764⟩,⟨(R u71 Z739 71),Z1833,(R u128 Z2900 128),Z3924⟩,⟨Z970,Z2185,(R u128 Z3303 128),Z4034⟩,⟨Z1191,Z2437,Z3545,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4124,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1221,(R (R Z2563 u52 52) u58 58),Z3615⟩,⟨Z520,Z1584,Z2776,Z3827⟩,⟨(R u1 Z821 1),(R u37 Z1913 37),(R u128 (R u123 Z3083 123) 128),(R Z3946 u12 12)⟩,⟨Z1050,Z2266,Z3327,(R Z4056 u42 42)⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u12 12),Z4140,(R (R Z163 u2 2) u12 12),(R (R Z163 u2 2) u12 12)⟩,Z1384,(R (R Z2618 u52 52) u59 59),Z3658⟩,⟨Z597,(R u37 (R u1 Z1666 1) 37),Z2799,Z3876⟩,⟨(R Z887 u2 2),(R u101 (R u71 Z1997 71) 101),Z3158,Z3983⟩,⟨Z1123,(R u14 Z2339 14),Z3424,Z4072⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4156,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R Z1471 u30 30),Z2687,Z3726⟩,⟨(R (R u14 Z676 14) u30 30),Z1760,Z2857,Z3906⟩,⟨Z932,(R u57 Z2076 57),(R u128 Z3291 128),Z4002⟩,⟨(R u71 Z1163 71),Z2386,Z3506,Z4090⟩⟩,⟨⟨Z360,Z1558,(R (R Z2748 u113 113) u125 125),Z3780⟩,⟨(R u14 Z761 14),(R Z1843 u52 52),(R u57 Z2924 57),Z3928⟩,⟨(R (R Z995 u28 28) u52 52),(R Z2194 u59 59),(R u128 Z3307 128),Z4039⟩,⟨Z1197,(R Z2456 u64 64),Z3566,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4128,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1227,Z2583,Z3619⟩,⟨Z526,Z1606,Z2784,Z3831⟩,⟨(R u65 Z849 65),(R u101 Z1936 101),(R u128 Z3095 128),(R Z3950 u12 12)⟩,⟨Z1058,Z2270,Z3337,Z4060⟩⟩,⟨⟨⟨Z182,(R Z4144 u60 60),Z182,Z182⟩,Z1426,(R Z2643 u113 113),Z3665⟩,⟨(R u14 Z609 14),(R u101 (R u65 Z1692 65) 101),Z2806,Z3880⟩,⟨Z902,Z2022,(R (R Z3183 u30 30) u58 58),Z3988⟩,⟨Z1127,(R u14 Z2349 14),Z3445,(R Z4076 u60 60)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4160,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1497 u125 125),Z2691,Z3754⟩,⟨(R u7 Z714 7),Z1773,Z2869,Z3910⟩,⟨Z944,(R (R Z2165 u74 74) u105 105),(R u128 Z3295 128),Z4009⟩,⟨(R u71 Z1172 71),Z2394,Z3512,Z4095⟩⟩,⟨⟨(R u71 Z366 71),Z1563,Z2757,Z3786⟩,⟨(R u14 Z773 14),(R u37 (R Z1888 u5 5) 37),(R u57 Z2928 57),Z3932⟩,⟨Z1006,Z2223,(R u128 Z3311 128),Z4043⟩,⟨Z1201,(R Z2461 u64 64),Z3572,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4117,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1209,(R u57 Z2493 57),Z3579⟩,⟨Z386,Z1571,Z2766,Z3810⟩,⟨Z801,(R u101 Z1896 101),(R u123 (R u121 Z3029 121) 123),Z3937⟩,⟨Z1020,Z2253,Z3319,Z4048⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4133 u42 42),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z2592 u113 113) u122 122),Z3644⟩,⟨Z581,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2792,Z3854⟩,⟨Z868,(R u101 Z1941 101),(R u57 Z3111 57),(R Z3955 u12 12)⟩,⟨Z1076,(R u37 Z2291 37),Z3380,Z4065⟩⟩,⟨⟨⟨Z188,Z4149,Z188,Z188⟩,Z1439,Z2680,Z3703⟩,⟨Z644,(R (R Z1737 u2 2) u42 42),Z2815,Z3885⟩,⟨(R Z914 u90 90),Z2029,(R (R Z3209 u122 122) u125 125),Z3993⟩,⟨(R u7 Z1141 7),Z2372,Z3458,Z4082⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4165 u60 60),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1535,Z2700,Z3761⟩,⟨Z728,Z1818,(R (R Z2884 u52 52) u64 64),(R Z3921 u42 42)⟩,⟨Z952,Z2177,(R u128 Z3300 128),(R Z4014 u60 60)⟩,⟨Z1186,Z2432,Z3530,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4121,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1217,Z2541,Z3610⟩,⟨Z512,Z1581,Z2770,Z3824⟩,⟨Z811,(R u37 Z1907 37),(R u123 (R u121 Z3039 121) 123),(R Z3943 u12 12)⟩,⟨Z1025,Z2263,Z3323,Z4053⟩⟩,⟨⟨⟨Z141,(R (R Z4137 u42 42) u60 60),Z141,Z141⟩,(R (R Z1365 u28 28) u59 59),Z2613,Z3653⟩,⟨(R Z594 u74 74),(R u128 Z1648 128),Z2796,Z3873⟩,⟨Z877,(R u37 (R u7 Z1973 7) 37),(R u57 Z3118 57),(R Z3959 u12 12)⟩,⟨Z1106,Z2329,Z3386,Z4069⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4153,(R u14 Z267 14),(R u14 Z267 14)⟩,(R Z1468 u30 30),Z2684,Z3721⟩,⟨(R u14 (R u10 Z657 10) 14),Z1753,Z2832,Z3899⟩,⟨Z922,Z2058,(R (R Z3233 u59 59) u64 64),Z3997⟩,⟨(R u7 Z1148 7),Z2382,Z3500,Z4087⟩⟩,⟨⟨(R u7 Z341 7),Z1553,(R u37 Z2716 37),Z3775⟩,⟨(R u71 Z742 71),(R Z1839 u52 52),(R u128 Z2905 128),Z3925⟩,⟨Z971,Z2188,(R u128 Z3304 128),Z4035⟩,⟨Z1193,Z2439,Z3546,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4125,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1222,(R (R Z2565 u52 52) u58 58),Z3616⟩,⟨Z522,Z1585,Z2778,Z3828⟩,⟨(R u1 Z823 1),(R u37 Z1915 37),(R u128 (R u123 Z3084 123) 128),(R Z3947 u12 12)⟩,⟨Z1051,Z2267,Z3328,Z4057⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),Z4141,(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,(R u123 Z1387 123),(R (R Z2619 u52 52) u59 59),Z3660⟩,⟨(R Z598 u74 74),(R u37 (R u1 Z1672 1) 37),Z2800,Z3877⟩,⟨Z891,(R u101 (R u71 Z1999 71) 101),(R (R Z3179 u58 58) u64 64),Z3984⟩,⟨Z1124,Z2343,Z3425,Z4073⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4157,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1472 u30 30),Z2688,Z3732⟩,⟨Z705,Z1761,Z2858,Z3907⟩,⟨Z935,(R (R Z2086 u9 9) u42 42),(R u128 Z3292 128),Z4005⟩,⟨(R u71 Z1167 71),Z2388,Z3508,Z4091⟩⟩,⟨⟨(R u71 Z361 71),Z1559,Z2753,Z3782⟩,⟨(R u14 Z762 14),Z1865,(R u57 Z2925 57),Z3929⟩,⟨(R (R Z996 u28 28) u52 52),(R Z2195 u59 59),(R u128 Z3308 128),Z4040⟩,⟨Z1198,(R Z2458 u64 64),Z3568,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4129,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 (R u26 Z1239 26) 57),Z2586,Z3620⟩,⟨Z529,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2786,Z3832⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1937 101),(R u128 Z3096 128),(R (R Z3951 u12 12) u42 42)⟩,⟨Z1060,Z2276,Z3339,Z4061⟩⟩,⟨⟨⟨Z184,Z4145,Z184,Z184⟩,Z1428,Z2674,Z3666⟩,⟨(R (R Z625 u5 5) u9 9),(R u101 (R u65 Z1698 65) 101),Z2807,Z3881⟩,⟨Z903,Z2023,(R (R (R Z3184 u30 30) u58 58) u64 64),Z3989⟩,⟨Z1128,Z2356,Z3446,Z4077⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4161,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1498 u89 89) u125 125),Z2692,Z3756⟩,⟨(R u7 Z719 7),Z1787,Z2875,Z3914⟩,⟨Z945,(R (R (R Z2166 u74 74) u105 105) u122 122),(R u128 Z3296 128),Z4010⟩,⟨(R u71 Z1174 71),Z2395,Z3515,Z4096⟩⟩,⟨⟨(R u71 Z367 71),Z1564,Z2758,Z3787⟩,⟨(R u14 Z774 14),(R u101 Z1889 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3933 u60 60)⟩,⟨Z1008,Z2228,(R u128 Z3313 128),Z4044⟩,⟨Z1202,(R u128 Z2477 128),Z3574,Z4113⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
