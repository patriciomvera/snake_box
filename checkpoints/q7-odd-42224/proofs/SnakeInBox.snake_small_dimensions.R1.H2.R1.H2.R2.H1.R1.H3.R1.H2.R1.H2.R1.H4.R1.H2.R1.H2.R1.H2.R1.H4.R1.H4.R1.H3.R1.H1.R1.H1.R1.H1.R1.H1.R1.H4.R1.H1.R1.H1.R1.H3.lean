import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2375672 : Store4 := (node (node (node (node (node (lf 286725) (lf 128104447385737) (lf 8389369885) (lf 3449251)) (node (lf 1433759) (lf 106114751766673) (lf 15906726059) (lf 16644276252)) (node (lf 120407060603027) (lf 35738221977629) (lf 1007723) (lf 16913031292)) (node (lf 6644097059) (lf 128107132035271) (lf 3457321) (lf 6644097059))) (node (node (lf 4630618117) (lf 102816082649251) (lf 9445746397716005126304) (lf 1245191)) (node (lf 1812111379) (lf 12148170899) (lf 139104127639781) (lf 13892943916)) (node (lf 85837127663781805736230924) (lf 4362592303) (lf 140754468946140) (lf 2031840)) (node (lf 55528894341157) (lf 1925339) (lf 3359031) (lf 55528894341157))) (node (node (lf 319495) (lf 1062946280693907596) (lf 13134568226422339960868) (lf 1835143)) (node (lf 86321931657363) (lf 12148048020) (lf 7449976937) (lf 13087719478)) (node (lf 6375596055) (lf 864796144030826654) (lf 3227907) (lf 6375596055)) (node (lf 125905692565637) (lf 647239) (lf 3195211) (lf 125905692565637))) (node (node (lf 7379454313395251101828) (lf 8781505959783715651750) (lf 128108608659657) (lf 1835160)) (node (lf 100615985488019) (lf 94905178124557991190806554) (lf 2056371) (lf 12885549120)) (node (lf 123705863954589) (lf 1630403) (lf 3293455) (lf 123705863954589)) (node (lf 127005875298467) (lf 778263) (lf 3318163) (lf 127005875298467)))) (node (node (node (lf 1335429) (lf 1044928033423917192) (lf 139103053766813) (lf 3391869)) (node (lf 1140957193) (lf 1466419) (lf 7315742821) (lf 11274838056)) (node (lf 981871590655615122) (lf 68723839311901) (lf 16980599003) (lf 2031816)) (node (lf 11476983971) (lf 1044945627757707400) (lf 3244331) (lf 11476983971))) (node (node (lf 10000343173) (lf 90671650296583557193433100) (lf 7181475939) (lf 11274616839)) (node (lf 10403094675) (lf 12550824099) (lf 139104127590573) (lf 100067638165556)) (node (lf 720662262378037388) (lf 4228341807) (lf 7449862207) (lf 138553766936676)) (node (lf 125905424130211) (lf 5167947789) (lf 3522871) (lf 125905424130211))) (node (node (lf 1368199) (lf 7449468971) (lf 1044961022799544484) (lf 1884295)) (node (lf 99516339658901) (lf 1396149973036711958) (lf 1657385143260479568) (lf 15436529718)) (node (lf 12819112095) (lf 1441187619047702560) (lf 3350935) (lf 12819112095)) (node (lf 8412490009117514285188) (lf 1695943) (lf 3490125) (lf 8412490009117514285188))) (node (node (lf 42334217805837) (lf 35737416605737) (lf 128108608430249) (lf 16912679036)) (node (lf 720660063086346376) (lf 1126004372998078618) (lf 16712130743) (lf 16644571200)) (node (lf 106113677893785) (lf 6778626117) (lf 3244315) (lf 106113677893785)) (node (lf 8486322024707362447494) (lf 6376087579) (lf 3391845) (lf 8486322024707362447494)))) (node (node (node (lf 1335443) (lf 32438613270563) (lf 139103053652125) (lf 3539325)) (node (lf 5435957257) (lf 3557187603) (lf 8389501029) (lf 125355600674856)) (node (lf 33537319477275) (lf 68723570745373) (lf 2072701) (lf 15301640271)) (node (lf 29139809902627) (lf 12175328519692063703106) (lf 3457325) (lf 29139809902627))) (node (node (lf 11074117765) (lf 97318390292621) (lf 15369789603) (lf 12483354682)) (node (lf 1220629) (lf 1387141674136125460) (lf 1135037413930401964) (lf 13087703092)) (node (lf 990878240020267148) (lf 106115691405471) (lf 210014103650366) (lf 990878240020267148)) (node (lf 99517413531813) (lf 14832738501) (lf 3350935) (lf 99517413531813))) (node (node (lf 84122371432581) (lf 12819243183) (lf 9076870068535266394278) (lf 10470227996)) (node (lf 810731505810817156) (lf 855784546461073558) (lf 1007715) (lf 13087752250)) (node (lf 12819095703) (lf 106115624206496) (lf 3547567) (lf 12819095703)) (node (lf 30239724216359) (lf 1513254010252525584) (lf 3424597) (lf 30239724216359))) (node (node (lf 112710479093893) (lf 35737416572945) (lf 136904835670185) (lf 102265050841116)) (node (lf 1269787) (lf 35738222026797) (lf 17181909238) (lf 1695939)) (node (lf 123708011454621) (lf 125907571875973) (lf 3359007) (lf 123708011454621)) (node (lf 57727649128487) (lf 14967070875) (lf 3359083) (lf 57727649128487)))) (node (node (node (lf 1089541) (lf 10994736881380318601250) (lf 778271) (lf 3441023)) (node (lf 11879587985) (lf 3959840803) (lf 8389500973) (lf 98967589650476)) (node (lf 85835946946058649289785356) (lf 35738356244511) (lf 14020088513050138345532) (lf 2031695)) (node (lf 55528357437477) (lf 1794255) (lf 3424565) (lf 55528357437477))) (node (node (lf 7231862348606289805445) (lf 130304007577765) (lf 59930162274341) (lf 1638535)) (node (lf 29139004465157) (lf 12148162724) (lf 131407411994799) (lf 15436513332)) (node (lf 4228128799) (lf 105015911309471) (lf 141303956119745) (lf 4228128799)) (node (lf 125906229469349) (lf 15906480269) (lf 3473729) (lf 125906229469349))) (node (node (lf 110512261111941) (lf 16040452267) (lf 9076870067985174806694) (lf 1245251)) (node (lf 3691241495) (lf 1107989974220062870) (lf 2056439) (lf 16644522042)) (node (lf 35736342749213) (lf 565315) (lf 3178765) (lf 35736342749213)) (node (lf 127004935774371) (lf 14698569875) (lf 3539287) (lf 127004935774371))) (node (node (lf 1302673) (lf 106114751783085) (lf 7315742763) (lf 13423050780)) (node (lf 10404368998033204142098) (lf 68723570860085) (lf 1024123) (lf 1884227)) (node (lf 1335331) (lf 1468216364241534982) (lf 3326247) (lf 1335331)) (node (lf 10920940892388331929608) (lf 6241869853) (lf 3482023) (lf 10920940892388331929608))))) (node (node (node (node (lf 9518817198302440767492) (lf 128104984289417) (lf 68725718491165) (lf 3187075)) (node (lf 1695919) (lf 106114751733905) (lf 16846282987) (lf 98967321215016)) (node (lf 120409073885339) (lf 68723839311925) (lf 1007707) (lf 1638479)) (node (lf 11208532131) (lf 128106595147913) (lf 3522857) (lf 11208532131))) (node (node (lf 2483200005) (lf 129205167055019) (lf 1153045214564843680) (lf 1245319)) (node (lf 1812127763) (lf 12550856883) (lf 130307900350637) (lf 125355869110316)) (node (lf 121506840682651) (lf 4362592287) (lf 139105000063196) (lf 16913268860)) (node (lf 55528894275589) (lf 1053962173398220994) (lf 3408183) (lf 55528894275589))) (node (node (lf 581639) (lf 1062944631225090188) (lf 130307766132901) (lf 15301640199)) (node (lf 99516071190675) (lf 1499191) (lf 7449976881) (lf 13423263798)) (node (lf 86441664369572614550798358) (lf 860289795624386718) (lf 3252619) (lf 86441664369572614550798358)) (node (lf 125906229436549) (lf 778319) (lf 3244363) (lf 125906229436549))) (node (node (lf 1155085) (lf 1450033) (lf 128108608659625) (lf 15302066276)) (node (lf 819742003801809030) (lf 138001528610971) (lf 1859763) (lf 13893107776)) (node (lf 106113677910169) (lf 1728707) (lf 3326223) (lf 106113677910169)) (node (lf 127005875364007) (lf 188022797156374) (lf 3514795) (lf 127005875364007)))) (node (node (node (lf 1597573) (lf 1044931881915957384) (lf 139103322218701) (lf 3416479)) (node (lf 2214731789) (lf 3691421747) (lf 8389501035) (lf 13423149096)) (node (lf 981886983952621714) (lf 33538661785629) (lf 16980598971) (lf 16913072252)) (node (lf 8338730055520019054755) (lf 1044949476249747592) (lf 3309867) (lf 8338730055520019054755))) (node (node (lf 11074084997) (lf 90673421238059478307651620) (lf 6778806307) (lf 12080701492)) (node (lf 14161191059) (lf 12550824083) (lf 130307497500845) (lf 102266661453876)) (node (lf 8117288054694580748428) (lf 4228341791) (lf 210014909087838) (lf 2031846)) (node (lf 99517413499043) (lf 100344827939109294114897932) (lf 3359035) (lf 99517413499043))) (node (node (lf 1630343) (lf 4228243495) (lf 1062975421309026468) (lf 2031623)) (node (lf 99516071190661) (lf 1396146124410372118) (lf 1657385143260479536) (lf 16644489270)) (node (lf 10671579287) (lf 11806208975238779502624) (lf 3449251) (lf 10671579287)) (node (lf 8412526040113757855876) (lf 1827023) (lf 3293521) (lf 8412526040113757855876))) (node (node (lf 9887797112474236461060) (lf 26941055115281) (lf 136904835899593) (lf 94568469331996)) (node (lf 87971199107220) (lf 1126004372998013082) (lf 16577781943) (lf 138551351017536)) (node (lf 123705863938201) (lf 55530505150469) (lf 3326235) (lf 123705863938201)) (node (lf 1384489) (lf 12765696389844770185242) (lf 3424613) (lf 1384489)))) (node (node (node (lf 1597587) (lf 58827831877675) (lf 1135030266232520908) (lf 3359103)) (node (lf 3288604689) (lf 3959873587) (lf 7315693645) (lf 15436415016)) (node (lf 51129505521691) (lf 1564735) (lf 1711436586065690716) (lf 15302516836)) (node (lf 55528088969251) (lf 1695949) (lf 3522861) (lf 55528088969251))) (node (node (lf 11074183301) (lf 130303739125925) (lf 15504007331) (lf 12885426183)) (node (lf 29139004465171) (lf 1387137825643986964) (lf 1957999) (lf 13423247412)) (node (lf 990879889489035404) (lf 106115691372719) (lf 141304224751841) (lf 990879889489035404)) (node (lf 95119098552453) (lf 15906480325) (lf 3375425) (lf 95119098552453))) (node (node (lf 92918464454789) (lf 16040468655) (lf 8781695141208057757862) (lf 11543969836)) (node (lf 810733704834072708) (lf 1107989974220161190) (lf 1007667) (lf 13423296570)) (node (lf 14966579351) (lf 140750441922736) (lf 3383707) (lf 14966579351)) (node (lf 10846892702916925472774) (lf 123709085556937) (lf 3473749) (lf 10846892702916925472774))) (node (node (lf 112711552966797) (lf 4362477609) (lf 1049465172316979368) (lf 105563585773596)) (node (lf 32437673631771) (lf 35738222026781) (lf 16712122600) (lf 1835075)) (node (lf 106113677861009) (lf 918844288368394372) (lf 3178785) (lf 106113677861009)) (node (lf 10920688686960707141640) (lf 14698569883) (lf 3375473) (lf 10920688686960707141640)))) (node (node (node (lf 872488965) (lf 102816082665643) (lf 122610177917086) (lf 3473791)) (node (lf 14027202705) (lf 12282405043) (lf 7315497005) (lf 100067101294636)) (node (lf 85837127663781805736280084) (lf 4362592315) (lf 1711436585126035516) (lf 2031823)) (node (lf 29139809902597) (lf 1925327) (lf 3473717) (lf 29139809902597))) (node (node (lf 1105927) (lf 130303739076749) (lf 13134568226422340206660) (lf 1695751)) (node (lf 1946329093) (lf 12148162708) (lf 131407344877774) (lf 16644472884)) (node (lf 6375612447) (lf 864796144299327662) (lf 141304157438144) (lf 6375612447)) (node (lf 125905424130181) (lf 8707854109071898083468) (lf 3522881) (lf 125905424130181))) (node (node (lf 92919001391241) (lf 12819226791) (lf 1908841) (lf 1597592)) (node (lf 10256632915856606773254) (lf 1531963) (lf 2023651) (lf 12885450816)) (node (lf 35736342732817) (lf 581699) (lf 3162383) (lf 35736342732817)) (node (lf 100617059377319) (lf 119860928987282) (lf 3359067) (lf 100617059377319))) (node (node (lf 1433745) (lf 106114751783081) (lf 7449960491) (lf 13892812828)) (node (lf 87421711769747) (lf 33539064438813) (lf 8389615723) (lf 1884355)) (node (lf 2617548835) (lf 927851487757353094) (lf 3375401) (lf 2617548835)) (node (lf 10920940892388331913224) (lf 68725718605853) (lf 3359091) (lf 10920940892388331913224))))) (node (node (node (node (lf 1106053) (lf 792726454291169416) (lf 139103322218715) (lf 3219847)) (node (lf 927837191354318982) (lf 797232803100295312) (lf 9224444023324234498218) (lf 100066832859176)) (node (lf 102815008776339) (lf 35738221912093) (lf 1007675) (lf 1835208)) (node (lf 11476967587) (lf 128107132035209) (lf 3162411) (lf 11476967587))) (node (node (lf 4630683653) (lf 1053937981860438178) (lf 1153045214430625952) (lf 10469212167)) (node (lf 10109040946669330530323) (lf 12282388643) (lf 139104127639725) (lf 15436447788)) (node (lf 121506572230805) (lf 34638576148527) (lf 140754468831452) (lf 15436906596)) (node (lf 95119098552483) (lf 1679437) (lf 3424567) (lf 95119098552483))) (node (node (lf 1122439) (lf 1062946280693858444) (lf 1062977070778040516) (lf 15301927012)) (node (lf 99516339626131) (lf 34638307581975) (lf 7449944113) (lf 13893025846)) (node (lf 10805829787) (lf 1581121) (lf 3293443) (lf 10805829787)) (node (lf 6641602578041397330052) (lf 909391) (lf 3293515) (lf 6641602578041397330052))) (node (node (lf 24740957921293) (lf 35737416622121) (lf 136904835915977) (lf 1884312)) (node (lf 84122774184073) (lf 855786745484361882) (lf 1126035161941164210) (lf 125357211287616)) (node (lf 123705863954585) (lf 1859779) (lf 3490067) (lf 123705863954585)) (node (lf 6715398561535624495238) (lf 1794139) (lf 3228003) (lf 6715398561535624495238)))) (node (node (node (lf 1204359) (lf 1400875) (lf 123709890863261) (lf 3441021)) (node (lf 5435957261) (lf 3959857203) (lf 68726792478821) (lf 11274936360)) (node (lf 1286173) (lf 68723570810925) (lf 16846250171) (lf 1835087)) (node (lf 1351717) (lf 1044949476249731208) (lf 3391789) (lf 1351717))) (node (node (lf 13221568645) (lf 90673421238059478307651596) (lf 13060772240729089523746) (lf 12214255623)) (node (lf 10403111059) (lf 1482805) (lf 139104127393965) (lf 105565196386356)) (node (lf 990879889489084564) (lf 106115691405495) (lf 210014909087806) (lf 16913318012)) (node (lf 125905692565667) (lf 14027432133) (lf 3391803) (lf 125905692565667))) (node (node (lf 1122313) (lf 7449468967) (lf 1062977070777794724) (lf 2031751)) (node (lf 99516339626117) (lf 1396149973036613654) (lf 1657385142991847472) (lf 138550679928886)) (node (lf 12819095707) (lf 1441187619047604256) (lf 3482023) (lf 12819095707)) (node (lf 1368103) (lf 1958095) (lf 3342673) (lf 1368103))) (node (node (lf 95118293082253) (lf 3288703017) (lf 136904835899561) (lf 98966515908636)) (node (lf 87971199107208) (lf 1126002723126591642) (lf 140754200477928) (lf 1638595)) (node (lf 106113677893777) (lf 6778560517) (lf 3391773) (lf 106113677893777)) (node (lf 26940786663461) (lf 14967087323) (lf 3457381) (lf 26940786663461)))) (node (node (node (lf 1597603) (lf 10994520702001000833058) (lf 1826911) (lf 3383707)) (node (lf 5436088337) (lf 3691405347) (lf 7315693613) (lf 16644374568)) (node (lf 33537319477269) (lf 35738356244535) (lf 1711436586065690684) (lf 1884239)) (node (lf 55528894275619) (lf 1794253) (lf 3375413) (lf 55528894275619))) (node (node (lf 13221666949) (lf 130303739125901) (lf 15772442787) (lf 12886007872)) (node (lf 1946329107) (lf 11363464594523139899412) (lf 909419) (lf 13893009460)) (node (lf 2214846491) (lf 106115691372703) (lf 141304224751809) (lf 2214846491)) (node (lf 125905692598437) (lf 15906611405) (lf 3408193) (lf 125905692598437))) (node (node (lf 92919001325701) (lf 11745452199) (lf 9076843046387410583718) (lf 12080840756)) (node (lf 1237015) (lf 1107989974220161174) (lf 811059) (lf 13893058618)) (node (lf 14966841503) (lf 140750441922720) (lf 3227913) (lf 14966841503)) (node (lf 10846928735012479320070) (lf 123709085524113) (lf 3539285) (lf 10846928735012479320070))) (node (node (lf 918828891648401540) (lf 4362477585) (lf 1117020815994978472) (lf 10469531676)) (node (lf 32437539397651) (lf 68723839311931) (lf 17181909224) (lf 15301640259)) (node (lf 123705863905425) (lf 1026932878448541828) (lf 3211559) (lf 123705863905425)) (node (lf 10920940892388331929636) (lf 1810525) (lf 3408241) (lf 10920940892388331929636)))) (node (node (node (lf 2483101701) (lf 102815948431523) (lf 141302345474257) (lf 3506559)) (node (lf 7674638256168252833928) (lf 12550840499) (lf 68726792429613) (lf 102266124582956)) (node (lf 85837127663781805736280076) (lf 35738356211759) (lf 141304224768237) (lf 16913129596)) (node (lf 55528894308389) (lf 1794243) (lf 3506485) (lf 55528894308389))) (node (node (lf 73735) (lf 792728653582860428) (lf 13134568226422340206628) (lf 1695879)) (node (lf 3557007381) (lf 99517749035156) (lf 131407344681134) (lf 138550545711156)) (node (lf 2080595991) (lf 864796144299327646) (lf 141303889002688) (lf 2080595991)) (node (lf 99517413499013) (lf 1695823) (lf 3547567) (lf 99517413499013))) (node (node (lf 110511187435657) (lf 16040452263) (lf 7047258153) (lf 1638552)) (node (lf 100615582834835) (lf 94905178124558541550665770) (lf 2023603) (lf 13087801408)) (node (lf 1297054836638056464) (lf 811075) (lf 3211535) (lf 1297054836638056464)) (node (lf 127005875314855) (lf 6241689621) (lf 3490139) (lf 127005875314855))) (node (node (lf 1302663) (lf 106114751766697) (lf 109412288176133265261609002) (lf 125354795368476)) (node (lf 102815008792731) (lf 68723570860077) (lf 8389615707) (lf 2031683)) (node (lf 2885984291) (lf 1035941177349128326) (lf 3408169) (lf 2885984291)) (node (lf 92919941079177) (lf 8389369933) (lf 3539315) (lf 92919941079177))))) (node (node (node (node (lf 1204357) (lf 1044931881915957412) (lf 123709890977949) (lf 3375485)) (node (lf 1187857) (lf 864788446912512144) (lf 1941613) (lf 105564391079976)) (node (lf 120409073868947) (lf 68723839311917) (lf 16980599019) (lf 1884360)) (node (lf 15235063971) (lf 936859236700815496) (lf 3195179) (lf 15235063971))) (node (node (lf 9463472261) (lf 1417261) (lf 1859683) (lf 10470088732)) (node (lf 10134659219) (lf 12282388627) (lf 139104127590605) (lf 16644407340)) (node (lf 121506572230797) (lf 4228341815) (lf 8255168575) (lf 16644866148)) (node (lf 99517145063587) (lf 5436448781) (lf 3473719) (lf 99517145063587))) (node (node (lf 1237127) (lf 3154468903) (lf 1062977070778040484) (lf 1884167)) (node (lf 86321931657349) (lf 1396149973036711974) (lf 7449747505) (lf 125356540198966)) (node (lf 10805829783) (lf 1441187619047702576) (lf 3326211) (lf 10805829783)) (node (lf 8412526040113757855906) (lf 1712335) (lf 3342667) (lf 8412526040113757855906))) (node (node (lf 24740957888517) (lf 4362477615) (lf 136904835915945) (lf 2031768)) (node (lf 720660063086346376) (lf 1126004372998078634) (lf 16712130791) (lf 15436611648)) (node (lf 88521223381137) (lf 1613893) (lf 3227927) (lf 88521223381137)) (node (lf 8486285992611741450374) (lf 6376104027) (lf 3309923) (lf 8486285992611741450374)))) (node (node (node (lf 1335431) (lf 32438747504683) (lf 139103322218653) (lf 3473789)) (node (lf 2214731785) (lf 3557187619) (lf 59930565189677) (lf 13892911144)) (node (lf 18143888236557) (lf 68723570810909) (lf 16846119099) (lf 1835215)) (node (lf 24741763391523) (lf 876621) (lf 3440941) (lf 24741763391523))) (node (node (lf 10000375941) (lf 90673421238059478307602444) (lf 15504023779) (lf 12214919222)) (node (lf 7748434236364146507923) (lf 1387141674136125476) (lf 1067481769849749676) (lf 12080144436)) (node (lf 990879889489084556) (lf 106115691405487) (lf 210014908956734) (lf 16913465468)) (node (lf 125906229436579) (lf 15906513101) (lf 3440955) (lf 125906229436579))) (node (node (lf 1188959098322862084) (lf 11879702695) (lf 9076870068535266394310) (lf 16912539772)) (node (lf 702645114753925252) (lf 105015642841239) (lf 1657384043480219696) (lf 105565599039546)) (node (lf 14966579355) (lf 1441187618913386528) (lf 3514795) (lf 14966579355)) (node (lf 30239321546787) (lf 1712209) (lf 3391829) (lf 30239321546787))) (node (node (lf 95118293049477) (lf 4362477613) (lf 128108474212521) (lf 100066027552796)) (node (lf 87971199090824) (lf 35738222026805) (lf 140754200477928) (lf 1695811)) (node (lf 123705863938193) (lf 125907840344261) (lf 3490077) (lf 123705863938193)) (node (lf 57727112241189) (lf 14832853147) (lf 3539301) (lf 57727112241189)))) (node (node (node (lf 873787397950718084) (lf 10994736874783114616866) (lf 778331) (lf 3408255)) (node (lf 11879456905) (lf 3691405331) (lf 8389501005) (lf 138549740404776)) (node (lf 51131384602653) (lf 35738356244527) (lf 1711436586065559612) (lf 1884367)) (node (lf 29140078370853) (lf 1925325) (lf 3391797) (lf 29140078370853))) (node (node (lf 13221798021) (lf 97318390243469) (lf 1876069) (lf 1597447)) (node (lf 3556941843) (lf 1387141674136010772) (lf 909359) (lf 125356405981236)) (node (lf 2214846487) (lf 105015911309487) (lf 141304224555201) (lf 2214846487)) (node (lf 99517145063557) (lf 14832738445) (lf 3440961) (lf 99517145063557))) (node (node (lf 110511187370117) (lf 12819226795) (lf 9076870068535266164902) (lf 12215058486)) (node (lf 3691175955) (lf 1107986125593821334) (lf 203417839222834) (lf 15436562490)) (node (lf 1318945) (lf 140750441808032) (lf 3326217) (lf 1318945)) (node (lf 100616656707747) (lf 1008921229322191048) (lf 3359063) (lf 100616656707747))) (node (node (lf 9961593105864873607174) (lf 97318524526761) (lf 1925227) (lf 13087506460)) (node (lf 50031738724379) (lf 33539064504349) (lf 2056315) (lf 15302418532)) (node (lf 123708011454617) (lf 1630279) (lf 3227943) (lf 123708011454617)) (node (lf 10920940888539839889416) (lf 8389369947) (lf 3457393) (lf 10920940888539839889416)))) (node (node (node (lf 4630585349) (lf 129205167038635) (lf 1013431976714698912) (lf 3539327)) (node (lf 1543675923) (lf 12148170915) (lf 59930162339885) (lf 105564659515436)) (node (lf 85837127663780156267462668) (lf 4362592311) (lf 140754468946156) (lf 1884384)) (node (lf 55528088969221) (lf 1925315) (lf 3522869) (lf 55528088969221))) (node (node (lf 188423) (lf 1062946280693907620) (lf 13134550210374361710628) (lf 1835015)) (node (lf 3556941829) (lf 99517749035156) (lf 131407076245678) (lf 105565330604086)) (node (lf 6375596059) (lf 864796144299262110) (lf 3195139) (lf 6375596059)) (node (lf 125906229502117) (lf 663631) (lf 3227975) (lf 125906229502117))) (node (node (lf 110512261243017) (lf 16040583343) (lf 136904835916005) (lf 1695896)) (node (lf 100615985504407) (lf 94905178124558541550665754) (lf 2056419) (lf 13423345728)) (node (lf 106113677910173) (lf 1614019) (lf 3244303) (lf 106113677910173)) (node (lf 127005338427555) (lf 186923151294484) (lf 3539291) (lf 127005338427555))) (node (node (lf 1433735) (lf 97318390276241) (lf 16040960235) (lf 15436316700)) (node (lf 102814874558611) (lf 35738221977645) (lf 8389615675) (lf 2031811)) (node (lf 2886000675) (lf 128106595147973) (lf 3424553) (lf 2886000675)) (node (lf 128104447402149) (lf 6241755165) (lf 3252619) (lf 128104447402149))))))
set_option maxRecDepth 524288 in
private def p2375672 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd6e31e85be80870f041ad8042802b00541d1400b80160e8a009c0130745005e38080168bc7196c00b45e18dfe005a2efc6c1002d177636e80168bb71ac400b45cb8df6005a2e4c677002d171637b80168b831bb400b45bf8de2005a2d8c637002d0e761ce801686c30d8400b436386c6005a1afc35f002d0d961b280168a8f16c42a345798b6215e22b5c5b10ad5155e2d88556872317841c840778bc201da001c5e1000516f62f085ca8aef17fc2bb45678bfe159a2c9c5ff0b7d161630285c08a7f181429f455b8c06156a2c1c6030b0915c62de85828adf16f42c9455f8bc6157a1d5c5e3075502962f180a48acb17e42fb447d8c2a11f21f5c61507d5050e30a814289af17f426b447d8be211f21bcc5e706f10fae2ed83ea8ac3177c1f5455f8bba0faa1d5c5c907550e462e28390828715c40a140a58aca029203bc56100ed156e2ad80768a8b157c03b40038a8a000a2a3c547000500b6005802c87170a8c2b74259879a09621c4c38907151eee1b087ca8f4f0a7c3d3442d85261eea0eac04103a9036e01f80da83a701040e9437986ba10b2027c03d009d010e021837887a30efc1e8476189d21d823cdc3610f350dce1af837280c3011403043d7878e0f5a071c04701c507a602481e883cf01240f341e5809207921edc36307b512ee1e684ba897b0f3425e44bf879a12fa20dc3cb08350df61b0837c86f70d841bd4125824a1f5a2f2c3cb078e17923e2c4010f89182e148828f0336150a29fc53f0005014e02982048b5b16b430586168bcb107c38745c3872210b42e185ff0bc9203e30685148b5718542d5478981321e22406c4d50879158e30a85628ad3087417345418a1a0b9a19ec0f9000615042b4433b867a020419d480b876a0edc120480980be03ba403c2a30a1a087c17348058832105c2d0457380ee156c3018572868701ec03c83428f8b0c3c05e87c485d713e428b40e981aa013407442e585d61384172437586be0dd22c0c2b30b0207d2401c0dd01cd166627c859890030c4c259852c86670cd419980848fff0a2c3a947fd80b602723eac42f089d016602c87d48f8b0ac42ccc5990f8a145a3fdc1a5043a08f23fcc21d03151fde07f812c8feb13e429747f380da059c09945558bfe15522e3c5c707211fc614e82be8fdf14ec27847ed833a11740fd479d851a0bbc15841fd85a207f415e45ed85f21e7228cc4d309aa14642f6843c8fd70a2c3ec47e9833a1e1614582b28e9f0be43a745818f0a16023f3c5150eb2133a3c9c28104f202122f6c7930bd915762488514829f157403b410b829e042a276c46509d915362a685808c030774169453589b214d4277457f8c0215fa3f2c1bf057d1f8e2e18390829707340fa40ad815a052a3f0c2f1068d052e0a5810a8eab0dc4224454b8b32166c2a5854d0c1a17b428c84d1087900b60dd8209088e11241d9802d06e505960b287548fbf118c10347dd8e960d1a3edc43d09a214523b5c4d30ed5175e17382e50a1e052c08441cb8c2a175a0e3c1c70012072a3ecc30d055d1f5e05483ef02111f560dd82088fa7026404247d181be02123e7c31f068d1f3614682ef055d1f2e1be846906f51f2627c85148f8f1d4428a47c58c02183212cc47f097a097c12c82e68f87141416e47c189a614ba21fc4d109a610fc39fc73f055d1efe35d819d0e4d1ef626c84f28ba318042e847bb864e0b223dcc4d30a2d15be2b7808501fa0ce4174456f843615ba218c431088d17062e083908adf0cdc173454f8a9e15ba3dbc29b05750cc610e82ec865f0cbc19847ad85d20bb40a487ac8f6b09dc04247b3845208bc23c82188f6311c43d7c4e909e51eb612b80848f570c0c3d147a9885e11123d3c1ab057d1e9625484468adb182c2b647a3869e1dbe3b782b68f430774104479f83720ae23cec4ff0a2d1e6e273837c8f33137415c479789b6111a3cac4990f0708bc3c185148f2717e4307479182ee03b23c7c01707130d7c1b0838886630cc4042478d8bda17e42e9478783b61e1c199878b89ba0b623c4c251029202123c3c33305a11e162a6859a8f07183c2c8c5f90b2117a630585e88f03069c15c477f853e0ae23bec29f075b06ac15c438b87160e241d683748ef7139c3494779861e100428c458d8c1616323bbc46908e21caa3bac2a10ee7030c15d477188d613ca3b7c16f0b69161e30285868edb0a7415c46d18a6613d22f5c6010bd518c63688631002d1dae2d483468ed30a8415d45a180ee0e442ae86050b81154e2d085530b660d223b3c4e708be13ba3b2c74b069d1d263a483468eb318242fa46138ec617ca2d4c52d0eb2184a2a8c5510b511d8e30a86128ec30a6c16a475f8a1613923aec42f08c611423adc6190b4b18042d247598c2a16ca2cfc5510b3d17ee26b85170bf6185430347578802145a3aac1750109158e2fd84d68a9301dc2a485628ea7065c15747518e6e18323a7c28d05611d361a4874b8b6a182630586088e930b1c2d987478c2a16823a2c007002207223a1c00300ee14fc302855c8a87000c2a0c5430a811d0621e873f8b361cf62fc85ec8e770a2c15845bb8aa216ea2e7c60b0b9d1ce600183910a8217fc2e147378a9616622cbc4ff0a2905be305859682c305bc0b080848e6b0614112839f873e005a399c4d5058d0c5636c86a705e20c54398c26f068d) (q (ReplayFast.packedGroup 6 0xbb20d9c2a70bc1014e0d9805280b311bc02c487188c621c2250c5070942147a454c45506f7012c1bd41db8546076c19b82d2914f03fc09848a585ae054416948a387b61392450c30d03420ad244fc04700920b5a433c2a110cd082e103802b0415227624c87c891371db42b54781853e1e02448c4910de519ee285867a8f3f13743cf43b387660dd212bc35104c22242112c257044922662408224805303ac01480ec86c30a941b04897840e025c1044857885e06ec0d4836108a919ee14e82e88c9f19ec32747d386061c023c5c4e708ce13ca168c78b05a11dfe38d84a1094e1b020a2c1450fa511e6285850f10ad096e12b825b0315100e0d7877e86330bec16f42d9850609ec199808501be0b62059c30f056e0abc05980b909a60a3c3dc85430a2a0fec2018478834713ac18c4195832a068c302853f112b02cc1584893833a1102448c16d11211b6636986d89123057c04243b7825a04a41db8074911f0a2c157488d89221f22445c53902e20d5a418c1d1039e1d0a413c4e70b251546418852c83db0a2c2dd859f0aa207b41a346d78c1215f2369c6d3104e1b5c279468988da13ca0f6c2c703da0aba0f2c4e708be10bc22a81e50012060c344488989ce117c279480d892206743f6857d02de17a440682ae910f11b4277448d89a2144a23cc48d0fc510fe0ce8441087e11e2442c45d033a07d2441c32106461682245c48b09f61452440c4b7096a1682305c2b70c160ac243fc7630fe921f601480330411115e23384568ee71f2418f874c8ab7156c2ac806a8c630ae40de877d0ee618c2280c50110f908560c9821490fb140c2d0487b81920aea43cc4e708ce13ba36ec49509951a7636e869c8daf139c36b487789ce13ba43ac4e709e1052e2a6814a90e706b40e0839e90e310bc22a456b85ea15aa437c47109e515a6154856890db0aac07f82e88c4f02f4180831f0c4d213e145831f059120760d8876c8fa306c440b431986660b4c16a81e30fa10a5e2478318852b0a5414b853e8ecb144c27d84fd0b8d1d663b2851a8de71f243ac84ca8ad70c0c18383090d561a7433886f3037a06ac318884f0ed1097612e849d08f31cf43078514889f12440ce85150ea20aba12ec49d103907962738455089e09740f240f985be028c16e82df08f203e42b585c690d711ac27a4869893209b43f345df88d61eba066c66f019a177a433c0c5057d219614d82bc90c70a8414f85e090430e8425e470d90421aca31fc70d0c7d0c66214881c826b0c641a4813505bd09961328321068d2136275843303c21142379c2b905820a8414f884c8c7f18fc37985a08d3704f416f44c987fa125c289442b8542177a144c28905260afc0df869a877f0efc1e284c8832710ac0c94861885e1184223485f8e221bd432185a0831f063c0e781f4807301bc01c485d83f605ec0fc484b9096114242dc1d503f1216603983ba907f20e441f84930b09215e38e80150016004c00b4855863609cc177834690a70d9c22548518c0a1f8a0c9c1930879213e062884d819a18c2425c1cd031a07d200ec1f5003a07e2424c0c5019a178a266c3bf078a1332423c36306ca139221cc1f50872132a18bc265062e0d1a422c4a90a45210e09c813b0a5d14ae1e283c30a550d761ae85629083141419484b70a5920fe41c844106d2161241ec5070a4520ee0de82c090731224214843c906f12d424484ca8fc30bbc13987e10f3911161b78461088920d61b485a09067020403c82869063184c265482f8a0e1284291482d841a08b2415c4eb0e5520a61ab8355066a1e4a413c4650dad209622c87168c9f002c327482386420c8c2a2482188ca1ae240fc4a709421f2e35a87ca903b066421e481b8306205a40cc42f08be111a40bc29b057120560df82b8902702dc05f873890230bbc13987cd0fc305bc2da831b068d164e23284f2808715142c980428faf119422846f78a121482360c00b0d811bb638d86a70dee1bb2135c26b00ca08ba3e5c0150026002c2ed475b83a212dc163875b0a591eee06680c50bc11b7636a86dc8f3716d40b787528e0309cc1a346dd8dee1b7237fc2a1018a0aea37dc47b0007000c2c582168def148429285070a1212b400544ed89ce13b2378c2690fc11bb629085250a0e142425686c08dbb148429285070a1212b400a80130c61193e00a80130b910c96192864e867b0fa419e46c1802a004c2f046b1841e1d0a348c26d099d19de33b866b05e219c2344c449088e0ecc1b9467785e60c1434e465b84221f0a06ac0d50859193e14981d1058d191634686890e85136e036823c83af0a8c10e81a503ae062c26d82d705a6037c19b808500b609fc102463d865a18e41a882790f26037c31b463984fa0d4231bc2a305a20b5426c84eb05ce08740f3462f843a150400a462b87aa0272313c28b0bee0ac4311c16f0b45185615582a90739181614782910a85179e28785e705d10ce607e833905c9180e13c82810bf917fe24886908bfb0cbc04280fd05c917e615482ec8bef0a2c16445f185160b1a229c45309b6115a2f3c1070739005e32780168bc7188c2f145e18c9a17822efc62f0bbd177631a85dc8bb718ac2ed45cb8c92172a2e4c6270b91171632285c48b8318e42e045bf87921eea2d8c03b0b610d86025836087470f243cd437d87920df21bdc3c906f5) (ReplayFast.packedGroup 6 0x7840c584eb014a08e423c80e504c618cc00a88d9109a11641bf83810776103439040e5843a003c154843303c2062c0d584eb004a1ed400483310ff2233407281310d6e164c341413181ca087400780a5055210cc0f0818b0472002419887f9119a13ac01287b5084e1a2c23c86e505a60dec18984590966048e27c85a90fa5039610e800f0866078400483310ff2233427587b508ea22a2052c0e502460aa410e843303c2062c0d584eb06721fe40078009066200441ed84e5014a0cdc17180850262059c0684123843a003c00483311016048c26d40e5843a1fe412084eb03c210cc2138511001e002419880e51016104c00a850d08fe0e2c426845904b20e0c31542598f6a003c0048331043a1fe4466824101ca202c00a847f109a10cc0f0847509d617f20c4c05d0c5503960078009043a0aa421981e1031606ac3fc824109d60ce4008812f02660344052833705c6021412c884d08b20b5c072837b07020272052c4eb03c20b4a012c7f9043a003c00483310022180c11e81ab02e20094196863d00b203444058132804b087400787b50c060f5c3308025043a1fe40078009066223342138603047a06ac27c8171031a090424381890d7605e4365878505161c9c37e864b0e3216742cd873708ba1cf430684c91072077c289836d07ea0fdc09785c701e2151c06b80a483130874007860311160f5a012c21d0ff2003c0048331119a109c3da8603047a06ac1eb84f902e206241208433016204cc405801500b211fc1978087077e0094330c88b0d290efe4458726804b0c4c01286bb0d2e1aca012c02511161b2a012c28b08ba02c409983f5047a063412084870a26235c30685a30bea185c2f583bf03be23541ac80250e660b2404f852f028219121ebc171001e0024008821d0ff2180c11e81ab0662109c28884130266034412083d7075e0d44197866101390f5e0b8800f0012004410e87f90c0608f40d58331084e1444209813301a209040c48433002a016423f832f0cc202741eb87210d2f139c3eb466180ba1c12209c80b082505c60b881690cc1164e2c987f9084e06340d584790472121c35986df08ba087418188d1062615a427b8515089e183426a85eb11a911e63fc842708f208740c3824104c618cc46c85fc8cd3183426a85eb087918ce22e84910a1a201c2428313096613e42a845fd8cd221322f7c21d0ff209040078009066217f402c453d8bfa0b9a27dc45d092213dc26884fd09f60b9c21e83130bde23442cf86330dc21b6c35f88130fd111e60d5821d001e1fe41208603034a20cc0c384270bfa15a427c850d11b21144232870d08f20a2c3614479889e0c0c36f4427801e0024198853d119e1cbc213847911161c8a334c45908ca0dea23cc2a9043a11e43fc8427047a061c0c1800f00120cc429e88cf0e5e096439684e708a211943854479801e0024198853d119e08743fc8427047a06ac39784d908f2202c1d7869701fa19a420d841f0e4519a60078009066214f4467866902d61c8a34bc009002204bc09880d102d61fba213c009001e0cc410e87f9119a14f446784870552180c11c84270d2e09fc07e82e505da1e2423c857b876a04ba213c6eb04c61ca421386bd05520ae2213c45d043a0aa40ce88db084e07d40e6818b08661cb2213c19d0af615f43a385e9087a1cb4213818b039a07842f886cc91b7087415483130ad2137c0c5831f0d9a0784396453d8a7a1cb43fc821d048614f4397800f00120cc4120818703060aa400884e711b62376232845104a60f6c272850d0979236e29e870a91b3094c25e453d8a16148c10e800f0ff20904301850b04860aa4173825105da05340c3800906620044207851f068214f427488a291af05bc30487e90a2602c41fa813291a30c0c22e87010b6a17a430487da8ff3003c004833100e6234402c47b583b21fe213fc00f0ff609fc3da48d5848208f4243818d08790e1e39384910e5d0df61c6838708ca0df2466c1ad119a090a469c3030a3618442cf82af0516146436348cd89462332468c21d001e002419882a900e601b400a832f086a17e4286814d07160d0412d825f04761212467c4ad094a0052466c4ab002917f612885fc91971a4c22e872491930874154800f04b608f42fec6030681136e2fc801483bf12442204189830606240ef84db0bf9231e28f83b50a41231619382c68f7305bc30487b90561230e14e82ba817302e430243318206143c30a8330918315d40ea40cd85820ae414f80cc917f12740cc878288570a7c21548bd8ae207ea2fcc50d0bf122ee287810305d1150624085409173030c0b587f6916f0c7c363487f90fe16ca2b9c19b0322150a0aec57302b91fe61548433034a1fe2440c05b01cd215e26e887a887f0c0c21f480d88ba20320ebc00f03ad041e006810690630f241e68452844b0c0c1124805878a2202322c041106118be1e188048c5318a43224059855218ba016c059005921262318856820f143c083405384fe014a22bc4e708ad111621784448d83032442445bf8e361b0223cc50d08f1012e02585be8747012c1d1437d80960df2315c06d0c5522d60c481e69167108c1f6c3ed08350e261c488b1819606dc15e48af843e0bb2456c4a50a3d22ae1fa811a8aa7154c2f845e783920afa112c491087d041e08382ab0022001c1d085e7044a))) (q (ReplayFast.packedGroup 6 0x4dc0bd87428173125c28d408381061c6a059c3690875029605c82b681071c3c04186b5014a1b1414582530a6614e438e86e309f20c0c2278242814b197c12981e901061ad412980a50606095c37140a581061ad428884e9014a094c1e383cb04b21b8c29d827302d6107c1fa82eb0c2216ec2b8870110aa0c4c36c82a305a607344428242814b090c04186b507260e641cd864f03ce1c7418786ef0c760ef422e819d09220dfc0598669055d020e12c86e304e609040f580a50d42079c38e830701061b1438b813102ce1c4a0f3c1e704a5029612980a503d31c740f3c5330e1d029605281310e2d029612c86e3014a1b14139871303d2059e2488096814b0a6c40b82bb02ce030c32f40838536020c40b87b70066096c098840303ce029212dc3c9079a07240c181871049096612982578a721c3a129c24109e1093e06487b68497032416042438e2e04c4389424189ce1c5a11ec2ff0ed61e6c1a3409985fe126c04c41f78a7e12dc460413188be04c20f4c39907360e4c184889b0c9e1bfc0b341df81ba0b5a0c5c29d10f506260df87f082f30a4c4624167835606f41ad4145833a07da0a0c3030f9104e6138834a82630f241e684e70fa90346145831f058d029616b80a706b5026613481970455025e3e7874b0f910166299840f0a41009645281db0109002615480090f6a039401283ad0d05009602c800901ca0294012809706ea034435480990d59034615483ac81330c7c04c40978262002202cc2a9075a002407286ba801303440c48427043a034400787f900b20ce41cb84bb02f2077c0b383130ad213dc26c82e500120cc4466827f074a0aa404b8139076a062c1214097801e087400483310ff22334068833904fe01640ef8693072e12ec0bc8167062615a426f82a9031a090c0a083b3075e025c3df87bd06fa11ca09cc8cb0d26098c37386b906060c4c0078145026602c43d582b70272166c39b854d0c1a07ec0fa85150a2e122c047824b09220fdc42f4145828a093c16941df843a1fe40688167062615a426c82a9047a062e0c182d282cf1fe410e80d1067209fc02c8397084e003c0048331119a12ec0bc8167031306ac40b416783121a4c0b386e6831308e43494179865a0622068c059072e003c004821d0ff200440bc8603048208f440583af035612ec0c4832f02da027409980d100ba1c1a0c4c21d0ff2003c301823d0306095a0bcc059001e08743fc81790312062c3c481df034a09fc12180fd0af5077e0bc869283171fec349418982f208743fc82e501fa09fc349417983d6003c10e87f9055205e40d5823d106606240c584df0a79062612781e882f3003c0048331043a1fe446682390dce109c00787f900120cc410e88cd0d7207ac4658167116e12441c1416782f212443924059801e0024198821d0ff2005402c84350a1a059c120848504a212fc0b3821d001e002419880150bf203f405285ee82cf1fe410e800f031206ac11e86030552087400780090662005421a81890356062c02c87f90bf203f40b388c903c21b9a0c4c16703121ab407286e68313003c0048331043a01643018025065e05b4383866503121c7a0b3c00f00120cc400a87f9043a17e407e827f00b210d40b38693014a039434181ab1191059e213800f00120cc400a84870ff208742fc80fd04fe01641898435119a0aa40b381df0316096c0f4881702f208e6392819d0d71077e3fc821d001e002419888cd02ce109c2438059062606340d581798e4a234435c4167801e0024198805906260262066c45d033e0db40ef40998262039401287b508661fe410e82a9013203340a0c23d0316093c14340998012003c198821d0ff2109c09880e5014a0094154807b00f20d042b4805909ee0e941da83af013208f4066c1ab02ce1aea04cc0870866004408682390132062c09981cd028203343544141892209cc22e81410b46169c3a385a50c1215942d986190a26132c1a68837096e14bc421841507ce107c31f41418922117416382cd02821abc0648658828300fc1398551078a12dc0a08805029e15241fb82950eca1b5c00e4141826e050443f834c826303940078009066208743fc88cd05520eb435b40e5814a00942198427001e0024198821d0ff2233415480e502f206340ce86e50d8e0c0c14588b7026105e607280a5001e0024198821d0ff223342138253060605e4363828b055e1cdc2db88b70fa505e60bc82a9043a003c00483310ff223342138025014a0394129825906ea121c22e83838606234c21f838186fe0f7415b437f8b361cdc39e860d0fb50dd627387f9043a090c0c1847884b30c0c39386cb08ba0894145836909f6113a129c00f00120cc410e87f9119a009437280e50f6a10cc15486e902ce08f4121818b0766093c143809701361b7c232838c82cf060c01284e70b25039601287b5014a003c0048331043a1fe446684270d0e1a143da81790bfe0392098c23d0316098c0e6874881cb0a2c18184f9063e1dcc3e486070c221d1c3b185bb0b3e213c163852d10860d1c39d82af013e093413a80230c5102963da8433001e002419882a90022078427580a501ca04c446e86948263039410e800f014a002419887f9119a10cc0f080250f6a04c4393869704a623641438397012e026c1ba837c8263109c0078009066208743fc82a90866) (q (ReplayFast.packedGroup 6 0x2224275829b06960af40f181df00fd132e44480c300fe205a1f9c72b0bbe1c1a14ac50b052a05341f982ec8977209c0ab870a8697059407580ef01be0cba126c695049a13ca09cc4f90d261cac32387150df21c9427484f308b609cc2488551096a12dc09c88650996063428a87e70c0e184430687630b7617ac3fa834b0882105c20c8095106904e637c864709f202c4064867f0612100431986070c2218343b185bb0ba21fd409c84bb07bd197e26f84331162211a31fc4e90d1118f63be83cc8273056c09c463b860e2272319c3090ead18ae1fb85168c5313a40ab460180a202140f186b88bf31cbc1e5850b030a0b9a2ebc3610d2907fe0ff86d28b8313ac3004255853a13a43b087b705a6029c01985f9019d07fe3ba829d0576032415c803309d21d843d782d30bae060c0ff8255116a11942e046198526180e07c842c886306bc21845ff8f761a022fec6a70b9a1a022fcc7b7102e060c36045cd80121eea208c4110b9917de290850b0d3917be28586d28b9b129c29145578aae17322bdc50b0a41119e0b787b905620fdc428420788ce07741034099832e09bc1908323104618142bd859b0b2208a404c855a8bcb13ac0ee875c832b181415740a582b2053c2a281950149171635d81b10582032434045a98d7616963c083cb05820aec15083608b33032437f836105810f0e1e283c30a61164e0da879682cf09cc0b3457b85fe1d4a255c7210e3e139c25584f2829b0b9c0a682ec868301ec1a0444d86e21132227c8050a0214b2204c5310a5e140c402414d829a04221bdc0cb107506ae14e82bb0572030c06581ab0b910d7639682570e4a13e4227403f85de141418f828b097e2154408875b096a16cc0c8819b0e8e16ac1ae803f085a0b7c16e80a3000507961bd81e48293142c06082ab01fe21b4176821f04360524094812d00e610240094553855603fc4578012882b09cc20a8475097e08f42da80bf051e181425b84b50b1a16243f18219013115260fc801d009d151e0de85ca8a7b1aec353828b097d00e602b803884e309c40ad834c89f70c2427d453b817a1cea27dc74d05d513de461877d07950b3614e8814838302ec05a8645038100fe01f80410599136e065877d0b9107b618181ec8997230c2b544bf85fe1e6c20a414982920d02213c103084d12ee1b4862e867f02540ae4295853a1d7a03ac1330a460ee403a40d7858e0b2406b864483830a54163407f838606bc2f0403986e2070401c407d83ba13ac23188490f410126023804900fa01fc04181e7067d0dce0058372862f1f342ca87370b5616dc18b44ab88ca1c1212cc4d309a20962251c2a304c601444234485833a204223cc5bb0b3e116223ac2ff032e1dbc20a445986020f9c1ebc3d7052222521f3c26507ba0d241f3834e87170bcc1c5445787960af222ac24f0d0110fe30386110b5616ec18b4435811e057218bc505051a0bbc0dc8317026a057418d8093068d0cbe022832e87170e2c3554427881204b220ac2ff04d20d1a209c0c70bb50f9e138882287bb05640ad854487af15cc05243c1872e1e72021c3c10085029605282ae80e301c409943cd85760f2e06180cb0bc10f26285851e86ff06040ea42e381fa13ac151889f04c6021417181e305a50d860d381b70bc103e634d80f8805b138c0ee802d06fd0b460ee82d110e20d8416b42d983ba0b621e3c49b00d208ba1dfc1c108950ef60b98163010900e60638038877706d43d243b38956128c2df431d863a099c1a343af8016004c00a85c4875b031c1d2c0c10bc10e6e21d878d07bd0e6632682ff05de1a9c1cc86d8865f017404242d180aa077416882d7041621f419780e6805b118c01643998fe6098a1cbc0b70ae5012e22c804b08a10e4e25285be87170e2c18082ef0ce10e2e36782f70ce5082e27181dd08aa082c1b04383890e126422381b50d4d0dfe0ee887106c30a9c1b041b3854a06ca041c04700920b42012c08300490026041800881cb020c07243758106109a16cc08305b1068e04181a286db020c414400b8106002a009c08300250d6e041879283af020c0eb43398106180a00ac08300290cce041863c8663020c199432f81061e220b2c08302c909fe04187ac84c7020c1c5425b81060cba042c08301090586041816084b31d0415742578e5a0c0c37342538a42231c28f8059080a193c252866a80a7014c2f0424d88ce119434542438b320aba120c5070a1216fa0f4c45d087906e618d81b883cf0a8c16b41b985de0d22041c71b0106079c38e41578a6613c209bc0bd0f3904c617f873081071c6c38b81310dc6020c12b8878826313e40f481b90e26124428a86110b7604c4350826f03d204dc3e786c4826307a409880830e3604dc36281b90e2612441e483cd103a1b5427f85150c0e1d1c0ab41b983d2020c09881b90f32020c344871a83d3020c2b58303060e1ad440e86a08107020c34741578e2e115c0e68178826304c418f81e882631ad4041868f02621c5c12086c50ee6154c24881cd02ae1c4a120c2410e3504c609886b48483020c34781dd08ce20c2098c13103d304dc362415788c620c209bc0830d1e0f241e6871703ba115c38d413182ae13e4098851707ea1792098c4f90c0e18443a387630b76167c2f8852d0f9e223c39d824d04ea008c377863b077a0d242fb85f1013e) (ReplayFast.packedGroup 6 0x5c32386b901c200ec18f809681c31f1414580978a2a1b2202cc78b0e49014600b80510712209c33240518f161c1a00bc0510956005c299877b09e1014600b84ab0a6601444358017095614cc02884ed01c21b4c02c84850e490166369853302760bcc02c809682771b4c29984ed02ca1c9402c8157035619fa070c8cb0a6604ec070814b0e4a19fc0ce80bd056e1cdc2db859b0aca153413987ed0f9e22143d184cd04ca00f40ad83dd0aaa15dc027800103a9055e352866509e2137415c877d0eea151a02cc05909b2055a0d5c19904d20c6c22e84950de216d42db85b90b1a15fc2b2826b045e07ec2678067074e013c2ab83d081c314cc285813b0a42147c4638405037a038414e81ab094a004c0a682330ed906ae2578481035506f611384af090205940d5c29d05da053400380110152179a0b2c70d10ee1ae204bc67702ca06ac29080970a3d06ae28385090c9d059620584ad0a49052e17785ef0a660c0417f8252812f1294202864e80a3014404b81e50e0d025e25580170a6621d404b40e18d320b6c28583c90bee231c25280e08277103c2bd40e1880a1f2a04bc4730da101462558629002d00e609d815c8033217442d40178956006400b84e70975006627c801700321a34139823908ba22243884019802e006401c403b89f2181c30887630b7614b43fa8347069212dc09d827502b900e6273824c8033005c255801900a200ec181830705ea0c24369809701c205ac0c586990012104c0b283f5029601242ed845d03fe00e43594165801204cc096806f01fe176a070c66d035619aa04bc491111207fa024c4f90a2609cc2a884b70c0e184430787630b7615c42b2834d099e210c04a815d007a01040fc403b84e613e41a385b30b6a16dc3a385ab0ec605bc304857f0a5a1fd431d863309921f2428b848b096612dc243849109820fd41fb803b0c8619f437a86a30fc6025c0b286d300921b1c39d8397111d01262738345009203820b2c3c110210386255816b01c2021c13182e30a1e14340978073075d038637a86430c5d025e07080968077139c01d40978d8e07fc37a809681c3222435b824f0cf901460288303060e0bd418486550ca61944369829d00121b043f881bd03da178a028c27309f2139c1a385b30b6a16dc3b186090afe14b43e484b3090e124426086630077117c217884b1031006613984f9002e139c255831306360c7c3698019007a010401d86210c5a0a8c16a82d31112037c06e81e303c2190c2d8808502ca117402881f901de15f406386090c66189200cc31b0da60c7c00b801906060c1c18480e10cae1aa40c5866e81c30c6c369831304e613e427383450546038402482d505a6222406f81cd03c6021404388230aaa07fc248825508ba08941fe83f704290956357818b0ce908561908323029e161c18d82731106201441b84290be617d423e85e90429089624885130c2215c42a441ff8d6e062c33e40e18546195412a82b88033005c00c80e0825705bc30482af09162142070c31f104e1b0a00cc017095600640ff404d86ce0f7a00cc31b0da60a8c1918321062609cc273834500920b5416981e303c2006444480df010a021c026813904ae05741fe84970eb101361ac86f508ba089200cc323064209cc32c813900320ff424b875902ba023c406804c80330d140248659027219440b0831306361b4c15182d3039a0b541398257010e021407080fd0bc600642be8885009b198c3b8865c8033006432c84f90c12013431d85170162194c1fa806f0255095e09c84f9004e16d4304851709160fdc44141ff86361b4c151831304e613e400b84e709560d1402482d505a6078c0f081ff0caa222406f80dd02ca1adc2ed849108ba18043f380ef079e00d41be86b283ff07fc413865c84970c0c1a787a30b6a066c23341ed801a07b211cc52b0c2613320f6c0ff0296229c096807300da09fc28780c08297101c20680c18aa6143400940978c321b4a00bc72d0d26005c06084f9068a09cc36486470e2a1be435c831f0516095c0f687d30246025c30885b5096a125c28b816f07ee223c15883970fc50306364866504e613e406081670f9e025c39285b5093218243528633037e092c33f40c1861215ac0c5867e809b18242458466802f1a4c00b872c804f09cc1328701069e0c8c0ae4017847210dc00b834509d2012425584f90cca191c38a86f90d7204e412b84f30cfe116c0b580c101d603bc06e804d02961a9401386d3051a215421f88110b66145c264848b0322158c1fb85c2804f05ac00484a30b96143c286802700160d762068132829709cc31d8197117a1842060c4e90162031c06085cb054a052c35280090fc21b4a0a5c26908ea065c18982b705a6052c2cd42398d261cb44658017068a1ae4392823904ae08941ae84910702146209cc4f908f2184431940178f6e0fcc34988cb053613a433280c90196030c00b82d3062604e439640178746206c00b43a3839a13e41d186470e2a1c9433f82730922224420086330fce1d6425b8611012a0f742b885550a910e8e184889b030617221c4c47110de017c26e83a3071117463cf8688874b0e9434044138182104a12fc29b0ba213ac0ee804905a60b5c45280dd0cbe012c12f80850f161c241b08469112d174639585158f621c1a265c3f309d6012444487090996)))) (q (q (ReplayFast.packedGroup 6 0x1a9c2df83e5082900760138017003a00ec04b85b502de1b6402881370d75025e013801d012e00041a3826f06920564049803b002e1b6432586fd0d4e14143e886bb051a02f4158872b0b2a167427581dd0b561d8c16f852d022603dc08784b30986131c402875d07560da43934097821a0bcc33b8097053618c201dc01d0002005c36c869505e609cc1a385b502de04dc00e86d905e6009c2558017068a1aec14d803b099606ac393403986920d1c0498038816713ac0594097868a025a05bc3c3089d02ce23182d0814b13ac16c409989ba082a04bc10d0715020e0b98880810314e427a4071853610aa021c01d005a000400b84ab0086009a02cc24f0f6e1dd426d40438a160b0c28886fd0c961a54340840f049e1aec02986a705fe010a029c64d06ea098c1d687f2808709cc1a385b502de007c2db857f032e11d425f823d03ea02fc14781f6804b10bc1dd401d8546005c01380430002009c00e80170b4a1aec05e80490d4e1cac0eb864d0546077427581e7004a03740294049826209bc2da816f056e0ac40d081230ed500761518017003a010e1808305007500f6297840909a2124c059403b8d4e18f435d401d805a005c00e82a30a161a543538273068e16d40b785cf0c7a1aec05e82b7031a1efc42284a90e560fd4217885307bd0076086801700761edc065801d066e1dd43b68227054619341e58735030e20ac14a403b802e1a5435d80bd08e9009e00b8666803f02dc14882b0803b0a8c285867b0f6e0b9c3ba80830eda032c0c2839d0212020406f86370e69000618f831b062600b400b86d90d960a8c00080590d29006e3bf85228003005c333831b0db20c7c365803b0d760a8c28587190c961bf4326831309560004340840f05d205ac07f80fd02060b9c1068019010a021c411801b004e16d40b7860b016202fc3f980990d4d006e17f83990d4e15a41d640198442088c1d685e100e216fa000c0170cce0c6c36c831f0d9600ec35d82a30a161c6432586fd06420c4c18080bd000216d42b6816f07ae0adc1ee81970f7e1a9c174884501e222aa000c0170c961c64333831b0db20c7c365803b0d761bf423c85d5017a0c041398323064211641f3834f0b3a159c0ad854f0032036c00080a30a020ffc1ef83a9023d006600b866706361b6418f86cb00761aec32587190dfa09cc180834f02b611e42ec832306420004293804307c5000600b87090c960c8c190871904e6199c18d86d9063e1b2c01d86bb06020d3c0ad814f0b0e1bf422c859b0b2215341f385770aaa165423c85d5017a142c00c845d0e561c9c00e8049000207540f9801f00360f7c3d983f5007901262bb85550c0a013c2b1837f03e500760c6819710c212a43534019864209cc18f8019009e00040ea801c807b2114353403b85460c4c28887b70bf20ae2016c0170e5e038400b87190c96012418184f9007a00b4365828b0f8a00ec0a0838701ca1caa016c01701c2025c353864d009200f40528141070e06d439581dd09d6118c01688a50fbe225c13b8084814b1c6432586fd060613e4303861100761d8c052852d02471c9c39584b30bc90386070803c81cb118c217838281c30c6c36c8017063e1b2c151831300b1022e004864d11760b9c436821b043e17840b085bf00de0d7202cc5c10e55012601e8017009201640454097860e09bc3ee863a8117192c38c866701161b6417a803b0b8a18ec353408b8d02062c35d405989f207ac00b8309080218cc27d86070c22056c0ac87470ec616ec295852d068e12dc137872b0c961aec33386a70a8a15dc02886cb00b21b640bc829303a606042fd405983621ed41e582c080a30d1412f4049807a0c7c00b86bb0cce1b2c40b877506c100f600b872f0092005c02c8695060613e400b8701024609cc2d985b50b6e16ec1e284b5096e1d8c304857f028218cc17584c9092213041fb86fd0c96171c1c880510af2210c01e885d00320de414584d680b3005c34a827306460c8418f831b06260c0c27c801709561bf432587190cce1b6436581390d021cac028815d0116021c02c86a7032e1e5202cc16b0c9a098c07288070a1e16fc2068073075a04ca028c273060613e41a785b50c12122c17584c904960fdc05f80b70fc615cc0954049802e1cbc00b869504e60144024403d807a10d2028c0170d76199c3958059012e0c1c17a830900a1025e00b86bb0e321bf427c83470b6616d43a385ab0c1218cc31d84c90f920bac340805108aa0fdc06482890c061b2a02cc31306360c7c36c86cb053a13ac16a82d301ba078403f84568093005c25587190d761c9c1c386670e56117402c830705ea0c2435386d90d021734127816b00121b2c18f804907ea22e404ac13300de178202cc45d0e32192c13984f91122059c3e487e7096e1b2c30884eb053616ec1a3834f06260c8c04a82d3067e208c0e684010aaa0892028c6bb0d4e1b642fe8188802f005c028846d09561b44028805911121cb202cc01700a2016404b828b063e13e43e28889060611b438a8647007618ec0a086890d4a121c2c940978ba2038202cc63f11121b22028c4ab00a2005c29988790e0e11c4368405180a2025c02c8016812f005c04b878b0e5902962dd859f068e0d2413a82670149025e00b8097060603863c586b8812f005c3c584f909221f2430387630a56) (q (ReplayFast.packedGroup 6 0x1f0c16f852d08f605f40508002813f01d40118327085a05e43e1852d013e05ec37d40a3838e060c0254095893e08bc1d4844081271b7c41386e681231264188851a811f0cac16f813f0a5d022e12d8540811314cc2554087802210cc45140778c1a223203ac32905ba09242964063856a17ac02cc4d503d1014e14587c480a3070c0d78362809b12b41c940498bda1d443a74043891a10f201fc3b30d4d00f61fe80b8807313f431540378532196a012c50d0049003628688ae800b003400285e2805b10c403f844d0bc1009624082ec803b00dc1af401b89d220aa00cc0cb03860af200bc5d70581000600080250032006c00e85b30b6a16ac3b1816f002e1b6433386810d2a166435d82ef0085007600d8019004a007400080170d961b6401382ef03720d1c18e80930071006e00c8025003a0004016801709560d1436586670d0205ac207802700921a9c09885b502de0bfc145850b111e0ac40d080b10e4e109c00d4019807a0d1400e801906760094000802d002e12ac36c86670c9a1a04149850502d6103c02685b30e8e16ac3b181790a5a0734259803f019204cc09680f105be0b84178820d0d4e1fcc3d3803b10ce03ec11b82610109013636c831510aa1aec0648133025a1e9c039803b10ce040411d883d0b7d0066012801d095600040168017007a0d14333868102d6103c00c853d00930524004803b875a025200cc40f02d6142c14e88b9019200ec1738523084e0afc0458019030a226201ec01d002e1b2a01dc50b053a03242918133057e04b4018823b01fa0d0403a40258076007400080170d961b6432586fd0e320a4c28282f3007a00942d985b50e8e16ac3b1856d02f210b416e82df108214b40bf80a308f603dc0e985750aee161c29f858507ba085c03383ff01760482012c03d00761b641798017003a1b2c0008315068e0d241138025004d00fe00b803f0d7500f6000803b0db214141798273068e16cc3b1852f002e0074365874707c210b201dc03b0b6a05bc00e80170d9600f405e83010e7500f600b86670d7600f418286a7002e13da01ec017003a1b2c35d80270cce000401d85b30ec616e42b285b70afe16d42b68747009a1a9c05b8017095600b408680530e4e11741398837053a1bf432583c30a1600f405880b501760afc0c681f503f6073c322808f012202242a184cf090e124c29187e307ea140c08e83e90a5d00f600b84ab005a0434029872708ba01dc13985a5053a142c1a2803d02b601241fa8523090e133c048808d03f604640c680f10fe201441764049810e046c09080f100c6023404482ed099e07ec10d8487031a0a1c122403d88ba1bf4325803d00910136000803b0b661d1c00b801d0d9600b435d802700ee09cc2da858d0ada016402680b782b202dc20c80d9028502de3b18747027e04f43e082c880b30a74285815b00ca016405882bf031a09ac1148487041a148c17683f501e2047202cc50b024204641fa80f10a460bb4243882c809b1bf432586cb0b661d8c1e18747029e07042d987630c961bf401e82270e561b2c2da85cf00b2116c22e8727009a10bc3d484490efe025e083807e80b316dc2bf818f00b101de13984b703a21dac16340598dfa192c2d98763078616d42c682db00ee162c04b85b30ec601642044097871e126c0348219045901662d98763082e02da01ec3f907fe02da01dc00100760c04098834706921c04012c15904ce09d418080bd003a000401680170d96192c38c86a70516189c39d83dd029e16542cd859f0aee1d1c3b1873d01a2009426283e10a61009634a87190dfa1cac0e9802502f60604393883f0a06135a01dc03b060a043400e84ab000200b400b86cb0cce192c37e87190d761a9c013827304e20d340888115022e014c393845d007a187c30b861d0c3615c42e78565106e016406b81d1096e025a06bc15901ae14042af85a081af105c02c85a0807b005c255802d021a199c029872708ba09cc00e86cb000200f40e884b70a5a134c16385a30b4e173c2a68565012f10e41ef403d802e12ac016810d0cce014c393845d02b2007436586fd0c96000402485a30b9e17a401e8417016e01661b483de80a70a7428587e5108a030c1e58405043a0532024c6fd0c960124297840909a20da4249839a80931c6437e864b082e0122028c21d079501260a780b706d2124c1ef85d30e7a20fc21d819f09aa035a01dc001002e0d1c13980278d2a16a4333401d8002009c00e8049007616cc2da85ab0ec605bc02880530087007c00b86d90c961bf4282828d0f3a1f3429782dd05be02fc0be804280a3005c340824f0d7500ee024803b00a2014e17786d8804b118c0124051800200ec024801d002e0d1c13a826700730d2436c864b0e3200e201dc049004e007400b803b00a21aea01dc03b003a009c0008017068e09bc2e286a68093009c01d801d000200b400b84ab0a161444340824f081e1aec02986a705fe0124058872b0c9a13ac0ed834b0e1100e60ae80390a0a0a3429785ad0269014612780590ced00ee01d801d004e000400b86d90d2a192c37e87190d02141412786bb05de215418b828d0b6616d40c8819b0b561d8c0b782df0a5e007c021c13f067900ee00e8027000200b400b84ab0086142c16d85110d2a192c37e87190d021174127840f0e4e1aec41780530822) (ReplayFast.packedGroup 6 0x13e437e840100a6020c35d80970db100be050845b014a00bc36c8065037e11241b888631029019621b86fd0d760be406887370c1a122c032402f89f20004374802f0d02014c16686ba805f143c0b8818b020604bc017806d0165025e04b810481070bf4193851b0c0e18442d5856f010608ba048c0450e5e002c00086e902ce0262034c6bb051604ea00ec4310eea046c00e8104808b000437481f103de116c0e781d100821c2406185bf008a1aec034872f02ce1282034c28b0b7e11dc21b80010dd21bf427c813b00a6029434083b300ca1b6410f80c10269019627c828b009203441fe83f701ba1652022c45b0e12030c2df80450e12116c01687750ccd011623b80a10dfa116c0e684870efe0ecc23f872f014a02a4022837700ca1a0442b866680cb13e40208311080202443c1860700d201940e587630c5e0f8c162852e8187028400086e902fa0dbc08b872f09f2050c35d811b08920ed403f866702ee030c0c8814701d5050e14580530d02060c09d80a50766216209dc49902b61f6206ec01501b904de0d680a4820f041c35d412b85260c9c3e1411d82860292083c1210d6503ee0bb816706a900a601486ca800b051400240f382ee03ba04dc17706aa0d5c19a812b0136052c1f6818c81bb0de42b140a58d4e05940b780a281330624290402185fa223430386110c1a15bc2f580208107019c03280238526008a014c6670d2a00a40ac407d81ee03cc0784037851a053a011c0370045016e02f80ec805303ec0528029023a081402a805b009706cc08c4029814a00a402d820101320462014c0fb0036054c03d80290106069c0db804a8053054c03d807d01f6006c0b082d701ba04dc0d28107005212f41d0848307b6055a09bc0fb02c2006c16b80dd02a601ec025803302e603ba025c137027612f40254161854a0a9c271815302e601ec07d801b0096058416784bd01ce00cc09b416182a605cc052835082a70294095817706a1052e0ba81850329051613d814a805f04b4017812e828306ec0b041058142111a074c2ab02aa041404240b382820552047c28b028a03a4165408381860374041407d8166037403e40218ec616ac17e84f9092a0664136845d10d2097445f82970326025422086f309aa02344208021011e20140cd802301ea0fec29483ea81eb03d407b819e828f054c20d40898536006c272408180f2051c1db400b80160224040400b8016056600086e8808f011c0ac4023808e008a0cfc0470e71066e023855a81f3011c07c40f1808e168200ac0470721004e02387e28017002c12081670335002e283850901e2110c25380130016005400085dd033e207c29a807e833f03c426c85090a0e129c00580150952147415681c5110e1dfa078c5090a0e067c0d184a700260054005813d01e1068e0cf80890a12141c26f844b088e149423583b106e5067e12084df0a121dfc225836f0e110596000869e808f1c643818165008e067a0b2c71902de05920cfc4f50e310446088820883370604292415985f60562047c505011d036e0b980da832b108c2554191883e12aa0c7c4210955063621284aa82eb05d4255418b880e12aa0c4c405095505de0bb84aa830f1074255418587aa12aa0c1c40d0955060620584aa82fb0f4c255416b82d612aa0bdc40f095505be29c84aa82cf14dc2554117894e045a0b2c0010dc1056e18687c681cb03942774135829204d411f40bf8c1615cc05f8194813f14640ad40778e6e01da024c28d05f213fc2f680490486181c3a385ab0ec6027a0b1c2a703bd02d608880b482c311bc3aa408385361e1c041814b025607f4073415d85f2165a0adc54b0569006614d801882b300dc0114157820e006c15284e482a30a340a8415582460ba20a8c0bd029f0bdc15a410f821e045440082d2829b035c03a8163027d036e14187fc8023004410e80090299001600280da806b001401a40d7800a035a028c00500a1022e002808a803b001400e4075800a01d2052c0050149052e00283bc816700140594149800a21ca08cc0050231050e002836c8283001430a413f800a0d6a09ec00506bd04ee0028364827300143c74137800a0e7a09ac005067104c60028332825700141984123800a096a042c0050109008e17d802281e302840788448814703942784029814600a2090c827005102d605a8028810f021c014411f89da00a208ec207005101f603e8028814b02940144099813200a2059c0b30051012e025802882371ea40144119834600a208bc4450051045642680288227078c014411183b200a2087c1e10051042e25c8028820f10cc01440fb83ba00a2078c45f00510396273802881c3118c01440b788c200a2054c45100510286217802881031d9c014404788ca00a2022c4530051003e17b853a800b000431a8045001e011c32087910009018605480a080531cac33280010dce02dc38f81770c920d5c1aa82510052021404d88b3084900a60bb835506ae020403c815502a2108c3c8802904060e1403040db80ea0d54141825a816f1c7c29c80b680070abc2828002806b138c30a8035077d036619682a305cd035e1ab83550502096a068c28d05f20aba05dc4990d2102e60618802816f000437340b580be11a410440a187e2042a03ac35706a605cc12d40238a0a0b7c3e180f301ea1ac2001c0750046))) (q (q (ReplayFast.packedGroup 6 0x1400a802d020e00040a4800701121b2c14581770d2a035c041802501ba1cbc09184f90f8a01b401180db018e061c01b4007800a005401686d900521efc0838131000e1cbc17c807701a1001e0028001029200ac0028015005a1b640148107000205240bb8131007216542cd87470b561cf400386cb004e027c39740078052001400a802d020e0a3437e8131064e003c00340298c961bf40028015005a041c000814902ee00a434a8327004a1cbc1c3810d02b9011e27c81310922144c308860d0b3e17ac02c82b2808302a40614037825a03dc039806f01fe040c2df80110bc100ae0b381470dd900560498666801f04c42498489051a0bdc2828005064e003c09582470029009e0b3811c802b05fc00a40118a1a0042012c167017d008e08980b30a1e143403985be8043021402982e4800b024c002401782160982002c7090242001427c8131002e0c442ae860f0aca18342f586110ade192c37e849500460664136845d004221a41358193008208ac04a80cb096e08642c585bd07a1008e00b800509f204c400081490d2a00a401181070cce1ddc0bb805f00aa01142f083610221008e1458080800b00040a4872f004600140f5801702ce04cc01386d90a160a742bd83c9012e022c0128079024a042407582be804f1cbc00081490046001400b81eb004e0b6c333816702ee01d407d402782ce0a6c04d80ce8047005c083830b000a09b409881990e5e192c37e80010292125405e80270b1e08ac10680230d9600ac00b86fd0c9602f4098849503320c2c13680270b1e08bc033822b04d602ac2d78505051a00dc10782130422011c2cf80f5065603c41fc84170ac1008e098849503320c2c13680270b1e08bc033822b04d616bc22e87ff0516160412c814b0b3607440e7854d0e7a1fb414b8023043216242aa804e80571b6428580d8804f1cdc0314005800a0ab4013400580521cbc00b8131020e0684185828b017a0ad42ca87470d2a00a433380010292059c0bb800500b6035436c40178002052408b80010292015c00b81eb0056199a00bc01700af192c37e805709f204c424a810703420c342ae86110c1a183c2cf856f0bd61594030826d08ba03340c982970176010401087830456025425b808d00d608642c1855880c3041c0d08511029d015e0008149022e00040a4803d0e5e059c0a380b90a4215ec120817d0772018200bc0c10f02005a021c09300ae010a00bc5ff0ed2005a011c0230261020624e80bd0ef21d44450404380ba012a018c6090bd2010a00fc0650186029c07e80e9029a007a003c2f7033a17c41928007039e052c21e825906d210a400a402b826a032415d88c305820a7c040802b0062039c096801f07de02b20a7c10700521fac397400d85560032063c0c70749053603785e0813b0214197809c80c3051c0968061025d025e1e488c7012d027e0ce845d0922027a0a4c0930dd102a607e80a882270aa40a440af820605340978123015e0b9205cc1470a4901f60b180b902260cba011c32700460dac03e40cf85720aec0758033019d0536036812e815304bc05482e48297067439f889282930244008810305d904a624184bc801b03fc00640ef80ae031c077410d8c0e18442cf8002819f043406740d3821a034a084c10d0211007e094801e825f04bc00f414782f6007a0a2c183003d050e0c5801e827f057c00f406d80da007a037c06f003d031e063801e827705b400f413582d2007a062c0c5003d0326064801e80e701cc00f41038206007a093c127003d03f607e801e81ff03fc00f407d85f601f2011c2fb0045043e152810e81570c2c055404188ba0102008c2a9002100be050802e826706240b386f680071d8c2d5828d05f2000c3a7413181261c9a004c3f50802002400f412d8266007a08fc05d02ea03ba051c403079900b60828775005a028a007c1790c46003a08dc185071903de096801e801305ac004401585ba0b7c10b80f70029032e214848f087901f616e8319041e01f201dc197007503060498694802b00542c540138b2a181c00940bf81060d5a030c061031d027e1878401017a027a055c26d032e0f1a01ec171003d00e636c819d02a1007e08d86808027007c01c803d091602fc009405581960154077408982ee0302028c0a10016205c3db80890156014208dc1210cf1045e0b7811e807713e409d400980120eb43fb803a81471784049c093014504062838100812700040b7809280eb0d5c1a1825100e902960a680a4820b0dec052401180220292080c8ad014900d601a80a481af035c05240eb844e1d12026c04d0149003600680a4807700ec052400980120292072c1490149038e40a80a481bb18e405240c3827e0292060c131014902ce3fd80a480db01b405240af846a0292054c2310149029e13c80a48133087c0524097844e12ba037c06f0149024610e80a4810709f40524081844e072203ac227050901ce03980a480d308fc052406585020292029c21b014900160028074808b03b405380ee808309b436e402f838602dc3aa402d8efa0292003c007005a116c0b780e4805b00040498007800e1174393401d831206042df400783e207bc22d81cf00820b0c02283950742024428884f90e1200bc11384990962014c0348681086200b42ff801d000e0a841ec8101015e02040714053844e) (ReplayFast.packedGroup 4 0x1a5414584f902b200ec3e2802f007a199c01281450b7e02642868011018e007c0068068804b00dc01280c7012200b4034401d820e1b2c34a828b09f21bf432583e5003a1b6417c83270076004c3e280490e8e16ac001802187fa10b439b80f9101d007608386cb0d2a0a2c27c81590a1e00ec3e28021007a050c01c810301ee01b400e8154800f1c240ac866702ee001c011802700be202402280d2801b0034018402580ca048c0204007807a009402f804501de04e400380b48043050c010402b805604140384021820602bc09d813f0246008201cc103025d00060518000806b0144000403181ca0002017c03f000100b609b80008057038c0004029805e0002005c00b0001009e0a0800080330064000402581c20002011c0a10001007601a8000802f02dc000401580fe0002007c77f000100262248000800f06a4000400586e200060498005002a00b40838001029205dc098800701121b2c00787bf003a008c3978009004a0e1c22e8047006202c438485a30afa00dc0a28143030e023c2df81cd0a1a0264008801f004e0b9407e8127002e0272013c11f0245009600280010292005405280068047059c0a380b9015e013200ec005002a00b400781070262027c002800102921cbc0b3802302020072011c0010292059c00286ec801f)) (q (ReplayFast.packedGroup 3 0xd4384815900020014003872f0006199a003c8170f6e031400a40058e1205643338001008605dc07680df008a005c00484e1023201ec0038005027a04a408a40098002010c0bb804501e6005c011800b01a6001401980088017000402180f302ee005c00d80ef018e06cc0258115010e01ec4104007865e046c0424003858600ac18884f9053604640b980790032006c00b805d00fa100428b86070ec6043c09c400182b200040b3800b0266003c28f40018e12000c333802910c60002001c72f09f21b2c37e864b020e0a2c0038695001a1b6417c83270076004c3e280490e8e16ac00183f70041003600e81070d96) (ReplayFast.packedGroup 0 0x498001000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2375672 : (runProg 6 (evenMask 217) (s2375672,get4 s2375672 0) p2375672).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h42 h43 h44 h51 h56 h58 h60 h63 h64 h92 h94 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u44 (R u43 (R u42 Z2224 42) 43) 44)
  have u36 := (R u44 (R u43 (R u42 Z2225 42) 43) 44)
  have u12 := (R u44 (R u43 (R u42 Z2227 42) 43) 44)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s2375672 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1012,(R u42 Z2348 42),Z3861⟩,⟨(R u71 Z330 71),Z1222,(R u101 Z2736 101),(R Z3977 u60 60)⟩,⟨Z632,Z1512,(R u63 (R u57 Z3116 57) 63),Z4100⟩,⟨(R u1 Z827 1),Z1850,Z3512,(R u1 Z827 1)⟩⟩,⟨⟨(R u1 Z42 1),Z1060,Z2485,(R Z3895 u12 12)⟩,⟨(R u1 Z392 1),(R u121 Z1271 121),Z2784,Z4007⟩,⟨Z678,(R u63 Z1562 63),(R (R Z3207 u94 94) u122 122),(R (R Z4150 u48 48) u60 60)⟩,⟨Z882,(R u101 Z1901 101),Z3572,Z882⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1126 u94 94),(R Z2567 u58 58),(R Z3926 u48 48)⟩,⟨Z467,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u56 Z2860 56),Z4037⟩,⟨(R u7 Z723 7),(R Z1604 u127 127),Z3321,(R u7 Z723 7)⟩,⟨Z909,(R u37 (R u7 Z1971 7) 37),Z3663,Z909⟩⟩,⟨⟨Z190,Z1177,Z2676,(R (R Z3953 u12 12) u48 48)⟩,⟨Z531,Z1473,(R u121 Z2941 121),Z4068⟩,⟨Z788,(R u101 (R u65 Z1698 65) 101),Z3388,Z788⟩,⟨Z958,(R u44 (R u43 Z2177 43) 44),Z3756,Z958⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1020 u92 92),Z2365,Z3874⟩,⟨(R u7 Z335 7),Z1235,(R u56 Z2754 56),Z3985⟩,⟨(R Z647 u69 69),Z1516,(R u121 Z3137 121),(R (R Z4111 u36 36) u60 60)⟩,⟨(R u65 Z849 65),(R Z1868 u108 108),Z3521,(R u65 Z849 65)⟩⟩,⟨⟨(R u65 Z63 65),Z1097,(R u57 Z2493 57),Z3899⟩,⟨(R u65 Z418 65),(R u121 Z1279 121),Z2797,Z4017⟩,⟨(R Z699 u94 94),(R u63 Z1568 63),(R u63 Z3231 63),Z4156⟩,⟨Z894,(R u37 Z1912 37),Z3579,Z894⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1145 7),(R Z2591 u122 122),(R Z3930 u51 51)⟩,⟨Z478,(R (R Z1364 u28 28) u59 59),(R (R u56 Z2880 56) u64 64),(R Z4045 u51 51)⟩,⟨(R u71 Z739 71),(R (R Z1629 u28 28) u64 64),Z3328,(R u71 Z739 71)⟩,⟨Z913,(R u101 (R u71 Z1997 71) 101),Z3677,Z913⟩⟩,⟨⟨Z267,Z1193,Z2683,(R Z3958 u12 12)⟩,⟨(R Z594 u108 108),(R Z1496 u94 94),(R u121 Z3029 121),(R Z4076 u60 60)⟩,⟨Z796,(R u42 Z1729 42),Z3445,Z796⟩,⟨Z968,(R u37 Z2291 37),Z3776,Z968⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1028,Z2375,Z3879⟩,⟨(R u7 Z341 7),(R u57 Z1245 57),(R u56 Z2764 56),Z3993⟩,⟨Z655,Z1520,Z3158,Z4120⟩,⟨Z866,(R u37 (R Z1888 u5 5) 37),Z3531,Z866⟩⟩,⟨⟨(R u65 Z67 65),Z1105,(R u121 Z2523 121),Z3908⟩,⟨Z440,(R (R Z1311 u28 28) u58 58),(R Z2803 u120 120),Z4021⟩,⟨(R Z703 u94 94),Z1582,(R (R u63 (R Z3236 u59 59) 63) u64 64),(R Z703 u94 94)⟩,⟨Z901,(R u101 Z1936 101),Z3613,Z901⟩⟩,⟨⟨Z178,(R u71 Z1163 71),Z2642,(R Z3939 u12 12)⟩,⟨(R Z490 u106 106),(R Z1388 u92 92),(R u57 Z2923 57),Z4052⟩,⟨(R u71 Z748 71),(R (R Z1653 u92 92) u94 94),Z3339,(R u71 Z748 71)⟩,⟨Z922,(R (R Z2033 u36 36) u48 48),Z3710,Z922⟩⟩,⟨⟨Z291,Z1199,Z2693,Z3964⟩,⟨Z599,Z1502,(R (R (R Z3101 u92 92) u108 108) u122 122),Z4084⟩,⟨Z800,Z1754,Z3460,Z800⟩,⟨Z977,(R u101 Z2317 101),Z3801,Z977⟩⟩⟩,⟨⟨⟨Z35,(R Z1049 u5 5),(R u63 (R u43 Z2401 43) 63),Z3883⟩,⟨(R u71 Z368 71),(R u57 Z1253 57),(R u56 Z2768 56),Z3999⟩,⟨Z673,Z1556,(R Z3183 u58 58),(R Z4126 u60 60)⟩,⟨Z877,(R u101 Z1895 101),Z3566,Z877⟩⟩,⟨⟨Z87,Z1115,Z2560,(R Z3916 u36 36)⟩,⟨Z457,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2845,(R Z4029 u51 51)⟩,⟨(R u7 Z713 7),Z1591,Z3309,(R u7 Z713 7)⟩,⟨Z905,(R u101 Z1941 101),Z3617,Z905⟩⟩,⟨⟨Z183,(R u71 Z1171 71),Z2646,(R Z3946 u12 12)⟩,⟨(R u43 Z512 43),(R Z1392 u92 92),(R u121 Z2935 121),(R Z4062 u60 60)⟩,⟨Z761,(R u37 (R u1 Z1666 1) 37),Z3372,Z761⟩,⟨Z947,(R u121 Z2109 121),Z3724,Z947⟩⟩,⟨⟨(R u71 Z320 71),Z1210,(R u37 Z2710 37),(R Z3968 u36 36)⟩,⟨(R Z621 u5 5),Z1507,(R u63 (R u57 Z3106 57) 63),(R Z4093 u51 51)⟩,⟨Z811,(R (R Z1788 u36 36) u51 51),Z3506,Z811⟩,⟨(R Z995 u28 28),(R u42 Z2336 42),Z3830,(R Z995 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1015,Z2349,Z3866⟩,⟨(R u71 Z332 71),Z1225,(R u101 Z2740 101),Z3981⟩,⟨Z635,Z1513,(R u63 (R u57 Z3117 57) 63),(R Z4103 u36 36)⟩,⟨(R u65 Z840 65),Z1854,Z3515,(R u65 Z840 65)⟩⟩,⟨⟨(R u1 Z43 1),Z1064,(R Z2486 u108 108),(R Z3896 u12 12)⟩,⟨(R u1 Z398 1),(R u121 Z1274 121),Z2786,Z4011⟩,⟨Z682,(R u63 Z1563 63),(R (R Z3209 u94 94) u122 122),(R Z4151 u48 48)⟩,⟨Z884,(R u101 (R Z1904 u69 69) 101),Z3574,Z884⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1127 u94 94),Z2580,Z3927⟩,⟨Z469,Z1341,(R u56 Z2863 56),(R Z4038 u36 36)⟩,⟨Z728,(R Z1605 u127 127),Z3322,Z728⟩,⟨Z910,(R u37 (R u7 Z1973 7) 37),Z3665,Z910⟩⟩,⟨⟨Z247,Z1182,Z2677,(R Z3954 u12 12)⟩,⟨(R Z544 u107 107),Z1489,(R u121 Z2943 121),Z4069⟩,⟨Z790,(R u101 (R u65 Z1703 65) 101),Z3390,Z790⟩,⟨Z961,(R (R u43 (R Z2196 u41 41) 43) u59 59),Z3763,Z961⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1021 u92 92),Z2369,Z3875⟩,⟨(R u7 Z336 7),(R u57 Z1239 57),(R u56 Z2755 56),(R Z3987 u36 36)⟩,⟨(R Z651 u69 69),Z1517,(R u121 Z3138 121),(R Z4112 u36 36)⟩,⟨Z859,(R Z1869 u108 108),Z3524,Z859⟩⟩,⟨⟨(R u65 Z64 65),Z1098,(R u57 Z2497 57),Z3904⟩,⟨(R u65 Z422 65),(R u121 Z1280 121),Z2798,Z4018⟩,⟨Z700,(R u63 Z1569 63),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R (R Z4159 u51 51) u60 60)⟩,⟨Z895,Z1931,Z3589,Z895⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1146 7),(R Z2592 u122 122),(R Z3933 u60 60)⟩,⟨Z480,(R (R Z1365 u28 28) u59 59),(R (R u56 Z2881 56) u64 64),(R Z4047 u60 60)⟩,⟨(R u71 Z742 71),(R Z1630 u64 64),Z3333,(R u71 Z742 71)⟩,⟨Z916,(R u101 (R u71 Z1999 71) 101),Z3694,Z916⟩⟩,⟨⟨(R Z269 u5 5),Z1194,Z2687,Z3961⟩,⟨(R (R Z595 u92 92) u108 108),(R Z1497 u94 94),(R u121 Z3040 121),Z4077⟩,⟨Z797,Z1731,Z3449,Z797⟩,⟨Z970,(R Z2299 u41 41),Z3778,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1032,(R Z2376 u106 106),Z3880⟩,⟨(R u7 Z342 7),(R u57 Z1248 57),(R u56 Z2765 56),(R Z3994 u51 51)⟩,⟨Z656,Z1553,(R (R Z3179 u58 58) u64 64),Z4121⟩,⟨Z868,(R u101 Z1889 101),Z3534,Z868⟩⟩,⟨⟨(R u65 Z69 65),Z1109,(R u121 Z2529 121),Z3909⟩,⟨Z446,(R (R Z1312 u28 28) u58 58),Z2806,(R Z4022 u36 36)⟩,⟨(R Z704 u94 94),Z1584,Z3302,(R Z704 u94 94)⟩,⟨Z902,(R u101 Z1937 101),Z3614,Z902⟩⟩,⟨⟨Z179,(R u71 Z1165 71),Z2643,(R Z3941 u12 12)⟩,⟨(R Z491 u106 106),(R Z1389 u92 92),(R u57 Z2925 57),(R Z4053 u36 36)⟩,⟨(R u71 Z749 71),(R (R Z1654 u92 92) u94 94),Z3341,(R u71 Z749 71)⟩,⟨(R Z940 u51 51),Z2048,Z3712,(R Z940 u51 51)⟩⟩,⟨⟨Z293,(R u56 Z1200 56),(R Z2696 u120 120),Z3965⟩,⟨Z602,Z1503,(R (R (R Z3102 u92 92) u108 108) u122 122),(R Z4089 u48 48)⟩,⟨Z801,(R Z1760 u106 106),Z3469,Z801⟩,⟨(R Z991 u28 28),(R u101 Z2320 101),Z3826,(R Z991 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1051,(R (R Z2434 u107 107) u127 127),Z3884⟩,⟨(R u71 Z370 71),(R u121 Z1265 121),(R u56 Z2769 56),Z4000⟩,⟨Z675,(R u63 Z1557 63),(R (R Z3184 u58 58) u64 64),(R Z4127 u60 60)⟩,⟨Z878,(R u101 Z1896 101),Z3568,Z878⟩⟩,⟨⟨Z88,Z1121,(R Z2562 u58 58),Z3918⟩,⟨(R u42 Z458 42),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z2853 u120 120) u127 127),(R Z4031 u60 60)⟩,⟨(R u7 Z714 7),(R Z1601 u127 127),(R (R Z3314 u120 120) u127 127),(R u7 Z714 7)⟩,⟨Z906,Z1957,Z3619,Z906⟩⟩,⟨⟨Z184,(R u71 Z1172 71),Z2647,(R Z3947 u12 12)⟩,⟨(R Z514 u12 12),Z1447,(R u121 Z2936 121),Z4065⟩,⟨Z772,(R u37 (R u1 Z1672 1) 37),Z3382,Z772⟩,⟨Z948,(R (R Z2112 u106 106) u107 107),Z3733,Z948⟩⟩,⟨⟨(R u71 Z321 71),Z1213,(R u37 Z2716 37),Z3970⟩,⟨Z626,Z1508,(R u57 Z3110 57),(R Z4094 u51 51)⟩,⟨(R u1 Z814 1),(R Z1813 u107 107),Z3508,(R u1 Z814 1)⟩,⟨(R Z996 u28 28),Z2339,Z3833,(R Z996 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1017 u92 92),Z2358,Z3868⟩,⟨(R u71 (R Z333 u69 69) 71),(R Z1231 u120 120),Z2748,Z3982⟩,⟨Z637,Z1514,(R u63 (R u57 Z3118 57) 63),(R (R Z4107 u36 36) u48 48)⟩,⟨(R u65 Z843 65),Z1863,Z3517,(R u65 Z843 65)⟩⟩,⟨⟨(R u1 Z44 1),(R Z1072 u69 69),(R Z2487 u108 108),Z3897⟩,⟨(R Z410 u41 41),(R u121 Z1276 121),Z2788,(R Z4012 u51 51)⟩,⟨Z685,Z1564,(R (R Z3210 u94 94) u122 122),(R Z4153 u51 51)⟩,⟨Z891,Z1905,Z3575,Z891⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1128 u94 94),(R Z2588 u122 122),Z3928⟩,⟨Z472,Z1358,(R u56 Z2866 56),Z4040⟩,⟨(R u71 Z733 71),Z1606,Z3325,(R u71 Z733 71)⟩,⟨Z911,(R u37 (R u7 Z1974 7) 37),Z3668,Z911⟩⟩,⟨⟨Z261,Z1187,Z2681,(R (R Z3955 u12 12) u51 51)⟩,⟨Z574,(R Z1494 u94 94),(R (R u121 Z2945 121) u122 122),Z4073⟩,⟨Z791,(R u101 (R u65 Z1704 65) 101),Z3408,Z791⟩,⟨Z964,Z2276,Z3769,Z964⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1023,Z2370,Z3876⟩,⟨(R u7 Z338 7),(R u57 Z1242 57),Z2758,Z3988⟩,⟨Z652,Z1518,(R u121 Z3149 121),(R Z4118 u48 48)⟩,⟨Z864,(R Z1870 u108 108),Z3528,Z864⟩⟩,⟨⟨(R u65 Z65 65),Z1100,(R Z2511 u51 51),Z3905⟩,⟨(R u65 Z424 65),Z1288,Z2799,Z4019⟩,⟨(R Z701 u94 94),Z1580,(R (R u63 (R Z3233 u59 59) 63) u64 64),(R Z4160 u51 51)⟩,⟨Z897,(R u101 Z1932 101),Z3591,Z897⟩⟩,⟨⟨Z141,(R u7 Z1148 7),(R Z2593 u122 122),(R Z3934 u60 60)⟩,⟨Z483,(R (R Z1366 u28 28) u59 59),(R (R u56 Z2884 56) u64 64),Z4048⟩,⟨(R u71 Z745 71),(R (R Z1631 u28 28) u64 64),Z3335,(R u71 Z745 71)⟩,⟨Z917,(R u101 (R u71 Z2000 71) 101),Z3696,Z917⟩⟩,⟨⟨Z287,(R u56 Z1195 56),Z2688,Z3962⟩,⟨(R (R Z597 u92 92) u108 108),(R Z1498 u94 94),(R (R Z3099 u108 108) u122 122),(R Z4080 u36 36)⟩,⟨Z798,(R u42 Z1732 42),Z3452,Z798⟩,⟨Z971,(R u101 Z2304 101),Z3780,Z971⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1044 u5 5),Z2382,Z3881⟩,⟨(R u7 Z343 7),(R u57 Z1250 57),(R u56 Z2766 56),(R Z3996 u60 60)⟩,⟨Z664,Z1554,(R (R Z3180 u58 58) u64 64),(R Z4122 u51 51)⟩,⟨Z873,(R u101 Z1891 101),Z3563,Z873⟩⟩,⟨⟨(R u65 Z70 65),Z1112,(R u121 Z2532 121),Z3910⟩,⟨(R u42 Z447 42),(R Z1313 u58 58),(R u63 (R u56 Z2808 56) 63),Z4024⟩,⟨(R u7 Z707 7),Z1585,Z3303,(R u7 Z707 7)⟩,⟨Z903,(R u101 Z1939 101),Z3615,Z903⟩⟩,⟨⟨Z181,(R u71 Z1167 71),Z2644,(R Z3942 u12 12)⟩,⟨Z493,(R Z1390 u92 92),(R u57 Z2927 57),Z4055⟩,⟨(R u71 Z751 71),(R (R Z1655 u92 92) u94 94),Z3353,(R u71 Z751 71)⟩,⟨(R Z943 u51 51),Z2055,Z3715,(R Z943 u51 51)⟩⟩,⟨⟨(R Z296 u69 69),(R u56 Z1202 56),(R Z2699 u120 120),Z3966⟩,⟨Z605,Z1504,(R (R (R Z3104 u92 92) u108 108) u122 122),Z4091⟩,⟨Z802,(R Z1763 u106 106),Z3500,Z802⟩,⟨(R Z992 u28 28),Z2329,Z3827,(R Z992 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1054,Z2475,Z3885⟩,⟨Z386,(R u121 Z1268 121),Z2771,Z4001⟩,⟨Z676,Z1558,Z3186,Z4129⟩,⟨Z879,(R u101 Z1898 101),Z3569,Z879⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1123 u94 94),(R Z2563 u58 58),Z3920⟩,⟨(R u42 Z459 42),(R (R Z1338 u92 92) u122 122),(R (R Z2856 u120 120) u127 127),Z4032⟩,⟨(R u7 Z716 7),(R Z1602 u127 127),(R (R Z3315 u120 120) u127 127),(R u7 Z716 7)⟩,⟨Z907,Z1958,Z3620,Z907⟩⟩,⟨⟨Z185,(R u71 Z1174 71),(R u56 Z2660 56),(R (R Z3948 u12 12) u36 36)⟩,⟨Z522,Z1469,(R u121 Z2938 121),Z4066⟩,⟨(R (R Z780 u12 12) u48 48),(R u37 (R u1 Z1678 1) 37),Z3384,(R (R Z780 u12 12) u48 48)⟩,⟨Z952,(R u42 Z2135 42),Z3739,Z952⟩⟩,⟨⟨(R u71 Z327 71),Z1219,Z2722,Z3974⟩,⟨Z628,Z1509,(R u57 Z3111 57),(R Z4097 u60 60)⟩,⟨(R u1 Z817 1),(R Z1817 u107 107),Z3509,(R u1 Z817 1)⟩,⟨Z999,(R u42 Z2346 42),Z3841,Z999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1018 u92 92),Z2359,Z3873⟩,⟨Z334,(R Z1233 u120 120),Z2753,Z3984⟩,⟨Z644,Z1515,(R u121 Z3136 121),(R (R Z4109 u36 36) u51 51)⟩,⟨(R u65 Z847 65),(R Z1866 u108 108),Z3519,(R u65 Z847 65)⟩⟩,⟨⟨(R u65 Z62 65),Z1076,Z2488,Z3898⟩,⟨(R u65 Z415 65),(R u121 Z1277 121),Z2796,(R Z4014 u60 60)⟩,⟨Z687,(R u63 Z1566 63),(R u63 Z3227 63),(R Z4155 u60 60)⟩,⟨Z892,(R u37 Z1909 37),Z3577,Z892⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1141 7),(R Z2589 u122 122),(R Z3929 u51 51)⟩,⟨Z477,(R (R Z1363 u28 28) u59 59),(R u56 Z2869 56),Z4044⟩,⟨(R u71 Z736 71),(R (R Z1628 u28 28) u64 64),Z3327,(R u71 Z736 71)⟩,⟨Z912,(R u101 (R u71 Z1988 71) 101),Z3670,Z912⟩⟩,⟨⟨Z264,(R u56 Z1191 56),Z2682,(R (R Z3957 u12 12) u60 60)⟩,⟨(R Z593 u92 92),(R Z1495 u94 94),(R u121 Z3027 121),(R Z4074 u51 51)⟩,⟨Z795,Z1712,Z3425,Z795⟩,⟨Z966,(R u37 Z2278 37),Z3773,Z966⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1025,Z2371,Z3877⟩,⟨(R u7 Z339 7),(R u57 Z1244 57),Z2760,Z3989⟩,⟨Z654,Z1519,(R u121 Z3150 121),(R Z4119 u48 48)⟩,⟨Z865,(R u37 Z1876 37),Z3530,Z865⟩⟩,⟨⟨(R u65 Z66 65),Z1102,(R u121 Z2516 121),Z3906⟩,⟨Z436,(R (R Z1310 u28 28) u58 58),(R Z2802 u120 120),Z4020⟩,⟨(R Z702 u94 94),Z1581,(R (R u63 (R Z3234 u59 59) 63) u64 64),(R Z4165 u60 60)⟩,⟨Z899,(R u101 Z1934 101),Z3593,Z899⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R u71 Z1161 71),Z2641,Z3936⟩,⟨(R Z488 u106 106),Z1379,(R (R u56 Z2885 56) u64 64),Z4050⟩,⟨(R u71 Z746 71),(R (R Z1632 u28 28) u64 64),Z3337,(R u71 Z746 71)⟩,⟨Z919,Z2011,Z3708,Z919⟩⟩,⟨⟨Z290,(R u56 Z1197 56),Z2689,Z3963⟩,⟨(R (R Z598 u92 92) u108 108),Z1501,(R (R Z3100 u92 92) u122 122),Z4082⟩,⟨Z799,Z1750,Z3456,Z799⟩,⟨Z974,(R u101 Z2311 101),Z3783,Z974⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1046 u5 5),(R u63 (R u43 Z2394 43) 63),Z3882⟩,⟨(R u71 Z366 71),(R u57 Z1251 57),(R u56 Z2767 56),Z3997⟩,⟨Z668,Z1555,(R (R Z3181 u58 58) u64 64),(R Z4123 u51 51)⟩,⟨Z875,(R u101 Z1892 101),Z3564,Z875⟩⟩,⟨⟨(R u65 Z71 65),Z1114,Z2541,Z3912⟩,⟨(R u42 Z450 42),(R (R Z1314 u28 28) u58 58),(R u63 (R u56 Z2815 56) 63),Z4028⟩,⟨(R u7 Z710 7),Z1590,Z3306,(R u7 Z710 7)⟩,⟨Z904,(R u101 Z1940 101),Z3616,Z904⟩⟩,⟨⟨Z182,(R u71 Z1169 71),Z2645,(R Z3943 u12 12)⟩,⟨(R u43 Z509 43),(R Z1391 u92 92),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),(R Z4060 u51 51)⟩,⟨Z758,(R (R Z1658 u92 92) u94 94),Z3359,Z758⟩,⟨Z945,(R Z2058 u120 120),Z3716,Z945⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1209,Z2700,Z3967⟩,⟨Z609,Z1506,Z3105,Z4092⟩,⟨Z803,Z1765,Z3501,Z803⟩,⟨(R Z994 u28 28),(R u42 Z2335 42),Z3829,(R Z994 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1058,(R Z2483 u108 108),Z3886⟩,⟨(R u1 Z389 1),(R u121 Z1270 121),Z2772,Z4002⟩,⟨Z677,(R u63 Z1560 63),(R (R Z3206 u94 94) u122 122),(R (R Z4148 u48 48) u51 51)⟩,⟨Z880,(R u101 Z1899 101),Z3570,Z880⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1124 u94 94),(R Z2565 u58 58),(R Z3925 u48 48)⟩,⟨(R u42 Z460 42),(R (R Z1339 u94 94) u122 122),(R (R Z2857 u120 120) u127 127),Z4035⟩,⟨(R u7 Z720 7),(R Z1603 u127 127),Z3319,(R u7 Z720 7)⟩,⟨Z908,(R u37 (R u7 Z1962 7) 37),Z3645,Z908⟩⟩,⟨⟨Z187,(R u71 Z1175 71),Z2675,(R Z3950 u12 12)⟩,⟨Z525,Z1470,(R u121 Z2939 121),(R Z4067 u36 36)⟩,⟨Z787,(R u101 (R u65 Z1692 65) 101),Z3385,Z787⟩,⟨Z956,(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3741,Z956⟩⟩,⟨⟨(R u71 Z328 71),Z1220,(R u101 Z2729 101),(R Z3975 u51 51)⟩,⟨Z631,Z1511,(R u57 Z3112 57),(R Z4098 u60 60)⟩,⟨(R u1 Z823 1),Z1847,Z3510,(R u1 Z823 1)⟩,⟨Z1000,(R u42 Z2347 42),Z3854,Z1000⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2375672 ok2375672)
