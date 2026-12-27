import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2448849 : Store4 := (node (node (node (node (node (lf 1161964990027055108) (lf 104465886920854) (lf 125909249589412) (lf 116560715481146)) (node (lf 30238650343447) (lf 35738289111088) (lf 140203907735727) (lf 131956831289446)) (node (lf 35736342732825) (lf 647239) (lf 3195139) (lf 35736342732825)) (node (lf 1417261) (lf 745555) (lf 16107044871) (lf 1417261))) (node (node (lf 95118293082253) (lf 1126003273486385306) (lf 7047274597) (lf 139650862661696)) (node (lf 252219172996677640) (lf 680003) (lf 811091) (lf 252219172996677640)) (node (lf 123705863938201) (lf 132506252353681) (lf 3244315) (lf 123705863938201)) (node (lf 11879702695) (lf 69825498701911) (lf 139648178307096) (lf 11879702695))) (node (node (lf 5435957257) (lf 35738356211759) (lf 15638241481) (lf 139651399532616)) (node (lf 981886983952629915) (lf 117661570236615) (lf 16577650871) (lf 981886983952629915)) (node (lf 15369347237) (lf 118761551708308) (lf 3244363) (lf 15369347237)) (node (lf 132503030849709) (lf 8265145767599913156766) (lf 100067101294636) (lf 132503030849709))) (node (node (lf 1728663) (lf 106115691372719) (lf 925741) (lf 125358553464916)) (node (lf 6375596055) (lf 745551) (lf 140204578824383) (lf 6375596055)) (node (lf 11879637129) (lf 9076798001593970114710) (lf 3342703) (lf 11879637129)) (node (lf 12684927125) (lf 6913040483) (lf 12214362166) (lf 12684927125)))) (node (node (node (lf 73735) (lf 35737953558553) (lf 495453140528414790) (lf 126456320278586)) (node (lf 12282175639) (lf 106115691421873) (lf 9372022478413690945710) (lf 12282175639)) (node (lf 35736342700049) (lf 1695943) (lf 3326211) (lf 35736342700049)) (node (lf 846773498580123812) (lf 14967070875) (lf 100065759117336) (lf 846773498580123812))) (node (node (lf 112161729937549) (lf 12685107373) (lf 7047274569) (lf 14362001475)) (node (lf 972861642219094152) (lf 46734143692805) (lf 2056439) (lf 972861642219094152)) (node (lf 123705863905425) (lf 12470404365078758056002) (lf 3227941) (lf 123705863905425)) (node (lf 16040452267) (lf 69825364418591) (lf 105563585773596) (lf 16040452267))) (node (node (lf 10805715085) (lf 69823350956063) (lf 876587) (lf 14362992726)) (node (lf 88521223348365) (lf 468418346611163204) (lf 17114816699) (lf 88521223348365)) (node (lf 56628540137507) (lf 1761367) (lf 3227987) (lf 56628540137507)) (node (lf 12953460909) (lf 6510338081) (lf 109962706092076) (lf 12953460909))) (node (node (lf 1243039678521843716) (lf 140200686117023) (lf 69826572574827) (lf 123159664394326)) (node (lf 12819112095) (lf 1695949) (lf 9445881521099733975230) (lf 12819112095)) (node (lf 127555161342116) (lf 123709622509769) (lf 10200743943) (lf 127555161342116)) (node (lf 1343636) (lf 6913024035) (lf 116560447045686) (lf 1343636)))) (node (node (node (lf 1122313) (lf 1531963) (lf 131407143526599) (lf 12885549120)) (node (lf 12282224791) (lf 141300197728433) (lf 141303419363505) (lf 12282224791)) (node (lf 87046201075363972919820304) (lf 62128917192777) (lf 3211535) (lf 87046201075363972919820304)) (node (lf 3288719399) (lf 745501) (lf 10201194520) (lf 3288719399))) (node (node (lf 9961593105864873607174) (lf 12953559197) (lf 132506789404901) (lf 16107044931)) (node (lf 50031738724379) (lf 125908377215173) (lf 2056403) (lf 50031738724379)) (node (lf 8265006124671624773776) (lf 14698602707) (lf 3260715) (lf 8265006124671624773776)) (node (lf 1450033) (lf 140202833862875) (lf 13892812828) (lf 1450033))) (node (node (lf 14026940553) (lf 69823216705567) (lf 15772442795) (lf 15302516836)) (node (lf 846763051944411276) (lf 119311039013061) (lf 69826438225983) (lf 846763051944411276)) (node (lf 12282355879) (lf 51682885550102) (lf 3277151) (lf 12282355879)) (node (lf 132503030833297) (lf 123709622460577) (lf 117659287601196) (lf 132503030833297))) (node (node (lf 1286293) (lf 140200551866543) (lf 69826438291503) (lf 139652339056726)) (node (lf 12819095703) (lf 1925327) (lf 141304358904033) (lf 12819095703)) (node (lf 127555161325704) (lf 123709622493337) (lf 12482723847) (lf 127555161325704)) (node (lf 34638307680279) (lf 128658297356515) (lf 126456051843126) (lf 34638307680279)))) (node (node (node (lf 110511187435657) (lf 138001528610971) (lf 8781695141208057757862) (lf 123158187999296)) (node (lf 18143619768341) (lf 1153027620231053472) (lf 1085498367650955440) (lf 18143619768341)) (node (lf 123705863954585) (lf 132505178579089) (lf 3326223) (lf 123705863954585)) (node (lf 7449468971) (lf 696349) (lf 123155503644696) (lf 7449468971))) (node (node (lf 113261375897744) (lf 35738356244535) (lf 16175145191) (lf 116561655005256)) (node (lf 12550643867) (lf 1630279) (lf 17114783959) (lf 12550643867)) (node (lf 3615787041520735256611) (lf 5704818709) (lf 3277119) (lf 3615787041520735256611)) (node (lf 62126769446957) (lf 140202833862815) (lf 125354795368476) (lf 62126769446957))) (node (node (lf 7674638256168252833928) (lf 106115691405495) (lf 7181475885) (lf 17046683727)) (node (lf 6375612447) (lf 7969930299079227113608) (lf 69826371108926) (lf 6375612447)) (node (lf 126456052433063) (lf 8191327264458147414166) (lf 3211631) (lf 126456052433063)) (node (lf 132504104607889) (lf 1153045214564843680) (lf 131952938975276) (lf 132504104607889))) (node (node (lf 117108525703317) (lf 7084410014100092207262) (lf 140203907735787) (lf 139653010145376)) (node (lf 35736342749213) (lf 13758931085) (lf 141304291786976) (lf 35736342749213)) (node (lf 102816082665643) (lf 977398781112287384) (lf 14362001415) (lf 102816082665643)) (node (lf 252231819058266134) (lf 128108474179749) (lf 12482797626) (lf 252231819058266134))))) (node (node (node (node (lf 1409359877) (lf 135252682399910) (lf 127558718357668) (lf 117660227125306)) (node (lf 47832447000599) (lf 35738289111072) (lf 140203773485287) (lf 139653412798566)) (node (lf 53328528777241) (lf 778319) (lf 3227907) (lf 53328528777241)) (node (lf 3288703019) (lf 745499) (lf 17046683655) (lf 3288703019))) (node (node (lf 112710479126669) (lf 1126004372998013082) (lf 57731273498697) (lf 13422362691)) (node (lf 119307817394327) (lf 811075) (lf 811059) (lf 119307817394327)) (node (lf 123705863938193) (lf 1728595) (lf 3277083) (lf 123705863938193)) (node (lf 12819243183) (lf 53332690001951) (lf 94568469331996) (lf 12819243183))) (node (node (lf 3288604689) (lf 35738356211743) (lf 16175145161) (lf 14227767375)) (node (lf 1286173) (lf 126457663258823) (lf 1144050110474928310) (lf 1286173)) (node (lf 1876133) (lf 972894631594852500) (lf 3260747) (lf 1876133)) (node (lf 12953460911) (lf 9371954918371161129118) (lf 102266124582956) (lf 12953460911))) (node (node (lf 115459056910484) (lf 106115691372703) (lf 827437) (lf 126458065109076)) (node (lf 6375858207) (lf 876623) (lf 140203773386943) (lf 6375858207)) (node (lf 15637733513) (lf 123709622509781) (lf 3252619) (lf 15637733513)) (node (lf 12617810068) (lf 7181475939) (lf 109963377180726) (lf 12617810068)))) (node (node (node (lf 188423) (lf 4362543159) (lf 495453140528414758) (lf 131953878499386)) (node (lf 14429659287) (lf 106115691421857) (lf 1974385) (lf 14429659287)) (node (lf 53330676293657) (lf 1827023) (lf 3350935) (lf 53330676293657)) (node (lf 846773498580074636) (lf 1126021967331868826) (lf 102264782405656) (lf 846773498580074636))) (node (node (lf 647185) (lf 12685107357) (lf 7584161893) (lf 15033172035)) (node (lf 972865490711134344) (lf 55531042021381) (lf 2023651) (lf 972865490711134344)) (node (lf 123708011454617) (lf 14430150867) (lf 3227943) (lf 123708011454617)) (node (lf 12819226791) (lf 105784551419033653416149022) (lf 10469531676) (lf 12819226791))) (node (node (lf 11879456909) (lf 34638576148511) (lf 7449960491) (lf 15033172047)) (node (lf 720662262378037388) (lf 468414498119122952) (lf 16846250171) (lf 720662262378037388)) (node (lf 56628540203047) (lf 51682885648454) (lf 3277149) (lf 56628540203047)) (node (lf 11879686289) (lf 53332622835744) (lf 11543371820) (lf 11879686289))) (node (node (lf 10537345173) (lf 105015911309487) (lf 69826572574823) (lf 125358687682646)) (node (lf 14966595743) (lf 1794253) (lf 9445881521099197104318) (lf 14966595743)) (node (lf 1044931881714614408) (lf 123709622509721) (lf 10469212167) (lf 1044931881714614408)) (node (lf 12617810068) (lf 15504023779) (lf 117659958689846) (lf 12617810068)))) (node (node (node (lf 40133852274697) (lf 34088820293674) (lf 135805726941383) (lf 13893107776)) (node (lf 14429905047) (lf 869299194305052832) (lf 132507191877809) (lf 14429905047)) (node (lf 88521357631641) (lf 53331750363153) (lf 3244303) (lf 88521357631641)) (node (lf 4228259887) (lf 794709) (lf 13892780056) (lf 4228259887))) (node (node (lf 1302673) (lf 12684992669) (lf 128108608659657) (lf 17046683715)) (node (lf 1270064574955225115) (lf 125908377247941) (lf 1859795) (lf 1270064574955225115)) (node (lf 8265006124671624741008) (lf 1761491) (lf 3178801) (lf 8265006124671624741008)) (node (lf 35737416622125) (lf 123710025195679) (lf 116558702215196) (lf 35737416622125))) (node (node (lf 11879587985) (lf 69823216672815) (lf 1126030764498763946) (lf 15435874383)) (node (lf 846764701413179532) (lf 128107668906181) (lf 8523726942) (lf 846764701413179532)) (node (lf 15503581351) (lf 122610110881991) (lf 3318163) (lf 15503581351)) (node (lf 12953460881) (lf 1153045214564909264) (lf 123156845821996) (lf 12953460881))) (node (node (lf 14295474325) (lf 140200551866527) (lf 110620845065368920025317422) (lf 125359358771296)) (node (lf 14966579351) (lf 1925339) (lf 141304358904001) (lf 14966579351)) (node (lf 32438613270563) (lf 119311307448473) (lf 548871) (lf 32438613270563)) (node (lf 34638307581975) (lf 1876069) (lf 131953610063926) (lf 34638307581975)))) (node (node (node (lf 13490069641) (lf 855787295844155546) (lf 9076870068535266164902) (lf 125357211287616)) (node (lf 252219172996694036) (lf 1153027620096835744) (lf 1153054011731607728) (lf 252219172996694036)) (node (lf 123708011454623) (lf 132506252353737) (lf 3227925) (lf 123708011454623)) (node (lf 7449468967) (lf 1567305452923551772) (lf 125354526933016) (lf 7449468967))) (node (node (lf 1187857) (lf 35738356244527) (lf 15638257865) (lf 123158724870216)) (node (lf 120409073885339) (lf 56630687899719) (lf 17114783927) (lf 120409073885339)) (node (lf 1351717) (lf 46734747664404) (lf 3350935) (lf 1351717)) (node (lf 62126769446929) (lf 140202699612375) (lf 126454307012636) (lf 62126769446929))) (node (node (lf 1237141) (lf 106115691405487) (lf 876589) (lf 17047347326)) (node (lf 2080595991) (lf 8560226109437932765320) (lf 141304358887647) (lf 2080595991)) (node (lf 11879637157) (lf 9076798002144061571222) (lf 3260783) (lf 11879637157)) (node (lf 3959873587) (lf 9445746397715736690848) (lf 139649520484396) (lf 3959873587))) (node (node (lf 14295441557) (lf 9371810785588751483038) (lf 132507192090799) (lf 126459138850916)) (node (lf 35736342749209) (lf 114362968211596) (lf 141304291786944) (lf 35736342749209)) (node (lf 129205167038635) (lf 1008925627905540248) (lf 15033171975) (lf 129205167038635)) (node (lf 279253966913847318) (lf 127558718603460) (lf 109963645616186) (lf 279253966913847318))))) (node (node (node (node (lf 2483101701) (lf 135252682399894) (lf 1892455) (lf 123157785346106)) (node (lf 10256632915856673923078) (lf 35738289045536) (lf 140203773485231) (lf 139654083887216)) (node (lf 35736342732817) (lf 909391) (lf 3252619) (lf 35736342732817)) (node (lf 3288703013) (lf 14967070931) (lf 85772107743256) (lf 3288703013))) (node (node (lf 112711552966797) (lf 12953559227) (lf 7584161895) (lf 1695811)) (node (lf 720660063086346376) (lf 1613893) (lf 679987) (lf 720660063086346376)) (node (lf 123708011454621) (lf 5839167571) (lf 3326235) (lf 123708011454621)) (node (lf 16040468655) (lf 69825364451415) (lf 100066027552796) (lf 16040468655))) (node (node (lf 5436088337) (lf 69823350956087) (lf 1925227) (lf 14228774996)) (node (lf 103914654638235) (lf 126458200178887) (lf 17114816747) (lf 103914654638235)) (node (lf 15369347237) (lf 117112082825364) (lf 3293515) (lf 15369347237)) (node (lf 16174686383) (lf 9371950412022486253726) (lf 105564659515436) (lf 16174686383))) (node (node (lf 1220629) (lf 140200686117047) (lf 1639371844128374828) (lf 131955623329876)) (node (lf 10805829787) (lf 876635) (lf 9445881521099734106334) (lf 10805829787)) (node (lf 11879620745) (lf 119311441764553) (lf 3187075) (lf 11879620745)) (node (lf 1540260) (lf 6778806307) (lf 12214460470) (lf 1540260)))) (node (node (node (lf 319495) (lf 3825655833) (lf 468430992672604198) (lf 139650460008506)) (node (lf 100615985504407) (lf 141300197744829) (lf 7584210993) (lf 100615985504407)) (node (lf 53330676293649) (lf 1958095) (lf 3178761) (lf 53330676293649)) (node (lf 1433647) (lf 794715) (lf 10201096216) (lf 1433647))) (node (node (lf 647199) (lf 103916399599773) (lf 7047258185) (lf 15301640259)) (node (lf 972865490711117960) (lf 117111747322053) (lf 2023635) (lf 972865490711117960)) (node (lf 123708011454609) (lf 14698586323) (lf 3326247) (lf 123708011454609)) (node (lf 16040452263) (lf 105785658228184424664121374) (lf 109961632350236) (lf 16040452263))) (node (node (lf 10805715081) (lf 69823216705591) (lf 16846282987) (lf 15034081376)) (node (lf 846764701413228692) (lf 468418346611163144) (lf 16846119099) (lf 846764701413228692)) (node (lf 10846928735012479320070) (lf 51682885648406) (lf 3342685) (lf 10846928735012479320070)) (node (lf 16174686381) (lf 123710025179297) (lf 13892943916) (lf 16174686381))) (node (node (lf 1253525) (lf 105015911309471) (lf 69826572574767) (lf 126458199326806)) (node (lf 12819095707) (lf 1925325) (lf 9445881518900173848766) (lf 12819095707)) (node (lf 127554490237064) (lf 119311441666201) (lf 11543085063) (lf 127554490237064)) (node (lf 12617810068) (lf 15772459235) (lf 123157516910646) (lf 12617810068)))) (node (node (node (lf 9740205138888510980100) (lf 34088820293658) (lf 9076870068535266394310) (lf 116561118134336)) (node (lf 118209782210711) (lf 1153027620231151792) (lf 1153054011731804368) (lf 118209782210711)) (node (lf 123705863954589) (lf 123709085556937) (lf 3260687) (lf 123705863954589)) (node (lf 7449485359) (lf 6510256157) (lf 116558433779736) (lf 7449485359))) (node (node (lf 1433745) (lf 864795044787617948) (lf 15638257893) (lf 13422420040)) (node (lf 10671595675) (lf 116561924391109) (lf 137455464104146) (lf 10671595675)) (node (lf 3422855203) (lf 1744981) (lf 3326257) (lf 3422855203)) (node (lf 62126769446959) (lf 140202833862871) (lf 117658213859356) (lf 62126769446959))) (node (node (lf 14027071633) (lf 69823216672799) (lf 925803) (lf 16107044943)) (node (lf 2214846491) (lf 119310502109321) (lf 8523726910) (lf 2214846491)) (node (lf 15503646887) (lf 122610110881943) (lf 3342687) (lf 15503646887)) (node (lf 16174817457) (lf 1013431976446263456) (lf 125355869110316) (lf 16174817457))) (node (node (lf 1745045) (lf 140200551833775) (lf 110621361578709332567638062) (lf 126458870415456)) (node (lf 14966841503) (lf 128657491869900) (lf 141304358772929) (lf 14966841503)) (node (lf 58827831877675) (lf 123709622395033) (lf 1695751) (lf 58827831877675)) (node (lf 279253966913945638) (lf 468429893160960036) (lf 139650191573046) (lf 279253966913945638)))) (node (node (node (lf 13490135177) (lf 1126004373065261226) (lf 9076870067985174806694) (lf 126456722931776)) (node (lf 252215324504653832) (lf 565315) (lf 9445818464106941382832) (lf 252215324504653832)) (node (lf 88521223381137) (lf 123709085524113) (lf 3211543) (lf 88521223381137)) (node (lf 7449600047) (lf 1826911) (lf 126454038577176) (lf 7449600047))) (node (node (lf 2214731785) (lf 35738356244511) (lf 132506789388489) (lf 125357748158536)) (node (lf 12550660251) (lf 98530627489893313900199942) (lf 16577781975) (lf 12550660251)) (node (lf 1315075282931302404) (lf 119311307415701) (lf 3227975) (lf 1315075282931302404)) (node (lf 11216124826914795126800) (lf 140202699612319) (lf 131951865233436) (lf 11216124826914795126800))) (node (node (lf 1269909) (lf 106115691405471) (lf 925797) (lf 117661971955796)) (node (lf 6375596059) (lf 8560262142083443769480) (lf 141304358887615) (lf 6375596059)) (node (lf 11208532105) (lf 9076770979996205891734) (lf 3285391) (lf 11208532105)) (node (lf 3691405347) (lf 1153045214162190496) (lf 102266795671606) (lf 3691405347))) (node (node (lf 14295474325) (lf 1581121) (lf 140203907735783) (lf 131956697071716)) (node (lf 53330676293663) (lf 1695823) (lf 141304291655872) (lf 53330676293663)) (node (lf 102266259734699) (lf 1794139) (lf 15301640199) (lf 102266259734699)) (node (lf 105015642742935) (lf 127558718603428) (lf 12482895930) (lf 105015642742935))))) (node (node (node (node (lf 2483200005) (lf 135252212498582) (lf 61029808136231) (lf 125356808634426)) (node (lf 10671562903) (lf 35737886392352) (lf 8855513644349823500462) (lf 10671562903)) (node (lf 53330676293661) (lf 1712335) (lf 3285391) (lf 53330676293661)) (node (lf 97318390292645) (lf 16846151899) (lf 94568200896536) (lf 97318390292645))) (node (node (lf 94568470151309) (lf 106115557187741) (lf 62129454243913) (lf 14227767363)) (node (lf 972865490711134356) (lf 55531042054213) (lf 6577340466) (lf 972865490711134356)) (node (lf 106113677861009) (lf 6107619411) (lf 3178785) (lf 106113677861009)) (node (lf 12819226795) (lf 52232909938719) (lf 102265050841116) (lf 12819226795))) (node (node (lf 5436219409) (lf 69823350956079) (lf 909419) (lf 14362001487)) (node (lf 103914386186381) (lf 1646665) (lf 17114816731) (lf 103914386186381)) (node (lf 1368103) (lf 118761551593620) (lf 3342667) (lf 1368103)) (node (lf 132504104607919) (lf 1843297) (lf 11543273516) (lf 132504104607919))) (node (node (lf 46730922074117) (lf 140200686117039) (lf 1957999) (lf 139652204838996)) (node (lf 10805829783) (lf 1486246157188972610) (lf 9445881521099734106302) (lf 10805829783)) (node (lf 96768164659336) (lf 119311441764505) (lf 3219847) (lf 96768164659336)) (node (lf 1540244) (lf 7181492323) (lf 13893025846) (lf 1540244)))) (node (node (node (lf 581639) (lf 4362543129) (lf 495453140528185382) (lf 109964048269376)) (node (lf 118209782161559) (lf 106115557105825) (lf 508967238012370992) (lf 118209782161559)) (node (lf 87046200935750735069642768) (lf 1712209) (lf 3162383) (lf 87046200935750735069642768)) (node (lf 3288719403) (lf 745557) (lf 109961363914776) (lf 3288719403))) (node (node (lf 647215) (lf 12953559213) (lf 7584161865) (lf 15435874371)) (node (lf 1269787) (lf 125907840344261) (lf 2056419) (lf 1269787)) (node (lf 7084274890716363292816) (lf 1745107) (lf 3195179) (lf 7084274890716363292816)) (node (lf 16040583343) (lf 123710025195735) (lf 10469629980) (lf 16040583343))) (node (node (lf 11879456905) (lf 69823216705583) (lf 16040943787) (lf 15301640271)) (node (lf 846764701413228684) (lf 468418346611146760) (lf 2089087) (lf 846764701413228684)) (node (lf 10847144907794593103878) (lf 47834259308566) (lf 3211615) (lf 10847144907794593103878)) (node (lf 132504104607917) (lf 123710025113761) (lf 116559775957036) (lf 132504104607917))) (node (node (lf 14295441557) (lf 140200551866551) (lf 69826438324327) (lf 131955757547606)) (node (lf 14966579355) (lf 1794255) (lf 9408965512754617893054) (lf 14966579355)) (node (lf 127555161342088) (lf 123709622493385) (lf 12214255623) (lf 127555161342088)) (node (lf 1499191) (lf 15772475619) (lf 125356540198966) (lf 1499191)))) (node (node (node (lf 10268844169) (lf 34088820228122) (lf 9076870068535266394278) (lf 117660629778496)) (node (lf 1253401) (lf 1153027620231151776) (lf 1153054011731804336) (lf 1253401)) (node (lf 106113677910169) (lf 132506252353741) (lf 3293455) (lf 106113677910169)) (node (lf 3154468903) (lf 794653) (lf 117657945423896) (lf 3154468903))) (node (node (lf 1695903) (lf 1564735) (lf 132506789404873) (lf 13893173320)) (node (lf 102815008792731) (lf 125358017413317) (lf 17114783975) (lf 102815008792731)) (node (lf 2886000675) (lf 5704933397) (lf 3211583) (lf 2886000675)) (node (lf 35737416605713) (lf 123710025162911) (lf 123155772080156) (lf 35737416605713))) (node (node (lf 14027202705) (lf 96114251522628260181950494) (lf 876645) (lf 16107823216)) (node (lf 4228128799) (lf 8560262142083443769540) (lf 8523595838) (lf 4228128799)) (node (lf 127005875364007) (lf 9076798002144061571270) (lf 3309933) (lf 127005875364007)) (node (lf 16174686353) (lf 1153045214564909216) (lf 126455380754476) (lf 16174686353))) (node (node (lf 10537345173) (lf 140200551833759) (lf 132507192090855) (lf 131956428636256)) (node (lf 1318945) (lf 14027432133) (lf 141303419248833) (lf 1318945)) (node (lf 10994736874783114616866) (lf 1008925627905638600) (lf 14227767303) (lf 10994736874783114616866)) (node (lf 279253966913945622) (lf 125909316706469) (lf 105565599039546) (lf 279253966913945622)))) (node (node (node (lf 109961364504713) (lf 1126004373065261210) (lf 1908841) (lf 131954281152576)) (node (lf 252219172996694024) (lf 581699) (lf 1153054011328954544) (lf 252219172996694024)) (node (lf 106113677893785) (lf 132505178546321) (lf 3195163) (lf 106113677893785)) (node (lf 11879702699) (lf 53332690034775) (lf 131951596797976) (lf 11879702699))) (node (node (lf 3288473609) (lf 69823350956091) (lf 16175145189) (lf 131954818023496)) (node (lf 14698373275) (lf 127008023060679) (lf 16577781943) (lf 14698373275)) (node (lf 1417381) (lf 118761551708356) (lf 3195211) (lf 1417381)) (node (lf 11879702701) (lf 140202699579551) (lf 139648446742556) (lf 11879702701))) (node (node (lf 1269911) (lf 140200686117051) (lf 7584129069) (lf 123159530176596)) (node (lf 4228112407) (lf 8560262142083443753096) (lf 140204578824415) (lf 4228112407)) (node (lf 15637733541) (lf 9076798002144061472918) (lf 3309935) (lf 15637733541)) (node (lf 3959840803) (lf 1859683) (lf 105565330604086) (lf 3959840803))) (node (node (lf 1237015) (lf 35738356228129) (lf 132507192058031) (lf 139653278580836)) (node (lf 18143888220177) (lf 663631) (lf 141303352131776) (lf 18143888220177)) (node (lf 128654538801323) (lf 778331) (lf 15435874311) (lf 128654538801323)) (node (lf 135802505322663) (lf 1044961022799544484) (lf 13893058618) (lf 135802505322663))))))
set_option maxRecDepth 524288 in
private def p2448849 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf623e1c07f04091f0608382828f671ecc0ed85e08013002c004809e8f7f0bfc18183ca8f7b0a8414e833a8f7703ec11e82828f73153c1d547b781ae036426b41118a4e04423dac3050606134a3d9c2a10546129a236c24f08da135220bc467082d1ec611f84d68f5f08fc3cf47ad84c6071a3d5c46b09a5033e11f873e80bb017406747a98016002404e47a7847e1c523d2c10b020216da3d1c5e705e91e8638a85ea8f3f11ac26a452387c210321f4c17307d204e220ac0b30a4605da1acc35906ba136c25984148f3b0e74274471f896e120c20a47138c56192c2bd86a48dfb0c8427883dc8acf06d422a86d08acb0c84278849e8ac7135c141828101b20dfc1d580430abb142c2aa455b80de022404380a50e1e005c01c4553899a0e2a2a4c35906b612f4161453b87da12d2255c26f0df9058e0b182028837133405ec0bf043d021e1978087017a018a20cc4190956106a0bcc22d02f10b1618482c485830c2416042c386120b0a15ec301053e0af229ac53b0a6914b629d852c8a4b14ec29242e78aa60b9a018c553006115162ae855a8653158c194452b8ac614aa294c5630a51146e2b1851a8a7b158c29e45178ace1c7a000c5670001143e2b2850e8653152419442e78a8a0b9a018c5170061143e28780308a27144c018453f860a14fa01bc0370e250056004801484d7076c13546d7803a1b5a0a6c00d029902160058084829f00340a7432985420ca223ac30508e911ce182847287570c0c1d543ad86060eb215ec00f05791db6186876c8a0309bc280472b861a1caa1e1c30b07850f1618583c487830c2c1e04489861a1222227c1a9089d1ca618587288f370c7401c4799876a0f5a3cbc32501060d32280c4bb099213ba000c50100011bce02986f28f2b12bc20b4521812608120e8c49309d507060e881c10071140e05980010a06148229fc2e708e614fc2b38558812b130404a82048f27120424d4791811e0d623c7c5ff00711e3600e80ac8f17132c0bd821c8f1311e4273478783b20c8424d478587520e94368478389e611f424b45278062143c2b285268f030504201477f8906139a1afc30b060e0f6a1acc359095a0d7a3bec6050c1a0e84301477b886e11f424e425d89720ed41b4825d09d11c261028203011a1c223bcc43f08051dde04480a48ddb0544101426184c6098401c448783a61bb2226c4bb09d613a4186844d0406055424344ed84ea09dc01c44eb89da12a42754775864a0d3a3b9c4630ee3118433e476f87d61d8a3b6c3eb07da1222227c44f02fd1dae05c80cc8ed3006c0b74767864e0e7c1a54765804204740694763896e11f420a45478a8e0b9a3b0c075068507ae11481ea8de301f41a041ab840e08140d586f08ebf08040ae81e88ebb08c40f1475b845607923acc23303c91d5e15284008eab020c0fb475388ba19fa3a8c2bb08191d3e03a83408a231444018474d80fa079a3a5c101050d1d260dc82868e8f04ec35d4745828a07aa3a1c06503d11d0604982068a831504173473f82020a0a39ec3c901351b9637283f48e77023c102454b886a0ff22a1c54b0a0f0b9c28385428a1b04642864539844a079228ac03104ae14542ae85388e7301d41a24701823604b4380473786660d5a39ac0f705051cce12282808e63071401c472f895e139a396c443093d071e0ec81c700711cae02981a500711ca6077838907851c9e192834c80830b2c02082c884db12040e2849c84d709340fb417982f200e405b826d043d05e60bc826a87f70ac41fd472589820812391c0b90db11c860a1871c8e3f14fc173471d80e207aa135c26b04391c6e10582868e3309c413980388e2f0ed425c84e884bb12c41ad425b84b6097238ac3a109ad1c4e0728707843e088407487068e2309bc102470f82a209ac100470d80e2079a385c26704d200e2384c15100711c1e0d380388e0b04fc0e681708e0712ec13b82048e03120401c46ff827e1aea37ec4c904451bee25583fc8df30f8421083f48def08bc0f2425d84ba00e237ac13f02e11bbe0a886ee8de7068c378c0e900711bbe13082008387070c0a8816e8ddb070c01c46eb865a0d02374c32506751b9e25c835a8a3f159c28f46e589420cea371c6e30392073430f46e38b8a07542ec452f8ace14ba370c13f0ba91b7e18d82dc8dbb191401c46db80f61b6619780628a63050c0f241ed828607b2291c5230aba14c236bc441028605b236ac1d509391b4e12684d68da300c417385110ace14fa367c1430d9b01d40f446cb81120812364c07503cd1b1e22883f08d8b0fac21a84168d870cac1ab46c180de1afe19783408d7b050c35dc06d03d114360948038802b00c400a850f0aca143235cc07d03d5128e20584a303f1146619983608a1700c428585188d6f046c09680388d6b084c0c182808d670a9419d46b1828a0ff2357c14303d11ab619083d88d570e2c02f83608d530fc425a4051828610fc0eb817100a2127a353c089040d1a9600080310a02159c28845058002140e28285028d470ad40a184028d4300cc01a82788d3f0b9c2a385098002142c284469d839a125a34dc0430d3300c40de850f0aca14ca34bc22f0d2b04fc0f246938246045401c4691887205540b7468f81060d3a346c34d094a07da345c2b1067d1a26344867b084a19f2344c42b08421a02343c06d03cd) (q (ReplayFast.packedGroup 6 0x9822c9c1650de513b60b284ec8aeb059438c454d82ca1c2a286c1650e1107060b281c0835705940d541c782ca071a280c1650a1911ce0b286b687ab0594383417982ca05e212dc16504b500e60b2803887370594349430d86ca1a2a185c20b04720a02086c10d061306ec14342fd841a1d52178c143109d0bbe0a081e485d3085414080d505f905960b28651028607a417782f105d2213c442416588ba0592183c2bb06950bf61c1882885cb01dc3ae429180fe0d420b2c657060e0c34443849902ca164c148820f10fd0a460b28593061a0c1c32b888709320a44326887f036220b2148c1650b260c341838657110e125424c81b10c4a15d417e84f709e2184c32d85010b9a0c2c1438101021203ec140873308b6091c2f386d10a160e3c2a68561078e19141cd830906de0b941c0837f0c9218dc269834b057611ca0b2c30d060e195c443849509320a4427b816506e20dd418683070cae126417481cd0b9a118c351865082cb184c0d882ef05e20ba4185820b0bce0f542d8816500f60e64322416582ca1c0604480a882cb05940f443d5824201dc04480a686170c1c185828701ee0f52148c30d060e195c443849509320a442f385010e0221fe0ea86128e03173432681b10c4a15d417e820b0e01140632b8887060e0c34433429186160c34343829109fa12ec2808291039a08d403b81e902b61a9a39dc4c10e750c26184830b06c621fa0f5c14503d5221e32b82ef05e20ba421f865108c6173409f81e900e222162d8839900ea19121fcc34506820fe416982b6910704fc0f1487383b621ca3fcc07d0ff1220603e885a90ff13043614159880a056243ec1b70a1d21ee0db86d090f3083c3a54877841e0a02417c43f028620ba43ac0df01351e863d085ec90e709340fa487185860d822afc23709ad067626b819d09a500c6018855e90df0a6c14b81d90e1520fe26680bb043d149e03b883e821f149c0874417828e105a436c0bb0aa521ae00b80a4903b12ec40e479b8992131426385fe8a6713dc299451b89ee146a2b3c4f10acd0e7e181839e8f0b0c0c3c2435f86be1e6a15fc4b7057d0ffe15083fe8fcf19643f347e58caa1f923f4c5af0fd1207613b881c87d3077c1f4441b899a106a426c4bb10991e4e25c8792806f00cc01b474189821d0228cc4c10a311c7e1f7871e90d3173417a45ff8bfe0bd2043c06f010d0886116876a82f705ec1104867839a1262213c311084e0b22432c50b0aaa0eb2431c65b05e920ee0bf8220883702fc179841b10760882430c2bb1017202c1a7485f854e0cea0e1c035003e070a42ec261012a00e2291c4230a4512460aa8419092205a242dc32f0689216611680b901a11d4621183e10ea103c610380f10405215e264826f09cd21563f981e690a717a4104861490a3200c2c3484f80e207a2426c15104ea080a425c32f00b60d123f7c7ef069d212622b86d0908f04dc0a64471848e11c426a4845846e210e02d82049083200c3fb483f8456079a41ec0710b7114d629a85469077069c0bf48398902139a41bc7bd03d120d611981e290670ec426384e882db0fbc23b841c809f05a4027816c8b6316c417a47d3848a135a1f2c4c709721f4a1f1c3e307c905ae0a3816a8a5714ac289483182aa12fc101482f83aa05a238ec1450e391dbe218876e8f270ed427884e48e03116c1c683a281eb11f425b84e501ea139a2b3c49b09d60c841dc80388a670a6428dc51b0d6e0f3c3c9451b85321c04275450f8482090c285850f0a660e342b3854708b606f2034c51b00d120b60858286905700d400f48298376159a413c54f075920961c6851690470bdc15a435984621c3215fc2bf06b12086252834e903f020c15d877483db01940f643a385020a1c07e8241021a1b421cfc3a3073e1b4240ec0e70409206e12382490da120662d387f50b8514660498518902f051c207481580fe1dd2409c07b03d11cbe25b847d09e21cbc20e435d80b60d72408c155040d203e192834a901b0cac19f480b89421022404c3ef0969069624f8495034a12220e9c1d305351d0e3a1833a900f0bac15b480580fe0e742a440fd848603f414147318172087a0ebc1d70e61200e09f822903c91e6e1eb83dd07721e6a1ffc3270d3d0e9e1a885050a820e9c289400183ba00021a1c2b106860ffa3c4c4cb09e209bc25d8788868712cc1a148018462169a3ffc48509cd1ff60a287588ff7073c117829a8ff308c40f347dd8fba14963de81e68893084c10a8449016614942a347f78e1a168a3fac2330e191f8e32587e28fe701c42dd447b88f6126a06ac23d01aa0a0a297c52f0ab211ca2a2c3ab08e615142a840d581aa08523f8c1950a7d092e0ed808104951fbe250840c8fdb11e426284e48fd70c1418083df07d6102432943e58a820f9428247e98ad616ac3684557828a1bda232c24d09a90b9e23282e70aad1f9e2c186330da11f962c086310da11f8e2bd862b0da11f8608482868fbf16f411985d88fbb16dc11985d28fb719f433984f10cfd150e2a1839a8fb308c411785a281b7036c10a47bd80e216da3d4c7a90f7a1b423ebc5cb0ada171c36846b380ca1aca3eac64f0c5a15f436847d3866212d23d6c29b0f5a0a5a3e8c0fb0505092e12581f68f9f0e7426b47cd82160a0a3e5c64505e91f2618b83d88f8f051c20547c58636) (ReplayFast.packedGroup 6 0x48403b86c5064a0aec1a7807f014a004416582cd053a0a9c3c2851d036e011414246c58cd60a9c37c846302760e8c2e845978b7216ac2da82a705760e941d480411091163e1b587908a3b16e41e485d484030a7c151840881e30c94183408583ca02142ce84bf02aa03c4100859f0872075c0b48143027e166c2318586840312fc0aa84d508ce1b1422e859a810b0794100859f0a4a021428e858f0b2e1d0422183690982054423185870e0a006c01c83b706b5147620282c7058621bc26b40858a4a02142c78443063614742cbc59b028607a41cc88868a3b1354231846710ce161a042c5970b2216340f7829105760e941d4877509aa11bc28b851d010908063cf81e58dfe09140f282010d76050c23185ee8403079434381e50dfe08fc11b852504fa20d40a182010456118c303420183c2060411a808904021c3c0ae85010149224e23085bc906b1aec0f2c6ff047e162c0f2822b073216120f2c1e50286118c2cd46ff847e20d4428823f11261bfc2e14893845208ac446c3990b4521462c582290b0d20d6343823f10a2162a292c3930a4a20d40618837911a174c41b814304f522463d282828a4b0e4c1cc8524911f0424288488d846620d220bc873082e1352445c0c30f791d663ac85a485df08a4177435b8666024c1ad452189821482444c0f103ae059a0d4c1a90911221e038858490f7116c43d4835873216da18cc31909311f4e1f683fc8cf30c9425343c984661a1a1d1c0771069021e1e486790c42021c2fa8397071a16fc32c86330b061a1c11582330c1a176c1d1830a8f4308a434343a3836603f610580fd08b621ec1d145df836e1c6a1e4c087079218642ef887f0cd217b412284d709aa0ea41d2820b048a1ccc1418043032a111c3f145df8792186404385ed0cbe082c122857b0c96025c1cc84d50e660a0c02181950f6e043a1e4c0870fa60f242ef887f0c2e1c5412685f70a4e0e5c2d443c98fa6021c43f83c9072e169429386570f4121fe03d8367104b0cac1a0480584160a0a3f8c2b710191f4e1c98615010e0f242f447af88c61abc33043c984160f2226cc305060613623cac80509ad00a617c8028879309141e487d282f702e40bd82f48efb01dc0f5400d832a1352005c00b001a07ea3b3c045021d116602184588e53119c0a384188e07175415385c88e0302e439884b100c5195e122823f0bb9190615386f88c4b0ccc381413188b6209428840878c4a005c0438641095a01b40448063014e079c07280c5026119063128017010e01b404481ab014d1896043860f80da1c02148c42905760a4218fc443063d0a461488624863f0c7c16e455b80da148e260808f090f02a4053804d0355116602383ca810f021c0bc8683090e19e422c83730726199a22cc6710cf21964319864106ee10a415d807b03d204fc0a185db0cfe0f843b387510812066c22f84590a2e156423a44878cf20d9c1b6866705861ca41ca85be810f01b404381e905db04fc0a185d304f7118c339411385060a0402181b3021d021e044808702f2187413d861707420bb403683730c2a0e84089801d11110bb630b860f06ee0aec03d81e90286186c2918147090e135a13dc17906ce0db430a82c30e52044e1ca85a8810f02240bc808706e6044c0ffc3930cc5044e00e837310fe07fc1d0865d04f61df411f87af02260bb213dc3730cba149c17641ff803a0dcc2ad411380ee217405281130f2a195c0ff827a8ab7221c445855b0fe21e9c1ca8600911701dc444c85d014a044c26b82370cad221e2938393110b0e5c2d9455b8cba0bb61ca85b4810f21fc0bc837700f607a409d813f0286086404383a10cd60cbc37c82a5068908662eb84630cf5021e43f837700f607a40a1808709ae08dc11f82010c0617ec30381470ea1021e43f837700f607a409f814302f2086409d84fd09ae08dc100820502be12b42ad8087026201541a282a5056e1be417687ab034a19f210cc527043121fe0bc84c106da0814161855f10df0e7428c472980ee1ca2312c34b0942135c312840c90bb005c08e80a48e17044c38547af8886135c1d0877d0f5e19ba32bc657040109ee13d81a302dd0f261e4828284330864231866b0f4e181a007c00b001e1dd42bc47f18b6a1e9c2d342198ba21e9c2e1417982aa12fc3534157833a14fc26940b7816e12fc0bc80390432055c10147ad865a21b2391c0890e451e5608e81aa8e530ccc04980630e52146206dc0db08911c0e05c8062811b0234381477f898a1dfa38cc4c90e61045e09381170071012e02580ca8d3b10e434e42bf898e0eec272408b886a0db404582be836b09040da82808e17047401c469183ae1a4202bc49500ae125a384c4c70565025601c84ed01291c1e276850c8de714ec15946b7846e119c1ce84ea8d47006401c4693888e1fc220ec47d08721072241c43908fa106220ec7950f250fbe24183ef08391a2e262853a8c7f1a2c33e842d0c7d1a2e217842b0c79196e262847909dd195e0a880388ca30cc41c5464d86d20f6a159c2b305e910de23e84370929192626484b48c8b120401c463787360f5a1afc39b06bd18960a38487846e0802186c32b061905960b284868c27059443745e782ca2172299c1650a65146e0b2851a8acf05942b341d782ca075a2e6c1650f590bd60b282f48ab705942ad426182ca))) (q (ReplayFast.packedGroup 6 0x16fc2d585a50a2e153c1d6872700fe1c4210ec101010a0ce410e818102021cc43d285a502fe1e244494135837a042c0808237010a113c2308134889f06f40808237010a0ce411b81bd0202113c3d285b50e2e13c4449444f846e1cc2110c6290af21b4202ec8670992132c26685db0b7e218c012805d04410ce639885be837b083c0de42a3889e139a0dec39903790a7604282430f2e020c1d687750a9e0a7c28b41bd85460a1c0de8085037206dc19c853508b60e3c1088237053a037c07187270a1114d626485bf08c614d2284c393030204d410e844f08c614242df85358eb619fa284c4630a120e8c2db875b0ce514263b9875b0b790e8e278879309ce12ec2f54135842208ac16685bf0b7a04d42db429d84ae145414e8536867308dc1218009071e116c0db850b0aaa06e404283930fc60eb43f387070fca1e5c26481350c5106f61cc81bc8547064c14341ed871e21220f5c4550f5106f64338840832b176c2e985d90ba2132409ac4f10e2d02161078135050603ec14080430f6a021426a838f032a111c3d48065037a118c35787d4837b1a640de85730a6904d60f687b5047e15c42fc838f026a0924107845b0e0e1d6209ac1ed047e0e3c1cc85a70bf215c412382490f6a170c09a856902121b4422b81ea826b07b411f83990b4e08cc32b838f0bf215c411b87b500ca019c19c83370e8a181c22b82a30a8e129c284813510621be430441ed841e07b414180fb020203dc14080430f6a13541c78195088e1ea43f4806504561daa0f6c3a30732083c3da82470492116c231838f0b1604243f487a90faa08ac0f6458b88b60a1c0db87e90eb61f521d1c399048e09241d18109071e200c2d187d70eb6115c2ea43a38732219c10787b5048e092411b8085050e00242c5869900ca00fc04f807f11060e8c2d1458b8f6a15a61078287014200fc00482470492021434c417383be05cc10944d980360162247c13b0df10e8e038870082f72164012817a853b15cc28b41e5816a041635e800c816b16442c68569016a0e642c2800d047e1d6c2c54045855e100a006c045001a16cc2ca81050792173a082c045016d0036022859503ca1ee433080b70b9e0e8c2478665092200342f4829d020912462218704820b123c33286270c86115c1c881050a8d0e8e3138643041617a414e845d0cca073426a84570722119c2a381050636110c24c41058a5a1354233865d027e17a431c82c10746198c08288030c010e8e248869c820b11c43c3875103be053205bc4630cc101160f287b9008a041405b85ee820b0e8c0f287b9016f0e641e380b70016136426b84d50dbe0a02006c4d900160a04141810501f2003434c43a383ca01141d185690b1a164405a46df832a1b7a05ac085016907960f287b9899e09f404385250b291c1600e870482af1ed428b87b902ad0b36301822b0b690796122823703ca165433085e90e7620c432e866307c211742108665059a18e415d829109a21022443c32d0e9d0d0e220814300ea0d0a43dc2290d9121be15682f490d712cc3a74867845608a42d1485180fa1daa349c37f0d251d6e0a1875a908f116c2a3453b899614ea41ac13f0d991ae611586b89043133415948198106206240dc78509a51e563ca826a903320843aa474d84561d32408c6f10b791e461bf832706951ca604184d50e5207ea166c375003a1cec41882cc8f0f084c3a88471108d1dfe21484210c791df625f88108e470da416140dd81ba135a36fc2830502010c36f4707836621ea1f1c4bb0e0d0a8e15183e2892310e4248441d89721072309c4f30c2501ce0398722863f006c18f417b845a05ea324c4bb0c91049e093886a8ecf13dc3c3435b89820d6a15fc4b9057d1c4625d87108d8b12dc3bf43ef896e0fba34dc22f11050be617c82b68ac706ec1d4c105050d02d626a80b50a4a0f1c1d48281032a158a1d4c38f016a135c26a828105060ea40ca887b0d3506fe0df8038810b02d4247823f0732118440c86c501091d66143810910351c762e0813f0eb11b1605a84610f6a0924123838f1006162622a856d0b8e1f5c286c8290fc1021605a8085091f1b1426a434f8a4e200c2d14085846e08fc122824704920e6404241eb8ffa181a042c1eb010a15a439d800e810b118422e838f010a169c303810f8ffa170a042c45508c21ed4087808483d70d3c2c4410f837620a43f487d50fae1df42c6408588c21ed405a8525078e123c1438085021e00ec38e850d097e07ac2eb448f816a14941e3846b084a0a1c1cc8767091d1c762c2858710a21c72042c4610e660a04143845d0bde08fc07b867b0b3616e42ea860700ee02123b2c5d10fea16d23a0c0fb111d1bfe3ef870c8dbf03640874085845a0212362c48d0501053e09b814e82f705ec26582f483d71fcc0f54597907a079a05ac20f016d024604880b500c5156e1158730869f11841a740b7808a156c05b458f841617c22adc6bd0ab50b3616282cc8ab7082c2f783a388c60d3e2e0813f074605e61cc85a4816f01141058588810b1d9405b80cc808b021402286bd02f219ec1cc85bb08c60f242eb429d86d6156a022c085008a1af42928399053a18f42d6846307921722166c4430dbd0a761ba801d0c1d011604286bd080a0b1c161808503ca149421484d909ae13542388399073a11bc2c7800f0b2e) (q (ReplayFast.packedGroup 6 0x2e1cc800a821f0404059c0230505002e107800a81330cc41dd86aa80cf0ef4274406189e20c6c1da864c801f0e3c1f083e705cd002e227800b0046003c2d5856b0b5e0a0c140838f01f6042415782210b7a219c2d185a70d3204fc0c781e90426085c03284a503be0cec28182a505520aac2d685b908861e02007c2330456008c0308349001e0a0c140838f01f60424059810f0132171c03381970d32063c109821703be140a033c0670dd2213c15581430ba902661a4810f021203ec1c7800f08b606cc38387a9053e02643ba40b38bf217f411085c280c308cc115802300c206bc05987df0b8e172c2b6819681670bc43b94061872620dc278806104ee0e1427684e30642075c24d4061897607bc059821d10620e8c102847900c2213c25a814307e102ce27881bd0e2d002e01180b30b4a16ac2b585af100a002c07d85a704fe219a059c3930046021411980b30692003c1418281071e03ec08483830bc2179411085c0816708ac13c823304ba05e40594279872617b4005860482f313c40bc425d804606bc00585c1067217ca0d7c5c30672182a0bcc3b502f206bc26384c509c2097420a87a284bb008c005879b0e6a1f220d7c179076a09f40d78793001611e42408279073603b43e486510f4502ce2bc86470bd602cc16641798e2e05e4005825c889f008c38685ab0ad616bc141828101f6088434a85a2870b09d418484ec87070d24007808310321e5c0fd8301075a06442ae419780460e0a005c02303b6002c0fa824b042a084c0598281071e065c09b82e307090e0e14087bb055d02ce0ed802303ea092c141828103221d0428f8215070602ca20ac7c9062e164c24d4385830610520d7c02304fa180c2fc85710bfa0e4c3028283050203dc07d82af0c1613c43c983850e2e06bc07686a10f1d0e1625c83b509ca11e43e486510bfd0ce60dc828086130e6c35642af871e20a213fc28104430e3c3834015807e00520f5c605047217b20e0c385096906ee0848308824711f4277410f86060aba06bc0d710e9017632382208047021402e81bb0246008c25482370382043c11d823d040a01fc230809307321d943938775001e0c0c14f827e821f017409183990b4e11743038461021d070609181c1047608f411c85e50bc215bc13f41c1824601742b881ea8247070419c823b047a048a19cc339038301740e0844f0c1616043188655047608f426c80c3071e0a7437f44d9873216f2227c023046e06f410ec4f1098a131c19a827d012e21341cc844f043a0c5c18d85b106f218da10ec4f109d608741ec83d3103a04bc395837908861592227c3b909be075c2b341bd89e20ed4275847d012606f212ec79b089e0e642d341c180ba070430582390be5070601184c5098e017411b84f109b208ec11e82390f4617942f0856f062e0e642d2838f04ba0a741dc84df0b82070424d4179898a131c3d1844f02f1136627885dd0f360e642d3844f0c061e5c1ce825c889f13c41da825d862e087627583d909020e6a0dec3b5095212c412e88708047017404280230377183411d823d010a18cc32c858307320e3c2df829d022b1fd42ed4023846e045410e823b047a008c091c38f0726192c31583990af60a743ee40238046048c0808109037611741c784550faa11840de41bb8caa160431885bd0a160e3c42386fe8247083c14380230a42003c1cc838f024606ec0dc845d08aa1f540dec7e90ffa1f5a091c38f0caa18c42de87070dfd008e25d820f066a025c278844f0e2e13a42738833073a11f423c800f07320abc091828701ee1bf41bc80230a6a16d2011c0f7064200cc17a802303790abe18081ed901e191a091c32109e206c424f803b066a136409180490b5616d42dd85b103da03c417d85b9055e16b226cc6fd08860de210ec05d043a045411b805d0a1213640c983c70bf217f425d80850a1a182c2908603071e115428b854f075a14d63e187268a1b083c278844f0e2e13a4273883300660c84301839d08fa11e443c880f0c1217fc14385a70576008c07b81bd0bf5142608a805d046e037c07187270a42180a26cc05d0bfa15c408a84bb046e02140f785150076113c30585f90bfa15c413f444f89e213a427383b90c89045608a844f04720e4c2f6444f822a0ce602e821d8726181208ac21d001e045411d823d04720e641c787b30bca1c7414ec20f08b61c1c3f086d0822b0874007805d046e17f42fc85dd0c0609041218399022a09fc30541158b4e1e5c1ce84f109d213ac25b84810c12207c2fd87c5022a048c3c7421d846e1c5c278821d047608f411c85e50bc215bc2f9827f841e0e3c22a850d0da1087602e85710c1607ae2fe85f90bba0904121838f08aa20a436881090e3506f60eb84d8826b08ac38c405d80ba08dc09a419582161efa09ac0850cb213242ad83990b5d017611b8085037a03dc080813510ce017419c8237010a06f407b8101026a0174433821f032a017c10e87110b49065609a81bd04fe042c08480fb046e0214120838f032a0d243cb800f10c906561c7808501ee0404085805d10ce042407d8195043a1e942d5856b0b6a07b438b85b909e21d142de806503d5087602e88670e6106561c780850b12065209ac1bd0202021429a81bd0216042407d8101042208dc04281350692003c1c7845b053a14540c6821d0456) (ReplayFast.packedGroup 6 0x12ec0f3884d018a1c2c1cd832f06820d1436c8091012604cc1bd8053009a0b4c156816f03fa055403480850196196c17a40cb898e0e2a042c4ff089901a61e0838705e61aa2030c4bb0196017c102820709da056c0ae8058807f084c06a8281031e060c34c4015828610fc0b84011857610a420640098022000400185c1026213c403485f306560d8c0dc86f10e961692001c011000600242e88083021a087427885d9037606d422a80610fad002600180110002005427880688007000419584b9002209f4001856d0b8e172c00484ff0ba6122c08582870f9a00fc11b82390a1e01fc2e1845909920e74373836106ca0212004c32b09e20d8c2ec821d036a002437885a2801311540dd83910fad000e000801104fa04e427f81390972000c3e681851121000e09c82370006042c3d2813503d5000e11c823708b608740718197091604e419584b9099e0a1c00481b1021e132425a803103660d9412e8201010a000c02f8355044613bc228848102fd021625c835302460b0a001c2390012043c071832b09720d8426d83bb077e000c1cb80850f7e09ca042c5ab00fa1892001c4b90472002408784c9065612d41ef800302d610e438f841905ea054c0424003881607cc0a4809f0136000c389425d8c76188c31a8272840310a4216816b07d619cc316864f04e500c6182803108e906ce25c832b099221ac25a413989e20d8c19586f1027204044494139843a038c00487490c62195440883910539004600881390b8204c62f687cd105a06cc0db85e50ade178410081310bb9080611b8397026a169209cc0110272043600a82010ada171c2e585d3021a1f32100c0150ada172c2e885d30106042c01f4015843a038c0cb82010029087612187d08403042c3df800904e60a7c150868f0c510056315857b0cd2020c00a41978212177a09cc011027212e40cb825d0472080410e810b0c0909763e683390ced087611b8201026a1e92100c74900121c6c318865510fa19da09cc011000212e409c81978ba6172c2e3856d0f9a20b411b82390a1e170c22c84c90f3904e625c813902161e940c2c21d0c0a065c13d413981c60cac25c871b00120a0c0db82370472090c08784c909ce12d4233847d07be05ac0c2809f0136000c09c84a3040210240a483010d49061625c84c9065612d41ef823709ce119c0f98139081505ae33a862f0ca609ca09cc4c90972139c23c84e9077611f419584b5083e0fc40a186f30805043e30285f90bfa09ca011c0cd00460f5200ac13906020c0c1a840118002005400880690b8217642e881850b96171c2b6871b050608e412185c308ba1754414814307221ae42d1406982d601a423085f280d3042407d810101ee087412e80e3021e01a20b5c16b0e9217ca0b5c0e3050e0a0c0dc81b704861604318865502d619ba12ec4610c15004624580110ada172c2e085d1010600fc0c2c0f70202168c08785c301a3076c11c82fc807f027c38d8283007e0904121869880230f1c0058011030a040410e85e10bca17ac2d280d10582178c22d84630bde150c3b78791057617c210ec1db04721ad20c2c0e70bc215bc2f28287036e06cc3dd850b08c6211c2f7837d028610fc3e982b30805039e11c82828023004407b810101f6042407385dd021e1692073c0e701c6043c30185f90ae217f40b5c0830273142c030884681cf01a4071c24103660a02034c45b01cd004622d84cf043a01a42b785e50bd60a1c0d881b703660a0c28a80df01c6035c04f834d0006004425284a108c606140c183ff0bde04e40a1843f02d5087611b828280d3002c12e86030ae217f4041871b036e06cc141809b013e090c10e80030a26030c034425d826a177c141821d8482090c22d846301ce0e443ea8143087e1f4c37d840310660aca073c5b50fd2020c030c32706fe0d3200ac27d012e0d8c19586f106c60ed419586e704ba0f4c073821c8003002c2e78001002a197c005839704e1005600585cf09e209e2000c00b0002173c030865f002a09e6230866480c312ec00585cf0c4e15dc32187cd105a08dc0c981b7040a017c030860102631eec09840618976132415184aa802b002c2e78061002a0404138c5b300e21eba00ac00b0b9e197422d84bb109a189c2bb8643050e06dc0d98283046e0814418820300fe017c33181470136027c00182710c021eec00a818505760fa41d342718f1205fc2554061876a024c1ad85190efa1c8a000c00b0b9e189c2bb86430bd209cc230800b0cbe17a433280010c02076c11c875503ea19740a384b9076a10743f6828301ee1f2403087cb0586131c04c40018016199432f85e90b9e09c422d8001020216cc11585cf0e4202da000c00b0cba020c33286270aee190c267871b0506026c04f81b7036608dc12180030a22142c00a80010ac20b1c0fc84750582051c3978663057610a4405427382161c6c0db850f0f9909c6264800b076a1c5c11b827104e61b74184873f0b6509de22e866084bb0d8c3cc40d188860c6c1b780d084430554241421d80aa04ba0dec6cf0cc906be27186ac821b20b4086850e832f08ac264832f0e3202e429d811584e220ea087c22b10a10346136835e8167076c17e4085863200e2011c0d100920332005c20f0016021408785bf0c6619642c18023016603ec1408221022905e601c85751071)))) (q (q (ReplayFast.packedGroup 6 0xf3618d849e878f0c0417f8327885a0c9a10ec3030602203a0cac37306a606542c84209841208720d4c4f303510f0e21f878087830f1c27c43bf878e13f21bbc3c706ed0dee1e3837a877b0f1c1e143bb878e0f0213dc3db04f50ee61ec827a876f0f5c13d43b587a609ea1d9c3dd04f504a6094827a825b04b413d4119823209ea08dc11b04f50ebe1d7827a825704ac13d43b1879a09ea1b1c36304f50dae1b5827a86d30da413d437586ea09ea1d4c3d104f50c86190827a874f0f3c13d431d863a09ea18dc31b04f50e8e1db827a87370ee413d4385876609ea1c1c3b104f50dc61da827a862f0c5c13d4315862a09ea1b7c4f104f50486090827a86cf13dc13d435f86e209ea1aac4f504f50496092827a86a70dbc13d4339828205ba198c30105fe108c193c2a705910c661a584a106130c0418284088543093415041bf839606fa176c04903150b560e4822f0529019e263806684f70c242db827b05da186411786c905a90c2613d82ed0c32222c34d42ed8612166413d83c90b6e0e6432f83090b320bb440943098016197c41a827a85e308d4364427b8ba60bc413d42f983ea0942178c2f10cbe0e643de42f18ba6118c367867285ab0e6432f427b8d5e09ea093c1db049a0e64135838f01b5045e044806d0dde049c08b82610ebe029213fc22104fe007416042d387ca0aca168c2010366139a166c3670a450b160d984e483f7020c1078245103213540fd82b908ce051c20381f503750b0e107873e80cf15340338038855f08f407c82828553107c21082508547020c135427784ee19920d4c48104ce13aa098c4050351000e098800280a7014c001416f82de000a0c2c1850005024e04980028443088400142a1882e000a14fc72900050a763be80028117022c001428f9062000a13fc691000509e6362800284e710dc001427187de000a0b6c16d0005069620281a481eb03d4001425d8ede000a128c7830005093e38f800284471dec001421f88fe000a10cc47700050856208800282ab05540014201896e000a0ffc4bd000507d621c800283e710d400141eb8876000a0f2c4bf0005074621980028377106400141b9880a1a220d9c47d0005067e2098002832f0fac0014191880a0b120c7c405091105d620282c282d710c4001415b880a130a0abc1d500c103663cb80830e7902e6112821e8163002c0f24087852e0a6c0ec825a800702e406c81b3016218740ab8675010e163c05c85f1032e16740808283048a1a0c43d800282af02c430e80870be2163c05c86530c5e15fc0ab85d704e61674293818e82af02e411486c903fd03662dd822b10a902e6058861d010e17c40c886088103020404d80d701b21a32058c19f045e175c05884610d0102c60cf82250c12021c2f881db045e175c11885bb0916055c2ce815b0cea04ac0b5866d06d606e4341824d042602e4034821509ae13540ba80b10a8906e61da81b882d7056c33a81570b3a067c11885bb02d61a0c0dd8371036506ee0ab859d02b619d427b812b03720ee40e382990dfa15320b5c0870be2067c1128609045e175c12681db091618bc26b83a509aa084c03481750a7d056e0cf8231031d055e0cf82310b760e5c245819f045e175c11885bb044a182404385f10c5e056c341824d041a076c1c882fd0496116c0ab415b8cea13dc0cf816b02b506e627b83db064215340e8829882b7056c0dc83b9038e14ca0dcc4f707ae0a3c28d416b82b605ac275848108e60a6424983d882d713dc1e683b902d5056e145815a833f1b24331839910a9061e155850482ff061c0cf817e836b0a6c14b826302c9021e043813f02860862043c08707321b343314087810e16ec3f9875c83670e64331418f872e16ea069c0751049021e30e818f0cc6002c2ce80d3010e19d442683e30a02005c0ccc06d0eed063e06981b30d99034e30e81990016198c03a86af0c3a0664005866300ea079c0f480d3027e19ec0c7823481a7187434181990016198c107862f0e9a034c30441998d06021c33a861d0b3a0664006819786e21b02043c61d0c5e0f1c0cb84cf0a4a021c331859d041e0e5c06985bb0e9a18220cbc6830c3a065c2ce800b0cc60e5c02585ba832f0e5c0cb41b38096050c09f86c9065e08d4388864900be1b1c25541af81121c4411a41978b7601dc0cb41998d7a16720cbc08910ba0f8a0c8c6530afe053e11c81db04160c2c14181f5042603540c880430a56053a0bbc52f02ed063e23188030bad04561068429057604520c2c4b7012505be1f5854a82d7071c14c415b89ea15340d7876682a706d409c8243010904e622a83910da220a41d44135898a1ffa099c24d0f2904c623e885682470d4c16041158106206440586b706a1043e11585a881bb132c41040d3847e032e26b84d50502123434940b5816a1652063c23100fa034a05cc25101ba0852042c39105020a0c07c882880d3093c109819909a9018621f849e80b3132439880b90229014e21c8762809701f442d84bb00fa07a402583f7065e0432025c07d03d2079c25d87f900c20ab44268053065e02441a083f900720d9416a836f05a2012c0aa815b00d2016406386d9019607f417a865b0109012e103816f00be012a030c07d03d20be415b82f700a60182086c3450d161c2425a40c588ae116c2ea4093898a2022029c07d0ff2) (q (ReplayFast.packedGroup 6 0xe5c19087cf077105860b081b5099e050c21f882f03aa06961fe8497035a1db20b0c61504f6180411f81b504ee10f4119808b099e050c3e981a506361f340b0427b836a09dc21e84cf011601840a187d30806069417b831b0f96106c115888484ef022c0da84cf028610fc20187d310460692119c20f0d7a1652045c08b0369086e08880f50775078e046829d011e09fa0e0c11b074609ea015c31b06e207040d4802b04f5073e221826c839b0a6c0f1835d00b60ec41b041b58cc2018423185ce82ff0e8414840e585ae0e7c1834037852a0a5c0b2803701ca132c10d817f0a71069e105815282d309a42a68165025a0a6a0b1c261025a06d20a2c295052e046c0b240f38cca018423085ce80c3073c030855705da09da030c61500c2069c03081cf012b04fc0aa81f5039a05a2030c695046616cc0a2866500c202541cb831a812b01840a28665039a1cb2030c305028a199411985b3039e200c30086390852025409f81cd00c20c0c24f849b0cc2033c39f846707c2199c11b840b0976058c0a38888812b0c1411985b3072e051433281cf0642200c30082b5012e033c39f8667046e12ec4268095040a00e41bc881d01e60eda182c1450cca08cc2d981cf041e165409f84910c720c0c1cb82b58b2a124418b832107c6199c00682b507850c0e21481cd0b2a018424d8661001a119c1f0866707c6005c3e38166828b08cc2d988030c0215dc313848b04ee0514181820f02c305840f44303855e04e411d8084839f200c30085770c4e17a40e78233045e16cc30a820b02a6082c2bb82de839f17a40e7853104ed073e24588030c0215dc0e7861504160b7a0e7c2d5039e04fc02487fa834f0ce413b40498316062402481a6860308e416941a781d2069a17fc3e30b290bb60e6813f045e173416a82ed04c10bd6041809a85d314c400642e7823604b401c42e3841e1f32170c3670ff50b7e0ed823906160a0c021803e834f069c01c42dd88860f3216cc4b906e213a2116c49f09ba12620bdc39b09c6075c24e4023845a01c4011817a8177111c0e84023899a02ec01142c580f60d02093c3890779044610082c4807b00f4088401b8036049a0a9c01b02a5053e00d814e85af006c1ff403f803600fa09cc01b0271021600d808485a7006c174400f8036003a12ec01b108d088e00d869e8443006c383421d80361a6207ec01b01f9044e00d811281b7006c06d421980361122088c01b022107b600d86d083a3006c17341c58036150a0ddc01b0a0d068e00d85168343006c285419f803615020cac01b10510586036859482b30c7416c405d8b0e002c2e2404f82861534133826502b2013a017c4f303aa0a52016c1430dc1006e0b0801a8057046c01c401b86020c0c00d864303da088c02e863503421844171802b005e0b84016801b0c86067c19887d508520c141808143032a195440b882e8343067c00d864300ba05d4005859106d606ea02ec2e305c200bc016802b034201743ea41a187ba067a02ec05d0c22067c00d86430016164400e81a30286110436b81710342056202ec36900ba07040e2854d07b1071602e83690f6a196425c84e9098a131c17a83150769070618e812d04f506ee3da865909721cda0d1c36906b5067e045864f07a6022c327801b0c860c0417f819f064e18d20cfc19f0036190c1c9831a833f07d402e849503660f62045c19703e6050c1fe405d82c201741aa83d880bb18440d1863502c2067c32a84fb05c600ac017802d05c2006c321821d00ba002c2c8845d0faa0c14180808b084a103c0a386d68347058400d864305c60b84017802d00560f1c3ea819f0caa050c0ca419f86de0f620cac42f0345058600d83930c85006e18082ff0d9e193c00d8635085a058415282c8830b0dcc360401b865e006c1cb85af00fa1fe41a081950c21058600d830306020e5c2d7807d068a0c8c195834b0c8d015e1958185032e0b4a00dc01b0f6a19641b7825d0ca9006e02b86cf0c9e088420f81d1085a108432a86350636006c10c849d03ae0e6c1ec401b86360d4c02b8161093a075c0e28385003621bc16f416182c20c6c1a98057033e087c10a801b05be21bc1c381c080370d4c02b801b007203ac1d9416186360d4c02b831f05ae0b741568161043e086401c838505e9058624e81610375088602b822104470dc41ec422184ba195402b86cf0c9e0c0c180864704460d7c1a981230b22088431a42238c8e088c18c86348447097432a80570d9e193c18d87b50cb20e6c18481d704450976367845d0c9d068e18082ff0fd61d5c164405787aa09741ed8057110e0bd202bc3d707aa015c1ec417d82861f4a02bc3ed08f213142758453087e125c02b86b1034615d40be43dd88420c261f0830887af0f5412e83d706360ed21ebc6350c9e09741ea83db05c60b84017802d00560f5c3f8805c87b70c5c1da43d784ba10b418cc30306020bfc1eb425d87aa0c0c180836306be0d4c32385910c6a0b0412e864f04430c641a887b50106196411085e4863310b418c425d84ba10a418c425d84ba0f663da865887ab195406983d50c8e074423085cb06320ce21ebc34b05920c8c152876087ab193c1e9c45d0ca907460e8842b0c9d074621281d1085e18d20e8c1d1032e0fea1e8c3b700aa0ed2069c36301a50f3e25c83710fd90c6618183010631) (ReplayFast.packedGroup 6 0x15b422e80ad0f3e1eac1298255007a0e4c1d5403d841a002c08783990106020401e40678bb6019c2ec845d005a0e6442785a2815b1754052c02d02dd019e2e3819f012e017424581d503a20be400185c1012e01740ea82a909e6019c22185c902ea0454320885f0726174409d8323073212e43ec81cc80cf0f8400185c1012e01740ea85290a7a125c24f8467061e102c204814900ce0a9c32082cf000a04f2033c0030b8208342e482bd01b20c6a02dc4570baa11542ec802d0ef1011e25c8371008e06a4190831700ce21a2025c1d500b5000e025800307321fda039c367052e029414a4019864a0dd401a801900e61acc05640a58236071a001c04b0006023e1cc87d880b70e4c047404b8b9e000c13e804b00b61b8a025c5cf0096176402dc45d01bd012e00185cf0ff2168c1cb804b051e045c053805503861bbc21f805b0baa212c0f482a5091d023e42680a68097000c2e787f90b46099412c82610bb6170c025823709ae0e7426a803b0b8e15b4145828d072e111c1dc83d106420d8c2ec85d108da1e12037c15503d6023a02ac36705b9011e27981a905ce0ee2001c5c50b8e01542e7806f0b9202942c3820f0006011c2e1823f019e135c26a82e306fe111c0e24047841e1b242e3856d0232219c11b8249048e040409c828f050e10a410e8013008e02841678065054a216a08cc20f0e7e041e3a685a2800701542e7800301bf1b3c2ea404b8d92173a001c5c5014a161c10780550b9e176c02585a3072e040403782870e7e064c17882370bb6012c2d184bb0b92132400185d106560d8c1b8864909de0d5c0ba821480070e441f980c5042210b42ed84bb03de171c22e81a30bb214dc2ac836f04ae11d400180df10c102962e280550b9e01ec0f380a50bb6012c0d740a58b9e01ec0f4802d0b9e01ec16685d103ce171c1f980c500c2219c2e1823f0f4e135c1d281c480c301ec197806080df01542e786c900de219c1cb807506a61afa037c0550b9e1b242e281850b0e170c11a804b0bb60cbc11f82e306a61bc2036c36f05b101562e2833500ba041c05885db011a046413a84ed0d4601bc0fe806d0d76183c35780a502760db42ea805502aa057c0c882db054a1be2037c05d0b8a0cd4058806f0bb504662e283350162176c25d86cb00b9041e02e83350b8a00cc1a480930bb621341f180170d0e1aec0f0860f01120ddc16b80a481270cd405840598402024c02c40af83b6170a055c7d90fed02a60418328814f0d9c1738298811f098c13081650ed101ce01c86a30252056405582b91029018e09483b2809f068c413403380661304047829d040e1c9403681510a460db40ba852306d6023c199804f00c614640768389024e1c44060406f89761a9a019c03300de12ec353815f0d7500ce03783e3002e00cc0e586f480671af403783e3006619ac2e8845f0cde075c00b84bb011201b410280a500aa08b2037c06f0b6a19c41e480730ba2118c335406f822e185c338809700e6003403d86c103d20d7c09f81070ba2022436c806f015e180c11f821703060a12039c1170c2e1abc03d82fe80df01bc387807306be02a40538017023101ce03983970b690bfe058865c80630aec176803110150bb615d84290fdd0b5e0948119823200e2161c00f094d03a618e8038819b12e41b883b707a2139407484850071031e03b82970536033407681c680530d4c18d83b2804b049403e80c7005200941978745012100a609280c70052220215ac35f0d8109fe29885b884f70dd43c6426d8d7a08ea125c2250a61043e1cb8715049a0914087824b07261b242d9424b8e2a0934122870d021f092c112810e849720042fb41f1894a07c41a6401d803a0dcc056423b88c616e20dac6870b3503ce1b3812b053102760ea809d06ce0a5204ec36702c500f604d803d0139039e0ed824b049a1b4c2328755075611a40dd8550812301d43a7834506a60ada035c091028601ac33f409181221684073800b0d9a199a073c62106b218842df839701ce03cc342836705da06d2104c4c104c21bb42f341b581e61a141cb8367036a176a0d0c36702c3075416e40f381e611842ed40f38aae1d4a073c0f30cce0584073862106b21b242df822f0bb611841cb83670d0905860b080f30cce1b2411785db034206d60ea84630cfe050c417843f034906860b080f30cce1b2411785db08c21a120b0c62101cf039c2fa81610c1a02440798667034216fc03e86be834308e416185a082c303cc333874d100616fc2ed85f501221684080820d050e082407181b70b060684319816081cf17d404885a1041a03cc33386330b06039c306874d100616fc2ed887901c608240db819b834205861c8825c81cf02442d085f501e6199c073836301a219c2073c5f50122168410680f30cce042c0b080e70c1905863a683970b7d03ce04885a1001618841ac83990b7d00c60cd803081231af433f86bb00d704fc23185da80c30d041cb835e809f0224035885d012200e2017c0f3036a00bc30a804f0bd208cc0b0866700c2000402882fe811708ec0f6404f809e165435e81b4809f07bc01788530c2a0584333806103de0022015c369005500be0da808b02c2199c017804d887e07540278298805f06d40b08667009a153421f802f046216cc1cb811b007206a41d3826c809b0764026801484ef))) (q (q (ReplayFast.packedGroup 6 0x171401885a280570d4c1a1401d85ce0edc1d9839b01d1002601585cf00be017400185c10416171c2b685a30722031400485db048a1ccc065828308e2010c07c81ec8013000c2e0820b00ae00242b685c70b46069c2ec80590b86132425c801d00761f041b1805506e205d4361403b846e0e5c036401d8b46000c2e08057001215b42e381a70bb20e5c1b2831b06de0dc41da400980ae174402c85c30006170400e84b10996132426685db021e00242e4886f06a60cfa00ec5a30ba2011c2e4856d0006170402e85c7034e176413e839707220d4c18d801d048a090c12085db06de00a41da80eb018a07b401d86c1025d007600185c104160a0c39f80f7003a161a023c397000617042b685c700a6176c02c85c3034e1764023823702320ad42c3405380b2170c02980050b0d011e00185c106de0b4402381150d82161a02ec0590b86000c2e0820b0b8e15b403180670b0e023c2e4805d0b46054c39f85d9046e09142ed84c906de0b6404fc05105a1017613e806700ba017c2e7409986560d8c1a0408f84fa019c02e85cf00b2170c083827d00ce01742e782b100c60d4c2c380030b82082c080830d068e174403282f480cf019c02b408186de0f3a034c0050b91019e15a80638056173c1cb85a300bf01643a685c280b7076c23280690426112c09b817680b3000c2e085c70ada08e40ed820b05a60b7a00ec07b0039015e01585ce8083002c00640318ff2173a012c009072e1fe42d14009800617040028587041a01042ea845708ba034c2e880830012027c01885c500ae00ec07f85a30fb2009202bc0410baa1174002858708ae034c00185c1041a17440418009013e015c018c0030b821744041820d0baa10b42b682df01f6040408485c30b46219c02985db00620cbc02c400981a6174402085d508ba176422b80030b8200142c3820d0026015c0fd80090bb5015e2ec85c70ada17143718367065e1d3c02b82e707620ea40c681a90936176c233881a80af000c2e0829b0532089411b80b30b85014e00185c1048a0462020c041065e1ce2020c0030b8200142c3820d058e0acc02085db00a6015c2ec805b03fe05ac2e882c1053e093412285c30b8a089420d405b800617040028587041a176c0ad805f00b6170a02fc5d9000617042b6887305be051c41785c480b700142c385db058e016c02f81030216168c2e287ad044e0e742af883e80bf000c2e085db06fa0e5c2d187ad073a135c0ce84d30796095423783130fad016e1968363075e152402f855280af000c2e082b30082176c029832d058e015c0ad846b0f5611941ce85c30aa621b402f85a30a920e5c1b1405787e60292029c32d0082176c1be83f30b8e014c2e180dd096a065c05f8553073a134c3d580ba80a7000c2e080050b0e083416381db049a09ac369805300fe0e742e8836102ea065c0f982a080a7000c17e85c08083010419e88868083000c2e080050b0e0834375804100a60804023835500121712029c0030b8200142c386eb06c61744263832d07060e2c05f85c303b6000c2e082fd01a208dc2e2835509d101062638005058e0dec25c809902ea015a002c0050bb2010422e85d4808300142ec80030b8210bc03d887f0ba20104152805305660cb4375835f021e0c442ed82c90576065c100810c80a701ec163887f0582174400185c100a60cbc1a0835f021e176c0f9824e80a721fc2e880050bb2010415282bb084e0ad2020c07b10b5001643f85d10006170400285db021e0ad2002c07b00b61754216887f0ba20b1c00185c10b8e15b415a805307c21d4415d814b029210241978345054a0fd41658041088e0014072405380f60b040318053095e12cc10d88070689018e16080030b82122c2b684f30b8a082c16f85c309921754100807b00c60d1425a82a507be1d1c1fa40638966014a02dc07b005b0fcc01681e880ab12e41b8836f0fda06cc1ed82bf10d1014608a85d0808f000c2e0836306be174408a8586805700ac02383990b8a168c38680030b82082c2e3856d10ce0e3c2e181db061603540a78195066e0b0a023c399015500f60908367018d00ae015845d007a161c02880030b82171c2b6802d008e17140a9834f0b86076c18040518056117401e85870006170410585c5005a011e172888c805700ac22b85d5007a1af42c3402b80560cd401e838f0b8e07441f9800d0b8a161c37185d907260d9c095808f053500ae1c9856d0b8e000c2e085db008e0e3c0cf81d100aa06ec2a885d906de00f42c3802b0b86132402885c50732168c02d807f00c615d403b885c80c70dbc16c82d10ba20f8433c405b8bb6000c2e081f7046e090c16c83ad0e4e174202ac4a503ba061c19d405182560894309402b808e00f42c38051000617040ed85d906de15b418d827307c20b7c2e2802b094e0c942e8405187e6000c2e0856d0b921c0c21686e505be04ec1cc85c505ca168a023c5d906de00f42c380030b82082c2e286e30256015414c854d06420144031870306d61ba42e8403d808e0e3c01e4047888a1154223805b0bb20a9403385db0726176404b805d09e61ba402385d080cf025c02e80030b821194269833b0726170c1ce832307320d9c2d1812510da0ee418b8868807b025c02e800b007a1764371839306ce0e642d187d9024a0a6a01ec0030b82019c2e381bb0aa2) (ReplayFast.packedGroup 6 0xf2001c06900b600bc1b7806b05d2016c00180070202083c034802f06de01ac2bb873f050e09142f480450c72004c03280ac808b016c017836f00d60c6c022800d041e01a4001800702021cfc14382370362110c0338095011e1264098806e808b01a4313805b07e610f401883fd0fa60114257800f0f9608dc05e405186de01aa027c37100d50136016804d013a0e4c330404d805a19841188399000d002e005804d0b35002e2f78349005a0834005803e809b00b401d8660808309841448321093d002e112800a807f181c33582a30bdd00b630d80410cc100ae03e800680530aec3f74017802e090c143839104410066230823903b600fc185401781c60a0c39f80f90051004603c800680170d9c0438072800f001c005823a800f001c02385b2801f135426b837f0175002e00386cf0b65001e007800b000e117405285b8801f1184005c00f0b52002c2c280070b7a07d42b580930b7e08040f180110b4a0dbc0a785a70992044407a82d102f20c840bd4011801e16a40058585000e16f42d5856b03c616940a7805900ae169a007c0070b7a07d40ea800f04a216fa007c3930b7a075400381f5001e119c10f84d5046e029a007c367092d001e01585a900161614136838f072600ac2d48335016216fc00585850b56001c10585a50066019c426808d05ae00e4059801702ce051c00c85ad002203c417683e701c2013a003c5ab000e0f7c25083e1001e16e40188051054a1d0a003c02b0b5201342d3838f0016161402984a503be028402a833b00ca001c37c802d0b7101561558054814316141c785ab0ad6088c22b80558b7200c435d4053805616a400585850b5603542538219064a08dc11c85b50e761692026c02b0b52002c1a785848037083400d402b8056013402e84630d5e16e2015c04d00ba118c2dc84610b7a00ac26781e103aa10fc41781a507260d9a026c27f08c602aa015c5bf072600ac2de80530097118402e402b86aa00ac2a6812d00aa013411d402b8056012c2d2402b83aa00ac053858503520e741b887970b69012e132804a8027064c05080d700260872043c25b025a021a05cc43f0fa500d63308023806a186a001c023000502d63fa8002812b025400140498092000a000c181000102ce0df8002815f0b5400140ad9106000a055c695000502a61778002813f1a6c001409b8dee000a047c78b00050086010800281030724001406f8312000a036c18b000501a6114800280cf04fc001405d845e000a02dc05d0b3e016c00186bd0ee5016e3d0805a80c71a5c001405d80c6016c034861f00ba08a4033406980b6018c29c813f00cf1dcc001406380b6018c125861e80c7002c0de405b80c6016c364822f00061dcc357807500b5018e30f80630d0e167c02ec00b00b9018e031805b8cca016c26c4063906a08d402dc0c300b6167c1ac861f0016199402e807d0fbe1abc3b9405f80de18fa02ec6c90cc9016e03b83c9000607a40a184630cf90166105802480af1e84001405585c2000a029c35502d20512028c4610062100201ec0b5007a011e41a8002808711c412380ca807b118c01e859a807f06dc01f403d8d9e02d201dc3990b7208c401e403786d60cac1624005849a076c106838d000900d6005859a80630504001402b82560d5414c4029850206dc0cd8112804f091426b873305061edc1bf8220804b0e3407180fc80130cac004401d86c61b0a004c3630265000e0018056800b036c1354003806200242e2801d0b9200942ec802b000a161c01a80290bb60d5400180270ba20d8c0664003801217141aa80030b8209e416c8050805300742e480250bb200242e280050b0e000c2e0820d0b8e11742ea80290496170a01ac0030b8208342e384c50996176c2e180298da60dfc0734025803a172400485c5004a00a4190801d0b9200242e2848b066a000c2e085c7088a00142c3820d006a176c01b823704b6135c26a85c306fe02ec0ed826b10e6016c0cf83e10152129a01bc5c9000a161c01b80d30ba100de00185c1041a00242e283670bb6020c13580370b8500d600485c506ce172400185c1010213142a6809e805300742e480290057002401285c4805300a400485c506ce00ac1dc40298006170400e80690b0e08342e4802906c6048c2e880830ba20e7400485c500061704346835103e20aec0fc8147004a08dc00485c500061704179827102da176c1e284a9049a03bc05c85c28053007400485c506ce0ecc2e480090b8a0d9c08d82e7004a002401485c48057046c1738029838e11ea00ec0090b8a00ac00e858700f600d200ec01d005600ec02185d9000617042e88083041a0c6c00485c506ce00a41da80f702360b9c02383c50dd6019404d40478bb20c6c00485c506ce073a021c01d0bb200ac18d80090b8a0d9c01d81c1038e00a440683b505ce0ab41d7847b10d100ae00485c500560e5c3ec402b8e1a00aa01bc225006d00ee0188352803b000c2e0801d0bb600ec1a98365021e174201dc45d0686175201ac12b04f500ae1cb85a2803b00242e2801d00620d52013c0030b82083400485c5046e097c0578754803b00c400485c5004e099c1a9801c804f00242e28031004e0d4c00e8135095a1d3a013c02b004e0bac1968090804f0d4c00485c510d221bc18a801d068e0bec01a807d004d00c61cb83350012)) (q (ReplayFast.packedGroup 6 0x29a005c00500460074004805b06ce002c007801b0022075400f8021002d000603c803906420002004c0030032007403c802f0732002200cc01900b6008e23080628033007400b80190022024c010c1ad00f900761cb8008802b01c400a40178016005a007c00f00b500060ab8000803702e400040198062000200bc16f000100563578000802700540004011905e0002007c43f0001002e0a18000800b1af400040038d9e00060008003002500060018067013600040024009810e010a003c067010201740578027053500060008463008d00161cc800c8007118c000c0010c36000c33e804b000d000e000861b0006166c0048005022e003c33582b50015003e000861b0006166c004803700761982004c0010c36003c003c00303690016001859b000a000430d839700a6021c0458297053601cc0e34005800a000430d81d501e50016000861b0256014c01c81d90642126c02b83b88007001c00b80010c36000c00286c906ce1dcc02e4007800e000430d800500060d9c3b840058012004436480050bde000c0268084801300240f480050bde0114000861b00d2210a004c0050bde000430d8009003201a402288428033000c042800903c200142f786c90099002600881e6800b000430d80050c0e08940f3883d0002186c0028607044a0062002c0030002186c002836700121dcc02e80198d92005e1cc86608013000430d8003000a0d9c3b980078002186c41e809e800b000c000861b0c5a0e5c00280010c36021c33e808508c2019c04f808100da023c00380390525001600280528007000430d800300ba1dcc00c80170002186c001822503aa00740fa80210012019424b4009841a07bc303809700361984004803e803b000430d8019002e000c04382250042181c0ed820d03de18f43bf81750732198400e866b007e020c17e82bb046e0d44405839d00d500761b1832b02660072010c0010342186a00cc5ef0032005c00180010c360084011828f037205843bf4023883e000430d80230372017a011c0010082186a010c5ef0002186c1128607010e0174316839108c219f412e81d505ba14b431e8021046e0a2c13b82608043000430d81d50bde0a3c14c80a7025a0634377820900fe19ac01482bb0522053440584d102e5006600b80010c36000c02e8069008a080c0a882e7009e07543b940178002186c00780028023000430d800f872e021a001c0030d9219841ca85968007000430d8145000617bc04b80010c36003c01c825b00361b24330400f825a074a001c0010c36051400081630c3500060018001001d000e00780110b36040400c802300ee18b42be80250cfa0e5c1438021002e1f6c0d885ef050608dc03a8203007a07a40af8002804b003c008859b020200643a48076802301ec00c8023001e01dc316857d065e0d141a0837306be004401285ee8023011400840198046003c13e820b012217bc03d832f030a01141a28011856e0bac04486db003200441024023801e09f401180610121008e007802300c2166a011c077001e18b42be887907221cfc12482208043166c080827d012218b42be8045002e17ba00cc04500aa0812008c0ed0041003e13e80110056079c00786070b3601dc316857d0122006408582e3071a0a1c0c9823d08b606dc0f6401984fa0044015803503ce003c303832f004601dc3168099007a0d1433582f7055a18f43b8845b038a0dfc1c087b1060e07d4028401184fa00ac00880190bde07a404486a7090e057403781988033082c13e802b00ee15f400c80490c0d004613e802b00ee15f40f3800f0c0e004401680450119004625680770c5a15f40088033008a01642f74033895a004413e802b03ce003c30380770afa00cc046c5ef04160062019c185006607940bf863c80ef011c13e80350a3a00061cc8000805701dc015803480df028c04681aa809f01a403c82988093003c0f3401d809e012400e403980e601bc01c409388860c6c1b386d48123166c107861a803f12740b88321003d006e31686070036166a008c35f00220d02035c46700d5014602880650929008606180c0800f0084003408f8192001a046c11d000d022e08f8006810f08c4003407180e2001a03bc077000d021626783c080fb133c0c7406b89d601aa03cc35500d501ce134806a80df099c035406984ca01aa032c1b300d5015e271806a80ab09bc035405389e601aa024c4b900d5011625d806a80770e4c01d4041851a010201ec32f012100c621f817c804f164c024400d80021852001c317093d00060018595000200340188027109e001a013c397004d000e35e800c8003000c000806a804f009c006800300d600bc1b7805b08c202a2013c00d000601ac017836f0466180402d86270aee11540138007072202142b182af0115009e02d84610169003e11580068003083c000400d8cc2118c330800d08ba016a006c02f000601ac1b783970025000e001800f016d000e13e84cf005e13ec24583bf00060032007c27d099e00bc27d848b007a083c1f986270aee10fc0a186fb001e17a43578071000e211439f400f848a009c007403d8d7a00f2021c70d000d004e05a8006801b004c006827d005e133c27d848b0c0208fc31385770506010c08480fb043a21da006c27d005e180426784fb091608fc313800d07e6003a009c20f020a) (ReplayFast.packedGroup 1 0x1000600341cc8014800300140058001003a01e423080068003002c02d801d0012075400980011056)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2448849 : (runProg 6 (evenMask 217) (s2448849,get4 s2448849 0) p2448849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h30 h44 h58 h59 h60 h61 h62 h64 h73 h84 h90 h92 h122 h188
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have u54 := (R (R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64) u190 190)
  have u46 := (R (R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64) u190 190)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u38 := (R u54 (R u46 (R u37 Z1913 37) 46) 54)
  have u110 := (R u46 Z2329 46)
  have u118 := (R u54 Z2753 54)
  have good : Claims4 f s2448849 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),(R (R Z1388 u89 89) u92 92),(R (R Z2592 u118 118) u122 122),Z4056⟩,⟨Z499,(R (R (R Z1628 u30 30) u64 64) u160 160),Z2841,Z4158⟩,⟨Z770,(R u37 (R u7 Z1971 7) 37),Z3319,Z770⟩,⟨Z1076,(R u46 (R u37 Z2281 37) 46),Z3931,Z1076⟩⟩,⟨⟨Z287,(R Z1498 u89 89),(R u60 Z2649 60),Z4078⟩,⟨(R (R Z572 u44 44) u140 140),(R u37 (R u1 Z1677 1) 37),(R u57 Z2926 57),(R (R Z572 u44 44) u140 140)⟩,⟨Z797,Z2057,Z3445,Z797⟩,⟨(R u71 Z1161 71),Z2388,Z3959,(R u71 Z1161 71)⟩⟩,⟨⟨(R u7 Z341 7),Z1558,(R u84 Z2689 84),Z4113⟩,⟨(R Z649 u69 69),(R (R Z1813 u67 67) u97 97),(R u121 Z3041 121),(R Z649 u69 69)⟩,⟨(R u84 Z903 84),(R (R Z2166 u110 110) u122 122),Z3665,(R u84 Z903 84)⟩,⟨Z1212,Z2430,Z4000,Z1212⟩⟩,⟨⟨(R u73 (R u65 Z428 65) 73),Z1584,(R u62 (R u54 Z2768 54) 62),Z4134⟩,⟨(R u7 Z723 7),(R u37 Z1879 37),Z3252,(R u7 Z723 7)⟩,⟨(R u84 Z1002 84),Z2222,Z3825,(R u84 Z1002 84)⟩,⟨(R u90 Z1331 90),(R u57 Z2490 57),Z4036,(R u90 Z1331 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1400,(R (R Z2615 u59 59) u179 179),Z4060⟩,⟨(R u73 Z522 73),Z1634,Z2858,(R u73 Z522 73)⟩,⟨Z775,(R u101 (R u71 Z1997 71) 101),Z3327,Z775⟩,⟨(R Z1124 u118 118),(R u101 Z2317 101),Z3943,(R Z1124 u118 118)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u90 Z1531 90),(R u60 Z2655 60),Z4087⟩,⟨(R Z596 u92 92),Z1727,(R u121 Z2935 121),(R Z596 u92 92)⟩,⟨Z802,(R Z2086 u9 9),Z3491,Z802⟩,⟨(R u71 Z1171 71),Z2401,Z3965,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z362 71),Z1563,(R u54 (R u37 Z2710 37) 54),Z4117⟩,⟨Z689,(R (R Z1839 u44 44) u164 164),(R u121 Z3144 121),Z689⟩,⟨Z932,Z2170,Z3701,Z932⟩,⟨(R u84 Z1219 84),(R u46 Z2439 46),Z4005,(R u84 Z1219 84)⟩⟩,⟨⟨(R (R Z465 u9 9) u26 26),Z1589,Z2808,Z4140⟩,⟨(R u71 Z739 71),(R u101 Z1889 101),Z3260,(R u71 Z739 71)⟩,⟨(R (R u84 Z1018 84) u92 92),Z2254,Z3895,(R (R u84 Z1018 84) u92 92)⟩,⟨(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R u57 Z2503 57),Z4041,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨Z141,Z1447,Z2632,Z4068⟩,⟨(R u73 Z531 73),Z1647,Z2894,(R u73 Z531 73)⟩,⟨Z782,Z2028,Z3384,Z782⟩,⟨(R u7 Z1135 7),(R u62 (R u46 Z2339 46) 62),Z3949,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u90 Z1538 90),Z2674,Z4095⟩,⟨Z609,Z1752,(R u121 Z2940 121),Z609⟩,⟨Z808,(R u121 Z2102 121),Z3522,Z808⟩,⟨Z1182,Z2411,Z3970,Z1182⟩⟩,⟨⟨(R u71 Z367 71),Z1569,(R u101 Z2745 101),Z4121⟩,⟨(R Z703 u110 110),Z1855,Z3231,(R Z703 u110 110)⟩,⟨(R u84 Z948 84),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3754,(R u84 Z948 84)⟩,⟨Z1224,Z2479,Z4009,Z1224⟩⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z1594,Z2824,Z4146⟩,⟨(R u71 Z748 71),(R u101 Z1896 101),Z3298,(R u71 Z748 71)⟩,⟨(R (R u84 Z1022 84) u92 92),Z2262,Z3907,(R (R u84 Z1022 84) u92 92)⟩,⟨Z1353,(R (R Z2537 u81 81) u97 97),Z4045,Z1353⟩⟩⟩,⟨⟨⟨Z185,Z1489,Z2643,Z4072⟩,⟨Z547,(R Z1657 u92 92),(R Z2908 u118 118),Z547⟩,⟨Z791,Z2053,Z3390,Z791⟩,⟨(R u7 Z1145 7),(R u62 (R u46 Z2348 46) 62),Z3953,(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1554,(R u84 Z2680 84),Z4105⟩,⟨(R u73 Z631 73),Z1765,(R u121 Z3037 121),(R u73 Z631 73)⟩,⟨(R Z833 u145 145),(R u46 Z2135 46),Z3610,(R Z833 u145 145)⟩,⟨Z1197,Z2418,Z3974,Z1197⟩⟩,⟨⟨Z386,Z1580,(R u54 Z2760 54),Z4130⟩,⟨(R u7 Z714 7),Z1866,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u7 Z714 7)⟩,⟨(R (R Z969 u67 67) u81 81),Z2218,Z3820,(R (R Z969 u67 67) u81 81)⟩,⟨Z1228,(R Z2485 u110 110),Z4013,Z1228⟩⟩,⟨⟨Z479,Z1600,Z2834,Z4152⟩,⟨Z761,(R u101 Z1938 101),(R (R Z3311 u124 124) u126 126),Z761⟩,⟨Z1051,(R Z2273 u124 124),Z3923,Z1051⟩,⟨(R (R Z1365 u59 59) u155 155),Z2583,Z4051,(R (R Z1365 u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z1389 u89 89) u92 92),(R (R Z2593 u118 118) u122 122),Z4057⟩,⟨Z503,(R (R (R Z1629 u30 30) u64 64) u160 160),Z2843,Z4161⟩,⟨Z771,(R u37 (R u7 Z1973 7) 37),Z3321,Z771⟩,⟨(R u54 Z1080 54),(R u46 (R u37 Z2285 37) 46),Z3937,(R u54 Z1080 54)⟩⟩,⟨⟨Z288,(R Z1499 u89 89),Z2650,Z4079⟩,⟨Z579,(R u37 (R u1 Z1678 1) 37),(R u57 Z2927 57),Z579⟩,⟨Z799,Z2064,Z3446,Z799⟩,⟨(R u71 Z1163 71),Z2389,Z3961,(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 Z342 7),Z1559,(R u84 Z2692 84),Z4114⟩,⟨Z652,(R (R Z1814 u67 67) u97 97),(R Z3050 u124 124),Z652⟩,⟨(R u90 (R u84 Z905 84) 90),(R Z2167 u122 122),Z3666,(R u90 (R u84 Z905 84) 90)⟩,⟨(R u84 Z1213 84),Z2432,Z4001,(R u84 Z1213 84)⟩⟩,⟨⟨(R (R u73 Z436 73) u89 89),Z1585,(R u62 (R u54 Z2771 54) 62),Z4135⟩,⟨(R u7 Z725 7),(R u37 Z1880 37),Z3257,(R u7 Z725 7)⟩,⟨(R u84 Z1006 84),Z2250,Z3854,(R u84 Z1006 84)⟩,⟨(R (R u90 (R Z1335 u89 89) 90) u92 92),(R u57 Z2493 57),Z4038,(R (R u90 (R Z1335 u89 89) 90) u92 92)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u60 Z1401 60),(R (R Z2616 u59 59) u179 179),Z4061⟩,⟨(R u73 Z523 73),Z1635,Z2859,(R u73 Z523 73)⟩,⟨Z777,(R u101 (R u71 Z1999 71) 101),Z3328,Z777⟩,⟨(R Z1128 u118 118),(R Z2325 u110 110),Z3944,(R Z1128 u118 118)⟩⟩,⟨⟨(R u7 Z306 7),(R u90 Z1532 90),(R u60 Z2658 60),Z4089⟩,⟨(R Z597 u92 92),Z1732,(R u121 Z2936 121),(R Z597 u92 92)⟩,⟨Z803,(R u121 Z2093 121),Z3501,Z803⟩,⟨(R u71 Z1172 71),Z2404,Z3966,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z363 71),Z1565,(R u37 Z2716 37),Z4118⟩,⟨(R Z700 u110 110),(R (R Z1842 u44 44) u164 164),(R u121 Z3149 121),(R Z700 u110 110)⟩,⟨Z935,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3746,Z935⟩,⟨(R u84 Z1220 84),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4006,(R u84 Z1220 84)⟩⟩,⟨⟨(R u73 Z467 73),Z1590,Z2811,Z4141⟩,⟨(R u71 Z740 71),(R u101 Z1891 101),Z3261,(R u71 Z740 71)⟩,⟨(R u84 Z1019 84),Z2256,Z3897,(R u84 Z1019 84)⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),(R u121 Z2516 121),Z4042,(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩⟩⟩,⟨⟨⟨Z159,(R (R (R Z1469 u30 30) u61 61) u157 157),Z2637,Z4069⟩,⟨(R u73 Z535 73),(R Z1653 u92 92),Z2895,(R u73 Z535 73)⟩,⟨Z785,Z2029,Z3385,Z785⟩,⟨(R u7 Z1137 7),(R u62 (R u46 Z2341 46) 62),Z3950,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z320 71),(R u90 Z1543 90),Z2676,Z4101⟩,⟨(R (R Z621 u5 5) u9 9),Z1755,(R u121 Z2942 121),(R (R Z621 u5 5) u9 9)⟩,⟨Z809,(R u121 (R u73 Z2106 73) 121),Z3545,Z809⟩,⟨Z1184,Z2412,Z3971,Z1184⟩⟩,⟨⟨(R u71 Z368 71),Z1571,(R Z2748 u118 118),Z4122⟩,⟨(R Z704 u110 110),Z1858,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R Z704 u110 110)⟩,⟨(R u84 Z950 84),Z2201,Z3756,(R u84 Z950 84)⟩,⟨(R u84 Z1225 84),(R Z2482 u110 110),Z4010,(R u84 Z1225 84)⟩⟩,⟨⟨(R u73 Z473 73),Z1595,Z2829,Z4147⟩,⟨(R u71 Z749 71),(R u101 Z1901 101),Z3299,(R u71 Z749 71)⟩,⟨Z1028,Z2264,Z3911,Z1028⟩,⟨Z1358,Z2541,Z4046,Z1358⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z1494 u89 89),Z2645,Z4073⟩,⟨(R (R Z569 u44 44) u140 140),(R Z1658 u92 92),(R Z2909 u118 118),(R (R Z569 u44 44) u140 140)⟩,⟨Z794,Z2054,Z3415,Z794⟩,⟨(R u7 Z1148 7),(R u46 (R Z2351 u38 38) 46),Z3954,(R u7 Z1148 7)⟩⟩,⟨⟨Z334,Z1555,(R u84 Z2683 84),Z4107⟩,⟨Z635,Z1773,(R u121 Z3038 121),Z635⟩,⟨Z864,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3613,Z864⟩,⟨Z1202,Z2420,Z3975,Z1202⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),Z1581,(R u62 (R u54 Z2762 54) 62),Z4131⟩,⟨(R u7 Z716 7),Z1867,Z3245,(R u7 Z716 7)⟩,⟨(R u84 Z997 84),Z2219,Z3822,(R u84 Z997 84)⟩,⟨(R u57 Z1248 57),Z2486,Z4016,(R u57 Z1248 57)⟩⟩,⟨⟨(R u90 Z482 90),Z1603,Z2836,Z4153⟩,⟨Z764,(R (R Z1957 u110 110) u118 118),(R (R Z3312 u124 124) u126 126),Z764⟩,⟨Z1058,(R Z2274 u124 124),Z3925,Z1058⟩,⟨(R (R Z1366 u59 59) u155 155),(R (R Z2588 u118 118) u122 122),Z4053,(R (R Z1366 u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z1390 u89 89) u92 92),Z2594,Z4058⟩,⟨(R Z514 u9 9),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2847,Z4164⟩,⟨Z772,(R u37 (R u7 Z1974 7) 37),Z3322,Z772⟩,⟨(R u54 Z1089 54),(R u101 Z2313 101),Z3939,(R u54 Z1089 54)⟩⟩,⟨⟨Z293,(R u90 Z1527 90),(R u60 Z2652 60),Z4082⟩,⟨(R Z593 u92 92),Z1712,(R u57 Z2928 57),(R Z593 u92 92)⟩,⟨Z800,(R u57 Z2067 57),Z3449,Z800⟩,⟨(R u71 Z1165 71),Z2394,Z3963,(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z343 7),Z1560,Z2700,Z4115⟩,⟨Z681,(R (R Z1817 u67 67) u97 97),(R u121 Z3142 121),Z681⟩,⟨(R u90 Z908 90),(R (R Z2168 u110 110) u122 122),Z3668,(R u90 Z908 90)⟩,⟨(R u84 Z1215 84),Z2434,Z4002,(R u84 Z1215 84)⟩⟩,⟨⟨Z440,Z1586,(R u54 (R Z2776 u38 38) 54),Z4136⟩,⟨(R u71 Z733 71),(R u37 Z1885 37),Z3258,(R u71 Z733 71)⟩,⟨(R u84 Z1008 84),Z2251,Z3866,(R u84 Z1008 84)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R u57 Z2497 57),Z4039,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u60 Z1404 60),(R (R Z2618 u59 59) u179 179),Z4064⟩,⟨Z525,Z1636,(R u54 Z2863 54),Z525⟩,⟨Z778,(R u101 (R u71 Z2000 71) 101),Z3351,Z778⟩,⟨Z1129,(R u62 (R u46 Z2332 46) 62),Z3946,Z1129⟩⟩,⟨⟨(R u7 Z315 7),Z1534,(R u60 Z2661 60),Z4091⟩,⟨(R Z598 u92 92),Z1749,(R u121 Z2937 121),(R Z598 u92 92)⟩,⟨Z804,(R u121 Z2096 121),Z3506,Z804⟩,⟨(R u71 Z1174 71),Z2406,Z3968,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z365 71),Z1566,(R u101 Z2740 101),Z4119⟩,⟨(R Z701 u110 110),(R (R Z1843 u44 44) u164 164),(R u121 Z3150 121),(R Z701 u110 110)⟩,⟨(R Z938 u20 20),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3749,(R Z938 u20 20)⟩,⟨(R u84 Z1221 84),Z2468,Z4007,(R u84 Z1221 84)⟩⟩,⟨⟨(R u90 (R u73 Z469 73) 90),Z1591,Z2815,Z4142⟩,⟨(R u71 Z745 71),(R u101 Z1892 101),Z3262,(R u71 Z745 71)⟩,⟨(R (R u84 Z1020 84) u92 92),Z2258,Z3901,(R (R u84 Z1020 84) u92 92)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u122 122),(R u121 Z2519 121),Z4043,(R (R (R u90 Z1340 90) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z1470 u30 30) u61 61) u157 157),Z2641,Z4070⟩,⟨Z538,(R Z1654 u92 92),(R Z2906 u118 118),Z538⟩,⟨Z788,Z2048,Z3386,Z788⟩,⟨(R u7 Z1139 7),(R u46 Z2342 46),Z3951,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1550 u126 126),(R u84 Z2677 84),Z4103⟩,⟨(R u73 Z626 73),(R (R Z1760 u66 66) u97 97),(R (R u121 (R Z2945 u89 89) 121) u122 122),(R u73 Z626 73)⟩,⟨(R u1 Z819 1),Z2117,Z3551,(R u1 Z819 1)⟩,⟨Z1191,Z2414,Z3972,Z1191⟩⟩,⟨⟨(R u71 Z369 71),Z1572,(R u62 (R u54 Z2755 54) 62),Z4124⟩,⟨(R u7 Z707 7),Z1859,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u7 Z707 7)⟩,⟨(R u84 Z952 84),Z2203,Z3757,(R u84 Z952 84)⟩,⟨(R u84 Z1226 84),(R Z2483 u110 110),Z4011,(R u84 Z1226 84)⟩⟩,⟨⟨(R u90 (R u73 Z476 73) 90),Z1597,Z2830,Z4148⟩,⟨(R u71 Z751 71),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3300,(R u71 Z751 71)⟩,⟨Z1032,Z2267,Z3918,Z1032⟩,⟨(R (R Z1363 u59 59) u155 155),(R (R Z2565 u58 58) u178 178),Z4049,(R (R Z1363 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z1495 u89 89),Z2646,Z4074⟩,⟨(R (R Z570 u44 44) u140 140),(R u37 (R u1 Z1666 1) 37),Z2910,(R (R Z570 u44 44) u140 140)⟩,⟨Z795,Z2055,Z3424,Z795⟩,⟨(R u7 Z1149 7),Z2382,Z3955,(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z339 7),Z1556,Z2685,Z4108⟩,⟨(R u73 Z637 73),Z1787,(R u121 Z3039 121),(R u73 Z637 73)⟩,⟨(R (R Z885 u20 20) u26 26),Z2158,Z3645,(R (R Z885 u20 20) u26 26)⟩,⟨(R Z1205 u20 20),Z2424,Z3976,(R Z1205 u20 20)⟩⟩,⟨⟨(R u73 (R u65 Z418 65) 73),Z1582,(R u62 (R u54 Z2764 54) 62),Z4132⟩,⟨(R u7 Z720 7),Z1869,Z3246,(R u7 Z720 7)⟩,⟨(R u84 Z999 84),Z2220,Z3823,(R u84 Z999 84)⟩,⟨(R u57 Z1250 57),(R Z2487 u110 110),Z4034,(R u57 Z1250 57)⟩⟩,⟨⟨(R u90 Z485 90),Z1606,Z2837,Z4154⟩,⟨Z768,Z1958,(R (R Z3313 u124 124) u126 126),Z768⟩,⟨(R (R Z1070 u69 69) u81 81),Z2276,Z3927,(R (R Z1070 u69 69) u81 81)⟩,⟨Z1384,(R (R Z2589 u118 118) u122 122),Z4054,Z1384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z1391 u89 89) u92 92),Z2613,Z4059⟩,⟨(R u73 Z520 73),(R (R (R Z1632 u30 30) u64 64) u160 160),Z2855,(R u73 Z520 73)⟩,⟨Z774,(R u101 (R u71 Z1988 71) 101),Z3324,Z774⟩,⟨Z1103,(R u101 Z2316 101),Z3941,Z1103⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z1529,Z2653,Z4085⟩,⟨(R Z595 u92 92),Z1726,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R Z595 u92 92)⟩,⟨Z801,(R u57 Z2076 57),Z3469,Z801⟩,⟨(R u71 Z1169 71),Z2395,Z3964,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z344 7),Z1562,(R u54 (R u37 Z2703 37) 54),Z4116⟩,⟨Z686,Z1818,(R u121 Z3143 121),Z686⟩,⟨Z917,(R (R Z2169 u110 110) u122 122),Z3670,Z917⟩,⟨Z1217,Z2435,Z4003,Z1217⟩⟩,⟨⟨Z455,Z1588,Z2806,Z4139⟩,⟨(R u71 Z736 71),(R (R u37 (R Z1888 u5 5) 37) u38 38),Z3259,(R u71 Z736 71)⟩,⟨(R (R u84 Z1017 84) u92 92),Z2253,Z3868,(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R u57 Z2499 57),Z4040,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u60 Z1413 60),(R (R Z2619 u59 59) u179 179),Z4067⟩,⟨Z529,Z1646,(R (R Z2884 u64 64) u184 184),Z529⟩,⟨Z780,Z2011,Z3382,Z780⟩,⟨(R u7 Z1132 7),(R u62 (R u46 Z2335 46) 62),Z3948,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z316 7),(R u90 Z1537 90),(R u60 Z2664 60),Z4093⟩,⟨Z599,Z1750,(R u121 Z2939 121),Z599⟩,⟨Z805,(R u121 (R u73 Z2100 73) 121),Z3519,Z805⟩,⟨(R u71 Z1175 71),Z2409,Z3969,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z366 71),Z1568,(R u101 Z2742 101),Z4120⟩,⟨(R Z702 u110 110),(R (R Z1844 u44 44) u164 164),Z3211,(R Z702 u110 110)⟩,⟨(R Z940 u20 20),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3752,(R Z940 u20 20)⟩,⟨Z1223,Z2470,Z4008,Z1223⟩⟩,⟨⟨(R u73 Z470 73),Z1592,Z2817,Z4143⟩,⟨(R u71 Z746 71),(R u101 Z1895 101),Z3263,(R u71 Z746 71)⟩,⟨(R (R u84 Z1021 84) u92 92),Z2260,Z3905,(R (R u84 Z1021 84) u92 92)⟩,⟨Z1341,(R u121 Z2525 121),Z4044,Z1341⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R (R Z1471 u30 30) u61 61) u157 157),Z2642,Z4071⟩,⟨Z546,(R Z1655 u92 92),(R Z2907 u118 118),Z546⟩,⟨Z790,Z2051,Z3388,Z790⟩,⟨(R u7 Z1141 7),(R u62 (R u46 Z2345 46) 62),Z3952,(R u7 Z1141 7)⟩⟩,⟨⟨(R u71 Z331 71),Z1553,Z2679,Z4104⟩,⟨Z628,(R (R Z1761 u66 66) u97 97),(R u121 Z3036 121),Z628⟩,⟨(R u1 Z823 1),(R u46 Z2124 46),Z3608,(R u1 Z823 1)⟩,⟨Z1196,Z2415,Z3973,Z1196⟩⟩,⟨⟨(R u71 Z370 71),Z1579,(R u62 (R u54 Z2758 54) 62),Z4125⟩,⟨(R u7 Z713 7),Z1865,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u7 Z713 7)⟩,⟨Z961,Z2217,Z3816,Z961⟩,⟨(R u84 Z1227 84),(R Z2484 u110 110),Z4012,(R u84 Z1227 84)⟩⟩,⟨⟨(R u90 Z478 90),Z1598,Z2833,Z4149⟩,⟨Z758,(R u101 Z1932 101),Z3310,Z758⟩,⟨(R Z1046 u5 5),(R Z2270 u124 124),Z3921,(R Z1046 u5 5)⟩,⟨(R (R Z1364 u59 59) u155 155),Z2577,Z4050,(R (R Z1364 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z1496 u89 89),Z2647,Z4075⟩,⟨(R (R Z571 u44 44) u140 140),(R u37 (R u1 Z1672 1) 37),(R Z2911 u118 118),(R (R Z571 u44 44) u140 140)⟩,⟨Z796,Z2056,Z3443,Z796⟩,⟨(R u71 Z1158 71),Z2383,Z3956,(R u71 Z1158 71)⟩⟩,⟨⟨(R u7 Z340 7),Z1557,(R u84 Z2686 84),Z4110⟩,⟨(R u73 Z644 73),Z1799,(R u121 Z3040 121),(R u73 Z644 73)⟩,⟨(R u90 (R u84 Z901 84) 90),(R (R Z2164 u110 110) u122 122),Z3663,(R u90 (R u84 Z901 84) 90)⟩,⟨(R u84 Z1209 84),Z2427,Z3979,(R u84 Z1209 84)⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),Z1583,(R u54 Z2766 54),Z4133⟩,⟨(R u7 Z722 7),Z1870,Z3251,(R u7 Z722 7)⟩,⟨(R u84 Z1000 84),Z2221,Z3824,(R u84 Z1000 84)⟩,⟨(R u57 Z1253 57),Z2488,Z4035,(R u57 Z1253 57)⟩⟩,⟨⟨Z493,Z1612,Z2839,Z4157⟩,⟨Z769,(R u37 (R u7 Z1962 7) 37),(R (R Z3316 u124 124) u126 126),Z769⟩,⟨(R (R Z1072 u69 69) u81 81),(R u46 (R u37 Z2278 37) 46),Z3929,(R (R Z1072 u69 69) u81 81)⟩,⟨Z1385,(R Z2591 u122 122),Z4055,Z1385⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2448849 ok2448849)
