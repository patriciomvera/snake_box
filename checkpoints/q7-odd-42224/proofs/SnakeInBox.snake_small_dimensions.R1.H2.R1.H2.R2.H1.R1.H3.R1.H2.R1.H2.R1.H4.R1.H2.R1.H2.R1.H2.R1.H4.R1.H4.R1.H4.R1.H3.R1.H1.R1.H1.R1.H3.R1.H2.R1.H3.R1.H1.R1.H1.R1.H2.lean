import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2471839 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1695751) (lf 57349) (lf 57349)) (lf 125906229502117) (lf 106115691421873) (lf 1941613)) (node (node (lf 1302663) (lf 102266795671606) (lf 1302663) (lf 1302663)) (lf 130304812884109) (lf 15906480325) (lf 62129789599792)) (node (node (lf 14429708439) (lf 16107044936) (lf 14429708439) (lf 14429708439)) (lf 12550840499) (lf 14967087323) (lf 8389492828)) (node (lf 12819095707) (lf 103916399665309) (lf 1013431976714698912) (lf 3178785))) (node (node (node (lf 4630814725) (lf 17046757502) (lf 4630814725) (lf 4630814725)) (lf 127005875364007) (lf 1614019) (lf 132507057873125)) (node (node (lf 14026940557) (lf 13087752250) (lf 14026940557) (lf 14026940557)) (lf 7449600047) (lf 62127843418185) (lf 9445818463007429755056)) (node (node (lf 1269787) (lf 17047347326) (lf 1269787) (lf 1269787)) (lf 103915996995749) (lf 12839366271999406604316) (lf 69827176415294)) (node (lf 12953329823) (lf 9298023808194401632412) (lf 8634112179769926238370) (lf 3350935))) (node (node (node (lf 1122439) (lf 139648446742556) (lf 1122439) (lf 1122439)) (lf 127555161325704) (lf 963883583311200390) (lf 9298240007368016167116)) (node (node (lf 12013707411) (lf 117660629778496) (lf 12013707411) (lf 12013707411)) (lf 35737416605713) (lf 1794259) (lf 17114783975)) (node (node (lf 981871590655615122) (lf 131956831289446) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015642742935) (lf 139103053652125) (lf 141304224686305)) (node (lf 6644080675) (lf 69823216705583) (lf 1892455) (lf 3277151))) (node (node (node (lf 112711552835717) (lf 139649520484396) (lf 112711552835717) (lf 112711552835717)) (lf 1053944579064430763) (lf 1794255) (lf 140203907735787)) (node (node (lf 12147990677) (lf 15301640259) (lf 12147990677) (lf 12147990677)) (lf 132504104607917) (lf 52232641470487) (lf 8255135803)) (node (lf 8117414155484147122316) (lf 105016045559979) (lf 140202699612375) (lf 3293443)) (node (lf 55528894275589) (lf 140200551866551) (lf 16175145189) (lf 10470088732)))) (node (node (node (node (lf 1204357) (lf 14362402902) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 141300197744801) (lf 68726792478821)) (node (node (lf 1695919) (lf 12214403126) (lf 1695919) (lf 1695919)) (lf 8707709976289488486540) (lf 15906480269) (lf 132507191877809)) (node (node (lf 118209782210711) (lf 14362992726) (lf 118209782210711) (lf 118209782210711)) (lf 12282388643) (lf 14967070931) (lf 141304224653533)) (node (lf 14966841503) (lf 139100906021021) (lf 1153045214430625952) (lf 3227941))) (node (node (node (lf 10000375941) (lf 102265050841116) (lf 10000375941) (lf 10000375941)) (lf 15637733541) (lf 1613893) (lf 130307900350637)) (node (node (lf 11879587985) (lf 117660227125306) (lf 11879587985) (lf 11879587985)) (lf 16040468655) (lf 62128917192721) (lf 67076786634802)) (node (node (lf 50031738707987) (lf 131955757547606) (lf 50031738707987) (lf 50031738707987)) (lf 99517749035156) (lf 16980353243) (lf 9445881521099734106334)) (node (lf 12953329821) (lf 35738356244535) (lf 59380406698052) (lf 3227975))) (node (node (node (lf 1188959098322862084) (lf 105564659515436) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 96218878664867) (lf 360328107062231048) (lf 9298226494919463764140)) (node (node (lf 7748434236364146507923) (lf 131954281152576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11215908654132681342992) (lf 14698569875) (lf 16577781943)) (node (node (lf 18143888236565) (lf 139654083887216) (lf 18143888236565) (lf 18143888236565)) (lf 1107989974220161190) (lf 69825498701911) (lf 1157564759124345056)) (node (lf 11476983971) (lf 96114251522628260181950494) (lf 56631426072614) (lf 3309933))) (node (node (node (lf 918828892453732493) (lf 12080144436) (lf 918828892453732493) (lf 918828892453732493)) (lf 59926672416811) (lf 1925339) (lf 140203907735727)) (node (node (lf 1482901) (lf 16107044931) (lf 1482901) (lf 1482901)) (lf 16174686353) (lf 1108007568553951382) (lf 16980599003)) (node (lf 2214846487) (lf 102816351084699) (lf 9371950412022486253726) (lf 3162383)) (node (lf 12148056227) (lf 140200551833759) (lf 7315742819) (lf 12080701492)))) (node (node (node (node (lf 1335431) (lf 15301927012) (lf 1335431) (lf 1335431)) (lf 10847144907794593103878) (lf 1153027620231151776) (lf 62129722662957)) (node (node (lf 3288473609) (lf 123157516910646) (lf 3288473609) (lf 3288473609)) (lf 3288719403) (lf 647239) (lf 141303419347121)) (node (node (lf 10805764233) (lf 15302516836) (lf 10805764233) (lf 10805764233)) (lf 6863008549520194945170) (lf 16846119067) (lf 1153060609606910172)) (node (lf 53330676293663) (lf 106115557073053) (lf 7181492323) (lf 3326247))) (node (node (node (lf 13221666949) (lf 10469572636) (lf 13221666949) (lf 13221666949)) (lf 15637815461) (lf 15369609413) (lf 132507057823917)) (node (node (lf 1204243) (lf 131953878499386) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 1080987069898670284) (lf 2023603)) (node (node (lf 102815008792731) (lf 126458870415456) (lf 102815008792731) (lf 102815008792731)) (lf 34638307581975) (lf 16980386013) (lf 9445881518900173848766)) (node (lf 12953329809) (lf 35738356211759) (lf 59380406452260) (lf 3244363))) (node (node (node (lf 1122437) (lf 11543371820) (lf 1122437) (lf 1122437)) (lf 129204227498147) (lf 745539) (lf 69826572574827)) (node (node (lf 1243008891726479364) (lf 1597512) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 132503030849709) (lf 14832672917) (lf 8523849851)) (node (lf 414348759850500108) (lf 9076653868811560468630) (lf 105784551419033653416149022) (lf 1157563658807279808)) (node (lf 8338730055520019054755) (lf 140200686117051) (lf 9076870068535266394278) (lf 3260783))) (node (node (node (lf 385055) (lf 13893009460) (lf 385055) (lf 385055)) (lf 130304007577771) (lf 6241755205) (lf 8855513644349823500462)) (node (node (lf 1237015) (lf 17046683715) (lf 1237015) (lf 1237015)) (lf 3691421747) (lf 6510272585) (lf 17114816699)) (node (lf 6375596059) (lf 9224227824150619963546) (lf 123710025212113) (lf 3326223)) (node (lf 125906229436579) (lf 9371806279240076607646) (lf 16040960235) (lf 12483354682)))) (node (node (node (node (lf 873787397950718084) (lf 16107233392) (lf 873787397950718084) (lf 873787397950718084)) (lf 12282355879) (lf 565315) (lf 68726792429645)) (node (node (lf 2951695242168969035784) (lf 138550679928886) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 4228243499) (lf 1695943) (lf 9445818464107210014896)) (node (node (lf 10738647188) (lf 16107823216) (lf 10738647188) (lf 10738647188)) (lf 3557179412) (lf 68725718605853) (lf 1153060608667254972)) (node (lf 53330676293649) (lf 139100905971885) (lf 15369789603) (lf 3178801))) (node (node (node (lf 73735) (lf 125354795368476) (lf 73735) (lf 73735)) (lf 127555161342116) (lf 1630279) (lf 139104127590605)) (node (node (lf 5570207763) (lf 13087801408) (lf 5570207763) (lf 5570207763)) (lf 1450033) (lf 6107619411) (lf 1859795)) (node (node (lf 120407194820755) (lf 126459138850916) (lf 120407194820755) (lf 120407194820755)) (lf 34088551759894) (lf 139103322218653) (lf 141304359002305)) (node (lf 8265006124671624773776) (lf 69823350956063) (lf 1062977070778040484) (lf 3195219))) (node (node (node (lf 95117487743109) (lf 125355869110316) (lf 95117487743109) (lf 95117487743109)) (lf 129205167055019) (lf 1695949) (lf 69826438291503)) (node (node (lf 99516339626131) (lf 14362001475) (lf 99516339626131) (lf 99516339626131)) (lf 12953460909) (lf 120960373522580) (lf 8523833451)) (node (lf 6936696433977169445004) (lf 549473243359494170) (lf 123710025195679) (lf 3227907)) (node (lf 55528894275619) (lf 140200686117039) (lf 9076870067985174806694) (lf 3187075))) (node (node (node (lf 1187975) (lf 126455917625396) (lf 1187975) (lf 1187975)) (lf 130304007577741) (lf 14832771277) (lf 1974385)) (node (node (lf 10671546515) (lf 14362001480) (lf 10671546515) (lf 10671546515)) (lf 3959873587) (lf 1794139) (lf 68727732019293)) (node (lf 10805829783) (lf 106115557187757) (lf 141302345474257) (lf 3227927)) (node (lf 12148056197) (lf 4362584096) (lf 16846282987) (lf 1105987))))) (node (node (node (node (node (lf 286739) (lf 1105999) (lf 286739) (lf 286739)) (lf 125905692565637) (lf 106115691421857) (lf 62129722712165)) (node (node (lf 1433735) (lf 105565330604086) (lf 1433735) (lf 1433735)) (lf 6936768500368374268044) (lf 13758931085) (lf 62129655382064)) (node (node (lf 14429905047) (lf 16912449608) (lf 14429905047) (lf 14429905047)) (lf 12148170915) (lf 14832853203) (lf 141304224768189)) (node (lf 14966579355) (lf 139100906021045) (lf 1153045214564941984) (lf 3277089))) (node (node (node (lf 10000343173) (lf 94568469331996) (lf 10000343173) (lf 10000343173)) (lf 8486322024707295297670) (lf 1630403) (lf 139104396091627)) (node (node (lf 10805715081) (lf 12482838586) (lf 10805715081) (lf 10805715081)) (lf 11879702699) (lf 62128917192781) (lf 1007715)) (node (node (lf 32437673631771) (lf 123159664394326) (lf 32437673631771) (lf 32437673631771)) (lf 103915996881045) (lf 15101305051) (lf 69826371108926)) (node (lf 15100813471) (lf 9298010295745849426076) (lf 1876069) (lf 3178821))) (node (node (node (lf 1237127) (lf 98967589650476) (lf 1237127) (lf 1237127)) (lf 1400875) (lf 1035941177349128326) (lf 9298240007368016167084)) (node (node (lf 10403111059) (lf 123158187999296) (lf 10403111059) (lf 10403111059)) (lf 62126769446957) (lf 1728659) (lf 17114783959)) (node (node (lf 981886983952629915) (lf 138553901154406) (lf 981886983952629915) (lf 981886983952629915)) (lf 135802505322647) (lf 9298167940976811278492) (lf 141304224686273)) (node (lf 2886000675) (lf 69823216705567) (lf 61029808365607) (lf 3318163))) (node (node (node (lf 112711552966797) (lf 100067638165556) (lf 112711552966797) (lf 112711552966797)) (lf 1053944579064422562) (lf 1925327) (lf 132507192090799)) (node (node (lf 1286293) (lf 15302418532) (lf 1286293) (lf 1286293)) (lf 132503030833297) (lf 122609976631495) (lf 114248139091603012690067514)) (node (lf 8117414157133615890572) (lf 103916399648939) (lf 140202699612319) (lf 3326211)) (node (lf 10773132750418740527108) (lf 140200551866543) (lf 131957033582820) (lf 11543085063)))) (node (node (node (node (lf 1335429) (lf 15033171975) (lf 1335429) (lf 1335429)) (lf 56628540137507) (lf 106115557105825) (lf 68726792478765)) (node (node (lf 927837191354318982) (lf 12214460470) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707709974640019669132) (lf 8707854109071898083468) (lf 141303419347177)) (node (node (lf 7896026205551422750854) (lf 15033172047) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12282388627) (lf 16846151899) (lf 141304224653501)) (node (lf 8191210140627843104918) (lf 106115557138605) (lf 1859683) (lf 3211559))) (node (node (node (lf 11074117765) (lf 105563585773596) (lf 11074117765) (lf 11074117765)) (lf 11879637129) (lf 55530505183301) (lf 139104127639725)) (node (node (lf 14027071633) (lf 123157785346106) (lf 14027071633) (lf 14027071633)) (lf 11745452199) (lf 132506252353741) (lf 2056439)) (node (node (lf 10404368998033204142098) (lf 138552827412566) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846776247694688404) (lf 14832853149) (lf 9445881521099734106302)) (node (lf 15100813469) (lf 35738356244527) (lf 59380406698020) (lf 3342663))) (node (node (node (lf 1188989884648439812) (lf 11543273516) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 102816082665643) (lf 647245) (lf 9298240007367613317292)) (node (node (lf 1220629) (lf 138551351017536) (lf 1220629) (lf 1220629)) (lf 11216124826914795126800) (lf 14832787653) (lf 16577650871)) (node (node (lf 51129237069845) (lf 139654889193596) (lf 51129237069845) (lf 51129237069845)) (lf 1107989974220161174) (lf 69825498701855) (lf 1157564759124345024)) (node (lf 12013854883) (lf 106115691405495) (lf 131407277777063) (lf 3342701))) (node (node (node (lf 918828892453707908) (lf 13087703092) (lf 918828892453707908) (lf 918828892453707908)) (lf 59926403964965) (lf 1053962173398220994) (lf 140203773485287)) (node (node (lf 99516339626117) (lf 16107724912) (lf 99516339626117) (lf 99516339626117)) (lf 132504104607889) (lf 1108003719927611542) (lf 16980598971)) (node (lf 4228128799) (lf 7010609527555859234970) (lf 1843297) (lf 3211535)) (node (lf 15369281699) (lf 7084410014100092207262) (lf 7315742763) (lf 12214255623)))) (node (node (node (node (lf 1335443) (lf 15435874311) (lf 1335443) (lf 1335443)) (lf 11745419427) (lf 9445602264933595480224) (lf 68727060930637)) (node (node (lf 3288604689) (lf 125356540198966) (lf 3288604689) (lf 3288604689)) (lf 3288719399) (lf 778319) (lf 141303419314385)) (node (node (lf 10805747849) (lf 15435874383) (lf 10805747849) (lf 10805747849)) (lf 1482805) (lf 9224371956933029675162) (lf 1153060609606910140)) (node (lf 35736342732817) (lf 139101174472877) (lf 6913024035) (lf 3195179))) (node (node (node (lf 13221798021) (lf 13892812828) (lf 13221798021) (lf 13221798021)) (lf 15637717129) (lf 13758931077) (lf 139104396091597)) (node (node (lf 1543675923) (lf 138550948364346) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 1008921229322190992) (lf 2056419)) (node (node (lf 102814874558611) (lf 131956428636256) (lf 102814874558611) (lf 102814874558611)) (lf 34088551858214) (lf 15101304989) (lf 9408965512754617893054)) (node (lf 15100813457) (lf 35738356211743) (lf 130307497681093) (lf 3260747))) (node (node (node (lf 1187977) (lf 13892943916) (lf 1187977) (lf 1187977)) (lf 129205167038635) (lf 876611) (lf 69826572574823)) (node (node (lf 10537312403) (lf 1695811) (lf 10537312403) (lf 10537312403)) (lf 12953460911) (lf 14765670596) (lf 8389615723)) (node (lf 414348759850450956) (lf 1531963) (lf 105785658223678075989245982) (lf 3162371)) (node (lf 1351717) (lf 106115691372719) (lf 8781695141208057757862) (lf 3285391))) (node (node (node (lf 647199) (lf 117659824472116) (lf 647199) (lf 647199)) (lf 130303739125925) (lf 7315497029) (lf 9372026984762365821102)) (node (node (lf 47832446984211) (lf 17047249022) (lf 47832446984211) (lf 47832446984211)) (lf 3959857203) (lf 794711) (lf 16846250171)) (node (lf 4228112407) (lf 9224218816401005428890) (lf 141302345490653) (lf 3178773)) (node (lf 12148121765) (lf 1581121) (lf 16846266603) (lf 12885426183)))) (node (node (node (node (lf 1089541) (lf 16912449543) (lf 1089541) (lf 1089541)) (lf 15503581351) (lf 581699) (lf 68726792429613)) (node (node (lf 9731940489) (lf 139650191573046) (lf 9731940489) (lf 9731940489)) (lf 7449468971) (lf 1827023) (lf 8892402629997261095088)) (node (node (lf 10067542152) (lf 16912449615) (lf 10067542152) (lf 10067542152)) (lf 29140413874196) (lf 68725987057741) (lf 2089087)) (node (lf 10625756950164884652048) (lf 139100905971869) (lf 15772475619) (lf 3244337))) (node (node (node (lf 188423) (lf 126454307012636) (lf 188423) (lf 188423)) (lf 1044931881714614408) (lf 56630687899719) (lf 139104127590573)) (node (node (lf 1812127763) (lf 12885491776) (lf 1812127763) (lf 1812127763)) (lf 35737416622125) (lf 5839151123) (lf 1859763)) (node (node (lf 120409073901723) (lf 131956697071716) (lf 120409073901723) (lf 120409073901723)) (lf 105015642841255) (lf 16980353229) (lf 141304358904033)) (node (lf 1335331) (lf 34638576148527) (lf 1044961022799544484) (lf 3277149))) (node (node (node (lf 95118293082253) (lf 126455380754476) (lf 95118293082253) (lf 95118293082253)) (lf 129205167022243) (lf 1679555) (lf 110620845065368920025317422)) (node (node (lf 10537312403) (lf 14362894422) (lf 10537312403) (lf 10537312403)) (lf 11879686289) (lf 14765555860) (lf 8523833435)) (node (lf 8117288054694580748428) (lf 549473243359428634) (lf 140202833862871) (lf 3252619)) (node (lf 29140078338053) (lf 140200686117023) (lf 132506789404901) (lf 3195259))) (node (node (node (lf 1302673) (lf 131953475846196) (lf 1302673) (lf 1302673)) (lf 103915460010125) (lf 15906513101) (lf 62129856946225)) (node (node (lf 12282159251) (lf 15033172040) (lf 12282159251) (lf 12282159251)) (lf 3691405347) (lf 6376104027) (lf 68727664902236)) (node (lf 12819112095) (lf 106115557187741) (lf 123709890896033) (lf 3277079)) (node (lf 15369412773) (lf 35738289045536) (lf 16040943787) (lf 1597575))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1695879) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229436549) (lf 141300197744829) (lf 68727060930667)) (node (node (lf 1433759) (lf 12214362166) (lf 1433759) (lf 1433759)) (lf 8707709976289488486564) (lf 15906611405) (lf 132507192107217)) (node (node (lf 100615985488019) (lf 17046683720) (lf 100615985488019) (lf 100615985488019)) (lf 12148170899) (lf 16846135515) (lf 139105067180253)) (node (lf 12819095703) (lf 103916399599773) (lf 9445746397716005126304) (lf 3178789))) (node (node (node (lf 11074084997) (lf 98966515908636) (lf 11074084997) (lf 11074084997)) (lf 11879637157) (lf 1728707) (lf 132507057873069)) (node (node (lf 11879456905) (lf 12482895930) (lf 11879456905) (lf 11879456905)) (lf 11879702695) (lf 62128917192777) (lf 1007667)) (node (node (lf 32437539397651) (lf 125358687682646) (lf 32437539397651) (lf 32437539397651)) (lf 103366241173668) (lf 139103322218715) (lf 141304358756543)) (node (lf 123708011454623) (lf 9298023808193998979228) (lf 59930162520101) (lf 3227973))) (node (node (node (lf 1368199) (lf 100067101294636) (lf 1368199) (lf 1368199)) (lf 58827831877675) (lf 4899528773) (lf 8855504637150434525356)) (node (node (lf 12013723795) (lf 125357211287616) (lf 12013723795) (lf 12013723795)) (lf 62125695672337) (lf 14698602707) (lf 17114783927)) (node (node (lf 981886983952621714) (lf 139653412798566) (lf 981886983952621714) (lf 981886983952621714)) (lf 135801968320663) (lf 1826911) (lf 141304224555201)) (node (lf 11208532131) (lf 69823216672815) (lf 60480052543558) (lf 3342687))) (node (node (node (lf 918820095555379332) (lf 102266661453876) (lf 918820095555379332) (lf 918820095555379332)) (lf 1417261) (lf 1794243) (lf 140203907735783)) (node (node (lf 12147925125) (lf 15435874371) (lf 12147925125) (lf 12147925125)) (lf 12953460881) (lf 1108007568553951430) (lf 17114833147)) (node (lf 1302559) (lf 138001394393259) (lf 8265145767599913156766) (lf 3350935)) (node (lf 10773348923200854310916) (lf 140200551866527) (lf 1925227) (lf 11543830572)))) (node (node (node (node (lf 1597573) (lf 15033491552) (lf 1597573) (lf 1597573)) (lf 56628540203047) (lf 869299194305052832) (lf 68727060930661)) (node (node (lf 1187857) (lf 13893025846) (lf 1187857) (lf 1187857)) (lf 8707709976289488437388) (lf 1695823) (lf 132507057856721)) (node (node (lf 10805764245) (lf 15034081376) (lf 10805764245) (lf 10805764245)) (lf 12550824099) (lf 14967070875) (lf 141304224522429)) (node (lf 1318945) (lf 106115557138589) (lf 6913040483) (lf 3227943))) (node (node (node (lf 13221601413) (lf 10469531676) (lf 13221601413) (lf 13221601413)) (lf 15637815463) (lf 55530236715013) (lf 139104396091621)) (node (node (lf 14027202705) (lf 125356808634426) (lf 14027202705) (lf 14027202705)) (lf 12819226795) (lf 123709085556881) (lf 2023651)) (node (node (lf 10404369013426501148690) (lf 139652339056726) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103366241058964) (lf 139103053766813) (lf 9445881521099733975230)) (node (lf 106113677893777) (lf 35738356244511) (lf 55531914428452) (lf 3162443))) (node (node (node (lf 9731907717) (lf 13087637548) (lf 9731907717) (lf 9731907717)) (lf 129204361732267) (lf 745551) (lf 1957999)) (node (node (lf 29139004465171) (lf 139650862661696) (lf 29139004465171) (lf 29139004465171)) (lf 11879702701) (lf 14832787605) (lf 1144050110474928310)) (node (lf 18143888187405) (lf 1107986125593821334) (lf 69825364451415) (lf 1157564759124213952)) (node (lf 12013887651) (lf 106115691405487) (lf 128108608413863) (lf 3211631))) (node (node (node (lf 139271) (lf 12080185396) (lf 139271) (lf 139271)) (lf 216197523944275980) (lf 6241787981) (lf 140203773485231)) (node (node (lf 10537312389) (lf 16912449603) (lf 10537312389) (lf 10537312389)) (lf 8855301943827497320592) (lf 1108007568553853078) (lf 17114816747)) (node (lf 6375612447) (lf 9224227824150620029098) (lf 53332555735073) (lf 3244303)) (node (lf 99517413499043) (lf 9371810785588751483038) (lf 7449960491) (lf 12214919222)))) (node (node (node (node (lf 1597587) (lf 15436144742) (lf 1597587) (lf 1597587)) (lf 12282290339) (lf 1153027620231053472) (lf 68727060930605)) (node (node (lf 5436088337) (lf 126456051843126) (lf 5436088337) (lf 5436088337)) (lf 4228259887) (lf 909391) (lf 141303419314353)) (node (node (lf 87970997764232) (lf 15436734566) (lf 87970997764232) (lf 87970997764232)) (lf 29140480991253) (lf 1810525) (lf 1153060609606779068)) (node (lf 53328528777233) (lf 139101174472861) (lf 15504023779) (lf 3244331))) (node (node (node (lf 7231862348606289805445) (lf 117658213859356) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15637815433) (lf 15369543813) (lf 139104396091565)) (node (node (lf 1812111379) (lf 139650460008506) (lf 1812111379) (lf 1812111379)) (lf 16040583343) (lf 1080978823360118928) (lf 2056403)) (node (node (lf 120409073885339) (lf 138553498501216) (lf 120409073885339) (lf 120409073885339)) (lf 34088551858198) (lf 139103322218701) (lf 141304359002353)) (node (lf 15101075617) (lf 69823350956087) (lf 130307497435301) (lf 3293515))) (node (node (node (lf 24740957921293) (lf 117659287601196) (lf 24740957921293) (lf 24740957921293)) (lf 102816082649251) (lf 876635) (lf 62129856897071)) (node (node (lf 12147925139) (lf 1597519) (lf 12147925139) (lf 12147925139)) (lf 16174686383) (lf 14765670548) (lf 8389615707)) (node (lf 121508719763613) (lf 279255615845777434) (lf 123710025195735) (lf 3187075)) (node (lf 29140078338083) (lf 106115691372703) (lf 9076843046387410583718) (lf 3342703))) (node (node (node (lf 647215) (lf 123157382692916) (lf 647215) (lf 647215)) (lf 130304812884139) (lf 7315628109) (lf 9372026984762097385646)) (node (node (lf 47832447049751) (lf 647240) (lf 47832447049751) (lf 47832447049751)) (lf 3557187619) (lf 712777) (lf 16846119099)) (node (lf 6375858207) (lf 9224227823600260169882) (lf 123710025212065) (lf 3227925)) (node (lf 11611185285) (lf 35738356162593) (lf 15906726059) (lf 12886007872)))) (node (node (node (node (lf 2483200005) (lf 16912539772) (lf 2483200005) (lf 2483200005)) (lf 15503646887) (lf 680003) (lf 68726792233005)) (node (node (lf 10805715085) (lf 105565599039546) (lf 10805715085) (lf 10805715085)) (lf 4228243495) (lf 1958095) (lf 9445818464107209818288)) (node (node (lf 10738647176) (lf 16913129596) (lf 10738647176) (lf 10738647176)) (lf 29140413874196) (lf 68725987057693) (lf 69827176546398)) (node (lf 10805829789) (lf 139100905906333) (lf 15504007331) (lf 3326257))) (node (node (node (lf 319495) (lf 131951865233436) (lf 319495) (lf 319495)) (lf 127554490237064) (lf 98530627489893313900199942) (lf 130307497500845)) (node (node (lf 10134659219) (lf 12885549120) (lf 10134659219) (lf 10134659219)) (lf 62125695688749) (lf 12470404365078690807826) (lf 1728691)) (node (node (lf 120409073868947) (lf 138553766936676) (lf 120409073868947) (lf 120409073868947)) (lf 105015642841239) (lf 14832738461) (lf 141304358904001)) (node (lf 2617548835) (lf 34638576148511) (lf 1062975421309026468) (lf 3211615))) (node (node (node (lf 112711552868493) (lf 131952938975276) (lf 112711552868493) (lf 112711552868493)) (lf 837765199746654370) (lf 1794253) (lf 110621361578709332567638062)) (node (node (lf 12147925139) (lf 15033172035) (lf 12147925139) (lf 12147925139)) (lf 16174686381) (lf 1761367) (lf 8523833403)) (node (lf 8117414157133615939732) (lf 549471593488007194) (lf 123710025162911) (lf 3260675)) (node (lf 55528894341157) (lf 105015911309487) (lf 15638257893) (lf 3219847))) (node (node (node (lf 1433745) (lf 138550545711156) (lf 1433745) (lf 1433745)) (lf 130304812884133) (lf 14027432077) (lf 62129789829200)) (node (node (lf 14429642899) (lf 15301640264) (lf 14429642899) (lf 14429642899)) (lf 3691405331) (lf 6241869907) (lf 8389607532)) (node (lf 14966595743) (lf 139101174472891) (lf 141302345474209) (lf 3195163)) (node (lf 15369281669) (lf 35738289045536) (lf 15772442795) (lf 589831))))) (node (node (node (node (node (lf 1106053) (lf 14362001415) (lf 1106053) (lf 1106053)) (lf 8412526040113556504708) (lf 141300197744817) (lf 62129722712109)) (node (node (lf 1695903) (lf 13087719478) (lf 1695903) (lf 1695903)) (lf 8707655931444491223180) (lf 14832738445) (lf 132507192074417)) (node (node (lf 118209782145171) (lf 14362001487) (lf 118209782145171) (lf 118209782145171)) (lf 12550856883) (lf 14832853147) (lf 139105067180221)) (node (lf 14966579351) (lf 139100906021037) (lf 1153045214564843680) (lf 3195173))) (node (node (node (lf 13221568645) (lf 100066027552796) (lf 13221568645) (lf 13221568645)) (lf 11208532105) (lf 1859779) (lf 139104127639781)) (node (node (lf 14026940553) (lf 13893058618) (lf 14026940553) (lf 14026940553)) (lf 12819243183) (lf 62127843385361) (lf 811059)) (node (node (lf 50031738724379) (lf 126458199326806) (lf 50031738724379) (lf 50031738724379)) (lf 103366241173652) (lf 123709890977949) (lf 140203773386943)) (node (lf 10805813393) (lf 1564735) (lf 55531981545509) (lf 3211591))) (node (node (node (lf 1630343) (lf 102266124582956) (lf 1630343) (lf 1630343)) (lf 10994736874783114616866) (lf 5436416069) (lf 9298240007368015970476)) (node (node (lf 12013756563) (lf 126456722931776) (lf 12013756563) (lf 12013756563)) (lf 62126769446929) (lf 14430134419) (lf 16577781975)) (node (node (lf 1286173) (lf 138554572243056) (lf 1286173) (lf 1286173)) (lf 855784546461073558) (lf 69825498701915) (lf 141303419248833)) (node (lf 11476967587) (lf 69823216672799) (lf 60480052543526) (lf 3244397))) (node (node (node (lf 918828891648401540) (lf 105565196386356) (lf 918828891648401540) (lf 918828891648401540)) (lf 26941055131685) (lf 1925315) (lf 132507192058031)) (node (node (lf 1220741) (lf 15436636262) (lf 1220741) (lf 1220741)) (lf 16174817457) (lf 999917328870719638) (lf 16980599019)) (node (lf 2214846491) (lf 105015911211163) (lf 9371954918371161129118) (lf 3211529)) (node (lf 11611185315) (lf 140200551833775) (lf 7449976939) (lf 12080021511)))) (node (node (node (node (lf 1204359) (lf 15301640199) (lf 1204359) (lf 1204359)) (lf 10846928735012479320070) (lf 1153027620231151792) (lf 62129722662989)) (node (node (lf 3288473613) (lf 117659958689846) (lf 3288473613) (lf 3288473613)) (lf 1433647) (lf 663631) (lf 141303419347153)) (node (node (lf 10134659209) (lf 15301640271) (lf 10134659209) (lf 10134659209)) (lf 12550824083) (lf 14698569883) (lf 139104127525053)) (node (lf 35736342749213) (lf 139101174472885) (lf 6778806307) (lf 3309863))) (node (node (node (lf 11074183301) (lf 13087506460) (lf 11074183301) (lf 11074183301)) (lf 15637733513) (lf 11953832472922519257092) (lf 132507057823949)) (node (node (lf 7674638256168252833928) (lf 126456320278586) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452267) (lf 132506252353681) (lf 2023635)) (node (node (lf 87421711769747) (lf 125359358771296) (lf 87421711769747) (lf 87421711769747)) (lf 1499191) (lf 15101305037) (lf 9445881521099197104318)) (node (lf 123708011454621) (lf 69823350956091) (lf 486444291670442020) (lf 3195211))) (node (node (node (lf 9731907717) (lf 11543314476) (lf 9731907717) (lf 9731907717)) (lf 102815948431523) (lf 876623) (lf 62129856929895)) (node (node (lf 29139004465157) (lf 589891) (lf 29139004465157) (lf 29139004465157)) (lf 106114751783085) (lf 14161584277) (lf 2056315)) (node (lf 51129505521685) (lf 1107989974220062870) (lf 69825364418591) (lf 1157564758318907584)) (node (lf 15235113123) (lf 106115691405471) (lf 9076870068535266394310) (lf 3244399))) (node (node (node (lf 647185) (lf 12080242740) (lf 647185) (lf 647185)) (lf 486415151055323172) (lf 7315529805) (lf 140203773452463)) (node (node (lf 12147990677) (lf 16913031292) (lf 12147990677) (lf 12147990677)) (lf 1466419) (lf 9076798001593970114710) (lf 17114816731)) (node (lf 2080595991) (lf 9224227824150620029082) (lf 436900847076114464) (lf 3260687)) (node (lf 125905692565667) (lf 9371810785588483047582) (lf 4501501009324950700074) (lf 12482723847)))) (node (node (node (node (lf 1597603) (lf 16107044871) (lf 1597603) (lf 1597603)) (lf 15503515811) (lf 1153027620096835744) (lf 62129722466349)) (node (node (lf 5436219409) (lf 131953610063926) (lf 5436219409) (lf 5436219409)) (lf 7449485359) (lf 1712335) (lf 9445818464107210014928)) (node (node (lf 87970997764232) (lf 16107044943) (lf 87970997764232) (lf 87970997764232)) (lf 3557179428) (lf 68725987057755) (lf 1139548160517701820)) (node (lf 53330676293661) (lf 103915996946589) (lf 15772459235) (lf 3309867))) (node (node (node (lf 1105927) (lf 123155772080156) (lf 1105927) (lf 1105927)) (lf 96768164659336) (lf 1026932878448541828) (lf 132507057627309)) (node (node (lf 3422724115) (lf 12885450816) (lf 3422724115) (lf 3422724115)) (lf 8781505959783715651750) (lf 1728595) (lf 2056371)) (node (node (lf 102815008776339) (lf 139653010145376) (lf 102815008776339) (lf 102815008776339)) (lf 30239925518358) (lf 123709890863261) (lf 141304359002337)) (node (lf 123708011454609) (lf 69823350956079) (lf 1062977070778040516) (lf 3342667))) (node (node (node (lf 86321394720901) (lf 123156845821996) (lf 86321394720901) (lf 86321394720901)) (lf 129204361715875) (lf 12175328519692063703106) (lf 69826572574767)) (node (node (lf 1220755) (lf 1695939) (lf 1220755) (lf 1220755)) (lf 132504104607919) (lf 14094467220) (lf 8389615675)) (node (lf 121506572181645) (lf 549473243359494186) (lf 140202833862875) (lf 3195139)) (node (lf 55528357404707) (lf 140200686117047) (lf 9076870068535266164902) (lf 3252619))) (node (node (node (lf 9961593105864873607174) (lf 125356405981236) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130304812916909) (lf 14027432133) (lf 9372022478413690945710)) (node (node (lf 10256777031044682629126) (lf 1695816) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 3557187603) (lf 794697) (lf 2072701)) (node (lf 10805829787) (lf 106115557187765) (lf 141302345490641) (lf 3211543)) (node (lf 15369347237) (lf 4362584112) (lf 16040943843) (lf 548871)))) (node (node (node (node (lf 4630683653) (lf 17046683655) (lf 4630683653) (lf 4630683653)) (lf 127005875298467) (lf 811075) (lf 110016382146554406048989228)) (node (node (lf 11879456909) (lf 12482797626) (lf 11879456909) (lf 11879456909)) (lf 7449468967) (lf 1712209) (lf 9445818464106941382832)) (node (node (lf 10738630792) (lf 17046683727) (lf 10738630792) (lf 10738630792)) (lf 3557064724) (lf 68725718491165) (lf 69827176546366)) (node (lf 106113677910173) (lf 7084401006900703232156) (lf 15772442787) (lf 3277119))) (node (node (node (lf 581639) (lf 138548935098396) (lf 581639) (lf 581639)) (lf 127555161342088) (lf 98531217821735768159698950) (lf 139104127393965)) (node (node (lf 10403094675) (lf 13893107776) (lf 10403094675) (lf 10403094675)) (lf 62126769446959) (lf 1761491) (lf 1126035161941164210)) (node (node (lf 837756402579759250) (lf 139653278580836) (lf 837756402579759250) (lf 837756402579759250)) (lf 100617327796375) (lf 16980353181) (lf 141304358772929)) (node (lf 2885984291) (lf 69823216705591) (lf 1062977070777794724) (lf 3244383))) (node (node (node (lf 95118293049477) (lf 138550008840236) (lf 95118293049477) (lf 95118293049477)) (lf 1053937981860438178) (lf 1925325) (lf 132507192090855)) (node (node (lf 10537312389) (lf 15033983072) (lf 10537312389) (lf 10537312389)) (lf 106114751766673) (lf 6376054807) (lf 8255266875)) (node (lf 8117414157133615939724) (lf 4501284809600976371738) (lf 140202833862815) (lf 3285391)) (node (lf 55528357404677) (lf 105015911309471) (lf 16175145191) (lf 10469212167))) (node (node (node (lf 1695889) (lf 139650057355316) (lf 1695889) (lf 1695889)) (lf 130303739076749) (lf 14832738501) (lf 62129789829168)) (node (node (lf 12282224791) (lf 15435874376) (lf 12282224791) (lf 12282224791)) (lf 12282405043) (lf 6241869851) (lf 8389607516)) (node (lf 10671579287) (lf 103916399665325) (lf 1153045214564942032) (lf 3326235)) (node (lf 99517413499013) (lf 4362469408) (lf 9224444023324234498218) (lf 1105992))))))
set_option maxRecDepth 524288 in
private def p2471839 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c9e36886fe94470d2c1a480ff14452c9630a87009647061404545038a06140427249cb808601044e54b2187aa0f4c0454b1f86f6209a58ec2e513c52c6e1f383e901152c6623c84b5892e12d2398c053015d1cbe39886ab0e5d2c5e029811e962b127424b869e9627186c30a893a962312943414b0f843619bc2e84b0d8b2a2bd2585c2e708292c263f8808a960f03c42a284e8960b16542cb8676960717ec12f4b0183fa16e257fc1e7049e0a0a57ec24f03a12bee368872095f31f643a980048f4b1f5c3d24af7874e0cca57ac6c10cca173a579c6c10b3a1afa578c6ab15df18cc3884aed89d613b4262856695d70b642074ae98dae2b9e28e86fe8f6f1edc22b4ae586020dfc1954ae385e20cda570c5290a2527a61a6834b056227a256fc347044e0ca256ec3290d7a135a56dc5910b2625aa56cc2f1062d2b5e30085bc95ab10ec2e442cf85be0b3c045495d8592257403b4ad38c1a1bf2568c4f512592b3e1798aca959b1204269476b8ed601da564c58d0b8925d637286e70dd622d44798921159221fc4ba82f315862b2e065831895931b9435a89210dce23cc4ba8ac781d21352562c0e9064d2b0e35a84d49583038c26a4abf8d6a134a55ec18302892aee151826095731adc55bc1fb06492ad6100832a9567120c2de4ab18bb616e2557c10706991ec63d88456955b16342d44aab820613aa54dc0c315352aa60fb85b8954f040c1a54aa580a60472551c24306b92a862f085b8953f044411b4a9d8c7e1c623ddc21506911ece21885bc8ebf1eec22b875f0f65098e15581c904c52a6e0bf814492df1acc2cb896f0e210a2e1c38253051529c62ca85dd14e1266e0d1899a9533040c1a64a978c2a258a54ac5dd04712a4e01d803d066d2a462d586a30df92a3e35f8375098205fc0a04a898a522a22283c50702812a360d882e5082927561bb89d48f3f1bc435886c106da0dbc12981830ce21cba1e4c07707921dbc3e9879e8ee7001406887530fb21dca545c43109a52a2626084d8950f0e3c38a4a8583fa10d42dd4a83820213a2540c6610c461a5a53fc65f0b36173a53ec555098a139253dc0ff011529e63a381b50b1129de0c683f894eb03a44124a738982134a538c1eb0b7129be16a808a94db18842cb85b694d7039c26b4a698cca08742e84a098dca282216bc2eb05ae022a3d6c4af0b0d1d563aa87ad08ad299e27b883094cb0bcc18b4a638b1a16aa530c36f0a1a1cca52fc6d10df90c76179831c94bb1b741ab4a5b8d4a1c8252cc1a90356230a52bc3bf066927f60da89fc94ab1a9437f4a539486022c09883df06dd290e1258a4294a30ac411f4a4f817e0c9a526c6530cf9292e359871693731ce44dc4a4982662742523c5990b7129163d7845694870f741b64a418abe1cb251fc9cb101928f61f183e5011528ee12783729473038c29f8a37897e13524f8c3cd13e1287e0bb817b86de0dcc0bd8a1e946b0b340454a3387c20d2a518c21907ba0d1a517c6b909a928b606c8326945714fc1ca871494530f641ed808a944f08fc0e28240944b0f2c1a54a238432022a510c2dd03ee090250fc2ad011528762ca85b694370e6450cc1ed0655285e31d85b8942b18b42dc4a1383e60b741204a11890211fc3884a0f843a08f2506c3990649282e3728710941319943954a078da2186c37e4a058dae1bfa501c6ad0b7128061a589ff8d560dba4fec745082d27ee10a8309069927e6178831a93ef16342d649f587ae1b1439549f385060a14244806493e30f3c04549e78432279c1e989ef8d620d3a4f6c21506120d1a4f5c2a713d305ec04549e787a60d1a4f2c2d3043208fa4f1c2d3011527860f4832493bf0c0c19249dd898213524e9c6b90b32274c26b477d8d8613a23bbc7770fba1df24edc9db05b20b7446449db90920b9c42e49d98c761c4a4ebc0d702351e4e3ee87928ab3156428949d586020c924e9c0d70031274626180c892b323443ff8958914322843f88018939f1cdc46149cd918a06d449749cb836a04724e4c7450b11271e1738698935f26bc47e45c38b861c7a4e2c1830281270e07486b1064d27061df8720937f01dc22b876b0fba1eba4dec53309a926ee29f871493731b9438949b78a6213524dac3b507ed26ce25f84ea93630c1406e8326935f178448049ad8dd61afa4d5c5950bba17424d4c4bf09d1269e29f8716934b130435f49a38c620b8c14680a10d41268625f84e4933f180437e499d81ae130c26a499b8366022a4ccc4b70d51265e17381a108292656077832a930716344c149938a2a1c024c8c5150df5263e02d828c931b0dfc3b8c0e906591d9603b87650ee1262e0e983169313082411b498783ba0c5a4c2c1c90445260e30d85aa93030bcc18c497f851a0a240e3826292fb07ec194497b89921afa4bcc00500ee1d5c3ee876a8eb70bcc17888a307c222223acc0050eb61d624bbc2f1063125d6294853b08d525ce078833492e30f5c1f0839e92df149429a846a92db01ec03e83ea92d7001422b87590fae1ec24b4c5310e21259e1c7871292cb12bc174869e8ec700143b2876292c71b5c37e496185ba1a624afc077059625763b487d90f31256e1c28367051125660f481f90031255e2ef821d047d119e233801892ab083432a85c692a7254449184f511f52546279894f89ee23e24a6c2c307ed) (ReplayFast.packedGroup 6 0x2f7620e841f0d51152e36e854b17b9195e36e83c10cae1c7a525ca4b0b792f9e32685d083ff07fc196460f8c1e1ec25f2c3af0e412f8e1d78bce97c30f5416b4bdf8ca61c725eec3c30e412f6e37386270e2d2f6633f83a70c9a1caa5ebc14502b52ed645f8bb4974b00345d24bd5876e0ee43b04bb790e22eda5e9c5f10ce12f464468017001a00543f24bcf8dba2f1a5e6c2ff06492f2e2e785d5056619ca5e4c3af07ed2f1e329871e978b16342e44ba7801a2e9a5e1c49f0d052f061c986350e312efe2a3854b137d2ef6429885d0c662eae0068baa977700543e94bb990e21c6438a86230c661ba45dbc017002a00343ee4bb5802e005400687e090431c5437487190c7e18ac45f8bad002e20825d4c8a717511f163bf87c483db0c0c0f6832497532eb45d44a2d860a28b25d9c0f114412ec625189be8873151421c84e6975f17b43cbc0050f2e091a5d6c7150e321b9c374863f00192eae00a80170f851dde05d812b0eee03da5d4c7150e321b9c374863f174f005c00a88a0974b005c00a87d697470b0c3414ba18d8219ac2e7417f82fe030c0854b9f870a016c1414b9d925e07645cdc8dd1216202c4bc4b99857e18144df4b3984122ce419b498f870a263a5cbc66b0b3617fa5cac5890e4a16025aac2db059a2d525c9c307049e079c10a81d10d5a0d341a480ff07ba022c02982db046d2e4606b80fb11d60454518805301152e3e1e58b8d86f22e2e16c840c8c8310d4019864105192d961278b65002d2d3e1878b4f00292e165c2890c971323dc27b890c970f1bd42894b8589e624225c1c4e709d21b1c2214b818b2e1afa587c30f061a1192540c2f505ee1d62529c48509021362522c6f511aa0dba50fc30707c227fe378836c930b013c057455989821bd409d85230ab123ce35889fe91df0c3c4e848eb861e130c07c81370191239e38086fd0a32147c36987b091c70c341b948df8d6a135a46dc6bd09b1235e17883348baf0bc419945d38ba61ab42eb48d5827a1192468c6bd061a221e21084d890d7092c12787b5011521360168064905f2be43ac87850f6218640f24821802a1f823cfc0870f3d20761c28a529033020450f401990320062408c80d110d1fd640e886a8fcb1fb442647e18fea20ba3eec7e90fb91f6e40487da8fb320543ec47d78fc21f5a3e9c8110fa51f4641087d08f871f943e147b98ffe1ee245cc6e9150111ae402846a8f43200c3d04423808e108a3fdc0451309110624c84408887126422147b5900a1ed221fc491087d10f6248843c887f106c21f443d883610f2235c7fb08d5005e00b846a801b00342354015802a11aa00cc8eb0031221e46f801890d723bc00c484d910e0062417c8b900311f7643580188fb7236c00c47d991ce00623ebc82f00311f4e47180188fa323cc00c47c3909a00623dcc8d100311ed646b80188f43235400c446588ca0062211c42300311096212801888b7116c00c442188420062213c42700311e763d0879c8f231e843c8477f8f421dfa22bc7c308ad00163e180048ebb1f4c3ae47a98fa61f423c6c7d70f191e263eb87888ef31f5c3bc47758fae1dd23b6c7d70f511b8e3ee86e2897b1f7425e47698fba29123abc7dd0ead01de3ec80768dc71f6c37144bd8f7212f222bc7b508ad01de3b480768ec31db403b40058ec200123aec75d00091e7e1e8879e94a70c1c52947af892a1eba56dc41f15b5298637a8a60943f021c50f49d3884e274a4b7c42712dd28061838a0095c31b045874a8189822b82145c62b0515295e39a8a8094870c1c5214a31860e28c250dc3031435288617c8a568cbb1784510420f807a083a108c03d042112f620e84bc8cb7125432e4553892a196a2a8c4930aa510be24985508097106421740398072012a024c039009110fe01f843e887b00fc21e40f7807603da582c49d16092de61f08b788967125c25944b1892e12c2085c0430215261615589848ce312743384223808a088a2b3c49b0acd10de21084368ce712743394675893a19d22d0c4270b4115a624d85688acb126c2b244418846110233bc49d0ced110e211844296070abc5814b758936125c5ba4b7f87ae1cf420a4b7d87ae2dee39f84148edf1dbc03b4b798d8a1bc439947578eae00125bbc04f046d2dd62c0890c96e719342e34b718dae0d624f5c0a913d528d616d8a3496df16640e84b6d8d6617425b5c6a70b551d4e00281e50ea61f643c24b698d4e0c6a344c6890e5d0b8e17182d101152d9e127836c96cb1bcc1b64b6384a207425b0c2db01151ebe22b865b0f5e1f743e64b5f80a204725aec0530e62047c243802900d52d6e36581090695141628285010e592d66242848705112d5e08184e696ab2c240458307008601141a34b09914e2c225a9c6b90d6a17fa5a8c307169f1bcc129836c969b19843954b4b8da21bea5a4c479090a1a725a3c6310b7d072e0e586be968b014c08a4b438bc21a825a0ca9b022d153e2a7854d137d1e0603b87690fb21e0259fc63103ee16fa59ec07d00f60fc2520c66b0e551e7e39f86f10f3e2902276c49b092e161a273c4e70d5e13b259dc1e50f161e1e3ee8786967303c408c476f8fa61dba1b8c24b06d70dc435b836a966f180437d4b3580b60562599c37907a2104a598c6610c4a1a72597c0f902312cb61d3836c965703f42744b298a2a)) (q (ReplayFast.packedGroup 6 0x7640f08c8f063203343ac88e70c3218243d885198a32327a647c6a514aa2a046474ccd863e0c5c06680cf0d4a0bd452a8759191f1bf428c851f191d332e0ee861b16d30c5c35286fc8093012444e874516d2211c0ee8317063e1a9c06585ab0c0214c4561871096d30e4c16c89fc94f71b2453d4af989a6135421480cb16d216b23d1caf90f46012a664c66f07b21caa65bc6cb154d1fc607f811c8b1f047c0bc811a888f087411f811f023605e453740498092228c22384f711560c5c18f80cb0b5a10a42c745a789aa032c18f458f89b614542988a551165111e45187f1088e1704221858f09ee22ac27a88a9187e30e42d383f691431e343b047a7819a1d622c7c1e103b201243f7889f114a13d427b88a9115630fc61c8881116a0ed41fc818f032611243b087591502330a224c2970526171a223c1e103b2074c45187ef113e229445784490572111c0668315000a1d743ab878f0ef6163c1fc818f03261dac15f82931162175c2ef8881043a08e22c7c8af052a08442c786c10d92169e65b88b48b1f0e9c45182b903a6163c44083b3066e13d407b458f843a0d3c1a4823701f60c2402888a0888f1fbc44f831915020bc444086c9043a0bbc3f788a5088e0e9c1a6823707f203fc029818f03262c24147876088931124459858f07ee0c641d384468b1f07740f081d90fde227c45280cd0eb20ffc473814f0c12327c417444989ee22ac0f081d900921fbc44f88a507fe064c1fb83a70a62111c18c80cb019a2b0c26d875908522f542d488b50c021cdc388444785de0bc4440843f843a0246364834880931fbc44f86a70b1a163c22388a306320c5c06680cf0b4e1d5c3d38767087e01240c9809107fd10fe22484f5087d282639a86c11411331e1cf8714888f228c35384f509ee111c45488ab097e331c459853115961352663c6a7062e169464a4cc583b2078454087571987033418c4cc1862e1a9c2d64cbf83b21d6265ec1dd059532ee2ed8a1c9973197c2cd85d0996f0ed44404aa98b2a18c45544cb58352105a586c5db1619325664a86fc996713dc4514cb18ab61cec3944b998cca1b043ccc72903121caa079c0f308761d640e085c880ef0ec41d9876500ee1e645cc85170a3632243db82cb195f1b4c30586fc973301dc3cc86ff0e021b4c36a8b99137e18741654cad8c1a297a655c51b137d32a61638b998c262e62649c31919261bfa653c4a7137d329607184da99471abc26b4ca18a2e327e36a86fe993b146c64dc6130e01326637f86fd08ea145c3d84c9787ee0ffc62f83b1033226fa64ac6a30b51324e065851509a932465b58316991f18243d84c8d876e0ee44df4c8b88521362643c605190d322615f8b99137e321e36986fc8047008c017823c990b12945264c838ca62b22640c0cb09a931fe0748adc96b710a42d44aed87162f32563cbc70d461712506c4e709d62bb435e818916b51b6e0f98a0c8db312fc563460f8db21b6a301c6030c1d31f625f84d2977f194c5e387230db22efa36dc6db137d31ee2cd86be98f3039c26b8027023531de29484d498eb1b6c38e4bb189522ec2639c43b0b892ea6308867e93c71ba42948714877b2ea4423419f98e60ef4590819f13c6103a639c1ad18e30b9420b4c6f856a19c2636c1dd063d15a60be856898d707bc101846698c70ca456e83050606318a634c5950ba9319e07885451705319635e84d4942b178450a4c63886a1082630c8810dae226262fc3b318bb06441fc4c5b85620acc39541c9855607225b3c30d16cd3166187813306dd07260e4825e94df0ba45374c5785e20ed419a4c5583e62632629c2ff069128961838a2498a310f43b687b0989f14cc5604c4d89a61354625c031086d312629784ab0b11311e29185570b05237e46f847f15853116352871e94f72c841a4834b044229ea621c2ff0699310625c84bb12d530fe3658103136530f612d81d098770c24185842085f70bec17e875698731b0c2ad89a0969b1bcc39d83e10d8a2d3261bc6b909ad1dfe1c688288bd719b4395412b85c20e2c20b40bb86b202ec1ab83590bd604ac3bf87b68f830e2c3e04c35904a0e444214c33864e0cb41828303040208143e140d9872e03641954c3185fe0ca21decb2108210eee1de83bb0ec130ae4858c2a8f83104420b82df1451059e1d6816707f11ea621785530f521f020b3c16706b130be14b87ae985b198437687288f930efc38f44578c3e115c3e44c2b901623744df475f927624bc39d893e8a431d7c2904c29871a0e2c411416f82de0d62613c0950d05309618287e49847123c24a867c9843243c470880f137d2f8620b8be10821307e2cc85bc983b247400b800d002a1fd260dc62d0e212eee60a8bba98332ed431988c8982f18d431f8c12982b18b431c8c139232005c006801500312eee49d89110c66005c0068bba97e718d45f9485990ba18b442c4c11907a18b441c4c0f8dce1ba45db482190422122606c8430c7e18ac5db4c0b874e1caa604c3c7078a1daa603c2f306b130160cb83f898072f7417c888498030e3c1cd882a97ff0bfc1934bfd8e721d1449b49cf939e23325fdcbf912921d0449b4bf98e6e1cd44994bf7891e12543404bf587320e6c4114bf38c7624ea5f8c425084e1afa5f7c7450e8624ca5f6c63b0e2d2fae0b5816d0e412fa624a84930e39) (ReplayFast.packedGroup 6 0x163448e827504e62c1c12786011b0236144384d81860236026c2c5a90e021bf46c1c4290a2a1a9418c80cb09b536061958d7981aa03943da4271923224546bc8271122135e623186310bb607243254271923a245448c860108c611642d1864904e2177c24e84970d3e35e457e40eb81d61ed26bec1ab0b0135e624c849b0d821cec57a86b909ca2e12583cb071239333e48a8b658bbe192a5b0c2f91af12c1e4538aff8dae267a57eca5f124128ee68b8d25011528d6353833293772c1c39048e3842e2bf213fc24f0022002c51d838504fe2d941b580630262004451a8afe903b1bac4dd47b383de18f43d9427f802209fc6c089eb054e20740c08b60903b093c008800b14760e140af88e30a7a005a1f7c6291af909fe1278011001628ec1c2830d00c6016c00b89f1147a167c47186f3030220741f78ccf056a09fc2ff4d81849e00440058a3b070a0c340f38aff173e018c00b859f11c6333c0c0808a9aff18fc31580169afb18f400b4d7b8e26121438a4d79877e0cca6bbca550631357e0678a8094770e1409a86f5161e28ea4ffc3d113fd256e0d4895a98c311dc26d4c258d6e32c254dc69f08f61a624adca9b05c210346128a9b05c2357c3f6888d13e2016c0af895b026a18dc3128bd0984b357c071815d02422a6c4408bc1184a218c1798c6105c210341d38358984b357c54d80e102c6017c612832695372a6c6af80e302c6026c08f4d7585e60d7418b826b0df92a6e0718d5f0fda22340ae8d7508ba35dc54d81189aef27c409882d7081935d66af816300ce357c0b1802d09b535ce330872e9ae3017c1464c25860630926b7c72105421c726b6c3cd04b20db26b5c41708220bac5144d5f85ce357c65a4d6989ee22226afcd5f0e7a2ca444d4d5f91321d0c29685411abe1c4c3738bd091c71bcc4714d678c4216e26afc4851abd359612582829ac71bd409a836e9ac31b0c2b24d5f8a5a188c5e84d5d8c461c4a591c303064d0296020841708220a9c0528b229657131c5954d5b8c32146c3804d598c5e188460e47818f02066a57ec30d0b3a079c57e4d578dda1caa6aac8df19a1354e334869897cf08245f34d518c6e189460e4d4f826a05826a6c2530c4a197c2ff4d4b986e16da691c9751a0f14a43884641886619025c8c00f1721314620d8c50972700445c9479f86f21e7a522c00f148926de25f89b69853167c6144ce38de21bb43778ba68c97126424e85d28c87190c22f864a99130b1c64440f3807603ca223c5df088d19060168640885710642154bb1891e2ec22a7c4930a9d31462498c5099bb1ae46914cbb801e3372554c5db15511e8e20c87a2988310746204b65861a2d923cfc0850f3d27a65d289e893df17744f748d1861e2342522c6f514892dde16d8b7699631cf46714c3d8d8a341a61ac6c319612aae3658aaa956316545584c29861a30f206cc30501b12ef65fe8bbc903301ec40c4aaf8d962aba083c6cb020d305e3168cba982b30a461a4bfd8c56305a5f9c6271829273e5fe89ce90b32fcc42c4b978dda2e5a5e0c74317812e862cd8ba09757214c5d54ba7914e2e9a475c0d711d533463798cd0909b120c4264443808e110a6a4c6ab0d5a0ab415a85fe9a8f0e140b1815d00be04cc3e84d4587ee0ffc1d581990ec134c6490800d1a61350e0728d4183f20ca263cc05118f234fe2c7810a9a7b094c1b94d3b8d620ca269cc62b0e2534de5ad84d29a6b01ec029810b023934ce21681e10b5934c64908017002a1f42627c6af189d339623b84b4948b04f41878013001211a45228ce506e534be10e86c918d134b631d828c9a570f2c183834896ef07d45bb4c518a92151c6284d2986120c2c3ee4405880a1c42525c4350b7a292c2cb85290a760032634c5dd18d1349e31387128883011c2204d25860e08641ee83489a47134c26a8031017a109a690c6bd09c9347e3088a6295d70e4c5754d1d946e312c26944ef8b3a085c2e84107898e041c2774d1b8b1a2b5268cccb3193110ae215842d12d5345e1a681850691345637883e10e5517be32782450bdd344e3088d1183ba298a687c72b0e5206242b24d0d8986342c35e83289a1707a40fc842499ff2a1421a8cff0b2e14f4295800c9a13135c26a847f086d2e96021804506990bb611c8ba505d9341e10c83e70691341611c8025047d340e16d804f1a0307d412047bb86121eea67fca8501da33f635c84d899f708741a64cf98c2a297a67bc3b70cb21c7a67ac1fd048133ce0f481f90fa1278618189e099e30e041934cef8dd60c041c1836e99db07e41964ceb91820b0c42a4ce98f3a1eda673c4d509a603742104ce5855a097a671c3d90cd21caa66ec30b16423372670c3970659337666e808a99bf127424d872899bb04141a54cdb83320fd41ab81bf052225e266cc5570dde1cb21b2c3650519335e2a2872099ab0c242114ba58472029411e4ae78da22b9a557c30b155d27be2ca81fd03d6108c2ea483390662e921a3c9ef068d334e25f85311899334637586f51839333e15682b103a126e631d89b89567122455949df83e2277a664c0171991132626480bf0a25332600a800d08d60c445f84cb38da6182437e4049809232cc4554c9f8d6a1362647c42909b50d3e17282d31642022c07f834e93af03ec4eb47ef8d823322024c7ef113e229402488b3199a))) (q (q (ReplayFast.packedGroup 6 0x30fc06785210bd224223e3c1e10f691efe28a846108c6125c24d84590a321f1a30fc49909362d5a22acafd1242297c23a86d116ca223448c8515165a15ac0e688d3100a200424c8461010e01fc231849b08b2187c4c08319063e2e9c35382f505ee2a040e980050f9e1e3c3df84550a3213ec4198d6f0e3a0e142a9820f050a0a342e4805f11ee10ec435810712111efe3df86d111a612345e447c79afa20ca30fcafd1242297c23a86d116ca223448c8515165a15ac13281cd11a620144008461010e01fc2318459178a115427e851909f620cc57d83af174e0e143e381d3062a0a1414686a900be07042d2886b0c3e02c43b187ca8f8f032c4698801062e1a9c54087c70c3e323c2d64bc588ea1b4448c88d3100212345e2831715021efc5e4c7b10bce17a438f871d077210ba5e2c4751232234c4008499091a30fc48485e90a42115c0668b6983b225aa57bcaf7093612746bb87010dfe2c9c52a86cf0daa1b4c58a8921062e22345b483a71b0a1cca5b4c01d11a6200424685d711ae06f4059882e95ef2bf45938920811309d457b890d01122d94446420184022b925b2c8d31002123457e89210da20ed44da87210e3e297c59383f90bce0a5c23a84fb17d6024c4df408995ee09d417f8919121a1bdc1f985e1122202244908a0710a607cc075c0e90651022617f81cd1232022423184970936127439d86c516f21a746c3823105ba08b43598261069a0ca419281d1017a03ac1d045e98bd2179c30489110bb623dc6398914965b125c24d82b90d2a0ffc0c6858495fb073448c84970936127439d869d0e5e0ae46c44af78ad62e223dac5e1122109d60e68919092e127445f82e704ea1a723d3c1f51ae11d560fa802905191c1e0f9832c84bf126424d825e8d17078c5c2425f96ae2e120f1c1b509d9073648c825f0c6224442308bfd1aa20734300870716ca2454345888d03c616344698801091a118423184590eaa21c453186fd03b2078436b86d50da62e9c4bb85a90e020e1423888330f0b1e9c3d8475586fe2bf20f1c68b111a18c44888b65122a1634132860111a61234230846308b2298c37e86a50d9e1b5c36a86d3174e16a4380802108e21d543d887850f6a21c40f1830104162bdc1b647b58a2a008421488d3100207644bb8759019602cc46b88db16591a2e31889110c022da43458b65122a0b743da8238962b1184231849b08b2127436b86d1174e2de449047b583a6298a383c91904be11845fe8d510c021ed458a88710e0e2da637e86cf0da2361c4904707893a082424d888d0e0e175a222c5a9088a2f123dac91904be11845fe8d510f6a21c43008b1598aa2bf64b188a68f6b082448c825f0c6224442308bfd1aa2180457e88d31002123423084630936116424e873b121a1bf43808cb30d4a1b5c36a851b062e0c645d387b703b207845bc8763111a09c6059833684bf180448c88d31002123423084630936116424e885304be08241388275117e2c5443887b5123a297c37e8caf0e02248436b86d50e762e9c4868b790a36223464b85d7058201da3dac9190f6a09c258ac91904e22c543da891c962b118c22c86f713fa1922527c2c1137d27f60fd880504e703a4631427190a6180448c8463092e116424e8271117e0b9c139869f122219242ef8915149e0e3c4fe42719232097c0e6860108c2118c1388911177635642f08caa84e30fcc429860108c611642d1864904e22da458a887084e30224043849b093a24844ba8cdf0e5e361c36083eb04e2245258ac1dd14c624542ef821d162a223415c89b496d32da41f986010bbe08a448a8271199e223417f82151af20ca25b4cb15057208945b48cdf17921264044849d0d760bfc18185cf04452f26490832507062f244534b69844a0ae4358832506520e0c4538b69111a36061d483f696d308546bc469185e20ed4199425f90a62464231845904be2474324869103f621c40e9860116d1338e1d383a919c61cca348c46308b2192448e8d81117e17843008691195732ac58a46918d2236362f082389b171b0c4a94cab8572126c24e83f70e0f297c1d3872f1241097e48c8b65122a07342308463177609c412f8707111a180466787b58e822e22383c70716ca24543008cab0f6a293a66fc6e50e6a337a3dac2ff064e2784192834d005e1ed2655c6b114c6074c0ee832510e11c1e12f8b65122a180438587071a2221c4667888d05fe361c4908cab11ed361e3628cde99570224043871b07da0d243658caa999f229c45f8089010e126c24e832f05f20ea41f5872f12421b741ab83f704ce298a12fcb65122a163430082e713fa0e3c12f8870995713d448447b5817a1ed24fec9fd171109c63008cab1a2221c4180832503d209c2655c6010706293e688887084e31bac2c6825f10e20c041b9832503f2293c3da425f83ba16aa0e6c91908c20224231827117fa2ef45dd826104be07240e681c7199e180453181dd10e22c1e1c1832484e3180448c84630936116424e891d160e09c442986491b0222fc655888d16f22bf2655c5e111a620042468497093a361c15c82bb05821a7c52f87010dfa32bc49086d50e76243462f8caa9b0f26d449086f11b0e36261d383f69b0f126c24e872f0e661cec6c2c6c31709360613a82738bc20b9c58a427184e209cc48c42758e8e2e22139c6311222) (ReplayFast.packedGroup 6 0x33263768b80997717742ca8a85194e1afa655c7350e2932a629d8bc8994f08746138c68891b118c2464c9b88522a2264bc219011531ce5e285ba820f15840834c6187120dba625c4c70d7d309e1858cd4983331842c449f58dda27d25c9c53517252f860068015002e1f6a5e4c015001a005c4084bc5886a10c42358015002e10825d6c015002e00343ec4ba78a762e4e31c8a0a93eb19ac4fa4b918b321afa2dfc4310c7a16fa400c53d10012e263328c3494670c1c5194b758de22dd25c2c0170f712dd618386be96ab23243118c18969f1cd460d4b218086011c2754b1d8cd2022a58dc043008a0d1a58ac1f710b52a9e2148aa695ef16540fb85ba95e719942e84aa78a2a136a53dc4350fad29be35c84cb0b79292e187881094770e7429f871709da134c31f843680ff01fc51d40a580fe029251ec07f163928a603f8d7e87df01fc1f74a2380fe35aa13fc07f04fd283603f8a4a869f01fc1a749fd80fe33224f8c07f197527ae03f8cfe833f01fc0cf49e980fe2832223c07f088d1f0603f87c0933701fc53d497980fe29ba4b7c07f17c1003603f800c802b01fc00a492180fe2eb248ec07f169d245603f8b90859f01fc167491180fe2d52486c07f1725005e03f8016921301fc59048f780fe27aa469c07f163522fe03f8a3c914f01fc514488d80fe288a171c07f05c521c603f89e885af01fc16b486b80fe25ba42cc07f133505ee03f817a90a701fc4f8408b80fe022a40ec62b1a612016378830d15e5200607687bf8866136a3c3c53f08c6094c4114755991e16ba345c9ef1529192e01384368c3f0e2440e44ed89a600c426a449d89a613545088c4a8937029c056823e8933166c3798d4c892f216442f8631128d123641f853d0a563072231c53f0a5214ec4194459875e0fe206cc307069901fe47b807f123a2e242988497093613d42c0890901b204344db425f870e1c5a0f1c2c31b01066e1cd8af683331b2c1838aa6829f066416383fe81e706fc1aa40d98932126c273408983522e2a043c1f90f8d01fe043892100fe22fc3df873f03c5021e03f88bf011219e438d86f7010e1d240da856b16522dd2043c0871212036448889fd10e212fc36880f3111a0bc464940f3810e187c48440d9995a0222043c4dd00fe1a2c45f407f829e223403f8911011218344698801091a1bf435286a30da61b542d4864b0e0211c41d883b3191226fc61383fe80ff01fc35680890dee19e44698801091a118c22c814f01e622340fd808710a6191c30a82c30b72177437e891511ee1a8c36986d507ee0ffc380868312aa05ac2368ca6810f03cc62a8787114d01fe3c388a700fe053c446407f81120fcc37b86790936127407981fb0336021c15c82c310a601fc30086fd14be1c0436789210a2a1ca4276875107f215ac0c68b74810f26d412f407f86fe2014043807f08b20a34142875510d603640324787829e223404488d3100212343c3419b829e223404488d3100212340cd88a70f0f1b5c17c83a90f071bf4309846186b20fdc0b386ff09fe32220cdc14f111a066c35286d50da21b4c49084ed08c22444325c0890c1a053c44688d31002123419a83f707f232543808169058e0afc23889be88c303cc198c30112f9066e0798301033625f4488425f924213b41fb414f81e60bfc0a7891103f603aa0a7cb15033503ce04480f3114e1b5c0a78ad31221053e0a7891510e2126424e85dd0b2a192c2e78209043a1b0444686911241053e12f814f10e203cc45382f30dae02241f986f70cf2126c24e86fd02ce260418b86ff003a0cc41d383ab08c20ffc3c187510e5d1e0e0c68515092e126c2c04461811218544698801091a0b1c654876b09fa1e1c354859303c90cc643880f3114e0bcc36b808902ce234c400848d06b20fdc27f8ca884bf03cc45386d703372b4c044414f81e6229c0448be3124103ce43880f31242066c1da83b9111a2484198891514be24840a786d10112234c400848d17be0ffc37f84fb1951053e1f9818d029e097a0cdc87101e624843688089178e2454198888d14be175c306820903362442198c089093208743648c69195a24420cdc5dd0c95053e37b80890cf2125c24d874b0b0d03ce044849d09362de4446814f057e0b1c17888d310021234230846308b22b644bb801d0f060ecc27680770ed61d8436086c3121a24240798337037a1d5c066819a81e7245400e888d11a60cc407988f68f0700744698801091a0fe446b85d7016605a43b7c1bd12f1053e04483f30dee19e423084630936116424e83f707fe0e9c1d883b309da1cbc3a8856b12ee053c0c9819b989e20ca0a7c089190e234c400848d0eca1dbc3c1819b0a32053c64d87b696cb00b41434b2d8c26147c3804afd9abe0c7a57bc0e117fd2b9625f891981d2135a3e7c2f906651efe5c286c30f7d1f2e26184248f8f039419641cd83f62852044c0891712127424b81cd12321a5c39d89210e8e22fc34d82b911ee13d4484861f136a22323dfc499093626845c244ed8936116424e8ce284eb03ec1a6408984ea022448e8b89092e073424e89190e821a7415c83ff031a13b23dac1f315c917a61d48c0488ab0e0c193408992320224438845510a6332c3da445584ea0224438891911a61264246826515ee2e242b58afd16ca24844468a5f08ea11543df87c7063e)) (q (ReplayFast.packedGroup 6 0x1f0a5f3cb6117ce1c7a5acc1f1148d2c1e1808b0696930fcc088497f8c621a82243cb59090e2d24157897e99e715046794e339a2e25e411b4e3193c20cb419381f903e60c143e143bd8e2a1bac1de4e2985fe1b6a702c6330e3137fe14e85c69bdf18fc5da4cf38c721c5a527ccaf149d33863158253050927a62cb85b8901b15043b7c63f0e2d1736540831681c3038467045c38d6a1bd43798dfe82fb007446b80b302f9137e4f089b119e61f1c3e84111822237ba0bec3f707f2175c04982930edd04460be811109be173443a44df82fa044449a88c313d2137c44844e18da20ed42e188d709c22bea26fc2f1076a203446b8afb1c0a137c4914e05897e381263cc6bb0651170e17883b50d52170c348411193d205f44488e2910ea230c07483b5022231e43e58e2f94ee047a63cc80d01d23434182830318f22042716c18f19892b1e3298ac69c5305f44f48891118638a4715ca3912a538a641b82f1076a2b6446b869107ee0fe418c80b3037a0a4c0c78093019e2e6a713c9b11c4b37141964e239022384e18280d5065138264d8881099ab165c66a4c77898231da6eac62b070e094c145828505b601920bec17d164313dc45d417d82fa37542e6c95301d212fc26b84d51c1211fc59081550a8614047098e210d620c041818d2109d20e8421181010372110c5bb85cd1a052c8625f84d7065a0c9c4d889e103f21ac459084209bab254c70f89e902fa35a425f8dd515ce38726eacdeb01c613dc6ea89029c3b13dc4814e1b81d237a63e58de9098631ea0bece1d12a6044607484bf1472135c26a85291c1205f47098e210d620c0c69084e91642108408881f91c3608dc22185cd048138863e58de89c27003c709417d82fa159a63dc32903f631ea704c0e9023e046402080510f9603f47044e1d9c3a387e27b886c9c3b254c51c8e1d076a30146f5c2f10fbe20b418b869118ae25dc0598dea9c3b27a46b44cc58ed61d846628afc9c37047c2c780a903712e8e30884a517453866028811a9c2f27844d880870fc138460fe8e109c2b07dc5014e13898e03f45c14d65859a359222ac3830602278422a8d4301aa1f92708c1eb0fc9383e3bc80f6937726ec46b4c6798ce1c82706c27f070a1af435a84c1098610941b6880104a60032705c8ed0da22f723c3c3870dd61af426084c31c021e1c12987170c7e20ca700c36d1c020dca704c3030841381e2ce830d1359381619a8c6715f502b605686989c0714a45e24de78ca6379a700c181028107fe07281fe92f70c3c4bd4cf1861e04cc69e8014988b03841808cf0852f0a4c14b8c45066534863588d20995314a46544dff978a13626fec02d086d37ee18084549bf302543c04df78c76363a6fac399156937ce1da83af110137c6684803309ad37be49b8ded89ee24126f5c01d037a1dca6f2c2ff0f9637946f447cb80a20104074832903d207ec3e58d089bd303a408d83291a86010c0f48d0b0842135a6f3c5c70d462f7a6f2c0d501f6046a6f0c30b1021377e06b80e710212abe27988c093d327a46f049fb843a1b242ee89ef141d27a63648ddf12a60874364810313d22abc6d289fb1a9a108a6f0cde10d96254a6f1c0410235378622189e912a5377e02180450102020c58d80d907d9377607d80d30235376e35185aa9bb3130462649e9820627a20c8c981032229926ebc37f10bd375659484d49b7704c46dd4dd388e61e8a6e8c5f517c1309e35e8aab984e2aaa668ccd102f5373e3e6865a9b9b079c11b82cd1b970b6c0454dc9874e0fe22a7c54f17bd371e10c82369b8b07a40fc88109b870fe41fb809305761e026e0c3df13d91e2e3ab878b041d36fe0f481f90fc136f60f481f90fb5365e02880df1b2d064600e82f3075e1b741ac845903220fda443c425110d36be0298dae9b2f04540cec19d1b2d325e58d8c97068d2f9636e8be49b1f1bac6c74dbb833a05626dcc43b10612cd60078133166a022a6dbc633176d35062ce8d41084d36d60c781930ec136ce1c38bec95fb2bf418b4001800203426afc6eb0e25292606980df0fb505be18380fb149102ee0b780ba98f70ca40fc8d0897131b9c63d421f8b3a087a5b6c443187d2a0e2ad86650bbe1cec5c48b6d12ca1cbc35a82b11506022a653c6bb1abe329a0c8c0b5032136c60818c3f16be309a4ecc39313b136be0d38116804708740118c69184e0d32535c43514d536b610e834e94831bb45204dab897e368408f4da980a2047a6d3c6f118b1080e21a82030b79369610e83469b4706c40d0808a9b43135c6cfc0271a1128960818a2492c3177c4b04d9d8dde158439440ad815a12ca50bc1f7142d366e08c811f0202014c0454d9987620afc1fb4d97834e022a6cac00d002a005c3e94d9384a62e5a6c8c52b1789363e1c387129b13215c3158bc89b0f25e44ab4d858cde17626bfc53f194935f634b8d79815a1a626b8c63b0b79087e10f85d49adf2e94469888c9ad707f402b803499b72e045e2404d809a047a0c8c19119b5008e028821d068e0d34667802311ee04526afc5dd150935360288b5f023623dc0178236985f179c6174cff8dce1ba45e24ce38dca1cdc3944b6d8cca2db266fc2b904712db62ef8b6c8bb311042ec4c358bbe19942e94b6d96da30d20cfc395033d10e6078843899ab189c2de4ccf8d7608742ea8d05184d) (ReplayFast.packedGroup 6 0x2bec38f83f714be19ec6174091860e024225ec6c51d650f0e37e86ff08ea12f422b417187860d640b8872098df338c6378cd89abf0df46af4ed98a320fdc1fc818f1911376e06780cd0c1a1bf46ed81d90eb2239a76bc2f3130d3b560cb83fe99c7155c6714cfd99fa16f24bec2ff12f9392e29f8e4a86c30d84156825c9a7b22ec1e0c4f511810a6e1e0835705361c7a579c5df14531b0457940c18e321c543748a28817f02fc0608d3c9da71bac38a4ed188ba11a43244ecf89ea22ea766c2151b9925fe2f0897e94d31b142ef8a6899af12bc66b85869bc70b5462d82369b0b186c5484d3f9a7e046a4afc0431bc5168610d8d848a1708140f8842488c3159428584690b410a4636b846084d31b5c37e835702ce0fdc148826912bd3b2e2f082409d9306cc6d181109d8f0ec415d83f68c5f18bc35045058dca0e1c2824bfd870e363c38a852917f920661c281f500be359400384330a7a013c46d81631032022a6a7c52b1a9d19061c2805f006a190412982829b23135c6c884d493d318a44f44ebb9d760c62762c1f719a93b0e0df87589d5728bc2dc4d6383ea3aaa3decbc50f7930d610e8c3498b307ac11c4bf18dca1b141c4830707c233cc5ed8d6318b22fc264cc7b10daa3262236c46d0a413b060ee8ad8969f1b945a74cbf83c232fa75fc3ef0b793af60b0809d02b92ef65fe8bbd0c462172027c04f03ea00d275dc6a515a53ae647b80a3047d2c7636288d3163939063198e408a0b0f8418385049d6f0bc4179888097e72f24311893297772fcc5dd862312753ad62b1872c9d670f841a44a11942218e450e4eb191560ea44484eaf83be16aa2d0c5a10d7d35ee1d488988a8318cc2a08a0a8a0b1cac38a85051af61c4c2f88eac8bf717ec15786709d5b11ac00a8bf08a6f20fc29b89349d5701641434ea998521f42753cb510ce133a64838ce8963b1cec396872b0abe2c72752c1f91861271628689c494c31b145bc8a61138933a646c8807137d1fde4af82cb0fee33a2751cbe90da2246a750c21303a13a7e14f871e9a7b1bcc69e4cd182c20574031805b19a13a7637485251cf53a6e3ac8a8103aa0c5a71ec26704d2298a677ce3d114603946fd4b7396e61a620e4ce5b1989066e58d819b070637ec67789b113c2039446a81c901fe050274cc8a905fe32da74bcca90e293a5635c859d19cd3a4e3298ba89d1f381c7474e738d6a1b9c3748e729d231b9c6544e8f935a3a361878422985f297c593847509f630ba745ca5f164e32bc23a85209d13187430587b69d0f12bc2c04b818de62e023dec62f0b6d179e37a8bc4897b179c2c885c4885f10bc25e87bc9d033a0426a4e8589863422741c0db01da2042633c6dd18ce2882673c4ed19cd3a0626984ed01b610826b3c5971acd39fe6fe843709020a1a12fc6eb04bd36ce3758db29cfb068c3f84e7b8e82306a73cc43501ce136a73bc6530b8900ce01984208f6713045e284db01ce10943d980169ceb1ad437986f51ce72f142694e719bfa056a737c0e700310136073804c9cdb135426d84c1178939ae514871699e314f42958cf09c77039410283288fab03543eb479183f238ea01fc03f007a17222a9c2f916c2297438f829f0bda391c2a987910fa933ee30c85a89807040c49545fd913e1b7460143258d9233ea0e7c5fd039e16820e4c6eb07060c041b68cef03920c9419389e1163600bc05f8466839338a40e4834697e3003400b8bf09cd327843eb4e679baa1a0a732c16917d61a9419a4e4785f21b747238b609c930a2c0148d4c88ab11544314a178bba285a06fc0df0fb105b61fc83f7012605b2527c2bb149d35d636b8d7480471b24011407f860e01fa2f7c6070bdd35be3628d6e944b1b2c5124e3f88f211ec38c4e338d5a38fa5d2cba51c6537e61c28e489bab123c6fc4d4d88be375259ac3851669350635d8d409a8f001c6a64cbb8d9232ea541c6c31505008e2ee802280ff2e9403f46df84fe351a2f7c6df0bdd365e0038d969b9b00446e64dad8d9236b2667c6b1199d30662978c189ad7013c6b54a238e7a288a082c30b020920361ce880c99c30e1c670416f81b605ba678c38519e132ae3728caa98c31bac6304ca78d62329a5bac6c516e92bde2ee8af69cc706c45a247b38b321eca4dcc393137133760218cdc995314c46544b938e6e2e4a6cec6c31b3928ce3628a3294831b04520421f8d92087a24bc5a3092d39861c789e08e0f0e2c3834d518c6a35426acc62d1ab137f62418dfc942f165450b4e5f80a608da72ec2f70631042602181090115396e1638e5983260ffa097cc5707f225dc0978ad89caf17742ca85b8988b311462a88229c9309fc7244a998d962a6272ac63d0c522eda729c6351b1d38b61fb83f9058e0afc7164e51802a00345c24e4f8dce1ba44194a9d8a6a2a72726c63f17a1392e1ce871882db05b43c04e4982ba058c099805f0031391e1ab8e4583860842721c419083e16a2678ccf10de60052097c16902f90416082812f0191390629a871097530b0c5d4486b8e821784316886b0b6d38fe359859d1a862fc271ec8a3070626c44f087b89c7707a43fa43fb83260b041fd40e183e6038271cc41b083e171271bc1f90fad375e58d8e36908f375c4598399108d375e1c18dd69c6f223402981b3023d38d617f832513621f0e0f981e903f2)))) (q (q (q (ReplayFast.packedGroup 6 0x25040e4894311ca20542578c6f06e33bfc49888150f5a1564286837101151eb65d6891d04a63baa2bdcee51dfe24c434489410392250c1f988150f5a39ec2bd85830a2a148c37f8bad1ae63c022bdcb671dfe24c440a88590af6092c1b6836b0d7a031c27687d89cf7161c2bf88590346148c125891d0a0e0daa3d6ceff12621eb4720c1c91286239440a8c6f874e22fc53ec67b12891eb60d987ac8d1307244a18ee510763bfc498891311ca20544098eef112a2cb41838a431db221641d3836f16a224545d689c50a46160a0e4c6890392216c1c38eff1262091443c891311ca204c298899d04be3b4c315863f0e6e2eb44a284c1025e13b444a890d0fb1072677f8931048a21e40e48741128229f45b5893894fb3bfc498853114f9072677f89310a621a24122887912262394409861f10762e4c4a28c6f1282072449c8a7d94fa331e7858926839325341db81c898df1a2477f89310dd625a42988e411cf6188c5d68c4f898212725c9ceff1262110c47f8c391e211a261f98eff126209144578f4104ca2e4c34486ab0a62313c6634b93915e3d0477f89310e6e1d044a28f4712811a26344824510f222bc7a08f431dfe24c45c98f1d0a6a39ca5c9ceff12d224c2344c8af1e823bfc4988f4512823d246378f4b17261a227a5c2451e8621e2637c46918dd3d264578f41128a3d1e1d7894c9e8b091443c88af1e8218b47a1ced712713d067a089450dca3bfc498873710b6091443c891311ca204c7a189411e8a18ec315863f12722eb42928c6f0d8a1c5444a839d075238b441d4f459e8225143728eff12621cdc4b44f439e82251442d8eff12621cdc372863512d1354e1688d529e83091443c83af0dba0bcc47288131e7f26043cb8a649e3f0ad433b4a9d9dfe24c43a28f1f07262a7478e41c98772072279ec3af1e6d3cee122887905e20bcc44a88af07960de42064f1f9dfe24c41c98d39153a3c7c38a4f398dba2eba79bc6dd0f2d2dae4c381dd0c222daa79ac4d1023d3cce30687009a730e4c69c4f2b80a63cac1858d6e9e630e744d34f2f96b62a226b8c1f71ae13cb61c98bec9e571b1440a805100a61f6446987ba9e5332fc3d84f2786fa3b4a65ac41708220b7c42942eb88220bac20b4c6182623182175c2eb10a509ee1ca8cb4840f09ec015820696ff0b9c39e8b7f0d8a2a346d18c251add33d60288cf498b3085462c4f2585e60d72122c2451e470c0470d4f21874e0cd278cc735141509164578eff048a24c24e0c0e91dd109160748245118e379444a88a1128614c477446fb8daa145c37d47a98dba2702344c627175909167858927048a251477f8931088630e2122cf190716216c1c78943048a33e44a042459e320ddc457838f1286379444a82f90716216c1c6883b102a19e477f8931036a3c2c4938689128a0efc36b8a5d02e20a6c1ac8afb0e3e091409387a88d13156c3a38587095e229c34484149e3f14945d64f1d8dd21b9c5d64f1b8dae1b4445783d112893c664d889e1010e1f6278bc2d3081d3c56361872a9e27105c20883d514793c4627a89269d7f13042678ebe9e1f180421485b09cbf0c2410a8e5f1add3c3607d830b1b5e35ba523c631148d3c2e27a88fe948f39e44ce87d903de291a450c91310260a4e36b83a905f236041fc833306ae059c149809311423912783c2f902ce2b640be8318856f229c33682b694fb26dc06584bf09da31f440a8e73088629f444a80e912ee21e253ec4bf0d9630ec53e8cda9cff183454843658dd60d944a14abf995a25021b2cb1512721b3c37e86010c1a186c4a0885b05ba2afc2148483086633040e983651cfd2afe36786ff0a2a2afa58ac6cf0d663c1c45786f10bce3c2c2f086fd1282180430a8b150b793c2e4a286b30b6e3c263008a5e9e0f0bcc36786b519253b9637a86f3175933565ed8435151200322b6c4d3183e33542608ee488db185464386fd0e021a0c36a856d08d93c1656c81d503b61d5c1fb83ff1b3205ac3b54f0387de307a75fc6b909863afc2124f01928a0444368853112853bfe27b88fe8f070bcc36b8782825f0ed40974efd860607a44ca49bd897e26f277dc6d705e6281465986fd08ea14842d28ef989fa1aa277bc7010c361bfc369851903c2076441780cd1aed131626284e514fa15840884abd8a1a2af277ac5df199e10fa779c4c701fa13aa76dc51d164931e621a820518f216f2699c417081e06c44294cfb8362105a25cc6a91a6612e225dcd0909ae002476d44b9897612e4620842b19f5334609a816119a2017c5874173866e0ccc0b980f68f2f0a6c00e8a5d06b21c7c2f681bf016a1e5a5d7c29b003a0efc5108b6114ba1c7c05981bd175d31ee18280dd18f53bc600b82130cda095c15b4eef9b322cb464483b31db132266438519165a26fc6448e589ddb3adc18b45eb8dda17aa775c9c506d53ba626a84c30d7a3882773c1c50bb13b9631c846a9ac33584424446b88d6005c0068015084210942694ee398ee1354770c6af1d5937be35a86e90dce1364529800d086d319e1df8c668f931b743e44d618c5637ba1b0c36104ba1cac39780851ac128661818a189dbf0e044154edd92ee2b6406581d31ace36422f3c6f30bcd3b6e0138d3e9d671b4c30486fa99c70ebc33d4cd98de61afa617c42914e51d5618f831701961a9c3aa467b8da2) (ReplayFast.packedGroup 6 0xa9633280de848b170433a41c98b36037a097c59501bd03662e08676810717042f140818b82110a03cc95701bd011e2ed80de808b1704366404385ce2d0a020c2d9082500de3a28718802305f446b800f82d20fe2003c011000e003c02280430082011c3fc8803006e0044003800f0fd2272c3f0812f0fa230e40e44045902213dc3ff404381d2257a020c7ed010601e41a980450d8a020402083ed163501063f680450d962024020804309e628fa022c1c9000e1fb40228043184e0d3203cc7ed0106020403c8b09048a010c02280d8848b1fb436581c9901213d43ff40df9dfe24c406f88c703921d140da8531153a216c1228c77158630645d687110e2a189c1be8f4b115d091647f80e71dfe24c406f88c703921d140da85310b06272412284771e3a10dc3888627178a1554788424583923bfc498853118fa3c420e4c1c912823bfc49880df118e06d43a3824514f212bc4a1881505ce10541d38f1b1212214c4538895115e154c4a242459dfe24c428a80df118e07244a08747128606d417384151e361bfa0e4c94309720724122887906e222541788977062e032c00e81d3048a21e41788eff1262037c46381b5102a2ce411b82a50232014c30a860d01e2022c19b828f037a2cec1084371928612e40e486791dfe24c406f88c7036a2df44a28abf1272250c77f893101be231c0da8b7d128a1b44122887911ca204c59382a50a2a18541b8885b06122e3c79d88af06320c5c649879701961abc1d38dd6897312e428a89430ab22c9442d45598972145433c894301be231c77f8931140a2c9c457879f128912e6122887912863bfc49880df118e06d44728813097225143688559115e0bcc3a5857b112a0efc79f457b80f63bfc49880df118e06d440a890901fe2d7c2bd474b92863bfc49880df118e06d425c8cf9128915ee08c89ed01ae1f622acceff1262037c46381b5097225144a183cf0ab233e442d45599dfe24c406f88c7036a2e3225cc73f0abe160a152ceff1262037c46381b50dfa297c78d8b7b1289072606f88c7102a28f209dc37d1a661044172885281bf15ec09d88af0392250c25c8939114222542ac885b03ee3bfc498881501be0a922bdc13b115e07244a188a1112a23947958ce312890a9673e823d04820a946e540df827622bc0e48943097224e44508895048a21e42ac885b1226239440985e11282338c3c1894507560eb406f8c89107512e647f81c9128604ec45786d7048a21e417989131026228444a86fd16da18244938a6503b2169425c40df9dfe24c40d58f2b1bba39f408f8ecd01bd156609d88af048a21e47a1857b128a07244a1813b115e091443c82f31dfe24c440a88a1112a1b1458a874b12821cec58e81b31892311c5d68661181615623a5c1c9128604ec54b88ae8af704ec45781c912862394671413b82763bfc49880e311fe26f478845738c2a25341ff867f0d0605ac1508dd486cb074c56c413b8392250c4728365074e04ec44a83e114f904ee09d83f3039209141d2883b0af61d2c4a0436587e60724122813b074a20ec1b28573112a1d2e12288790392250c77f89310e9624e40fb85e10c622c545a38a4714de280c2dc85230d76336a3a5c1c91286091443c891311ca204c347ccb30a3225dc56c80cf019a3bdc0ec851f12d515ce0cc8cc686cb25041b28895060e07241f9824502760e9441d890d0392250c12288791226239440985730a2a0dc449c8ddb1d7515ce12288790392250c77f89311aee2c9c06589450d8a375a1b2c1c9128615cc41d41c78de21cac39681c716060db41b5830f1389071e009830d138a0dba09dc13b10b6091443c874b112a071c7608938838f20ec09d885b0f5a1d2c44a87bf048a21e41b28eff126207244a18815162a0dc44ce830d0b320db41b781c704aa271442c85830d1e16023dfc1c91286244c47288131dde25023a5c24510f220ec09d885b0f5a0d9477f893107e607244a18815060e1efc58a837106da0dbc4ce8599038e09544e288590b06160434785fb14c21d2a347c6930d1e16e23dfc1c91286091443c8ccb12711eb60e489431dfe24c428a852f0a462eb43d688950f7e2c944a047bf8392250c77f8931169a2c9c4a247ad848a21e477f89310a5e148c5d682f1130e24e42bd89410d1317844c58d668af707244a18573922623944098eee86cb0e9c1b28b931289156612288791dfe24c44c38939129a250439d82e90cc21784310869886cb07244a188e50cf504ee0e489431dfe24c4472881502760d941d3852f14fa22fc0d984ad17290d9677f8931048a21e440a852f06ca2d9c28487d901ae23ac187836d06de092c0618859168a022a284c0e70f7d0dc673c899d0fb104ee41d81c907e63bfc49888151dca0dc428485730af625143a58559076a22541838a4316a20dbc42c8bad0276148c743808a8af73bfc49885730392250c48988e510261cec4a08eef112a290c7538b788ae70e9c0e489431dfe24c448988e51026156439d83e112823bbc44a45598392250c4728a7c8a130dc40e4894311ca14241d3872514f914261b88eff126215cc77288150f5a1434284836f09da2c3a1b8ceff12621a244a0857b0ab231bc3d683710a4606cc2c44c6f9dfe24c41f98815074e06241718e41036616242918bad166225147808cd68ab315ec77f89310d12)) (q (ReplayFast.packedGroup 6 0x4442e88bd2829b1bac4998d8f0e22215c65483f3129a0e9c401811081e724cc2828a1f029a20dc079818f04da0ffc45582c31b1e215a0a6c53f14162d22079c3f301e6363c42b814d022103ce4998e5b11560bcc4c08be314ca2d2400e80cd002225d407986c5074e0eac3958b9b0c9a06f40e085c6943f141449983f30e9e1b940a688571e6220dc72d81650e1a0e1c45582f313022994065801d019a28dc491826d01e60eac5cd81bd03822b5447d40f384da007472d83f707f20afc0a480f3173509b61d6818f07f1059649986e51e6220dc72d87171952064c4558253143e22444bb8d9915b2007406681d31a9a338450682cd05b62e740b2808a83271b9438b8ca912663cc441b8e5b1016237448583531302299400e80cd0022074c0c9892f1c5a0eb40ccc3ab1739064e36286e50e2e3b145068a6f14c233220a6c93316d60b0c4a6892f07fe05340ed81d5032638ac41b419382d6202c46e890b032609b40cc898107560a660668b9a84db0b0c4bb80cd1e09066645583a7112206644a9414d82d6202c46e890b14ca0c7c18b8ad911560bd417b8891155220dc0678193029a1d5c3b5829904d92aa629f8aa88a0b24cc40588dd121618042828709175a215c5b582c3129a24bc1ff867f0d0605ac31386390c9e0a8404a8bc909f226fc25088fa975b1804132863b0c7e24bc6c4858d185e16a20e7ca1f039e2dd2282c60112662eb40658b490dca14144558a6500221b145e988570c7618fc4978d890b1a3cba5e9c2c317b22532282c93316921b94300880b11ba242c30f8505106e224406780cd1b322b645e58857058607541ff87591b692f2e31583871d2d2eb649983f3130222ac4bb88910222141636285051a2a215c5d0c64d058619fa5ccc2a50b361cac39486991afa062445f82a711a60faa5cbc85306dd2e5653c8aa4972725bc20783d314f12e3e1be8ab092c325840298908971b242420a4af787ae2bda5c4c3a7170703c446b4407880e28a45bfc0ff068d2df652588ab16f622441848de096f7194c3e44a4b861a292a5b6c1311451004640588dd12162244758801096a3365c0bec0ff0115003e007817c9287037c4a18d62969b2c2455881a1059d2d1618682551d412d0e17287309677004c127827f1c012b362428acc8c8709943214b159192287458a43518af60d42592c4f312512c7625f85cf0d7d030e0618e6296370c341878018962b24cc5f785311da52c3e53c873110a62e2a586c53b0a52304a003c0071e25067e003819e8277001c09d4b09800e32d2175c00705d52bde0038b7e95eb001c75f42b7800e0ada579c0071d91142e003850a95c3001c668419d800e067255fc00718cd00ce00380329563001c6994aa9800e2fc254ec0071d712a560038e809227001c48947b3800e1eca541c00719cd23ae00388ea94ff001c7064a7d800e3432443c007110d22be00388ae90f3001c43c4a79800e368a538c0071b35202600388088ff3001c3fc4023800e008a139c00704e5288e0038a22869f001c1a74a69800e342a223c007088d29860038c3a948f001c63547c1800e1f02337c0070cdd25e600389789483001c631496f800e25ba46ac00711a928fe0038b0e859f001c16748d1800e2342210c0070841109e003842688cb001c2324467800e119a212c0070849116e003845a947b001c5c14909800e242247bc00711ed234e00388d2917f001c45f48a7800e229a446c00711190b8e00382e285af001c16b417b800e05ea429c00710a5274e00389d28117001c0454a29800e28f250ec4f71201285e4948a1189ea2402507cad912ee239c0ed80cd1d35282610b84b893f71b5c37e8a051aea13fc744495b9106209c4ad889693eb001c23387d7091a038c44349cb800e0fcc38d811108b6119423389ca93df0e0c76949cb8ad62726654846a937b166c2bd821d082517ee33483d90e5d17062e08f1e839f17040e740df8b8217ea048c09101bd11862e084608b43168406f49ab9dce037a4cdce5701bd258677a80de92bf29a406f495795e6037a4a2ca2901bd250e2e08bd2928330d406f49399422037a498ce8f01bd249e5f380de92273a5406f48ff94fe037a277c4ef01bd23ae71980de864b0c9406f443f887e037a472cd2f01bd238e50b80de918f381c06f48af9a82037a450c9fb01bd22565c480de90f336b406f485b9356037a42ccca701bd20ee6c980de902b333c06f481392c2037a404cd8701bd20166d280de9007290406f47ff93ea037a3fdccbb01bd1fe654180de8fdf2bdc06f421f843e037a011c02301bd17662ec80de8d171a2c06f47ed900a037a24cc49901bd1fa647180de8fb331a406f47bf93de037a3d6c7ef01bd1e7e55480de8f2f2f2c06f474b943a037a223c44701bd1b3665c80de8d932ac406f46c79412037a360cc1701bd19de50780de8ceb2e6406f4671961a037a337c99b01bd19ae5cb80de8ccf2e8406f466595c2037a32fcaf501bd178e53880de8bbf2a5406f42218442037a10dc21b01bd085e10b80de8bbb199c06f45cb8b96037a2edc66f01bd175633580de8ba7197c06f459d8b3a037a10ec21d01bd174636080de8b9f1b1c06f459b8bbe037a2cac5dd01bd15ee36480de8ab317043fd45538b8219c2111c5c1044512e62e980de8887174406f44138baa037a1b8c5cf01bd) (ReplayFast.packedGroup 6 0x2cc49985e100e2230c66f83f68167175c10582f1066a185418c8a0f01661dca038c5d71d8224bc10482e71b1900161e683cf0ba22b6410482f103ba076c0ea892f0fb20c6446e880b01661d74002877b0f1e084403880b301ee132e26e8440879f004430a8a5f126d0f36104801111ba24cc1e789370da23a7c1e643cf85e20f3c4c3892e879f011c0978944879b1b4457d871f195e2c9c52f84fb08ea1eba1b3c5d1054a1caa0acc83710a606b41e783cd06f609fc02d84cb02b22cd41b3881103ea2e7a265c83704fe3a0a1f5c12f0d7d0d865c9832383420b5a190c2ff1c7502fe15287288023004443a8361017e0c846e283230f96046c07e8952817f004443a80eb002221d449a8e1306c20e6442b8383115602fc46186bb0d621adc17f830311222044028811103c624cc5fc8de307d6088c11b823d12f21a1c3cc4361802221d44f089b106c238921fec2bf07620ff2241c59b09710fae2cd86c70cea19941f540bf926a004443a838f1cc202fc1b0c01110ea039470440bf802221d449a838f1c4d01164d888111b8a1f1a008c9350022011405f82b7959631da061c8a71d6a022a05fc8c305e20bcc44888ab144a254a022c0bf002224d442b88c3018610a40228bc9178a120423b892f03ba0adc4998bef05ce1a844fb859a808b030c21488c310ae1b9c02283d312660d84448887908160adc497440b8af608743fd84c30d150d8646183d3126610a417882b7125e189c1a1c98b13350ade0ee86110b6101160c780451121063e14c8952808b1b9c22f88571186192c02285050e2e1c441be89cf16f622aa022c8c301861b9c17888570c960d0c29f883709961344197880b11ba0c6406780cd130e0c5c49781d303aa165c5358a150b721d64499818f0e1a273c39c8b7b16fa22ac35f8d6d008a29e4538418f91f60bc437388571016242c6af871311562dec49b82b701e20cd41dd82c5094e1a04326818e856f2a3422f8119023629e4205822f0cda3bc41b082b6868713441d3833501e2046420484030e25030e461848301860d0c44882f10cd50f4e2cd83d28cd7254c25f86679596135a325c6270b4f3b0449743d38e860b9c31185d30d310d0e2a08ca909ae035c07388110b3e0c2435f85a707a624241a18b948b4f27b407f810d1452103438684148a831af435784cd0a82047c02989091119150635786bd14f206c41e9888c8a0b2fbc5f987108907134c25f895284df08543dd834f07a624245138a790136029c398424d8e862bba061c6b50dce32a426940bf8022230c49a8393017e32a406186b50dd22f2431f84d305b2120c14681e7133a00ca061c8c3017e32a41c987150e2e273c31f8bc9018607d40f3899d1021030e137839317da24bc38b863f0c020b64132880b11ba093444880c30a0a22ac5398437005a12c46b28b0e8a0b0bc41abc6dd175e25da126c4c107261c5c31f860117da0b64269892f08522ab410e864b046d06662ce857b06121afa061c5ab033216c205fc8c305b20e4c22f86e70c563cc469c89cf049a094c670828903ea079c525881100ca0dcc05f80c2849b22ac36e824c8533020461f424d8c560e4c17982d914ca074c1428243049a29e45c583a706ad09be1c987430c6a2f047488712833310a43538a8902cb032c18d40f38d8a3452056c389134d00461f98935002203cc0b28857015a20dc088853f0cf22fe478c8b4f0a822fcc49784c103ba169a056c1650cf20fcc1898147015a0e7c5a48cab17f21b946ae8ca8815b051c0b288570cf20fcc088871b015a24bc0ee819919523c643198bf30982169a0ccc3f302221c6c056892f02ca215c0ee867917f21bac18986230cc21c4c0c7897103272b64448418f9e2a254a056c67917f624dc31685e1169e2e9c6548a570cc202b20b2c67907e605943758bfd0e6a04420b2c2dd0c6a19e41f98b490e362fe43728f191a4632a429d8b310cc20204259807d00f6059468785650d8a0fac39741659e2a30fc4b6414d8b1a09b466283ab08920fda079c93500220fcc0798679029a32a4373811117f217445cc414d9e320442079c67907e618cc5f981110cf22fe41528d9d12a500461f9893501e6053441b853f0022187c37583890e9e269c2e8816510ae282c4978bdb0a09059649a83890dd6269c29f87e9101a18ac7418ae117910046079814d106e14fc49988ab05e60c5c4c081d30022032c2bd821d02ca24bc5058857031e18ac31f89dd1791063e0a68837115614fc49980f305e60c5c0e98981002215ec10e8165125e282c42b839d07e6392c0c9874e82cb238c4cd885b10ae18045d0414d81e624cc0a688ab02ca238c42b82f31cb62534136831713020eac0ed81d505310596179893310162374485892f130238b406680cf1cb609b40cc8316829b03cc49983f3029a1d3c0b28ca90e12199c41d866b125e215c12182c30c2207741374165831e117c2348667125e282c42b8d89070e0592333c1c90ba2189c2ca899b0e96178c58086670066130c498418f8ba21bac385825f10ae282c4978595025e1d2c542818f1789282e49989a58c221d560ee87548e1717440a686eb1266202c46e890b0e1614144978b6b1c5a215c1d3863f0fd2362426084ed149623541b745058dd618e42ca812f150a2f240c7ca4b13490536375893307e605343008bcb10ae))) (q (q (ReplayFast.packedGroup 6 0x1164b08078802306843f84005802201144998089106e05e445586d702f6230c00282651216237437e860d0c26181437f85190f621e2404e887501d21c1a04ec6d714ca2604067814b037e0792022c179115600143bd80c3013a01140bd88c3000a1cf416c864b0362014c14082410d1a02ba061c045000a02743128637179205ec461873d114e265c47d808b0bf6158419b409d808a362c022817b11861cf400282d90186064c43a838b051a02743e04193818605ec461800505b2011439e8af7151a014c44883a7046e08242eb40c3808a05ec461873d000a0b644538997011619a42f5869d018611f425940c3808a05ec46188a70326166c04080c30e7a05e400282d9050e098c4cb82370116014412485fb1962204435b86b51de611820c9c04502f6230c39e8179000a0b646a986990d4219840c9865a818701140bd88c30e7a05e400282d903ee18c42f08b4712fe354c34c8a0308ee19845e480c303270284053828704c608ea061c6ef018501160448179000a064c022892f03ee18c43c74045808a21d40bc88ab011220dc008890b11ba202c17986d70dfa0c6430c8609019e0334532851916d1064e49b8933008a21d40088089106e05e4455800512c614645968cad0c0224bc0fb899b179e0efc44889811216202c06780cd15b60a6447d8923087639da022c00502f6230c1c58045071607b20bcc00502f6230c16c837902f2079c127830d13fe0a1449b8f09002105e60bd88c3000a05e443a81f313a905e60bd88c3000a0de40c9832107960c1c3208179011622343558a4282f305e40bb8a008c8305ec0d888c2864322440c9817b118600141bc82d91562068453c81b10812092c1b58005049605ec461837905e2022416c8977062e032c0e98d6513e6213400481410a0e143c26c419382f6230c002837905b210340bd88c3074e0f2c42988911bbe0bc40bd88c312e6398a0acc1f70c62178414282af0d310226002817b11860e440a382d914b20384044887502b222ac56782f300221b5c1d380050722281428a815d02420d620bdc00500221bdc1f9832103260444378875101c60e140bd81f500a2017c3208dbb1aca0b6c045417b800a0e1413f8a4b102204cc6788ebd02f605723a8c3f3022200440c9893306420d4c00286f71216237440588370ea23bbc448830707c21b14519890d097a34941e6821d01fe35bc68a88111222250a32ec6fd0d4a0c620c9c321000a064c62a887483271d7400281930c6217840fb8b4707e6044416e83210cba004c3cf83cd0ab2088c142828700fa0e14426465d800a064c0fb85e1168e18c416e83210cba00140288053102209fc127884d050d1d76002819303ee1784347c2dd0471064e0c9892e801f0bc456c8319001e0cd20c9c3f30222001416e832111f6064c448830707c232dc19bc4f51245064e0c983f30222004419080051216237440582f112ee1a3c065883704fe0e143ae80f111ae0cdc1d382091b4e08dc02888108ebb00141c2827f1b5e22fc6d388111b2e017c6b2419387e60444190800503a6079c0fa881103260f3607d8a328643004437b83f3079a1d4400888ab0dae1bf430083cd0eba24bc190800505b60b3404582b90f0a22ac1f98d8107ee22441d380ff068e08b43d74321802222ac36b83cd0eba24bc49986ff0dfa11d430087851216237440587c70b2a0c8411b80530f9e224475882f905210c86499801107e6044445586d70eba24bc64386ff0a2a1bf423a86010f0a001448588dd101608243e58e5f04321f3c190808d00f621d417989810f06059c06583ab191230ac41b84f9033a016c7868bd68f9f0fcc0888e5f0d8a00146b788d30d761adc185872b0b7a204406f8b648f9722ac4488eb10f9d1f1e1f982390482014c3d7ca03133616e435986bb0b3204446b78c5b04450f3600888ab0dae1bf4300878507e6001448588dd05ba0f340a380e110ea1e64497865d0bc2014c11c81110bc20b742df899b0b7212cc35d85990d3635bc15982228f333bec53243cd802222ac36b86fd0c021e14002878f125e0f3417782f301d621d23c7c2dd0cba17846b38053168e08e44268263050d0f364558011106e146436b86ff0dfa11d448588dd19661ec43c78875079a254a3c7c83711ba202c18c8317019a32fa3c2c8ab000a1dee0e981f314ca21d213ac30b04e91d760088ad3126506fe0df8f248e1715ec69546c78b3a085c4ab4505860607a41944005800a21d4074885700221b1c497861b0a091b1e00288750cd707ec520466583622c5a32dc8a7132e022a282c0050a0a21d2325ca23081e169e0d888a68ae70b9c5584505802229f44c984d4879b145436c4321864207ec711418f85fe279c7318a7912122b7c08a4005800a224442b818f079a254a1e7c44112810f3608183cd004624ba1e6c1dd1b0a00420c7c005031e2242059c2a10cb5001600280b30bc2215c1788953097e03dc28a897705e2004448588dd10162b6476e8c93195e1c040ed81d5106e1b5430e878481ef2b2c51b40b38b4e215a002c0111266215c30a8005074e0bc448588dd101602cc46186fd0632283c36b80cb106e22ac38081a906f614542068b6d02b902ce00889331216237440582c31dde15ca038c599084d0016178801110ae242c46e880b066a175c10480051d8224bc56c81d303b6) (ReplayFast.packedGroup 6 0x22824b2c9790d3925861d4800e92bb1b741ac4957803a0fdc1fc82bf02921ef4761835488db11b41fb4953836a10524a1c85306d925062dc869905662c1205fc557017d16b627b855a885b077c21685ac926f1bac3a84935921206dc0034933824a049c40641a5881e10440d28a28925f0f6c51449278bba0a941f6468f83e608742cd868e92470eb462e491f87d2157c3964795848e1e543c68e4485c70b8c34e491b834a06dc04549178896306a488c64b0ea1215e2bd8856921f12bc002426985f20ea46c083f9012609a2485c6c30ab61cb2483c9790d3d23ee1bc8b09081e06dc42940b9997e169417b86a901720c62287c57b0a1d23d63688bc691cf149429a848e91bb14cc65248c3921232da45ec0e9023122ae0748df1023e367c56e48a59ace31ca448c52f0a4634c2445c38d145902fe2e880be90eb112c5ed8cf30029026e04d823690df0e3c19647a58a36012e02587a50ef511b61ff816b0c2a19fc23682a1103921ae3158e4c90af03ec6214037806e32620bdc03702f5003e01b800e8f3300dc3cc414d806e0532428c0371ddd0a4e01b8292907700dc7834837806e27ea236c03708d920be01b8a0e8c0700dc30143c3806e0f0a134c03704d1207601b8c88902300dc76c4291806e0a42406c03712d51fde01b87f6901700dc74547f9806e38b23e7c037191905b601b816c8f9700dc66247c7806e293a3e0c0371b85183e01b860e832300dc0c847bd806e36d23c0c0370f011ede01b895c8f6300dc6a247af806e3462215c03708551e8601b8ccc8f1f00dc5df4077806e01da05dc03701751e2e01b8c40877700dc1dd4787806e2f523c2c03718111e0e01b89be8a4300dc2904769806e1da23bec0370f6d1d9601b87648ed700dc3b5477b806e1ec23b0c0370ec11c1601b882e8bd700dc473457f806e2b6a1e4c037079112b625685888a2312ac2c441938b2a064a287c21d10b507c60f880dd08b5125637486e70d6a00bc006853b09b1123e5da8015002e00344e5444b88961e0c739444b8dce1ba45e286b508961364227c53b1ca1112e35986e70dd22f1422585bd091e07ac227448f8dce1ba400a853b1ce5113e35986e70dd22f1422585bd089b00bc3dc444b8e0a39ca1b0c36112dd10ee28785110d7d0f2e361855b09c901d632a82bd0d0101ce086858280df07ec7094037879610ec2bf891f0d56245c2f5886f089e1134225807500e601bc01b8273184100de01b891b092a123c22bc60d0cf910ee21d84570ab615fc48f4685836a04622bfc0371d4509ce0fd8272892712fc68e4491895614bc2bf443b88ae00dc48d8493092a124421d891e892312442f5886e89231b0c25f877d01e200dc48d80e9020628dc44585150a5e148c24886ed0e5a295479040ab8b0602ac2bf43218a6215fc3168685093a1abc3944037864200da195c531138100de227844d089601d4039806f11ea1dec48f86e50ba200dc48b8735054a1ca427b84f50ab633a201bc8f5006e21bc195838f117a0e6442882c317ed1e0e27b85308ef723d401b886f09261254195838f070622f445283af0e450cae47a832b006e21bc181877a865723d43c1803710de03a4195478391ea00dc43781e90ef700dc437844f089a112c03a807300de13d427b8ce9097e14c4541475d8ab62d5a3a8c5310e291d3e0da85888e9b0efc723429b8dba0a6a0b8c6dd02e11d260b58e648e8f00f43c5474588ba1ef23a0c2650f0d1cfe0d88b428e7701f457947378bc22cfa088c743022115ae2b587488e0f15ac3a641b98ad606e22a1c56b0a85161e2b5874e896715ac25944b18ad612c22b3c56b0acd15962b58564800b161c00245818b0200122c2c5850009160e2c180048aff15fc00245898b1200120d9c1b3000906de0db80048347068c00241a5834a00122aac5550009149e29380048a4b1494002457d8afa0012291c523000906d60da80048af315e400244ad895a0012257c4af000915d62ba80048ae315c4002455d8aba00122bbc5770009157e2af80048aaf155c002455b8ab60012255c4ab000914be29780048a6b14d400246ab8e760012299c533000906ae0d580048a7314e4002465f8e8e0012298c5310009196e3a080048c971cdc00246418e7e00120d7c1af000917ee3a2800482231cd43a081108bd700dc47a4491802e005400687a087a70df43a18572806f00dc3008c2307a500de24888bd07a613dc0028321184600dc487859508fa1d2c428861512361d1467f8968806f1844306885112360e4c298803689230f4c27b80050642308c5fb86010586214423e890f0c1a246c298825f114a260406589b709ea241a23ec1f713350f4e27b80050642245c2cd83d3123e0a9439d89650ff2110432f84b90d66086c33a808a87a70c8448b84f7000a13d448384910e8e06d46248ea307a611f466944919d4622f425f83210b9e13dc0028531136e267427680cb1396231c4c088a488fb21ac74e8bc488771b4438e432188760c8448f808111ea13d461c890688c325dc18b801d03c9115e48384f511e910ee00283cb89ee23d2190c3210d462fa219bc0330b6d0c8624884950b890a06315883a84773cc4406881c837f09fc53f8a9483270efc493417b9e52115a0bcc3791699030e35d843511b616f428a8b36813b0b6c166808a811329e410c8a9f13cd)) (q (ReplayFast.packedGroup 6 0x81c398811f005e119c22d867309621902287c66f12121af41858309100a00cc081850f10b1283e017811e90b3047c01787558f72179627a87da8b6721e40228a168a1f043426b4109846e02240298b8c80472394450850f0046216421f844100a60ad408442eb89b6339407bc0a7023d03d650b8a1d01ea0bcc2f289470a6203da07ac5e5128e2874474881711621bac07a896b17f6275450e85e5128e22c444b8a11125214c425f84d50dd630fc1758081033103d62f289470dd62874298875512762eec2608c771202134c27680cb0b662c6c35f8a1f01ea23a4197857b16ea1b2c4a4892906321a9435382f505ee33dc56a831f03b61d1a3aac6010bca251c07a8a1d0a621d5207aca1d01ea225c42e85e5128e14c450788b10dd60e1c12f83070ede18ac771890d05d5283e2f28947143a14c4474881705e629944c080cb18ee2b0c5de896b1e7a2fea2f2ca1d0bc90f2e25f83ca8f3307f421a8cfc8bcb1e642f28e79133a285400c80cb141e287e4bb8896941f240418482151532283a2f2c79912020fcc29785330a46304c2f28897143e0a645074a1f85da17e428745e58bca20f4474881701ea0bc456c8319105e076c0ea80cd0c3a14644064a15920228dc507c4f51251265e59c8941836621be0d1808a8f3323a440b893b19962174215883d0f3214cc0d580e31bf222c2215c7a103c2076421547d5898610922d6c265073d125e0d9808a83830b0415d876081eb0bc456c831911d2205c07a8961116103d60e980cb01ea21744748817001e27541d387d5129103d600e80cb01ea168c4748817107a03343a981c1037a1a444a441c1907a074c07a885d0382251c24b8db3070e28346a68b0c8383205c47480f50b461d4c40c890110ba180423e8081038206f456a89290d8616b44d048198e0217ac28a8759037613544ce8e79084903d642e82f111d2205c49d8961116203d44a389d512ee0c5c00789490196074c0ec81e1074e1f5441e842b932e10aa3eac6f104fe0e146d3801900be20646a78c1304a60a0c1b58131013903d640b88e912c222c442e87d5107a1bac1c386f71e6214fc07a80e315c11f5640b88e912c222c43ea885d05e225dc18b800f0196074c1da8bfb1daa0ae46708b0d146e2c923eac6eb17fa21723e0c0f115c50bae06b8e6e82cf1d643de40f597763b045de40bb89e603d441280bb05d620ac0b387c10a9a38da3e0c3b50fbe2c1c4148b610f521f2414f816c82cf0ed43ef81e913c22c1c5fa88290f821b7417c81668f0314c426d454d8a622672175c0f5104a02ec13dc38f136239843eb8e3701ca21ba05dc83f0da203d4412882d09e62c9c52f847504f620ac0da8781107a197c17583bf05f228843d4854d01750bae415882906ee0baa3c0c82515a6185441c8c151866277c32cc0e50fa909ee36887df105a0ed433d89b507f21c7c32c874901261e0207ac7df105a13cc07a883f04f62754415427b836a09ec178871b0632297c065894110460b641bc840d0cca214a4a0c60105e20c5c0e98ec10c2a20e441e85e10cbe0b9c4a0823884f70bc43ef882d10520efc532898112c629741358f3681eb0bc42798a0f107a044407a83f3036a0f4c173827b082e2d841c98209062e208c0e98ed70472178441c40f585e21f7c279882b076a315c07a8a23143e20a414d8a14943f20f40888df7143d288e3ef87c11045287e375883d022220e47608bfd1045283e37b84f30e3614c44ce8a0f10560ed44a68823143e25c412f87411072180427684d313ea10a455687e8943f20ac1da87df1052366450ac16d0f51283e0da85fb0b0604ec2a287a910511dfe1da867a86ef1dfc1bb8ede8eff1dfc44e4a0b85a629e2500c12f0b2a2a14504846493f704bc2dc427b913a22c441482e70e8609ea4f9c65f12a527561da800e938f0444729497192e204446fb41a58bf6069246ec42911b926fe32f89c68e17087438549b7860a312a4d3c30f172e04dc04547bf8222161a0bdc81f02f62a440ec81e108571bf435286a30da61b5418c85a90e020334238842b0f4505ee66588f1103e1834304861902f61efa4cbc6190c1218340bdc51902f60bdc66147bf91e2207c3d0440b831e21fa176c57b043a1fec28785950816216468b84c3055225e404e87bf05d9255e22589570222306c4c5cded0a61255e1f9894912ae22d4183897110c225341d3843f120a25fe14c8ad092e337dc6d985870a61255e0c7887f089623c440f82f3130225c4430863b11c62994798801d108209b472d80cd12ae0a641d5892d120a1dac3ab81c1037a2b524b8c2c307fe06341fb83a7126a36c465b493595a224120d2c935034904ae32f812a92df166c10e86cc89bf1da46e7418f84e6063c07484bb94fa37c20c7c0e91c260ca461882ef06020c0c44d88b50fa201440c78241047a082425d88cd0b1e28a225dc3a90665063e0748a7d1c260ca418187d1120a014418088b51862226c26f82730976252c1cc838f10c223340c7859b03c6252225dc0e906520c0445a8273127e1b5c25d859b15a6252225dc27301d20ca453e8e1306061f4448280511862063e04084f709aa12ec08f85751a41041606a80fb031d034e07d80d31b5e041404540218042007c18f496d83ba330224ec4f5125a14c425f849c92d714c438849698c02266a450c02301f6) (ReplayFast.packedGroup 6 0xf74482834502ca0d8448143dd8612397c1748d6e868b001c45d88cf0ffa332c42782dd121a397c45183451209013600f8007117609bc4368679005626bc46787fd00360144026890501ce04e442782dd046e08641b08903085620c41eac19d023d04e60ee8c6d130e25b409c8a6286c3233c3fe884f138e228c1a2c2f3075e299479b8980809b0144026884f05ba08dc10c8232863b1b143998b790dda098a119c05104660a6447c423389e6039c2c78497023d01364c382ef0eb635bc65b88f909e606cc026401f84de21b401585e10cf226bc1148233003e1ee4019802f068a2414203831c868b07d442781d3140e298c14c89030c0223e4088849506c1007e0e987fd0376079c4278c6d14c627dc00f84730f460bdc18b431d953223e46b784f3054706cc08f426f92b208c60748c30805700ac43682ff046201443dc80eb83d203aa118c0890f7204260728ea4811308540f4823c805702240158109046209bc4bc80ff03460472137c241144e1132118c051004a1ee447e8215033e213c16e82308213022401580cb021225e40458219047e26040878a311145022602982e90482289c11f81d30f7208240fe81f511fa213c2c68a6319961804481811116e500ae015808901fe068c08c4089805625e40458219047208fc68281d3004a1ee447e830903ce35bc4278905140e27dc48184290f0100ae044810912f2022c10c823903a62994451802b1a49042600388bb011223f4084819f109e08ac3dc82150463079c11c422b80a234020cfc7fd02cb0774636896d062e298c010813985ea02dc6e9410985720b7476a884f1062077476b8ccb062e0fdc451890305de0e9c6304089800e22ec00587b919ea0ae44bc82d51daa03fc6cb8830804b002c02880530f7201bc18580fb10da35bc4828025044e0d1c1d380d713a204840c0808b07ba228c179895c804b014400587b901f60c2c02980d713a200941a58c970d5a04e4452402580a600940c082390432022a012c0fb061625e41158d1703021abc06b80c880170c2410a81eb16de3164151897905ba03fc1a383df1ace0982003c00b0112043c003802503d608cc137802b8d5e37c2012c0070016022408180fb004a1d52005c1650462279453c800700160a6418e8033033e07e40fe802f005607d408483d301fe28a4045823f130a0d041a28a8d07aa2bdc258845d08be11e42b28553193e1cca1eac3d510e624b44928855140e344c495874312510f5627a884f11fa241450384048463001c0e28a2714520f545bf419f863a002c14c89e514f21fc45148a270ea905960b2800b010230fc18e8457033e13d4003800b0fb624b40f58af70105067e22b831d0016020461f8165000e13d43ed81e703d621540418925140e24ac3a1819f09ee06d400382310016079c0f5808313e6197c48484af0a832d742c4445782ca001c01784f707a5100e27a887287a706d408f4165800e0c741e987b903f207f40b243d3800e07ac0f4816582ca21b218ec0fb01ae04220b2c00b000e23f40418af7120a05943578df103a6032c01780d70f72079c4278a0712060f4c18e88a286c313cc4b54165800e08a40e98d2b11460bcc13a83610f721eec48481650cc90d8600382290016020c57b890511fa00bc0fa884f140e240c3a1836108ae0d2448484030099115e00384078d7a37c2084c9e714f20452044c007044e014c4848346800f022408480070239100606b8456802321ec2f08876800f001c044801100a608ac5c64109800e08640088406800f00440448007021228a42008b7e880f03fc1a08a8d011509262a48de68113282c0444011802213d412482190a82101c07d821501ce1ee22a0c2490432101c53c821516be150406b87b88a8313d4008c2490432101c53c82150022150408e8b5f00a6230c06b87da8a83092410c8407042a03ec081845781ce1f6a203ca790cca05f408c42498022101c54c8089046e01440298d6f121222341a3840d0d5a1abc07d80ff021e0ca404584570dee24d42a087db168a0744124825710aa0e8c5038d91124915060088a99080e08dc02880531ade242444686ad068e03ec044840d021e0ca407f808b08ae24d437b86af09ea1ee45a281d10492095c1d1884f140e364447e450f89ea241222bc405180623e427b85fa880b13d448184f30bf50d3e0298988820b1e644434011820a004411b8089067e0472103c0e70fe90046082801114510416358810504560d3a082c08906160c2402887b909ea36c43ed400b843a21e4005823700a2014c337890906160c2440284670f72119422d8103008b13d45f0400b90f2002c0298233102a19ba005c879008a08742bd850f00fa002c17f843f020a07a40fc8a9907ae2842005c50f036201f445081d310f20114385821d0af6081c21f8a99069a0f5c50a800b03ce16744d5864d0ce6117c2f885f9080a047c06580e300d61cc424f85b30a82115c6018a1789ea240a2a0c877063a22b2202c43f0af622542a084050e2d285610e8207153210fc1eb857b069a03ec28781b100fa21e40228a0f1423119c213833d8ce61762103c50f03621af41038103022a00bc555420786120c2c35d850f036201f443c8045043a15ec2ec820707ae0cf43398115005e119a103c57b0d7608742ec830b0612143c0d8807d114221e40228a8d081a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24a42cd8091000e230475288730052332c41a8d7f1255015e048871b000e230410c8215045e08a42008c3110e6009401487db106a00d402b8b5081e701fc05186790106001c0798855118201fc49280910d8a087413a80ff81fe12f4454816511d63b5c43941658bb219345d440ff85fe0c1c4398ed7115103ce04886c501e6087413a81090d760c242d087db16ee234c04580ff1009042604886c504ea04e46b78d1716ee3b343ed40f38cf2028c056c07f010502a602c804e8147024438d80071182028c6b7807b00a602a40698ecd05b6340c12087db03e602b2069c0a900fe215407980911ade249442a805311f2024438d80071182034c27b87db036603ec012811501aa21ca079c0911ade014c03f8925144e022417488731a2624a2069c0d309ee0a8a069c0cb01ca31b443940a9812235bc02984410d8a087421f8677043e09d454e885881470bfc43986bd05de199a04fca6510e501fe04f80910d8a028c0098309042a07ac2cc81391ade30f468b8b6f1b9a08dc13080a90bea332403f85bc8147110447280910e36001c46080a30fb601bc056c02510e5028e04880a31ade1af453540a380a21104472807d014620d40ce8a49023d027e04886c5000e230418383e1079a10fc3dd87db021221cc04f80291069028e08488730122001c01488c0813f02441e686c507c21eec52481391a4a0f52048c00711822364403892d012220d46f2887301462494071844111ca0324454816f013e03fc05687db03d616645a2819d033d02b60718051086a07f44f58d6b0bc2022c07a82191a4a194c35682488147024441a8007118224b40718de510e6236440380c91152028c42a81dd199632444958d550c0202b2064c2f3075e1b740c88721053605b2051c0e3013e05bc1c2827f01fe1f6c04e805f100207d43d382831a9e3742048c0911bca21ca048c00711820244492844101462392048c007118224b446c8807019203d4051821d02921fe445483a70121032606980cb01920592069c0071182034c051844681a7001c46080510882028c2bd821d0b3626f413a821f084d032604f80ff060e001c46080e90802038c0878873042a243441a84bd10aa03240488809074e253407a40c9800e028c460409f946628c4064840113da0f7c0458053013d032651880c902360464029886e8193034c003811b0232014c06481b91b8203ca069ca3102de038c6d78d97011637043ed40a3925a052445480d301f6035c48a811b01460322069c92d029222a406980ff03761f6c2008051023e063439d83ff01160ae410c8d25046e00cc65141bb829222a446c8807000e243442a81bb07fe0fe415c8ceb05820aec1dc80f50f9624942f08c58837706ec0c6819f01960c6418f86a505ee076c67b8166833f047c13780530115052622c819f02922602137c2150612349412a86ad0d5e07440f58da081a703cc4f683a707f2063408e811900a6032c4c080d3115103ce3ed84011c3100a600f8081005213dc3ae40298e36009400f80f304de00a2079c71b004a007c18c80cb062e074c27b81390b1e09e2014c13911b2201c36282ef0d4e0bcc5408d6f11520f8425e87bb04121f6c2e386f107c2201c362864d0e6603cc01481970f7a1aac32a80f480530ffc15c84f7036615dc08f8029130909e609c8279051e03d209cc05100a604e43ed428f800e047c0c681b307fe022c0348cea84f325e41ee87db00a208dc08f8219092d09be27a897f0036033c3ed8309042a12f40b2c9811151034e51883df0115009600f830b01f600946b7816501ae032445a898114ca09bc4208ad106162a64263821901a509be478881f01f60c2c0588007065e033c14c89d1125a08cc10481bd068e1d1c0c0828f07d908ce56a8d1b0b261d4a064c30b0191059606b830b004a35bc07d8233116a03265188165011603241ef86af069508ce18580251ade23c440f80b11dae2604532893f003a07543b1883712ae252a012c05301f6009404fc73b0239009602980d701f60c2c362826f0695007e00f8025109e001c45d809f10da03ec18580d7046624143628d6f0696014c137c3a714ee0452119c30b01ae03ec4e88121000e22ec38d819f1146245439d8164833f1b741d78c0682cb04dc518808a813f07cc7094025804a37944364025800e22ec00f830b013e014c6b78905119e1ff40cf88fd053223e40158901135e009204fc9d7003d01a61668dc6809b037c18e401f809a24140b2801f1202027c034416580a2014c3dc8139861235ba04fc1d3013e1ee40f581e711fa347c427409f8ffa006c0fc81fd03ea21b447e8139109d01a60348219042a08cc3dc4069809a2414362801f046e08f404180690f720c243dd8b6f1ade12f447b82db157617d46648c1f00ff133c08f4069803e08f40418237009a241436280e7086a00d404f8d6f00fe1aec46d88a30b7a2acc28a8279140a01a429f8902809b001c45d801f12021c6c329829911f201343dc805101ce3a944368be31146047c39d816500fe1ab412481fd03ea23f4689884e849308dc11e82b9010619fc21a8ad682cb082410c824910dd00ae329802a809b001c45d829911f2194c46787fd17c6228c486884f0057253416183b707721a041ff867f08de0254303860f0a9d007e3fe8007117619e401589af04de21b400f804d0f72) (ReplayFast.packedGroup 6 0x1e1c50383af07da0e7a200cec1076a102a1f6c1dd0b990f7e0168884873f226422a888086c3151c63a435b854237fa14ec29d041d09fe330827f18590d1e33a85d1054a166c5cc8a290d31036e1ad80db0e1a0d1a06dc36106b6112c38880db0732219c640897686c322ec25f83c086b71c3c1ad80cb01d225dc433435b8c4e18e44ee8bb4868f22ec22584f712d50d066bc84b281b7036c3868341118a09cc43388bb068e25dc0658a3707810d1e139839f11060c1c3818d3d097e1b2c14c83ea86831c341a088671dd20d04074886686831c340398111134a232214fc88302bf3b3c01240db8682036c1ca88ba81b714fc1a080731176036c14f844b17b633cc071836081b717ec0d7822d0c3e0d6c35a86e70dd203b406d815f17090a7e47e853f068e0a7c43643dd800e22221a3c3dd0e86240407186110a7e0d1c21484d9097e13cc47c43dd81c60d6a1eac025111d0f1e329843d0f561db41ea8a4d0cfe025c2518765078e1e3a1eac6070c2e314463a877a868b1b9c6934341868a0e5427b83408273038c29f81390356153455e8e711afd0d1651c83c0853f0a7c1a243cf843608da1b0c36118ee2f121b0c53f19aa2f6c54484d910ea005c212435b8a7e098438c8def14550d56375844b11590d1e0ee85b0868b03bc26c88db098629a44ca43418a7e17ec0d7822d126e1ad437386e908d6057e29f87191c7e294c244858501b62af40af433f8bf606d409d433b941604ea18ec653178e1a94563833508721c8a184c6d114be182430c8317164e02e42d28ef90ef50bae25f85cf13750ba63068c94859b255410683b114690b1e3fc8e5b1b320ecc3e542918dae0ea417c82690dfa184c148407380e6213a0a2c00902890a8e0298852853f03bc77e832d111600ca14dc599061a1afa147c2eb0b1109fe39581890ac909e6066870484eb044448b419f854a1cca039c4f7033e14c442f807304ea21820cfc4f510aa12fc26a819f108a032c0748977108509d627b85150a622c9c42f407389ea215425f84f7033e211442587e30ab61b0c4d0808104ea21740398641109221444118533158101ce2ad80730bb617544a085830a5e148c5d54073897e1b0c2ad84e91b3a1ca43768bab0a5e01cc46f42758d86156c3558c2d054a12446ce8baa84e33ce4532426f8da61b543bd426385fa09c2130c44b0e2909262cd869e847b23d43298bdf02ea19fc33e8295012e1eda117c309172108b62fd8750845318045328981140a074c065851519f906ee2998a3682df1bc40b741b98b8a172414f820e83670c5c6608c9105ea0bdc0108dd2833f009427a884e833b0eac3e5419189ea00920b7c6ab06cd05b60e48cd882cb130c3e141578a521ba4627414d8a5229ca09cc1ab0a66160a084c6410211045632f81099236105207fc40d081e15ac48d409b83ee026c079c3931a59038621d851281a72a2476840af87520fe2056c5570a4a1612054cbf5107d028e2a685310066136a04fc4db085227da041c053004a020c048c21d0af6009426e8d6f11a61aec1a385a102f90226012808389ea007a03fc1b300a602bc08f854102ae1622034c04f0049015e2798024809f13d44364035886a07f401a404d86aa1a941ad4025804a013454c829904390136014802502060cec6a38c26805b00a40128103005a309c54c8219043a00c4045818901022d5a018c05303660472016c02500521b2c0818b5f1a8e06cc19d8870805300943658103196e1af40148c2709d22d7c2ae81b3192d00a60128103100a13dc00f402581221b1401280130612085409c84bd115200a45d281d31b7a027a014c07f124a00a40488025042a004c09c8309021221544948d1310e6020c0444029804a0c2410a810910aa0244362807f124a001c46083cf0b3a05944944025804a01fc49280910d8a001c460804d005209d409c8033005a24a407f809100521b1413a8139004a00cc01680ad047900b611e82370d8a0ba45d286870d2a234c35b872a80530094048804f027210840188029067e046a014c025009e10840168031012204e410e804d04ca01fc6b780d3045a015c49480291d4a21ca014c091000e2304014894f106a06ac25780ae80af19e4041404f809e0242026c091009a013e1858d6f00a6275a026c855004a024409c80330842013411b8b77013a234c5bf404d90aa024409c8025006201a402683d51069013603f892510aa024409c804f125208742c680250852051c02b804d070e028c495404d8de20f84183836d06de27140264057843a0094214807f124a22a40548057125502a62c680a38c1a16a202bc07f124a001c46088d9100e38a4439814d058e39640a6404f804a00b4018842900fe2494048800711820b7403c82370b1a08242e385a90c9a18040278835005230c4439404f85ba0a1c11b824100d21b140ce8b511b2e263c057834104c61a4c6ab402581221b1405180f31252166c02b885502da009411481f504ea1f6a012c09102da009443982ff01c21b6c6b788351256014c02787db01f60f3406a811511522ba40d9404f81ca02a2012c0910e36001c4608025005204e43ed883500d2292402f804f16a105b60f383dc80af024436280a301e624a42cd805704ea05bc3ed840102d905be04886c504ea0c241ee84bd03a636f404f88a882db028c03f892501e6)) (q (ReplayFast.packedGroup 6 0x1ca0ebc2df00e506ee1c8807283070e140394109872e01ca07ac38b00e503ae13283a4814b0f8421f4019814a0064791887a8033006405280f5119203ac4a381830de20f4450e85d10c821eb40844183929203d44648007112e0bc4368801911d2205c37e83090c020d0c49d4019814a00644a3818310f60e0c2d841838032251c075c0f5119202941be8b148033006443d80f51192001c44b8183037620f407588e9102e20ba075c01910f603d44648007112e06ec41e8183014a23a440b807302f203ac4bb80cb019a033c40c40eb803221ec07a88c9037620f44748817127609e42bf864112910066052825903ae077c075801883bf02941808d4283af02c4037893b037620f40c188e9102e260c0ef81d70eb217aa075c0a5060203aa0c1c0a5030621ec11a8073162603a4198423598aa02920c1c0f5119202940dd883d11d2205c2bf894907a2060c30d827913b6067a0c1c0f51192001c44b82f10632180407a88c90afe252449d80cb1202001c44b82f1062e074c27b80a507a21bc42fc83d30c82067c58d8053145208d450181828aff03d44648007112e0bc40dd883d102e1b444bb80cb019a033c28c8b270a2a147c26a857f1331029650e85c5014a001c44b40a58b8a029443d85ef0be917e602883d28beb240427a84b3125117be052887b0cd60294074887a8bb703a433584bd94fa22aa052c8b10b8a176c065868501e202943208a21129102962e285db019606ec41e81b507a617bc4a386850cca0c4c45880a507460b6420a88a7129228140a584bc8bdf06d429885fb051d176e45882f90631173629885828b8b23240dd883d0b8a065c45885cd015e225a2e6c0f51bca21ea2d8c0870b6117262cf8b628b8b232407a887b1162205c0748de514fa225c26a853104d2251a2d9c87b01ea23220ddc0e3120213dc27a81bb125116c64f089b1003115763328a2910a61032283c0051632160a26fc0fd0231096662a807284af112c4ec42138b3e084c12b81d0834314fc294853b0a621bac1be81a100260c342ae801683430684332808510a609620d0c4dd004a032c07480e701ae1f944bb87dc810b02140d08a7084b3159c0458085097e28f407e850711e60dac4d08259001a108a125c24b00e510f625f8c7d133a13b4210433b86762e3a106c73904f500de27b85b103c2163465980370e0216a437d8e430f4900de27b85b1196607840ec82f1152613cc3068619119e1dcc184803704c61db405c820d087a1b5426f8ac88b630bc454981b284f3332c28e87a11d6635dc380851903b2078413c4283850601ca2d3c42109ad1696012888286bb032c4bb41bf837e01ca135c26b0c2e24cc1ae411d823a02f408f41bf8a6606fa095c1b5025601ca2d0c9410a21164e78180728973249449e8a391071121e6dc8834878f26c44ef80e918f2221a164c58d0ca6320c4aa8361087a0f1c3d5876d0f3a180c33e867f09520b221c9c20909710b8631f83930e860b842438bc087330e6403945919e5a01ca15fc14f12461ec415f87608b1f0b0c1ff426d8aaa160a0cec26d033915de27b856583ba06ca2aec25b1c01154e3118633091d0ede3688cf7076e19ea064c14901910ee652f88f50c2618141db83b9103a2f7c59384fb0a41153e5f680728a9314c429a876f0c0218ac24785a9085205322a3c63100e5150651f86be8a6f268c03945358a621c5a293c65b12d5138e034886288e7124c51b84ab08e5131e2f08e14897b0efc36882f106b112ce0da84bf1155115e293845689371b047018916892f1b342e985cf088212e20f7c1ef00e5125600b800d002a108a0fbc1f700e5122634f8a9b00fb12cc24d807d014e088e513822288af115c29a853688af307429c88328877185433f4379976219f219cc5910bdd0426320810908761cb217ec07306f221920cfc1b50c8210520b4c04f10da13dc3f3886710d205a40cf887f10e60a4e04083ca833f0ed43688a5f15f626d459383f917d6187427d87c682d3067c0b48876833f21cc30d86fd0e021a8c28a85a9085231f20b4c86910ce1f9c14988650efe21fc439886d02d20e9c1d981c1033e21ea0e0cec70c2a0b0c42883ff1622399a0cfc12f0de2173c338819f09c629ac22b4169825e168c3f383f707f20b0c008887b128a082419c833302d20bf470781c088f30be41df8a5c88e704342c0446f91f601ca235cb4700e5115e25f86f10fda2c7418787dc88ab0b84039444d8c4636da126c53b0499111e1bc80728877157c51442ab9b1e01ca0c1c8bf0e5a1cac0c180df06e909ee13d8a7907b23c5a153c411082e2cf40c282a701150976581825d0556110a21cc39300e510b656289b101d20c0c71b832c8387070c41f86d715a620e21afc007104d070e41c83f303860d4e6008393104a3b5c03941c3838620e213dc411125e105a0e1c1c310821ce413d88251dae01cc16c8aeb0b4e105a0e1c1c3000e209c38d867906a61ea42a2835e881712fc55f435f8bf606d42c18411000a14d459e84b48387001c41383bf01761b7417c827b104a2dec51085d70f52152c32b87c91dae151c328877706be070c3ca440786f20e4c459440592d61b9c374848f12e90fb627a84f70b1a00fc21683ff07f20b041f644018c36258a1f6c081005a0fb41e5888f1d820ea44398f2311510fb620083df1136) (ReplayFast.packedGroup 6 0x20e0e980a5104a20b43ef80830d760bbc048883f06320d0c19e801d104e20e418483511082257c41e40918106004c41580a5104a20b43ef8481104e0874183830b10521f5c06488410c6a0242240c0a5104a020c35e8013105620b43ef896110520c3c3eb8481099e1efc29884ec899f0b6c15587031da512063ef882d12c220a437b8281091a13b2041c083104e08d441580a5104a20b43ef8343107e19c441c84810f31132e39d879886870294412882b12ee00740e9882d0fbe1dfc19e800f108220e41d383b103b20d4441e834309961122041c1d3043a020c41e859b03e608e2041c1d310560294412833d107207840e98235105a1f7c1a88481105203240418840846b15ec11a44cb8f1a32fc1088262890320fc3248895135a118c2c583a984be180469b4351905a18345698cb305d21c0436a84710a4213dc025433d802604bc2ca847d0ce21a1c54285bf0c0220fc41987d514be1bf44b188410d9e20a42e8854084ab1d0433a828108c5004e41580a5104a004c41482550edd0c9627a883084ab20b43ef84dd12c20ea2009c82b014a0c9400988410ba220f410b882d0fbe1c1418682c304aa12fc463846d107d095641580a5104a25341d385d1087e209c760883908821f62009c83d042e16740098825105a1f7c38d80c910521c1418682c3129a33e44da83a7107e209c1a886eb0af62a3c58e825504b60cf2192c59d105602944128325104e26f4265882b014a209419283a9804a209a192c6c71bd62102176c2df0dee1264246825e846b08d441342798a6228da052cf23105610b40528279107a166c41483870dee0bb4413857b05fe10fc10e832512de0614493848d1226110a176c6f70b3608d41d482f906660824366848d138109e641e87df01521a3c13c882704d220a2052c42d105620b43ef80a505da077c13c8829052208c441342ed814a20ac41687df04ef0b0c23640a5814a20e4415842d107e02a41c18611058620a46c088270af60bfc10e867f0c9a03a442b8a99115e1762052c82b085a07ec052883f01522c1c22582c310520bb46c08826814b07ec2ca89fb085a20ac41687df0dee029413c82771052177c148821d104d02960fd8595025e16ec4fd84810cf210b41c3857f060202941988827099e08d45c040a5885a0e0c41f82590602029467c8840859f0f44378864112361cb416785ea838f0f4432081c6859f157c16745dd81ca36a21b3c6d10c9a177438f83a702290d0e35582a506ce200c39786ef1066157c1a182e389560b8a11ac5d10b9e210405d8834810708746b78083046a08da0c9c0bb106a173c36e81c3025e064a0ffc1df1c2607fc734479992c220a23cac6c5123d1e1e6228824833f0b9c0cf478186ee10b231fc8d5147e0dba30fc3a91075164e16f83990e261adc30f41ef83de164a06ec30501ba18fa317c4ab0c5d1dde29184928b8f15ec4b745698c9a0e4a235c3f305e23adc58f895a88bb134c276843708ba12ac24885690b1111263d78d5b04dd10ae582869a853b179c18788ef027a336a017c54708d616dc6a5802f13a508fe21085ba8447088c11f40b78b1a0fdc1fc8449012632f2059c0b3053a171a010c58d007e332c4fb831f062e106401082f5016e10ac3b9476f9062167e27a883484a3167c12885fe8edb17846b34765884a108448c46c18d8226c40ff87d28e070e9423145498faa342212bc6e70e0501ce12b807285c30b8403944c78a9201ca132c4c700e508ae115807284bb099412e409b813601ca3aece5500e5034e13280d280ff099403f4407880e01ca079c0f300e51d6e3da80728eab21ac03942e385c601ca3a3c76f00e5080e10180728e8325c4039473b938e01ca39bce5300e51a3e347807285030a04039417982f201ca0ffc1ff00e51cc659d8072847708ec039409d813a01ca0acc15900e511f623e80728e471fbc039470b95ea01ca0f6c1ed00e51c163f480728e0734e40394499893201ca37dc81300e5010602080728dbf35c403941c784ca071a36dce6b00e517262e480728d83286403940c1818201ca34acd6500e51a4e5fe80728d0f27a4039467d8e6e01ca33dce4900e519de3d980728ceb36cc039425f84be01ca338c8e300e519be6fa80728ccf338403946519a9a01ca324c74100e516fe2df80728c8f1e7c0394645947601ca100c20100e518fe55a80728c7b354403943ef87de01ca31dc6df00e518de5b380728c6b2ddc039463184ca2912315caed00e518a657580728c4b26e4039461f8db601ca30dca4700e5183e4c680728c0b24840394603923a01ca2fccb8b00e50b3e16780728beb2f0403945ef921a01ca2f5cb3300e50a2e14580728b8b286c03945b1942601ca02dc05b00e5016602c807285a30b44039406b84ca01aa129c25300e5094612880728aff0994323427784ee01ca1d2c62b00e50e8e314807287430994324439d84ca191202fc05f00e5093e1278072872f0e7403942d985b201ca033c26500cd0a1e143807285130a24039406380c601ca030c06100e5017602e8072872318f4039438b8c7e01ca142c28500e50a361468072870f09941d0438584ca0e8a1bfc62500e50d0e31b807285bf18d403942dd8c7601ca13ec27d00e50b6e1c3807284f30dfc03941f583ea01ca0f3c1e700e508d616d807283e70b7403941df83e6))) (q (q (ReplayFast.packedGroup 6 0x1be427b809f817206ca02cc0031072004c2c68c8f0b5100860018839104a00a46598035002616344168059004216a438084710a4100864128035005201640018839105632cc009882d0c1a186441e85210efa2c9c37f879d1082008436780b70d560e9c02ec90b0edd016600d80031072004c2c686d50dfe145427e86a9062a027a014c825006a20ac00188390026163441687df107e017402c80291052032442086e500c218041c583a50b52326c419402985b6133c3758911005101664128059104e20fc0018013015a0b6c32484cf039e1efa056c82b104a017441e8059104e000c41c80130b1a1f7c4148a65057e07643c681b91b72009202ec059104e20fc4158013105a1f7c16f873b022220a406488411a4625d478c80610d8a123414c827e80b320fc415882d0fbe0164265883c80b320fc3ef882b105a2584414867905b6133c375802914ce244201ac0031072004c2c680cb130220a400d883f0e760b6c32484cf0dd600a40e7882713f2074c33d8463075100a60018839002616344208587098d006e41580031072004c41687df12ee0c6418f88270d4a0bdc5698cbf0f3602dc1d383250051000e00d8003019600d430082dd107e016432e882480b3006c01a82dd107e18044b18259105100d600d805910521e1c01a882706ba000a02cc003019603a44c08824806b000c01a8a7500b2210400180cb105620b43ef80c910520c7c06881d3154220f202cc8410006032c00d882b0b46004c41687df0d5a165c2cc80e9104a032402e882904be20fc36880d1107a19f45e2808119ba13e44d98487078500d600180cb003600d435c85970b3203a44128981105201643eb84ed00bb14546bb848c80b302f451940358196080c0748825130220a45ba84c30e16186c26184cd0ced000e02e8003104e006c056882901a20c1c2f783cd1ade014c3eb80590069034e41f82db01a5034600d882b002620b43ef88410e8220fc6438a5f0da20edc59388f50c260ee45ef851702ea02c60a78782815b000c41380ad104a006c009882b105a1f7c4c08a650192007442080b1003630dc0fb86df0b7a2bfc41f40b183ee10c421a8a61016213043ea8833042a1722058c43514c2020441886c50b4620b43ef8cc9178a1bbc11786bf0fae162c05880d080bb000c41380ad104a006c0fb882b0b46004c41687df107a151c2f0876d0cfa20c404082650b722f1421a858b0d72166421380b100ba20a44c08a650192007442080d18ea606f456a81071069017607d829c800702b4412801b03ee20ac2d18013105a1f7c001883d0a8e178433e826515b225dc2dc8435003a1ae42cc842712c202c44148753053a082c3e04003815a2094178801b1056168c41687df12c220a402e82db06322b6441f801d01ba145437f87010c2609bc3ba878903ca000c06840dd9062027626a84bf0b3d01763ef882b015a209441689611052006c06989d5001e21041d386f10c6e0174300839107461c0441985150982136421a863e80bb006c378863703ee01743eb8105086a29bc26b405d861e0db41b7824b027a04dc0458603013a017414640d383ee20fc16e8675141a194424640ad803620ac41687df040225f44148827052220fc05485c50cde0b7406e87d70d76080a00dc82b00362094056882701a607ec1968331065220a41c386bb03c6073441e40d3803629d2056c01b104a03a400d897d104902460488840814b1acc35a86cf0dde1bb437e86ff178a20cc30085150b7a136410281f0812b145436c876e812320c404083cb0b3d006e533801b107a020c41f80910a2a14bc2918a550d1220ca048c5e11cf226743eb8599001607ac41388a506ba2772041c53104e9006e4158313002620b43ef82c3129a0ffc236818d02d620fc225801b0106185c3038a670a6214d403085ad108226d4329802b104e1a0441a8307012a12fc3658c7d0f9e13e466d4083802620ac16183ff031a25340b5882d0fbe11b441f801b089619fc329884100c22c4441840618c9625aa00dc82d0fbe180431386390cfe1a0c41986530caa193c24f84f910822ec432580ac802720ac41687df014a209400980610036074c0ed81d503ba20e44cd8595025e180454287d701621d6404182c3129a0ffc341867f02d6025415087608107029441280610026006c0ea882d0fbe076c0ee8839025e165454287d701621d8c0e9899b107a3044452883f01d620dc31888288037209411a882d0fbe299418b831f10520bbc35382f505ee032c041883f0dd6024441c8b6b107a0444069871108c6006c44a40d39072180431986230b5e20cc21480d2812320945328829010620fc375831705ee0bd4177831f046a20b43ef83eb00371f5400d877281070c7c06583170d4a0bbc5328829046a332c52a86fd107214543008615025e170c41e86bf008e1b24261833680c3024441c80a5104a020c5328829046a018441f82ed0c92133c12a831b01960c2c29884630502161a185c25f1e1e136212ac2ef0d4e22542d5848d0c02097a030c09110720294412808314ca20a40098317063e39fc52a80cb107a145424c84d50d4a1bf43008a550a2a20b43ef84c10faa20cc00d843300c22a042458449095502460528825010629944148235002604bc12a883f062e0c7c17786a514aa032c37e85150b86180435f82030fa9) (ReplayFast.packedGroup 6 0x5f2009c1af000701044128029107a004c00183f300350106014883d002620e400181c31052001c41380411d820b64223817900ba17e40da8a790ad6092c37889ff06d618dc358830f138a1f5c399805103ea0acc11b405d874e214c204805d11ad01060018007104e00a441e8013038620a441c837d0dd608341168841017620d425f81a115f21c5c21e81dd0c021c14014883d002620e400183f3105a1f7c05d8c85059100a6001835f0052210405d8835097e0104216882505e201cc3688c928083010441480291082004c41c800306fa111c503883e8083004c41c800307e6010441f835300e7000c41f874300e61c4c38a8623091901ce001883f0e861b9c727848d1c0901063ef882d002620e401488410082209450381df0fbe20b400988390052210402088250dba000c37e8a070c02115460a862b050a209c121847880830bcc1844029906213dc0018029104e01041d383d107b2229c414891b05f20cd402ec0f1154901060cf80028053000c01486c507ae04546128c3c80530b9c0014013906213dc009883f00060fcc0148c01104a017441482f30632032c41882790b3d00a602e8829002620fc02084630052112c2d18003105a1f7c11682610e2e1ce4300863918222104419854b0cae13e4039865306720de2039c041002620fc22584630e2e18e441984c10006098439c88410b46304402e882903261fec413405d802620fc225800306fa299c11640419062004c41f844b0c4e000c27b80358bf625aa014c013107e112c0018591091a165c312884100e61d0c41e85fb08720b741f987df03ee0b6406986df08fa0a344148653106221342a58657094a02343db86808027000c5338029006a004c41e865f08aa151c0fb81590141004e0018007190e00d40148a67000620b441381f705b2004c41486d705f21bfc37e84750a42180427f8aa30509004e01a80290026299c001805d0c0202440fb82d9050a092c48d85eb008221041d388f48123017430080130cf200d40148a670dee000c320884111ea0e9c0fb82d9050a092c07f405d802600d4533800307e61f7c02e864101210176009803500060fcc3ef805d01232104368823c80bb299c02e8002806b02444b1882914ce000c37e8a5f0d9e21043208034812300a45338003105a1f7c30e86150c1620f432f8091104a02544148573000502565328a05106e35d40ed81d50a4204a43b140918052004c53380910da202cc55b402980060fcc01483770dae025437f40298026299c014809080bb1bc401ac3d100b900a65938515005231f43b74029964e14544128003106200a422388291302032c04e40299062297c3008b270da2209453386f7000620b41c2880b0c2a179c27c84fb178a1c7427a85970c9a20d42ff84bf06c6324c35f86cb08d5004e5338003105a029442086d100522c9c52f8601002620940548447015a202a009c0a5108200a452f8601164e1b4411a8a6700060fcc41680f506ee202c30a84fb107a004c38e87a90cbe011c36483a70c9a209c3a58d7d16b200cc629822113e100a605288410da204bc11a8029006a02cc58e86bf106a130c28580bb179a209a059c303060a19643eb8205018500d605288410da2299c001882d104a02a401a8b2714be202c30080ad8c2a13ec41e871d008e19344df4035805202b435e84c1098600d43988a7a815b029442086d1025e08d414d86bf060e0c3c41387d70176080c21a88350c02264463e4029814a04bc11a8a670d6e1ad455c882501521bcc37a85e7005220cc2978c7d088216543cb40a594ce000c11a80a5015a02a441288290dae1bfc37e85150c020f1a054c0a9105102b632081c70de21eb416740a994ca258c0e98968814b029405486cf0de21bbc37686fd10522f1411440a994ce000c32082350f5a246c05483d70ffe1e54396808b0aae20cc29784ac815302945338003046a1bdc41382f101520b3c41489630c0211f2054c31703a60c4c0018641025e0e141e88595133605bc40185bb086215fa052ca67000619041f98825182a0ddc0528963152e18041a3883c81430b64146867d0bc2213429b85b901421cf42154059888e307c127830d0bce250c0eb8284806b1ae426084c303de1f5c1018391074620ca014c235025e011c0b68745106500861818b908037070c3c0401380062bec390883f0d9e0e3c11640039056000c41c80211082006c503883f14ce004c749883d0cb600d4014872114b61b3c36e875110520e0c4c388248053004c010884114ce00a40c6882b000620e400d8a07107e3a4c41e865b0a6215142c1403594ce20ac00188390042210400d8a07107e004c1d788290dd600d44128d131a2220f43008526806b20ac00188390042210400d8a07107e0ebc41483b5104e0e9c0cd402990560ffc415800310720084420801b140e20fc533853100261f7c16183f9107a0ebc32d882907da27bc2b288248043004c3b78a670525006e010801b015207fa010c01b000620e400980210a2a03a401481d302ca322c4fb4029803603a4415882d0fbe183c61888290522209a010c01b01d2006c37f86d70eb620a200dc0031072004c2c6882b105a209401a8029003632cc01084491942356c3c6877d0ed21e743e68059164e295438083170c1a076405b8037016501663ef882d000620e4224851500b2)) (q (ReplayFast.packedGroup 6 0x1960a380648283051c0a04143828e050a09fc147027d000e0ad800282c30584001415d82ba000a084c10900050cc61cb8002864b14e4001405b80b6000a0aac1550005017e02f800281db03b400141ad835a000a0d3c1a7000506a60d48002864314fc001431b8712000a18ac37b00050c2e1cd800285f70e5400142ef871a000a031c06300050bb629e8002826b04d400141318262000a099c13300050b8638d858685bf1c6c2b542d38e361c1a168c71b07e10b3e38d8566848b1c6c12240d98e36036215fc71b0ce500a63948028857b1cb401442b78e5600a2153c72f00510a962af802885431904014429d8baa00a214cc56300510a5e336802885270f8c014428187ca00a213fc3db005109ee1ec802884f30f9c014427187d200a2137c561005109ae1e8802884cf0f5c01442658e4a00a2130c66900510956330802884870a94014423d8e4e00a211dc3e1005108d639e8028845f1cd4014422b8e7200a2114c5d1005108863778028842b1bb4014420d8d8600a2102c6c500510806378802883ff181c13541f185e211820f7c3c5052d026e16c809a83cb2b0c77141e3898619da082c44b0209012e20c804a83af1b4438f41cf898631ea0e6c6f512f5071e22f82e083870c34398400b8bc2002a091c5a3024507062a38264837f0bfc21f41bb8376232a0dec88f09ea22220ddc061003106e62ab8028835f23844078277127506ae29d87468343192c014419f819e0334406416788be1d1201dc03b007a2b8c3f540b1993a321c6508c5f0161007600e81d5076203340b341838306000a0c9c3810005063e1d3800e82ff07cc2cd822a82fb0ccc51a8eaf05f505ee355802882eb1b5c1798bdc82df1b44354416d8ab600a20b2c16310ee2c4c003889302d2059400141699626203c470882e82cb0dec4b188ac827704ec1f98159939a176a09dc87707e62734003889302b2058c38d893d0bf604ec153897701961a120b1c007112621dc0ac83f311fa13dc4e680d1127625dc52f80cb0c2a1a145c485f881a30b9c32f80d082b300a413d8641029f13dc47e413d86821a5a08bc17f022d04e60b18002826f35b44d341298a5209d2091cbbb1ab2251a08ac99f0d91044e2968002817702ec001410d80c2240a083c52b000504164b586390c4e272202cc86d0ffa233c0038889020e041445182f1062e0c240e9805911f9041e6658ad9164e297c4bb88fd03a614543008615019628bc4d785b880b30bc43688b2714be25dc64985150c02032c2618e7900b2221a082c2f101ff09c44c040f18a5e2a2a077c5d30df5037629189dc818713d4492406180c2196c292891702ad020e43683ed10ed018607780dd00c200a406185530cb625ac37585310e32020c09c894115860b4407485ac81df018401480c30aa6196c29885110809037632d80610052030c2a98405095603742cd86a081d713bc50480e38b9e110206ec65b01ba14c448b40dd80c200a4061865b0102037424788e70c662bc44b586b508ba28dc4d9810d0a21037632d845f0c461012069c94114e1030e06186230dce00d2068c1b5082d030e4e480c30956196c03082e70d421a742cd85c113e5030e31989c880c31b940308633018603442ad855717c213d472840d18dca196c19040c38dca188c03040bf8ae2259205ec2d3081902ee0a38456816f2b6444c40b390c605a443e40ad81de000a054c2d713e5029605f8028814306ac001409d80a6047469a409585b210e420b40918a2a147426d808d81c6000a039c0030faa2a5202bc1bb00050106225854e805324d402b893f008201cc046818f10fe252c6f6802905e212fc535831712ee324c0e980cb0dae28dc08c8b39116a224407e8ea880e7015c49f80190bc2063c43f8041129637b401482f111e2207c18b897703a6007406580730006033440c876d0c0222447554073831e21fc014897701960bc418b81d31bda006402b893f0a661db4736405780ae063c43f8041129637b40bd80030356237417480190cbe025446640578082252c0398019031e21fc6f6802905e2023448283190196024446680570a2a0a3a048c029031e21fc478881f12c2003c42888b5074e0ecc00181c1037d0236020894b1bda00a4478881f035606d40018851119901ce0c7887f0082252c6f6802900e606ac0d1800312f205ec49f808d02260d94048408d9bda063c43f8041129601cc01481ab000605ec49f8365034625e47654073831e21fc020894b1bda00a41788073119a0c5c4bb81d30196025449f876d112214440464095831e21fc0148977019623c440f817b1d82258400188b50a6618ea048c5e10c5e1db4448808d93ba34c2039c2e7082a0e9c0c7887f005225dc0658b83023101066f6807300822fec4ba849d120901060398ded12ea24fc014818f10fe0bc4478881f011a233476082c70082000a046c22d130e10e2039c029031e21fc17880730c4e18e415b8d3080e701cc4c58ded0052063c43f82f10a9a39e43e881eb183e0adc5e240738896262c6f68711139e00a40c7887f05e223c440f85970a9a39e43e881eb0632258406588b5168a265c614404d857a0b1413383bb0ed6048c02640578e02281430a8179116900a60148057113501762788024808325d432284c1047500b629980028053226c287802c8037250408f811900a6) (ReplayFast.packedGroup 6 0xa04155409384020a4c04940d5927a0e6416880e501aa07b43e942d1927a0e6436042b5845e164a155c18302620dba145c05b01150526114824304f60e0c0a44273815a0cb2123c80d12661b841ac41f581c6190a0f7cd7b1165079649e88e10522224a076c05f01da1af40fa81f3051a0a0c529837f06d20034083816083a3066c43281bf1a52218a0dfc7e710d20a420cdc30f061a1f720ccc243056d0616097822913f615fc14e821506e20e1c2204149848608d415b40a380be03b409c409384960db200ac903127a002446588ed1036005444c82f112ee261c18b80cb03a63ce4459840709ea24ac25f8665010a022c34a8dfd09ad0056004800711950026004801510fa206c47689d50057226450b8024802b002400a802b06ea21b2015c01507e616cc0158321012621947a383310292028c38b82e10309052600a809310ca00ac1f985b31e8e0cc419083a50716303c247871509820b841af409380560c841f986eb0636064c170808d0142009e013824e80570fcc2d980150056024c170853101521bac16d819b0356376424740a987e616cc3f38865075e195c5f183f90f7a1e34034874d10c5024e1f9809310ca0ebc5f283f9180a15140c685cc80570b0c4da84e2802b00ac0a7802b07e600542d981490151064e190815786361c520a4c3f30222024c060c4f70ffa15da054c02b015200ac1f980150b660444190808d15861c440ab85528153065c22c804881471c4c38c89e30dce14ec247401587e619e45b582e1012602a4190833101821c54302871913c61b9c4e5838b0029024e16d819280570fcc03085310b6600ac5b580a3012602a43758148812714c404981858d6a0d7a051c54d0a62272c073850909b6319405181e51bfa066c14580a9066100ae2a68531101e23844ea80c9112622b41aa830700560b6c0a4819b0356272c07381e480572384407894d074e0094015843e82930b6c12f86db0c6e18042608c77029a0e9c0658429029225dc18c88930d4a2f1c0cc414986321a9c2d440a982920122049c08d066231dc36d40098012024c190830b015a2b0c26d87171bfa02a4050813881530c2c19083f301521ad426087150aa60b82054c0ad09a9024e0548009030a0e64049419b8dce0e9429a41938dd606ac15589e3074a123a0c2cc0507ee0184161801881530ebc1da800906260e7c1d783a70336228c27a8e98812727844d880e919da272a004c93d1206024c00440279bfa04e2004c3f7075e009c459825909ee3a4c00489468127240c49e8093076a0ebc01383f507da22644238e34812724f440d83f9012603a46f2889903de1d243b0876b0f1a1e4c05488b301770c046f440a996c211e43e4874d041617b471e824680ff0c040c98326804f0e9c1da81bf11310026030800904e624f2004c06101d2168c00480e91c421af417f83010606135c6f987f5004e38ba004c0091d0900160da865f01c60b9c0038415000a010c2f084af137e33d413d8853056a0b440c2811909a2274c2db4005873606d432f82e7082a00140c48185097e28f2002c061127a001c44c81b50cbe0b9c20a80d101c600142b884af011609ec42982b505620ab44598699071a0be436e859b0b1a020435484e71a4212dc07e84e50fea1ab46a481d1017607a40ad81e6800b02a416b81b50cbe038c002869d02da0ad404582d100fe11ba1cdc06105770ecc481412381c61a642bc869a81c701842428523074630742f88679024624f431e80170c0200b4071865f0736082617380d102fb27cc0ad8853095e01fa071c061120623b440d88cb01c608240be88990772171a0bec3b502fa0fdc1fc83fb05761d243b543b98b1a1112071c0611206038c2c685a9085213d4688892b15ca21f2071c59b0906038c36643a3802e180428a8b4a8743056c0358853095e1cfa022c49502da08342724017890a005c31083a10a46125402243a18a463942022c3a900890e1e0b6820d0051005e2918485070e0dfc24a800d002e005472883a90bc90e1e0308485074217c42f9817b0746240c1c38081076f0ea41d9c4f512550ea60b6820d13410e8e3008992868308141a0439b890a0e4431083978a4603a40068017002a10942d340d9856a0364111805304f50e560748a7d1be231fa1c8c1b5072109ee13f827b01150e4607484bc871303a41c4438d80a2283c11b438994fa36821c3c59b045200a415b85710312241a1bbc17b070602941148376870b088410a8d94870708a43598221042a0dde24a8370839716740e541dd89e62f820e3c74303ba278c03081c70c66188c1bb41c78e86071c0ee825700c2259c38c86e70a760dda12bcbb90a7614a4607844d0e25077603081c7071e387a0e3c74300c2077439b85f504ae071c294837683bb1d0c1c181dd0676001c77643838e860e040a7806087030184225849b0c5a011c49c85d302790dee17383798352105a1bbc4f71ca10dd627b806086e713d42d2436b8486120a1b1c20d02da26a21afc08d005a13521a9c2510b9617221a8c08d146d0d1e300861503ee16e21a1c10713b905060a08374868308ec15b424f811a00b426d41c38306093c0e1813506e50cf636d87d4859f31dc167418789d6061c1674337852e00a2084c0ad021238c219ac261056d051e0a385ac8667051c2a1415b828e0e12035c14700d5)))) (q (q (q (ReplayFast.packedGroup 6 0x1fe472d83a70f7606744598d25060e055400d80fb040d037e046802d0036319408140a5803a014400c80df014a137407b83df01cb1fac0a740a582f607cc1ea84410276055c121859b01ca0dac23d837f070608740528bd08277163401f81ae80a30ba45698d831e6500a60748a7d1b42135408f813b128215f42ba8215052e0a9c01488f7056235244e1823703ea09f2022c32f003a011476080b2808b034c00e8051103623b443e814b058e00640bd82bb0752011404082428297034c476881b065e028400781ef0177060c013405181a600740b2805102f60064174818f08321f9c428405181a6059405d88690fce214400c826910ca21b402880810752100a05dc01d02ca063c00c814b02da0ea408b8491010202ec24a414b82960cbc01d81af829e13d4467414b91b2201c0a5418f85d23ccc1ae8aa682fb063c4e441698802228a0b1c441003e058a072c2430491024e0c180e50126022a081c20502d1034e0af88bb09ea00744418103118208340b68b2b02fa36fc069417d9d82219a081c17d119606844ba810312d6050c6b0818f837222e4298854d051d05f60be81df01a703a47098de51a7629f41948da109aa1adc69f811f027605b4069857d066d05f600e87f3116e219c0a7816482d308640f64165803a037c127801908520ba20b1c21d06d5055e12186fa829f05043d081d903c21464659880d033e39720a5c97702822b640668cbf0a3232cc3bd41498a32067a0a2c061142d050e10082db0ea1050628f86190e0101461008229014a12640288bb70a5e168209dc52f072d011608b816d041a0e1c35a822109d218f4022810105c5045e10a8255070d040e4ba81a106621d4206fc24f011a00b4050817b0a22160c0138dfd086e0a940dc8183028a000a064c20103d1030e0728093051604e205dc221014900760a7801c80ef3b5460282c100ed014610082930669007647e8191003a24f444980bb00a2030c08b80c90206197c173817d02c5032644980bb10ee007449e80c3022e0bc40288163088e22b41df8a0512ee052c5b840c391fa064444980df0186231447e81030192029a081c0bb10ee014400e81691279032604084f50191037e05d88770186231416c8977118a0a8406589cd01bd030e00e893d00a2238440780c310a21d7a061c80f003a24f4081867904d222b410088fd0276050410680c282830af40b680c28277238440780bb031e21da081c01d127a0144470880f10a224ea07bc10306c5014607b814f00a2224c05d801d127a045c0b18315115a02345d98684822f02ec43b88e1101e275446240c987522492053c2e70b360a840a14051829e0234050802d049e029c49d875f0a22160c6fe843702da000c0288116814f029c06488c5003a24f433c81ae8193023405381a9019224ec11a82e701bf105458b827a819302ec00e893d0cf20592053c14f017621dc470880f01be04ec45680c9014d03de1188024814f037c046802d18ca04ec45680a1014e03dc0a08205162e223207bc0a104ca16040a0827104f203dc0454141803a203c0f2413b814200b40468ac318ca04ea053c0df014200b4046824f0b0616246328ac30a8a11dc09d88ad014e05044498be50372365410282b7052e006a053c0df014200b40468c65158604ec45685830a8a16240a0889317ca062405081b904f2022c02d80a71682000a0a0c01d127a02ec43b80df014200b40468c65158604ec45686d711c2203c30f413b8386060c0ae81390266052206fc8c50026015c013c02d011a009a00ec14f0dee04ec462800901be224c10280bb10ee007445682f30502018449d82c3034225d4470880f07fe253453283a707560eb40ed81d5056e1934340867f11fa12842538dd50c0e07fc370878281bf0074456813b118a02ec155401d8dee04ec4628009034201844ba8157003a224c102830704760d04446843f057a055403d80df037203ec0a0401d82ae04ec46280bb0502018449d82c310ee238440783ff001e25dc00e8ad882af04ec46286f700120c940d0897502ad0a060a78280855721dc470880f12c10a0614086f7027623140048975034214c42a6875112d60b6c1d2838b1b2a13040dc8513051f160c0d1813e85031bdc14084f309710a0619886f70276231400481a101420c9438c83a5071636540dc8582827704ec0a785fa826306a40ae81310ab907a618681c28277053c0f4806102761c3c05d8877000e06d4449897701960a3a12cc26b056d08f629281b504d907a60f486e7029e00d20f4c1e91b2a14ec38886b509a611dc47e84f70e9d07a63748d0682b30b5c67d40bb829e02ec0ac4181847a1612031c2ed00c604e20a4c05f0fa5050e121869f153612bc0a440d5836e31c205fc2e504f502ee4e08515017614c449e8b27017614c449e80d511c2203c13b80bb0a5e0e142918d950a6203540fa893b0ebe095405f86b11c3502fe01482a5017d02ee05d814282ab081411d834a817703a40aa8ae9017622b20a1c0e902aa24f40048dfb115a050c2f48892828714a429d8d9501d237ec4ba8a7d05fe30c45ff82050d7e07a438685f701f6274415b8181028505560aa80ad09760ca20f4c1f903d21f4a118c4f511f907b613c834882ab02b418183050fa607e419685dd02aa319206ac1df01aa1bdc4078259115a08c40f240e58402) (ReplayFast.packedGroup 6 0x162408d812d89ea0f5208dcc7d08ee124a07ac00100120dca060c86d015a000400483dd117502b6760801c806f0abc15f400f81ea00dc000800903760e440074037803203d40078037018202d405680e914fa13cc05c892a816b0e3c730808713621d92056c0e914fa13cc49586d909ae368423f811b066603f42808e210102348201bc0f5001e00dc05a82ef015a0cb40d484f31256137c3c840b585de1d0c1bd40378002002400780371195003e05a800f10f600740008061140e21f2018c65f00c20822007c01d0002281c05a8001001206ec0078019000e034417380611132056c4f983a70062214a05ac0b51c3d003e07a800e8227297c000400f801e0004004886710f621f43a182fb04ad003e00780f58002281c00e40c180020024590400f8032003c003846b130e0072007c0010012232c007806081271da43c2408f820e14340ae4083841a088413782bc805308d40494001810600a4000805181ea0142031c0d701ce1f72014c063018200740148001010614747998019046a05e4574813a80c7020c0008029011e08d40d480570bf2023413d80630962016c39f40ed84f61042064c23302e503060608e1d0051030e11481c9053a110a060c083000202fe11580950c5206c413d409780ae0b641bc408f80ae0b6404740838002020c04b802909e603a453e894f017337c46d08085023e28a41e78a78812f00a404b8e1e816b030400e40af8402096204bc097003a00a46658e1c812f020c00081c7003a2dac00c408f881e105c0d6827a810700040038083011e020405780e914fa025c0e78da11a7d02be00082ef015a12ec13940978052083436c89a104de0e5423f83328107023c000838f0456020c049c093081e0c8c208408f8052007404b80191c3e13dc760808e812f344c70f409384fe056413d4083800208ac4ba8967150e0e3c7308485010e26c4233839c80db001c0d8809c801b06a411582fb082202fc1bc400180522c840068001005201b40cb858e80db006400e8029000200340cb806d010613dc4818f2302d1020e27b8cef015e023a03fca51044501b60008029003a020c03f806c81072dac70f407f803208bc4ba8029003a00340008197018201fc6e480c280ff00a40068001032e020a01bc30b1c2d0036006803700fd003603f86f7001a0c2c0568b23065a26c40fc89f4801b00a4000801d001a00645b58ba310d9003603f8321011a25d411787110c66188c025843713ba003203fc0291c3a0074014800100da02b403f84f702d1023e444816309ba0092036c0c10069011627985a4806b01a40594001805200740008975028a00d400c82b5045e0114349813b0bd20592022c019045e25d40224035805200d40b2404b9512236c77084d8806b05140148001003a00d40cb804b07320b6c057813a8097051401480350002007437b804b1c3e01460ef8770809717a40cb83fd065e0bc401d8e5b18be0b1c3b5845108a61b8c5ee4035809600742c6800106620cbc4ba8321011a1c5c30080350b521abc645404b80020cbc1148035866225d41908717074a06ac084808d006a31dc4fe4035811a012c01a800d11a1012e09a803502c2017c51f40378052003e1908351155d00060148e1d028a00a400e8051003213dc02586190c120004007803709c6077c0748c31111100de0cb83ff180a0a5428e8ae918be32843fb8097011e15bc0a9815109e602d409687c50aa1003e0cb83ff180a0a5465088cf0efa053c3ce806d059500060258601021203b400786f9119e11243ba80010ffa02e2000c31703660c7c17b8000801f012c300810901da07cc5028a55062e074c00788a303060324146830f0125003e0258601021203b44678a5515260c5c0ec81e11aee11243b9800f0f1a098c1d880370421012e025814b0a3a1c02025ca910e021bf40f0851b0a2e1a8c369804b0b5103b60f987e709c621a4148886501da08040c182ed020e2edc12a82530225024e02d8092819303240c1828d00b6017c04983070fc903b60468865030600d4076819a80a300a400e805102a905962798157804a35a20aac4f702961474799414b821221b20a2cb210051044e14485ff00b61aec049410b8e26278c5aa40c384520662022c3310e261c540898bbc806b030c0d3809280530114030897500520a8400381b5006a14c42c4847b0b0605b404e84b4808b00a40038029008a0a840da841505ce0b94055ca29054a141a022c02904f602ac085820d02da2cac022410b81ee09ea055c029015609ec1d3889910fa00c65c18030815702ac014810b00320b9c4f94143959a3132085c0ab00520a840a181b5015600a4150810b0829050e16c895282170ae451482a5054e193421d40ab821600a413d81b70542243c055413b80922192055c10b005209ec150801d003218344c980aa821700a413d816d04ce03da081c2210a46130406e84c9027e144a07bc1b70139037e1148215053a0ada069c52f0a2101160da88bd00f612cc0854029803a034c0148975034225ac3008045014a018400c85310586163c0c68bc30b1102964ba81a112d60e2c1d2814302f90116030801912ea06843a8833103260c2c1618b6b10ca36042714029803a00a402284e3014a332c01540a581a600a402284e3003a029444c802501be03dc07dc145003103de10288ed1036)) (q (ReplayFast.packedGroup 6 0x704000416d840600020b4c5bf0001058e1f7800082c319d40004041808200020afc7230001008e011800082bb09d4000409b813600020acc29b0001002e005800081e703cc0004155868a000206dc0db0001054e225800082a328040004011914a0002002c0050021053e4fd8000829733d4000414594da00020a1c00503e105062ca80008277216c000413993360002097c12f000104ce2f1800082571c2c000412792720002092c7d90001046e3648000822715b4000410f8d0e0002086ce79000104260f1800081ff39d400040f59c220002078ca6b000103be5e2800081cb283400040e197b60002069ca850001030e00289ae8183189c00040bb8b76000205cc1eb000102ce0fe8000815f18e400040ad88620002053c5b50001028e21a8000813f16dc00040978b720002048c5bd000102262cc800080df165c00040698a8e0002031c5e1000101263168000801f01a4007804710f9003e0078047800203a40978595150a07ec0378505047d003e00780b30062387c000822910ce04bc2ca8a8508fa1d740e8804680630004784847c801f01240188e1f00020a840978595150a029c00781eb00c61f5406e83d301e22edc11380c2805308a41218235005202bc0ad40318092387c03c803119f221ea03cc001025e1654542835f00a21abc3ea8441042e1f62028c0010b9e02340d48085023229c451480fd04361a2a024c001025e165454281f705b21c8c2ef82410436085c0298a790116018c5978420808f08840dc852309820382007c001025e003a022c001008e359a00ec001045204bc0238167048623fc1bb400f8b7610c40c240098c8e0002002c5a30003000404b800e80030004004807915ce0012007c005001e0cbc0228007001f02240028d6900a202440028001003a01e400784f3013e00ec05180490e76006427b82c8813f027c02840a380020bc400780fe813f00144a88005000201e4007801d097e173c55f80b90092039c06b8705084602b421e409589ee0162048c00509ee0c4c000805912050146028808996420012028c005001e014470f4079800a00040448091083a107c45b800900f221a40b782f102c90246048832f02ca0012048c089000a003c00080910dee0cc41908009104204441704091812a0074051858d0112027c002800116962d6c04840958112027c00080950175028e044809f0146044a05dc005001e042470f40a38112027c000801d0c02183400c80a3012b00ec04a8b268147022404f8001000a0b4c00786fb021219344338863076a075a04fc0010012232a04bc00509ee233a04ac0050a36145c00086d1003a182427b809f0ef502260038095001e015c00281a9011a042404484f3012e0bc42fc83a712e6046204bc08d035236ac4394089801e015c1f980050112000204ac321001e015c0d4808d0272028c6fe8a8909b21ad419e408992b6025c33c82de80f3003c084405f836a017a01ec2d90bf20e9c429834f0bad009e0868900802b2b0c0f48026800b001400a801d007a00040078009119614c403c825f113a0224000800902bd022600088bb1106102c1e04079801e35842608142802b001400e8391002a00f63068112802b003c00a803c80bf17ec04a40158002003c00a84390bf6069429889e300763c9c1de87191d6e3bb42fe83570ea900f643e84390bf614c44f18c0d0e31009e09c815d00be04cc443400580f2003c00c81f3000a00f401380e903be0e541c48a7d09aa37f42d8823701c60a1c2ac859a804f000404484410182166c05d8027076a1a442b481d68183000400e858d007e030401384e111b22752060c04f10e5022600086d1011202ec01383b505d5009e000800f003a22143f5814f0612009c0c18eb68177000427188690efd0226000801d001e163401f8b290112151457d83b51be62214431814f014202ea044c4bf08e628f201ec079007a003c00c81f3000a03042cd808903be0e241204089803a220c3f988b701120002013c0a1004d030601e88bb01020f0401e8079110600140608e1b0db20e541c48d210aea3cd2060c7f3116e000400e808990ce0bc41844079804a1374007801903e61104044859b0af601e410e817f043e20541a6810f0a9100f600c80050002007432f800f012e04ac0bc813b03e6001c069803d0b3603042058b6106ce11041c940c1803a2214072403d8cbe003c0bc800701a63adc00081f3036a10541d3801d012e04ac09d86d10b1a03bc4bb80cf0282297c5b0816f0c1200f4105878b018103be00e858d0cbe003c0bc800701a63adc0f981b5082a025c095813b111204b400083a70da2137406040d3801e04ac32f81b501a621b407a84f510e61ddc5db837f01dd03d600e865f001e025c09581790276001c43182f9000207cc0da8415074e1b442c6804f01831aa40b883590e420494093842e800b0064030800f000200240dd84550cbe06d4002809701a6160c20a8589031212bc04582b1055a0e34032843709b6035c3fa81e704721a3414340ad8a06021e0c384e4801f00740008087001e184452f4087818202b40438390818302b4000800911960cac043c4f7120602b4060838f1362398404387b88183000400488ba815b0304056887d0002002443384f70a6217ec0da85890236100a056c0ad01ea001c27b80ad01ea06d444c85fb0a62) (ReplayFast.packedGroup 6 0x411a804505ce1054244825501b100c6142824b14f100a604481e7012d007600380291c3e00c400e80371ad2000432982f109e625dc06780cd007638e418b803303aa23e43ab831d0ece1e1401c84a9058a01540ca8098806f00dc4a8401d8002054c0b9801d087206ac16c817901e6039414280650ab2026a018c00102a600640228743009200c2019c0010ca60d842528c850d0201d430b8607058a024c3c7403185ce093403e8042805300a40c48e1c8053025443e4023801e0c54068400f8cbe0b9c0bf80d113e6052c1d0400180460002004c153016d0006000812f001208a400781a1020a036c0dc807b0346040c050402190da233c45189611111003e4a88009045200040a9812f097e03c400780e9136e00842d3400f800200dc09780090452003c25f80f102a62c7401880290066051c020853b13fa030414e85ff025e0504099825c808331f407080ee806f0c841a84033861a0c3c27b87b8801f12fc294826f00f60d444ce80371171002601880010012011c2208531021a01842a6812f028201040078139026600cc04f4041828211a42328151042e02e4020404780021534298802902a604bc2e784bf163a1b641a8843d061a051c29a800f0aaa144c01bc4e9020204fa007c0af0182123a004c95100020024018802902a6011c0a0800f05c2049c01b848f018205543888147064100de29489e3028e0d42018c001006208ac01b81b50097036c0824037806200dc000822b0452071c0148153025e011c0a080d3067600342208127082601ac1b884b105661cfc14e827b011627f414c82bc806f00c425f80f1000202d41158229038e00a40a981410676003409384b100d61cfc13d808301be27f2018c001038e00c429885fb036a04142c4826d029a027467240318062000402880c112a2050402381c702a604bc2e78b1d006e0c4405c804a80a3050409781390266027c0198951006f035c2e78036809713bc10b8041857e0aa411c40379656021416740318002054c1be822d0012071c014812f0282034c19d8441006202bc060870909620104035873f10a60774097814101a600a400081530c6228fc0a8803706d901060a9808d0352012c04780ee806304bc0a080d306fa054c0998717013e14a421080ef00da0c3c09b4009825e173c25f807b01e20022014c1710001007619083310081003e0888186801304bc2e78931010d0006011807900a2003c000881b11da226405388ca80030004014807900a2003c004801d00323adc01887eb110a09dc4414031803a08a456c803103a62504071821b027500c6097814101a600741148ad90632074c06580e3006202ec277844109be108203cc001005201440078313001206d4150807902b60354076401d8b360072028c00900020142014c009000200a40078091103623b444c88cb00a2029e4b088b28123003c1898051012216cc27b8a9711450246114812f0486166c0b3837108860e0c22084bf163a072c12e831101ae2cac26b826f002227f405385fe80a302441008229025e0504069805101c60a7405c87d50d7e28fc18780ef08b615fc04f4091840208a4121859b00a304bc1b880d309de031c22040299c3a00240008229001e0c4c01480191db60504097808d03520144220812506e2038c113811e805308a409782430b360dc4220802900a100260078009113223b440d8001012222cc4b080c51195024600080f880130004083800880f713040e6818f01e21192004c229025e05040698179001203d40b4810f0122130411081b90a46040c289807b02ee12d42c04107800203e4097814102f2043c27b84f3114623e4574810706a103e611480f5825e0504069817902be1c1408781cd084103ae0ba889e81b706e42918582818f3a3458e40c5845204bc0a080d302f20b6408782410472130411080530436085c35f827b011629e423280c7018a0a640c5400180460004442804710d20bc470540b7815e0304756406381b6220a022c063003100760978167048605ec00e8377022e1102018c141045204bc00e80e306e1000600780010062226440d89d5119500c60078001008a02dc01880eb01f2035c07a40f98626037407c8cf90b6503e6097859b02ce2f440a284970ba6028c0e282250fca048c4ce40eb806202dc44187eb0da20c4c13b81150b6502de1b281411e12053a048c12f011a0d7c01680dd0d7a1ad43ea8109021e058c1a940459ad2003c05b8365025e0244573808d068603bc022811a816f05e4573808d025e0d0c08e4001801e000470e80eb03a602da075c89906ba22640a080dd036a0bc4097814f0176028c07785f1167203ac08c82390fea03e4514411d8282043a071c141025e04e405d85f1015a15fa000c0e30001046e52f86150031000609781410032000452f410f8176043c07740e3801e0c4c09a80091ad2038c03c81b505ce03d406889f3023a0a8c0ad40e39ad2197c0da859b025e046c00880e304da06f209ac3650da20452047c4c1062a04d40478b86831f1bd40ac40919e1202420c4c3130129003e023800e80030d1c000418787020002038c0710001045608a800082cf059c0004105820a0002094c1290001010e0218000830b1db4000402f805e00020bfc62f00010086010800082fb19ac000417983ee00020b9c2dd000105c6338800082df))) (q (q (ReplayFast.packedGroup 5 0x13dc01288cf0ffa005c47c802113aa08340b08667098a113a006c003006616cc00680230092057408881290a76011409e84f309ee394412a8157076a3012006c0030b66004c01888cb00ba0032019c03700473874009c0070025007e27b803080330d7414f40138002004c27b8031119e1ff400b82cd0161005e000801f1111004e00984f7011a039c0118031119e1ff403b81648027004c00c86f709ee00c400e8001000613dc27986f7008a009404088cf0ffa23e46b484bf146e275426b820d002e02b426283328063000c45d4013803201a4009802380020064040806909e613dc06188f9005e00a40b78ef3084100760018034802f0004040820d097e03c4779834309ae01c401984208027028c61b816c801f185432e400d8006054c33c80630222042a001c003000f03a40be4003800e0034001800f000202040098016801f06d415080450032003c58540178cf206d41508a8d01561052009c27b075203da007c2e7054209ec25780430d3e005c0c04003801a000c009800f000e13d4481833f000222245bd88a280270034001800f19f2004a007c00f01f5004e00081b500be00c4027801d001f13d402c40038002003400980030cf206d400783d516f622a4011811b067e24aa011c179088e00f2007c00f000233e40208081187e014444c8001097e03c40da82f112ee0c7418b80cb074e074c53880dd146e135c34280bd01de14c407e815b00de2d143fa400f800206d402f800f003b001c44c817916f6101c01e88b2801f06d425f8001000e1b4447a83a70bf2324c2238eb680070004009800d0032018432f801d036a00e449583d5008a0b9c0038023001e25dc0bf841500fe052c45480cb00a635d40338121005a000a01cc0190072003e0308045001d00e600c81b50cbe011401c401d8002003400e4013801a21cc0098047009a01462fd823d0209013667c887c808f000400688730026017c43e81b511ea001c43183a7077e0bf42fc4041805a0d42009c019008a0184018800f0cbe004c01cc4bf005a13b42c180730aaa0224019c0b9002100c6000801d80320b9c022806902f226fc00389f3030a0362006c007003a00c405f822b0066387c006833b09ee000475b88cf0ffa22244518319019e033419c8eed03aa1d643ab804d00721a0c30b81ff0dc2067a01cc759094612a41dd8246806300cc00e8e1f09ee240c44480311db6185454b89770e02228c0658515062a04c2018c17905b200e4574851d11461c0413584470c0200c42fc403980020b640bc81a900ae17e413d805300b608dc2ac82828067001c00e8019000208d402282e7006612241308a788067) (ReplayFast.packedGroup 4 0x1600e80050fba01a401440098022000c000800d0a62037426d80ef00c216cc08281a109aa1abc63280090a9a04344438153002602e4109801b048a2d4c128825b058637cc1fb40118022005c00a80190322226200cc001001a005c0408b29075204b200ac017146e04b2008c0010102004c008800d065e005401d801911da240c00fc9d5076d006600080130022005456c81d3065e00ec040800d003200b459488510752233c27a88d88033004c197803b05e2003406e899d021a136c632888701de084c4a08b39185217240758276802b003443487e710fa00740df885110ca00b4050818300290046001800d0b6603740228011003e074c05c80b3003a1f5426a84d70a2a03bc56c80191132006c16a86630245006652a83168027000c43380130032000c00685310a9a04343f080b90226037463280ef0426038400d80628027000c43380190006004c43388cb00621fcc45b80230022321c59685190ef61de43c48afd06e60004178802112ee050c06780cd04160322008c0030b6601140084023800600c41b283728023003406e8185002203bc61b4021905e25dc305861d0292075456c401f805e05e40c280ee8027000c006803100820f02006c0070066003400f81970b1e0004001801f0066065c70f83ff0572008c0bc808109e6)) (q (ReplayFast.packedGroup 3 0x64475b400b800a138c001800d00c216cc004808d0026002c161800d00260ffc4da818d0342012a005c00d0a6201840b080a901490016004808d00260014005835d005600240468013000a002c1ae80170322000400980050012023400580cb1aee145418f81d301ce003c095835d01ae0c6400b84d3084214645968c870d4e00fc17a89811cb62214440877b102203fc0ac878d06b61f3c106820f15aa0f52005c8690fce21f442884e2800b000c00480d701ce16cc0028003000200342d980810012004c06b8011103623b410380270016007c44c4011808a002406b80e700e2032c18c86a50dfa0c7c30081d3012d) (q (ReplayFast.packedGroup 1 0x16cc18f808d1cb60c64353803f12ee260400782c3129a076c1ff835b02d61ef41e48a81083639da007c00901960034002800b12ee005c18c853102c2) (ReplayFast.packedGroup 0 0x700060004009800b0012032c006800500c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471839 : (runProg 6 (evenMask 217) (s2471839,get4 s2471839 0) p2471839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h52 h58 h59 h60 h64 h76 h84 h92 h100 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471839 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3918,(R u1 Z3 1),(R u1 Z3 1)⟩,Z908,Z1634,Z2753⟩,⟨⟨(R u71 Z327 71),Z4034,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1122,(R u101 Z1937 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u76 Z526 76),(R Z4110 u100 100),(R u76 Z526 76),(R u76 Z526 76)⟩,(R u121 Z1268 121),(R u101 Z2304 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z745 71),Z1532,(R Z2483 u108 108),Z3469⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3938,(R u1 Z45 1),(R u1 Z45 1)⟩,Z961,(R u101 (R u65 Z1692 65) 101),Z2780⟩,⟨⟨(R u71 Z364 71),Z4052,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1149 7),Z2023,Z2911⟩,⟨⟨Z599,Z4131,Z599,Z599⟩,Z1319,(R Z2351 u42 42),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z790 76),Z1550,Z2537,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3979,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R u84 Z1022 84) u92 92),(R Z1813 u100 100),Z2800⟩,⟨⟨(R u65 Z421 65),Z4071,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1196,(R u121 (R u106 Z2096 106) 121),(R u121 Z3036 121)⟩,⟨⟨(R Z647 u69 69),Z4158,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1384,Z2375,Z3304⟩,⟨(R u1 Z821 1),Z1568,Z2594,Z3754⟩⟩,⟨⟨⟨Z292,Z4016,Z292,Z292⟩,(R Z1073 u69 69),(R u101 Z1895 101),Z2834⟩,⟨⟨(R u76 Z478 76),Z4091,(R u76 Z478 76),(R u76 Z478 76)⟩,Z1223,Z2183,(R u57 Z3124 57)⟩,⟨Z703,Z1475,Z2420,Z3325⟩,⟨Z884,Z1592,(R u84 Z2686 84),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3924,(R u65 Z21 65),(R u65 Z21 65)⟩,Z917,Z1642,Z2758⟩,⟨⟨(R u71 Z332 71),(R Z4038 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1126,(R u101 Z1941 101),Z2895⟩,⟨⟨Z538,Z4117,Z538,Z538⟩,(R u121 Z1276 121),(R u101 Z2313 101),Z3198⟩,⟨(R u71 Z751 71),Z1536,(R Z2487 u108 108),Z3491⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3964,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z1000 84),Z1712,Z2786⟩,⟨⟨(R u71 Z368 71),Z4057,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1165 71),Z2031,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z618,Z4143,Z618,Z618⟩,(R (R Z1338 u92 92) u122 122),(R u106 Z2361 106),Z3258⟩,⟨(R u76 Z796 76),Z1554,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3645⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4002,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,Z1050,(R (R Z1841 u52 52) u164 164),Z2804⟩,⟨⟨Z436,Z4075,Z436,Z436⟩,(R Z1203 u20 20),(R u121 Z2109 121),(R u121 Z3040 121)⟩,⟨⟨Z653,Z4164,Z653,Z653⟩,(R Z1389 u92 92),Z2388,(R Z3311 u124 124)⟩,⟨(R u65 Z849 65),Z1579,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3816⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4020,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1080,(R u101 Z1901 101),Z2841⟩,⟨⟨(R u106 (R u76 Z482 76) 106),Z4095,(R u106 (R u76 Z482 76) 106),(R u106 (R u76 Z482 76) 106)⟩,(R u84 Z1227 84),(R Z2219 u108 108),(R u121 Z3137 121)⟩,⟨(R u7 Z710 7),Z1490,Z2434,Z3382⟩,⟨(R u84 Z892 84),Z1598,(R u37 Z2706 37),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3928,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z940 u20 20),(R Z1655 u92 92),Z2766⟩,⟨⟨(R u7 Z340 7),Z4043,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1132 7),(R u37 (R u7 Z1971 7) 37),Z2900⟩,⟨⟨(R u76 Z577 76),Z4121,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1282,(R u101 Z2322 101),(R Z3205 u122 122)⟩,⟨Z768,Z1540,(R u57 Z2499 57),Z3506⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3968 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z1009 84),(R u106 Z1755 106),Z2792⟩,⟨⟨Z387,Z4061,Z387,Z387⟩,(R u71 Z1172 71),(R Z2058 u100 100),(R u121 Z2938 121)⟩,⟨⟨Z628,Z4148,Z628,Z628⟩,Z1358,(R u106 Z2367 106),Z3262⟩,⟨(R u76 Z801 76),Z1558,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3665⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4006,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,Z1056,(R u37 Z1882 37),Z2808⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4080 u100 100),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,Z1212,(R u106 Z2161 106),(R u57 Z3106 57)⟩,⟨(R (R Z676 u30 30) u142 142),Z1393,Z2404,(R Z3316 u124 124)⟩,⟨Z859,Z1583,Z2642,Z3822⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4024,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1106,(R u37 Z1910 37),Z2855⟩,⟨⟨Z493,Z4101,Z493,Z493⟩,(R u57 Z1239 57),(R u44 Z2228 44),(R u121 Z3144 121)⟩,⟨(R u7 Z720 7),Z1497,Z2463,Z3390⟩,⟨Z899,Z1605,(R u101 Z2729 101),Z3908⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3932,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z948 84),(R u37 (R u1 Z1666 1) 37),Z2770⟩,⟨⟨(R Z360 u136 136),Z4048,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u7 Z1143 7),(R u101 (R u71 Z1997 71) 101),Z2907⟩,⟨⟨(R (R (R u76 Z595 76) u92 92) u108 108),Z4125,(R (R (R u76 Z595 76) u92 92) u108 108),(R (R (R u76 Z595 76) u92 92) u108 108)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2339,(R Z3210 u122 122)⟩,⟨Z778,Z1544,(R u121 Z2523 121),Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3974,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R u84 Z1018 84) u92 92),Z1765,Z2796⟩,⟨⟨(R u1 Z396 1),Z4066,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1182,(R u57 Z2076 57),(R u121 Z2942 121)⟩,⟨⟨Z638,Z4153,Z638,Z638⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2371,Z3294⟩,⟨Z808,Z1563,(R Z2589 u122 122),Z3699⟩⟩,⟨⟨⟨Z285,Z4011,Z285,Z285⟩,Z1064,(R u101 Z1889 101),Z2824⟩,⟨⟨Z472,Z4087,Z472,Z472⟩,(R u84 Z1219 84),(R (R u106 Z2168 106) u122 122),(R u57 Z3116 57)⟩,⟨Z699,(R (R Z1470 u30 30) u157 157),Z2412,Z3321⟩,⟨Z873,Z1588,Z2646,Z3866⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4029,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1118,(R u101 Z1933 101),Z2859⟩,⟨⟨(R u76 Z520 76),(R Z4106 u100 100),(R u76 Z520 76),(R u76 Z520 76)⟩,(R u57 Z1248 57),Z2276,Z3166⟩,⟨(R u71 Z736 71),Z1528,Z2475,Z3425⟩,⟨(R u84 Z904 84),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u101 Z2740 101),Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3919,(R u1 Z15 1),(R u1 Z15 1)⟩,Z909,Z1635,Z2754⟩,⟨⟨(R u71 Z328 71),Z4035,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1123,(R u101 Z1938 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u76 Z529 76),(R Z4112 u100 100),(R u76 Z529 76),(R u76 Z529 76)⟩,(R u121 Z1270 121),(R u101 Z2307 101),Z3188⟩,⟨(R u71 Z746 71),Z1533,(R Z2484 u108 108),Z3472⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3961,(R u65 Z63 65),(R u65 Z63 65)⟩,Z969,(R u101 (R u65 Z1698 65) 101),Z2781⟩,⟨⟨(R u71 Z365 71),(R Z4053 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1158 71),Z2025,(R u57 Z2923 57)⟩,⟨⟨Z602,Z4140,Z602,Z602⟩,Z1331,(R u106 Z2356 106),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z791 76),Z1551,Z2541,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3999,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1023,(R Z1814 u100 100),Z2801⟩,⟨⟨(R u65 Z424 65),Z4072,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1197,(R u121 (R u106 Z2100 106) 121),(R u121 Z3037 121)⟩,⟨⟨(R Z649 u69 69),Z4160,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1386,Z2379,Z3305⟩,⟨(R u1 Z823 1),Z1569,Z2607,Z3756⟩⟩,⟨⟨⟨Z293,Z4017,Z293,Z293⟩,(R Z1075 u69 69),(R u101 Z1896 101),Z2836⟩,⟨⟨(R u106 (R u76 Z479 76) 106),Z4092,(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,Z1224,Z2207,Z3129⟩,⟨Z704,Z1478,Z2424,Z3327⟩,⟨(R Z885 u20 20),Z1594,(R (R Z2694 u100 100) u124 124),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3925,(R u65 Z22 65),(R u65 Z22 65)⟩,Z932,Z1646,Z2762⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4039,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1127,Z1957,Z2896⟩,⟨⟨Z545,Z4118,Z545,Z545⟩,(R u121 Z1277 121),(R u101 Z2316 101),Z3199⟩,⟨Z754,Z1537,Z2488,Z3500⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3965,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z1002 84),Z1724,Z2788⟩,⟨⟨(R u71 Z369 71),Z4058,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1167 71),Z2051,(R u121 Z2935 121)⟩,⟨⟨(R Z621 u5 5),Z4145,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1339 u122 122),(R u106 Z2362 106),Z3259⟩,⟨(R u76 Z797 76),Z1555,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3651⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4003,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,Z1051,(R u37 Z1873 37),Z2805⟩,⟨⟨Z440,Z4077,Z440,Z440⟩,(R Z1205 u20 20),(R u106 Z2148 106),(R u121 Z3041 121)⟩,⟨⟨Z659,Z4167,Z659,Z659⟩,(R Z1390 u92 92),Z2392,(R Z3312 u124 124)⟩,⟨(R u65 Z851 65),Z1580,Z2627,Z3817⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4021,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1083,(R u101 (R Z1904 u69 69) 101),Z2843⟩,⟨⟨Z483,Z4096,Z483,Z483⟩,Z1228,(R Z2220 u108 108),(R u121 Z3138 121)⟩,⟨(R u7 Z713 7),Z1494,Z2435,Z3384⟩,⟨(R u84 Z894 84),Z1600,(R u37 Z2710 37),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3929,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z944 84),Z1656,Z2767⟩,⟨⟨(R u7 Z342 7),Z4044,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1135 7),(R u37 (R u7 Z1973 7) 37),Z2902⟩,⟨⟨(R u76 Z583 76),Z4122,(R u76 Z583 76),(R u76 Z583 76)⟩,Z1288,Z2325,(R Z3206 u122 122)⟩,⟨Z772,Z1541,(R u57 Z2503 57),Z3519⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3970,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1012 84),(R u106 Z1756 106),Z2793⟩,⟨⟨(R u1 Z389 1),Z4063,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1174 71),(R Z2059 u100 100),(R u121 Z2939 121)⟩,⟨⟨Z631,Z4149,Z631,Z631⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u106 Z2368 106),Z3263⟩,⟨(R u76 Z802 76),Z1559,Z2573,Z3666⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4007,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,Z1058,(R u37 Z1883 37),Z2811⟩,⟨⟨(R u76 Z467 76),Z4082,(R u76 Z467 76),(R u76 Z467 76)⟩,(R u84 Z1213 84),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u57 Z3110 57)⟩,⟨(R (R Z678 u30 30) u142 142),Z1447,Z2408,Z3317⟩,⟨Z864,Z1584,Z2643,Z3823⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4026,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1109,(R u37 Z1911 37),Z2856⟩,⟨⟨Z509,Z4102,Z509,Z509⟩,(R u57 Z1242 57),(R u60 (R u44 Z2229 44) 60),(R u121 Z3149 121)⟩,⟨(R u7 Z722 7),Z1498,Z2464,Z3412⟩,⟨(R u84 Z901 84),Z1606,(R u101 Z2734 101),Z3909⟩⟩⟩,⟨⟨⟨⟨Z35,Z3935,Z35,Z35⟩,(R u84 Z950 84),(R u37 (R u1 Z1672 1) 37),Z2771⟩,⟨⟨(R u71 Z361 71),Z4049,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1145 7),(R u101 (R u71 Z1999 71) 101),Z2908⟩,⟨⟨(R (R (R u76 Z596 76) u92 92) u108 108),Z4128,(R (R (R u76 Z596 76) u92 92) u108 108),(R (R (R u76 Z596 76) u92 92) u108 108)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2343,Z3211⟩,⟨(R Z780 u12 12),Z1545,(R u121 Z2525 121),Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3975,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z1019 84),Z1773,Z2797⟩,⟨⟨(R u1 Z398 1),(R Z4067 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1184,(R u57 Z2080 57),(R u121 Z2943 121)⟩,⟨⟨Z641,Z4154,Z641,Z641⟩,Z1378,(R u106 Z2372 106),Z3298⟩,⟨Z811,Z1564,(R Z2591 u122 122),Z3746⟩⟩,⟨⟨⟨Z287,Z4012,Z287,Z287⟩,Z1067,(R u101 Z1890 101),Z2829⟩,⟨⟨(R u106 Z473 106),Z4088,(R u106 Z473 106),(R u106 Z473 106)⟩,(R u84 Z1220 84),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u57 Z3117 57)⟩,⟨Z700,(R (R Z1471 u30 30) u157 157),Z2414,Z3322⟩,⟨Z881,Z1589,Z2674,Z3867⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4030,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1119,(R u101 Z1934 101),Z2863⟩,⟨⟨(R u76 Z522 76),(R Z4107 u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,(R u57 Z1250 57),(R u37 Z2278 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z739 71),Z1529,Z2476,Z3427⟩,⟨(R u84 Z905 84),(R (R (R Z1630 u30 30) u64 64) u160 160),(R u101 Z2742 101),Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3920,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z910,Z1636,Z2755⟩,⟨⟨(R u71 Z330 71),Z4036,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1124,(R u101 Z1939 101),Z2888⟩,⟨⟨Z531,(R Z4113 u100 100),Z531,Z531⟩,(R u121 Z1271 121),(R u101 Z2310 101),Z3192⟩,⟨(R u71 Z748 71),Z1534,Z2485,Z3488⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3962,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z997 84),(R u101 (R u65 Z1703 65) 101),Z2783⟩,⟨⟨(R u71 Z366 71),Z4054,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1161 71),Z2028,(R u57 Z2925 57)⟩,⟨⟨Z605,Z4141,Z605,Z605⟩,(R (R Z1336 u92 92) u122 122),Z2358,Z3247⟩,⟨Z794,Z1552,Z2548,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4000,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1032,(R u44 Z1820 44),Z2802⟩,⟨⟨(R u65 Z427 65),Z4073,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1198,(R u121 Z2102 121),(R u121 Z3038 121)⟩,⟨⟨(R Z651 u69 69),Z4161,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1387,Z2382,Z3306⟩,⟨(R u65 Z840 65),Z1571,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3757⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4018,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1076,(R u101 Z1898 101),Z2837⟩,⟨⟨(R u76 Z480 76),Z4093,(R u76 Z480 76),(R u76 Z480 76)⟩,(R u84 Z1225 84),(R Z2217 u108 108),(R u121 Z3132 121)⟩,⟨Z705,Z1482,Z2430,Z3328⟩,⟨(R Z887 u20 20),Z1595,Z2700,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3926,(R u65 Z23 65),(R u65 Z23 65)⟩,Z935,(R Z1653 u92 92),Z2764⟩,⟨⟨Z334,Z4040,Z334,Z334⟩,Z1128,Z1958,Z2897⟩,⟨⟨(R u76 Z573 76),Z4119,(R u76 Z573 76),(R u76 Z573 76)⟩,(R u121 Z1279 121),(R u101 Z2317 101),Z3200⟩,⟨Z758,Z1538,(R u57 Z2490 57),Z3501⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3966,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z1003 84),Z1728,Z2790⟩,⟨⟨(R u71 Z370 71),Z4059,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1169 71),Z2052,(R u121 Z2936 121)⟩,⟨⟨(R Z625 u5 5),Z4146,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1340 u92 92) u122 122),Z2365,Z3260⟩,⟨Z798,Z1556,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3661⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4004,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1053,(R u37 Z1879 37),Z2806⟩,⟨⟨Z446,Z4078,Z446,Z446⟩,(R u84 Z1209 84),(R u106 Z2150 106),(R Z3050 u124 124)⟩,⟨Z663,(R Z1391 u92 92),Z2394,(R Z3313 u124 124)⟩,⟨(R u65 Z854 65),Z1581,Z2630,Z3820⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4022 u100 100),(R u7 Z303 7),(R u7 Z303 7)⟩,(R (R Z1097 u30 30) u150 150),(R u37 Z1907 37),Z2847⟩,⟨⟨(R u106 Z484 106),Z4099,(R u106 Z484 106),(R u106 Z484 106)⟩,Z1232,(R Z2221 u108 108),(R u121 Z3142 121)⟩,⟨(R u7 Z714 7),Z1495,Z2450,Z3385⟩,⟨Z895,Z1603,(R u37 Z2716 37),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3930,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z945 84),(R Z1657 u92 92),Z2768⟩,⟨⟨(R u7 Z343 7),Z4045,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1137 7),(R u37 (R u7 Z1974 7) 37),Z2903⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4123,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,Z1296,Z2329,(R Z3207 u122 122)⟩,⟨Z773,Z1542,(R u121 Z2516 121),Z3521⟩⟩,⟨⟨⟨Z87,Z3972,Z87,Z87⟩,(R u84 Z1015 84),(R u106 Z1758 106),Z2794⟩,⟨⟨(R u1 Z392 1),Z4064,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1175 71),(R Z2060 u100 100),(R u121 Z2940 121)⟩,⟨⟨Z635,Z4151,Z635,Z635⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2369,Z3292⟩,⟨(R u76 Z803 76),Z1560,Z2586,Z3668⟩⟩,⟨⟨⟨Z261,Z4009,Z261,Z261⟩,Z1060,(R u37 Z1885 37),Z2813⟩,⟨⟨(R u76 Z469 76),Z4083,(R u76 Z469 76),(R u76 Z469 76)⟩,(R u84 Z1215 84),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u57 Z3111 57)⟩,⟨Z694,(R (R Z1468 u30 30) u157 157),Z2409,Z3318⟩,⟨Z869,Z1585,Z2644,Z3825⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4027,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1111,(R u37 Z1913 37),Z2857⟩,⟨⟨Z512,(R Z4103 u100 100),Z512,Z512⟩,(R u57 Z1244 57),(R u60 (R u44 Z2231 44) 60),(R u121 Z3150 121)⟩,⟨(R u7 Z725 7),Z1499,Z2465,Z3415⟩,⟨(R u84 Z902 84),Z1614,(R u101 Z2736 101),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3936,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z952 84),(R u37 (R u1 Z1677 1) 37),Z2773⟩,⟨⟨(R u71 Z362 71),Z4050,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1146 7),(R u101 (R u71 Z2000 71) 101),Z2909⟩,⟨⟨(R (R (R u76 Z597 76) u92 92) u108 108),Z4129,(R (R (R u76 Z597 76) u92 92) u108 108),(R (R (R u76 Z597 76) u92 92) u108 108)⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2345,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z785 76),Z1546,(R u121 Z2529 121),Z3551⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3976,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R u84 Z1020 84) u92 92),Z1787,Z2798⟩,⟨⟨(R u65 Z415 65),Z4068,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1186,(R Z2086 u42 42),(R u121 Z2944 121)⟩,⟨⟨Z644,Z4156,Z644,Z644⟩,Z1379,(R u106 Z2373 106),Z3299⟩,⟨(R u1 Z814 1),Z1565,(R Z2592 u122 122),Z3752⟩⟩,⟨⟨⟨Z289,Z4013,Z289,Z289⟩,(R Z1070 u69 69),(R u101 Z1891 101),Z2830⟩,⟨⟨(R u106 Z476 106),Z4089,(R u106 Z476 106),(R u106 Z476 106)⟩,(R u84 Z1221 84),Z2170,(R u57 Z3118 57)⟩,⟨Z701,(R (R Z1472 u30 30) u157 157),Z2415,Z3323⟩,⟨Z882,Z1590,(R u84 Z2677 84),Z3868⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4032,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1120,(R u101 Z1935 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u76 Z523 76),(R Z4108 u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,(R u57 Z1251 57),(R u37 Z2281 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z740 71),Z1530,Z2477,Z3443⟩,⟨(R u84 Z906 84),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u101 Z2745 101),(R Z3915 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3923,(R u65 Z19 65),(R u65 Z19 65)⟩,Z915,Z1641,Z2757⟩,⟨⟨(R u71 Z331 71),Z4037,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1125,(R u101 Z1940 101),Z2892⟩,⟨⟨Z535,Z4116,Z535,Z535⟩,(R u121 Z1274 121),(R u101 Z2311 101),Z3193⟩,⟨(R u71 Z749 71),Z1535,(R Z2486 u108 108),Z3489⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3963,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z999 84),(R u101 (R u65 Z1704 65) 101),Z2784⟩,⟨⟨(R u71 Z367 71),Z4055,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1163 71),Z2030,(R u57 Z2927 57)⟩,⟨⟨Z609,Z4142,Z609,Z609⟩,(R (R Z1337 u92 92) u122 122),Z2359,Z3257⟩,⟨(R u76 Z795 76),Z1553,Z2551,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4001,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1046 u5 5),(R u44 Z1829 44),Z2803⟩,⟨⟨(R u65 Z430 65),Z4074,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1202,(R u121 Z2106 121),(R u121 Z3039 121)⟩,⟨⟨Z652,Z4163,Z652,Z652⟩,(R Z1388 u92 92),Z2385,Z3310⟩,⟨(R u65 Z843 65),Z1572,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3813⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4019,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1077,(R u101 Z1899 101),Z2839⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z4094,(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,(R u84 Z1226 84),(R Z2218 u108 108),(R u121 Z3136 121)⟩,⟨(R u7 Z707 7),Z1487,Z2432,Z3352⟩,⟨(R u84 Z891 84),Z1597,(R u37 Z2703 37),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3927,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z938 u20 20),(R Z1654 u92 92),Z2765⟩,⟨⟨(R u7 Z337 7),Z4042,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1129,(R u37 (R u7 Z1962 7) 37),Z2899⟩,⟨⟨(R u76 Z574 76),Z4120,(R u76 Z574 76),(R u76 Z574 76)⟩,(R u121 Z1280 121),(R u101 Z2320 101),Z3204⟩,⟨Z761,Z1539,(R u57 Z2497 57),Z3505⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3967,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z1006 84),(R Z1734 u42 42),Z2791⟩,⟨⟨Z386,Z4060,Z386,Z386⟩,(R u71 Z1171 71),Z2057,(R u121 Z2937 121)⟩,⟨⟨Z626,Z4147,Z626,Z626⟩,Z1341,(R u106 Z2366 106),Z3261⟩,⟨Z800,Z1557,(R (R Z2566 u58 58) u178 178),Z3663⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4005 u100 100),(R u84 Z179 84),(R u84 Z179 84)⟩,Z1054,(R u37 Z1880 37),Z2807⟩,⟨⟨Z457,(R Z4079 u100 100),Z457,Z457⟩,Z1210,(R u106 Z2152 106),Z3105⟩,⟨Z665,(R Z1392 u92 92),Z2401,(R Z3315 u124 124)⟩,⟨(R u65 Z856 65),Z1582,Z2641,Z3821⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4023,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1098 u30 30) u150 150),(R u37 Z1908 37),Z2850⟩,⟨⟨(R u106 Z485 106),Z4100,(R u106 Z485 106),(R u106 Z485 106)⟩,Z1235,Z2222,(R u121 Z3143 121)⟩,⟨(R u7 Z716 7),Z1496,(R (R Z2459 u64 64) u176 176),Z3386⟩,⟨Z897,Z1604,(R Z2722 u181 181),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3931,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z947 84),(R Z1658 u92 92),Z2769⟩,⟨⟨(R u7 Z344 7),Z4046,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1139 7),(R u101 (R u71 Z1988 71) 101),Z2906⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4124,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2332,(R Z3209 u122 122)⟩,⟨Z774,Z1543,(R u121 Z2519 121),Z3524⟩⟩,⟨⟨⟨Z88,Z3973,Z88,Z88⟩,(R (R u84 Z1017 84) u92 92),(R Z1761 u100 100),Z2795⟩,⟨⟨(R u1 Z395 1),Z4065,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1177,Z2064,(R u121 Z2941 121)⟩,⟨⟨Z637,Z4152,Z637,Z637⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2370,Z3293⟩,⟨Z804,Z1562,(R Z2588 u122 122),Z3670⟩⟩,⟨⟨⟨Z284,Z4010,Z284,Z284⟩,Z1062,(R u37 (R Z1888 u5 5) 37),Z2815⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z4084,(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,Z1217,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u57 Z3112 57)⟩,⟨Z696,(R (R Z1469 u30 30) u157 157),Z2411,Z3319⟩,⟨Z871,Z1586,Z2645,Z3854⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4028,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1117,(R u101 Z1932 101),Z2858⟩,⟨⟨(R Z515 u12 12),(R Z4104 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,(R u57 Z1245 57),(R u60 (R u44 Z2240 44) 60),Z3158⟩,⟨(R u71 Z733 71),Z1527,Z2469,Z3424⟩,⟨(R u84 Z903 84),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u101 Z2738 101),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3937,(R u1 Z44 1),(R u1 Z44 1)⟩,Z958,(R u37 (R u1 Z1678 1) 37),Z2776⟩,⟨⟨(R u71 Z363 71),Z4051,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1148 7),Z2011,Z2910⟩,⟨⟨(R (R (R u76 Z598 76) u92 92) u108 108),Z4130,(R (R (R u76 Z598 76) u92 92) u108 108),(R (R (R u76 Z598 76) u92 92) u108 108)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2349,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z787,Z1547,(R u121 Z2532 121),Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3978,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R u84 Z1021 84) u92 92),Z1791,Z2799⟩,⟨⟨(R u65 Z418 65),Z4069,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1191,(R u121 (R u106 Z2093 106) 121),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z646 u69 69),Z4157,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1381,(R u106 Z2374 106),Z3300⟩,⟨(R u1 Z817 1),Z1566,(R Z2593 u122 122),Z3753⟩⟩,⟨⟨⟨Z290,Z4015,Z290,Z290⟩,(R Z1072 u69 69),(R u101 Z1892 101),Z2833⟩,⟨⟨(R u76 Z477 76),Z4090,(R u76 Z477 76),(R u76 Z477 76)⟩,Z1222,(R u44 Z2177 44),(R u57 Z3123 57)⟩,⟨Z702,(R Z1473 u157 157),Z2418,Z3324⟩,⟨Z883,Z1591,(R u84 Z2680 84),Z3897⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4033,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1121,(R u101 Z1936 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u76 Z525 76),(R Z4109 u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,(R u121 Z1265 121),(R u37 Z2285 37),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z742 71),Z1531,(R Z2482 u108 108),Z3449⟩,⟨Z907,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2748,(R Z3916 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471839 ok2471839)
