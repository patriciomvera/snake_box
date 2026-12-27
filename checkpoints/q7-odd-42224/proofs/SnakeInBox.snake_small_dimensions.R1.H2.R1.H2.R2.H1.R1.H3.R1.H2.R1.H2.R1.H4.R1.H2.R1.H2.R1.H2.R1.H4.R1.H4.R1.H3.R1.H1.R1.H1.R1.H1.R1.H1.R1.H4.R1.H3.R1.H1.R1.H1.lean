import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2376024 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3473789) (lf 286739) (lf 286739)) (lf 11476983971) (lf 7969930299079227113608) (lf 68726792429645)) (node (node (lf 918828891648401540) (lf 100066027552796) (lf 918828891648401540) (lf 918828891648401540)) (lf 10920940892388331929608) (lf 12544200349672429731860) (lf 8389615707)) (node (node (lf 99516339658901) (lf 12214460470) (lf 99516339658901) (lf 99516339658901)) (lf 1466419) (lf 53332555767837) (lf 3326231)) (node (node (lf 15944730714125) (lf 16912449615) (lf 15944730714125) (lf 15944730714125)) (lf 105015844192430) (lf 55531981545509) (lf 3490121))) (node (node (node (lf 2483200005) (lf 11543085063) (lf 2483200005) (lf 2483200005)) (lf 55528894341157) (lf 5436448837) (lf 7449960495)) (node (node (lf 3288473609) (lf 100066832859176) (lf 3288473609) (lf 3288473609)) (lf 102815948431523) (lf 6376071239) (lf 208915598770268)) (node (node (lf 2080579607) (lf 125356808634426) (lf 2080579607) (lf 2080579607)) (lf 12282388627) (lf 123709890928845) (lf 3227943)) (node (node (lf 2214846487) (lf 16913465468) (lf 2214846487) (lf 2214846487)) (lf 1859779) (lf 1062977070777794724) (lf 3473749))) (node (node (node (lf 1368199) (lf 14228185172) (lf 1368199) (lf 1368199)) (lf 99517413499013) (lf 778319) (lf 1657385142991847472)) (node (node (lf 82814444134824463330082835) (lf 102266124582956) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3288719399) (lf 5973286937) (lf 3187075)) (node (node (lf 10330573015638421454868) (lf 13423370312) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1396146124410372118) (lf 778331) (lf 3375413)) (node (lf 35736342732825) (lf 125907571875973) (lf 136904835915977) (lf 3490145))) (node (node (node (lf 110512261111941) (lf 102264782405656) (lf 110512261111941) (lf 110512261111941)) (lf 100616656707747) (lf 123709085556937) (lf 1859795)) (node (node (lf 46731190542357) (lf 12080144436) (lf 46731190542357) (lf 46731190542357)) (lf 3288719401) (lf 1008925627771322520) (lf 3326217)) (node (node (lf 32437539397651) (lf 116561655005256) (lf 32437539397651) (lf 32437539397651)) (lf 12550840477) (lf 9445746397716005191840) (lf 3375425)) (node (lf 123705863938193) (lf 48933703852101) (lf 16040943787) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (lf 24741763391523) (lf 8560262142083443753096) (lf 139104127639781)) (node (node (lf 1302673) (lf 13087506460) (lf 1302673) (lf 1302673)) (lf 792726454291169416) (lf 121510599237843) (lf 1007675)) (node (node (lf 117110136316053) (lf 125356540198966) (lf 117110136316053) (lf 117110136316053)) (lf 3557187603) (lf 68725718556749) (lf 3473689)) (node (node (lf 51129505521677) (lf 15436775508) (lf 51129505521677) (lf 51129505521677)) (lf 21475369008) (lf 13134568226422339960868) (lf 3244363))) (node (node (node (lf 10000343173) (lf 12214255623) (lf 10000343173) (lf 10000343173)) (lf 95119098552483) (lf 5167947789) (lf 131407344681134)) (node (node (lf 82209907429036952849055752) (lf 13087604776) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 129205167022243) (lf 6375923735) (lf 17249050861)) (node (node (lf 3691241495) (lf 548928) (lf 3691241495) (lf 3691241495)) (lf 1387137825643986964) (lf 139103322218653) (lf 3375401)) (node (lf 10805829783) (lf 55531042054213) (lf 8781695141208057757862) (lf 3408215))) (node (node (node (lf 22541666164741) (lf 15301927012) (lf 22541666164741) (lf 22541666164741)) (lf 6641602578041397330052) (lf 1827023) (lf 1007667)) (node (node (lf 10403111059) (lf 109962706092076) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 53332287234073) (lf 3285391)) (node (node (lf 88520954929301) (lf 15033172035) (lf 88520954929301) (lf 88520954929301)) (lf 855784546461073558) (lf 53332690051153) (lf 3506485)) (node (lf 53330676293661) (lf 8412634141899923931268) (lf 136904835899561) (lf 3309923))) (node (node (node (lf 110512261243017) (lf 109961363914776) (lf 110512261243017) (lf 110512261243017)) (lf 127005875314855) (lf 1728595) (lf 16712130791)) (node (node (lf 29139004465157) (lf 13893009460) (lf 29139004465157) (lf 29139004465157)) (lf 3288703017) (lf 6376087579) (lf 3162383)) (node (node (lf 10404368998033204142098) (lf 16644636744) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16980074653) (lf 1859683) (lf 3506497)) (node (lf 1008894837821505680) (lf 99135164195684672269221896) (lf 7315742821) (lf 3391859)))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (lf 55528894275619) (lf 1794253) (lf 139104127590573)) (node (node (lf 1433735) (lf 116558702215196) (lf 1433735) (lf 1433735)) (lf 1044931881915957384) (lf 121510599237829) (lf 16846250171)) (node (node (lf 117110136283269) (lf 12482773050) (lf 117110136283269) (lf 117110136283269)) (lf 3959840803) (lf 105180088500219139439820828) (lf 3244315)) (node (node (lf 10478164982626875768844) (lf 15436873824) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 175926222913568) (lf 130307766132901) (lf 3440973))) (node (node (node (lf 13221666949) (lf 524295) (lf 13221666949) (lf 13221666949)) (lf 125905692565667) (lf 14832738501) (lf 7449976881)) (node (node (lf 14026940553) (lf 116559507521576) (lf 14026940553) (lf 14026940553)) (lf 59926672416811) (lf 1540279456575832086) (lf 210014909087838)) (node (node (lf 100615985504407) (lf 1695808) (lf 100615985504407) (lf 100615985504407)) (lf 1387137825643986964) (lf 9298167940976811278492) (lf 3522857)) (node (lf 8191210140627843104918) (lf 46734412128261) (lf 1908841) (lf 3359067))) (node (node (node (lf 40133852274697) (lf 2031751) (lf 40133852274697) (lf 40133852274697)) (lf 8412526040113556504708) (lf 6510223437) (lf 1666398938913718322)) (node (node (lf 15944596496403) (lf 123156845821996) (lf 15944596496403) (lf 15944596496403)) (lf 12819226795) (lf 136903762026697) (lf 3391749)) (node (node (lf 720660063086346376) (lf 1884227) (lf 720660063086346376) (lf 720660063086346376)) (lf 1107989974220062870) (lf 12986944728738600452128) (lf 3424567)) (node (lf 53330676293649) (lf 927851487757353094) (lf 1117020815994978472) (lf 3457381))) (node (node (node (lf 1155085) (lf 123155503644696) (lf 1155085) (lf 1155085)) (lf 8486322024707295297670) (lf 679955) (lf 1153058410315186392)) (node (node (lf 83418980732527781374738436) (lf 15436513332) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4362477609) (lf 53332555817045) (lf 3293455)) (node (node (lf 102814874558611) (lf 15033172047) (lf 102814874558611) (lf 102814874558611)) (lf 16979959965) (lf 15504023779) (lf 3227973)) (node (lf 2885984291) (lf 99135754527527676485861384) (lf 59930565189677) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 10469212167) (lf 1089541) (lf 1089541)) (lf 29139809902597) (lf 1794243) (lf 1135037413930401964)) (node (node (lf 927837191354318982) (lf 16644276252) (lf 927837191354318982) (lf 927837191354318982)) (lf 32438613270563) (lf 990910679573217428) (lf 1711436586065690716)) (node (node (lf 17044108140563) (lf 12482895930) (lf 17044108140563) (lf 17044108140563)) (lf 12148170915) (lf 123709890978005) (lf 3178785)) (node (node (lf 14832345237) (lf 16644866148) (lf 14832345237) (lf 14832345237)) (lf 811075) (lf 1062977070778040484) (lf 3342673))) (node (node (node (lf 319495) (lf 13422878792) (lf 319495) (lf 319495)) (lf 125905692598437) (lf 8707854109071898083468) (lf 7047094321)) (node (node (lf 1204243) (lf 16644374568) (lf 1204243) (lf 1204243)) (lf 15906250925) (lf 5973385289) (lf 141304224751841)) (node (node (lf 13745439023113) (lf 1884224) (lf 13745439023113) (lf 13745439023113)) (lf 99517749035156) (lf 6510338139) (lf 3326251)) (node (lf 35736342749209) (lf 117111747322053) (lf 7047028777) (lf 3375457))) (node (node (node (lf 79791760533807327459983364) (lf 92369177608216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 30239724216359) (lf 53331750363153) (lf 2023603)) (node (node (lf 46731190509587) (lf 138550008840236) (lf 46731190509587) (lf 46731190509587)) (lf 8781505959783715651750) (lf 123709622395033) (lf 3514795)) (node (node (lf 972865490711134344) (lf 16912449603) (lf 972865490711134344) (lf 972865490711134344)) (lf 1414197357163397146) (lf 141302345474209) (lf 3359035)) (node (lf 123705863954589) (lf 44535120453701) (lf 7449960491) (lf 3375473))) (node (node (node (lf 24740957888517) (lf 138548666662936) (lf 24740957888517) (lf 24740957888517)) (lf 10920688686960707141640) (lf 1744981) (lf 140754200363224)) (node (node (lf 99516339626131) (lf 12214337590) (lf 99516339626131) (lf 99516339626131)) (lf 97318390276241) (lf 51133398294557) (lf 3490067)) (node (node (lf 1286173) (lf 1884239) (lf 1286173) (lf 1286173)) (lf 138550948757660) (lf 15504007331) (lf 3342663)) (node (lf 6644129827) (lf 119311039013063) (lf 7315693613) (lf 3375485))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506557) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15235080355) (lf 8560226109437932765320) (lf 68726792429613)) (node (node (lf 253969) (lf 102265050841116) (lf 253969) (lf 253969)) (lf 10920940892388331913224) (lf 12544182333624451366932) (lf 8389615675)) (node (node (lf 117108525703317) (lf 13893025846) (lf 117108525703317) (lf 117108525703317)) (lf 3691421747) (lf 68725987057741) (lf 3375385)) (node (node (lf 51129237069845) (lf 16913129596) (lf 51129237069845) (lf 51129237069845)) (lf 105015844192414) (lf 13134568226422340206660) (lf 3539273))) (node (node (node (lf 4630683653) (lf 11543830572) (lf 4630683653) (lf 4630683653)) (lf 55528894275589) (lf 6241787981) (lf 909359)) (node (node (lf 5435957257) (lf 102265856147496) (lf 5435957257) (lf 5435957257)) (lf 129204227498147) (lf 6376071191) (lf 17249050875)) (node (node (lf 3691192343) (lf 15436562490) (lf 3691192343) (lf 3691192343)) (lf 12550824099) (lf 139103322218709) (lf 3260711)) (node (lf 6375612447) (lf 1613893) (lf 128108608643239) (lf 3490133))) (node (node (node (lf 1630343) (lf 15033171975) (lf 1630343) (lf 1630343)) (lf 125906229502117) (lf 909391) (lf 1657384043480219696)) (node (node (lf 10134659219) (lf 11543248940) (lf 10134659219) (lf 10134659219)) (lf 7449485359) (lf 53332287332425) (lf 3195139)) (node (node (lf 10330573011789929414664) (lf 1695811) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 170427993604118) (lf 778271) (lf 3391797)) (node (lf 53328528777241) (lf 125908377247941) (lf 136904835915945) (lf 3514795))) (node (node (node (lf 92919001391241) (lf 10201071640) (lf 92919001391241) (lf 92919001391241)) (lf 127004935774371) (lf 123709085524113) (lf 1859763)) (node (node (lf 29138736029701) (lf 13087703092) (lf 29138736029701) (lf 29138736029701)) (lf 4362477615) (lf 6376104027) (lf 3178765)) (node (node (lf 50031738724379) (lf 123158724870216) (lf 50031738724379) (lf 50031738724379)) (lf 16980074677) (lf 9445746397716005126304) (lf 3408193)) (node (lf 123705863905425) (lf 44535120437257) (lf 16846250155) (lf 3506545)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (lf 29139809902627) (lf 876635) (lf 130307900350637)) (node (node (lf 1433745) (lf 109961632350236) (lf 1433745) (lf 1433745)) (lf 1044931881915957412) (lf 119311307530437) (lf 16980599019)) (node (node (lf 99516339626117) (lf 15436529718) (lf 99516339626117) (lf 99516339626117)) (lf 3959873587) (lf 51132995575837) (lf 3490073)) (node (node (lf 51129237020685) (lf 16644735060) (lf 51129237020685) (lf 51129237020685)) (lf 21475368992) (lf 130307766132963) (lf 3260747))) (node (node (node (lf 11074084997) (lf 12214919222) (lf 11074084997) (lf 11074084997)) (lf 99517145063587) (lf 7315628109) (lf 131407076245678)) (node (node (lf 9731940489) (lf 109962437656616) (lf 9731940489) (lf 9731940489)) (lf 1053937981860438178) (lf 1540282755513466950) (lf 17249050845)) (node (node (lf 84022336846697872777953286) (lf 1597504) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 169328347856932) (lf 139103053717709) (lf 3408169)) (node (lf 12819112095) (lf 46734143692805) (lf 9076843046387410583718) (lf 3424599))) (node (node (node (lf 40133852209157) (lf 1884167) (lf 40133852209157) (lf 40133852209157)) (lf 8412526040113757855906) (lf 1958095) (lf 811091)) (node (node (lf 14161207443) (lf 11543371820) (lf 14161207443) (lf 14161207443)) (lf 12819243183) (lf 123709622493385) (lf 3293443)) (node (node (lf 84122774184073) (lf 15033983072) (lf 84122774184073) (lf 84122774184073)) (lf 1107989974220161190) (lf 53332690051105) (lf 3522869)) (node (lf 35736342700049) (lf 8412670172895966150788) (lf 128108474212521) (lf 3375461))) (node (node (node (lf 6198790635083801870468) (lf 10201194520) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127005875298467) (lf 696403) (lf 16712130743)) (node (node (lf 46731190509573) (lf 116560312827956) (lf 46731190509573) (lf 46731190509573)) (lf 35737416605713) (lf 104576584825608357357961242) (lf 3211535)) (node (node (lf 10404369013426501148690) (lf 138551887888456) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12148121757) (lf 7181475939) (lf 3522881)) (node (lf 1008894837687255184) (lf 99135754491495030974873608) (lf 8389501035) (lf 3424627)))) (node (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (lf 29140078370853) (lf 1925325) (lf 130307497500845)) (node (node (lf 1433759) (lf 123155772080156) (lf 1433759) (lf 1433759)) (lf 1044931881915941000) (lf 119311307415701) (lf 16846119099)) (node (node (lf 6641530511650192507012) (lf 12482797626) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959840787) (lf 105181121531399715726983196) (lf 3277083)) (node (node (lf 10537361557) (lf 16644833376) (lf 10537361557) (lf 10537361557)) (lf 565315) (lf 128108474179749) (lf 3490125))) (node (node (node (lf 13221798021) (lf 1105984) (lf 13221798021) (lf 13221798021)) (lf 125906229436579) (lf 15906480325) (lf 7449944113)) (node (node (lf 11879587985) (lf 123156577386536) (lf 11879587985) (lf 11879587985)) (lf 11068532859376786292772) (lf 1540282755513368598) (lf 25636585582)) (node (node (lf 711652314142883974) (lf 14227767360) (lf 711652314142883974) (lf 711652314142883974)) (lf 169328347742228) (lf 9298154428528259072156) (lf 3195179)) (node (lf 1318945) (lf 55531042021381) (lf 7047258185) (lf 3195229))) (node (node (node (lf 40134926016521) (lf 16912449543) (lf 40134926016521) (lf 40134926016521)) (lf 8412526040113757855876) (lf 53331750395921) (lf 2056439)) (node (node (lf 29138736029715) (lf 125355869110316) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 119311307448473) (lf 3416479)) (node (node (lf 7969714099905612644488) (lf 1884355) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1531963) (lf 12986944728738332016672) (lf 3473719)) (node (lf 87045020344130017658339344) (lf 8486430125394151096454) (lf 1925227) (lf 3506533))) (node (node (node (lf 15944059559941) (lf 125354526933016) (lf 15944059559941) (lf 15944059559941)) (lf 1384489) (lf 14698586323) (lf 140754200477928)) (node (node (lf 86321931657363) (lf 16644472884) (lf 86321931657363) (lf 86321931657363)) (lf 3288670225) (lf 68725987057755) (lf 3326223)) (node (node (lf 102815008776339) (lf 15034081376) (lf 102815008776339) (lf 102815008776339)) (lf 102266662387868) (lf 15772459235) (lf 3211591)) (node (lf 2886000675) (lf 119310502125765) (lf 68726792478765) (lf 3449251)))) (node (node (node (node (lf 1409359877) (lf 10470088732) (lf 1409359877) (lf 1409359877)) (lf 55528894308389) (lf 1925315) (lf 1135037413527748780)) (node (node (lf 1187857) (lf 138548935098396) (lf 1187857) (lf 1187857)) (lf 58827831877675) (lf 972894631594852500) (lf 208915598884972)) (node (node (lf 30238247673875) (lf 13893058618) (lf 30238247673875) (lf 30238247673875)) (lf 12148170899) (lf 139103322218715) (lf 3178789)) (node (node (lf 8117288054694580748428) (lf 138553766936676) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1614019) (lf 8707908163813707907236) (lf 3375445))) (node (node (node (lf 581639) (lf 1695751) (lf 581639) (lf 581639)) (lf 99517145063557) (lf 1695823) (lf 1657385143260479568)) (node (node (lf 1543675923) (lf 138549740404776) (lf 1543675923) (lf 1543675923)) (lf 15906218149) (lf 5973385241) (lf 17249042680)) (node (node (lf 18143619768329) (lf 2031680) (lf 18143619768329) (lf 18143619768329)) (lf 1499191) (lf 794719) (lf 3391789)) (node (lf 53328528793625) (lf 125907840344261) (lf 136904835916005) (lf 3408225))) (node (node (node (lf 92918464454789) (lf 94568200896536) (lf 92918464454789) (lf 92918464454789)) (lf 10846892702916925472774) (lf 5436416017) (lf 2056419)) (node (node (lf 46732801122323) (lf 100067638165556) (lf 46732801122323) (lf 46732801122323)) (lf 1450033) (lf 136904298930329) (lf 3547567)) (node (node (lf 972865490711117960) (lf 16913031292) (lf 972865490711117960) (lf 972865490711117960)) (lf 12819325099) (lf 141302345375905) (lf 3391803)) (node (lf 123705863954585) (lf 40136939708425) (lf 7181459499) (lf 3408241))) (node (node (node (lf 42334217805837) (lf 92369446043676) (lf 42334217805837) (lf 42334217805837)) (lf 10920940892388331929636) (lf 46734814781461) (lf 2056315)) (node (node (lf 117108525670547) (lf 12214362166) (lf 117108525670547) (lf 117108525670547)) (lf 97318457409704) (lf 68725718605853) (lf 3178773)) (node (node (lf 18143888236565) (lf 1884367) (lf 18143888236565) (lf 18143888236565)) (lf 138550546104476) (lf 15772442787) (lf 3408201)) (node (lf 11208532131) (lf 119310502125705) (lf 8389501005) (lf 3391869))))) (node (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (lf 8338730055520019054755) (lf 8560262138234951729288) (lf 59930162339885)) (node (node (lf 385041) (lf 10469507100) (lf 385041) (lf 385041)) (lf 128104447402121) (lf 12544200348022960848916) (lf 1007723)) (node (node (lf 99516071190661) (lf 116560447045686) (lf 99516071190661) (lf 99516071190661)) (lf 3959857203) (lf 53332555702301) (lf 3408153)) (node (node (lf 18143888187405) (lf 123159530176596) (lf 18143888187405) (lf 18143888187405)) (lf 105015844126878) (lf 13134568226422340206628) (lf 3162443))) (node (node (node (lf 4630814725) (lf 12080021511) (lf 4630814725) (lf 4630814725)) (lf 88253503491431971867082756) (lf 5436448781) (lf 7449960495)) (node (node (lf 3288604689) (lf 11274813480) (lf 3288604689) (lf 3288604689)) (lf 129205167038635) (lf 6376022039) (lf 16980599021)) (node (node (lf 2080563219) (lf 16644522042) (lf 2080563219) (lf 2080563219)) (lf 12550824083) (lf 123709890928797) (lf 3309863)) (node (lf 6375596059) (lf 46734412161093) (lf 9076870068535266394310) (lf 3539285))) (node (node (node (lf 1122313) (lf 15033491552) (lf 1122313) (lf 1122313)) (lf 125905692565637) (lf 1712335) (lf 1007715)) (node (node (lf 12013707411) (lf 11543273516) (lf 12013707411) (lf 12013707411)) (lf 7449468971) (lf 53332287332377) (lf 3227907)) (node (node (lf 10330573015638421454856) (lf 14227767363) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1396146124410372118) (lf 122610177917086) (lf 3424565)) (node (lf 35736342732817) (lf 125908377182341) (lf 128108608430249) (lf 3539297))) (node (node (node (lf 110511187435657) (lf 10201096216) (lf 110511187435657) (lf 110511187435657)) (lf 100617059377319) (lf 941365585509941392) (lf 1728691)) (node (node (lf 46730922074117) (lf 109963242962996) (lf 46730922074117) (lf 46730922074117)) (lf 35737416605737) (lf 6241869907) (lf 3195149)) (node (node (lf 50031738707987) (lf 125357748158536) (lf 50031738707987) (lf 50031738707987)) (lf 12550774941) (lf 9445746397715736690848) (lf 3440961)) (node (lf 725166411895472272) (lf 57729796874249) (lf 9224444023324234498218) (lf 3539313)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (lf 55528088969251) (lf 12175328519692063703106) (lf 139104127639725)) (node (node (lf 1695889) (lf 10469629980) (lf 1695889) (lf 1695889)) (lf 8560081976655523119240) (lf 121510330785941) (lf 16980599003)) (node (node (lf 117108525670533) (lf 16644489270) (lf 117108525670533) (lf 117108525670533)) (lf 3691405347) (lf 68725718556701) (lf 3522841)) (node (node (lf 10478164982626875818004) (lf 138552693194836) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 175926222913568) (lf 128108474425541) (lf 3293515))) (node (node (node (lf 13221568645) (lf 12482723847) (lf 13221568645) (lf 13221568645)) (lf 125905424130211) (lf 100344827939109294114897932) (lf 7449976937)) (node (node (lf 10805715081) (lf 11274936360) (lf 10805715081) (lf 10805715081)) (lf 1417261) (lf 12617996333166321254422) (lf 16980484317)) (node (node (lf 87421443301523) (lf 13422362688) (lf 87421443301523) (lf 87421443301523)) (lf 169328347856916) (lf 121510330736797) (lf 3424553)) (node (lf 10671579287) (lf 55530236715013) (lf 9076870068535266164902) (lf 3490135))) (node (node (node (lf 40134925950981) (lf 1884295) (lf 40134925950981) (lf 40134925950981)) (lf 8412490009117514285188) (lf 1712209) (lf 811059)) (node (node (lf 7748434236364146507923) (lf 13892943916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040468655) (lf 136904298930389) (lf 3326211)) (node (node (lf 119307280507029) (lf 15301640259) (lf 119307280507029) (lf 119307280507029)) (lf 1107989974220161174) (lf 12986944728738600517712) (lf 3359031)) (node (lf 53328528744465) (lf 1630279) (lf 136904835670185) (lf 3391845))) (node (node (node (lf 7379382255801213173892) (lf 13892780056) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 127005875364007) (lf 6107603027) (lf 16577781943)) (node (node (lf 46732801187861) (lf 123157382692916) (lf 46732801187861) (lf 46732801187861)) (lf 4362477613) (lf 14967070931) (lf 3244303)) (node (node (lf 87421711769747) (lf 14227767375) (lf 87421711769747) (lf 87421711769747)) (lf 16980025517) (lf 6778806307) (lf 3547567)) (node (lf 1335331) (lf 99135754527523827993837576) (lf 7315742765) (lf 3506547)))) (node (node (node (node (lf 1597603) (lf 10200743943) (lf 1597603) (lf 1597603)) (lf 24741763391493) (lf 1794255) (lf 139104127393965)) (node (node (lf 1695903) (lf 125354795368476) (lf 1695903) (lf 1695903)) (lf 1400875) (lf 121510330671253) (lf 1135045110511911098)) (node (node (lf 7822122132367603810436) (lf 13087752250) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12282405043) (lf 105181121531399715726917660) (lf 3326235)) (node (node (lf 10805813397) (lf 138553498501216) (lf 10805813397) (lf 10805813397)) (lf 581699) (lf 130307497435301) (lf 3178833))) (node (node (node (lf 73735) (lf 1597575) (lf 73735) (lf 73735)) (lf 99517413531813) (lf 13758931085) (lf 7449747505)) (node (node (lf 14027071633) (lf 125355600674856) (lf 14027071633) (lf 14027071633)) (lf 11068532859376786292748) (lf 1777753) (lf 25636585566)) (node (node (lf 819742003734659206) (lf 15033172032) (lf 819742003734659206) (lf 819742003734659206)) (lf 12148170917) (lf 1826911) (lf 3244331)) (node (lf 18144022470681) (lf 97926090784102505085681668) (lf 7047258153) (lf 3277149))) (node (node (node (lf 40134926082057) (lf 16912539772) (lf 40134926082057) (lf 40134926082057)) (lf 1368103) (lf 5436448785) (lf 2023651)) (node (node (lf 46730922074131) (lf 15436447788) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 136903762026649) (lf 3449251)) (node (node (lf 972865490711134356) (lf 2031683) (lf 972865490711134356) (lf 972865490711134356)) (lf 1414197357163462698) (lf 12986944727638820388896) (lf 3506487)) (node (lf 87046200935750735069642768) (lf 1035941177349128326) (lf 7449976939) (lf 3539301))) (node (node (node (lf 24740957921293) (lf 15436283928) (lf 24740957921293) (lf 24740957921293)) (lf 26940786663461) (lf 14295916691) (lf 140754200477912)) (node (node (lf 99516071190675) (lf 138550545711156) (lf 99516071190675) (lf 99516071190675)) (lf 4362477585) (lf 53332555816989) (lf 3457297)) (node (node (lf 120409073868947) (lf 15301640271) (lf 120409073868947) (lf 120409073868947)) (lf 138550948823212) (lf 15369789603) (lf 3227975)) (node (lf 6644097059) (lf 128106595147973) (lf 8389501029) (lf 3187075)))) (node (node (node (node (lf 1409392645) (lf 11274616839) (lf 1409392645) (lf 1409392645)) (lf 55528088969221) (lf 1053962173398220994) (lf 1957999)) (node (node (lf 5435957261) (lf 94569274638376) (lf 5435957261) (lf 5435957261)) (lf 10994736874783114616866) (lf 990909030104334484) (lf 208915598884956)) (node (node (lf 1677910035) (lf 116560715481146) (lf 1677910035) (lf 1677910035)) (lf 12550856883) (lf 139103053766869) (lf 3309861)) (node (node (lf 1302559) (lf 2031846) (lf 1302559) (lf 1302559)) (lf 1630403) (lf 1044961022799544484) (lf 3391829))) (node (node (node (lf 1122439) (lf 1695879) (lf 1122439) (lf 1122439)) (lf 125906229469349) (lf 663631) (lf 1657385143260479536)) (node (node (lf 1812111379) (lf 98967589650476) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 6510288969) (lf 17249042656)) (node (node (lf 18143619751945) (lf 16912449600) (lf 18143619751945) (lf 18143619751945)) (lf 170427993702438) (lf 6510338079) (lf 3457325)) (node (lf 53330676293663) (lf 125908377215173) (lf 128108608659657) (lf 3440993))) (node (node (node (lf 92919001325701) (lf 98966247473176) (lf 92919001325701) (lf 92919001325701)) (lf 10846928735012479320070) (lf 6510223377) (lf 2056403)) (node (node (lf 15944596496389) (lf 102266661453876) (lf 15944596496389) (lf 15944596496389)) (lf 35737416622125) (lf 136903761928345) (lf 3383707)) (node (node (lf 1269787) (lf 13422420040) (lf 1269787) (lf 1269787)) (lf 9224227823600260169882) (lf 9445746397716005191888) (lf 3522875)) (node (lf 88521223381137) (lf 44535120453641) (lf 16040960235) (lf 3441009))) (node (node (node (lf 9887652997286160605188) (lf 94568469331996) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 89464347790445215167578120) (lf 51132995510293) (lf 1024123)) (node (node (lf 117110136283283) (lf 13087719478) (lf 117110136283283) (lf 117110136283283)) (lf 97318457409680) (lf 53332555767885) (lf 3227927)) (node (node (lf 18143888236557) (lf 2031695) (lf 18143888236557) (lf 18143888236557)) (lf 105015911309487) (lf 1876069) (lf 3424585)) (node (lf 11476967587) (lf 128106595131529) (lf 8389500973) (lf 3416479))))) (node (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (lf 1351717) (lf 8560262142083443769480) (lf 68726792233005)) (node (node (lf 9961593105864873607174) (lf 10469531676) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 128104447385737) (lf 12544200349672429617172) (lf 1007707)) (node (node (lf 117108257235077) (lf 123157516910646) (lf 117108257235077) (lf 117108257235077)) (lf 3557187619) (lf 68725987057693) (lf 3424537)) (node (node (lf 51129505521685) (lf 125358553464916) (lf 51129505521685) (lf 51129505521685)) (lf 175926222913568) (lf 13134550210374361710628) (lf 3195211))) (node (node (node (lf 78582687194285503361908741) (lf 12080701492) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 88255274378863047984037892) (lf 6241755205) (lf 131407344877774)) (node (node (lf 5436088337) (lf 11274838056) (lf 5436088337) (lf 5436088337)) (lf 102816082649251) (lf 5570617367) (lf 141304224653533)) (node (node (lf 3691175955) (lf 138550948364346) (lf 3691175955) (lf 3691175955)) (lf 1482805) (lf 139103322218701) (lf 3326247)) (node (lf 6375596055) (lf 55530505183301) (lf 9076870068535266394278) (lf 3359063))) (node (node (node (lf 22541129293829) (lf 15301640199) (lf 22541129293829) (lf 22541129293829)) (lf 125906229436549) (lf 1695943) (lf 1007699)) (node (node (lf 14161191059) (lf 13087637548) (lf 14161191059) (lf 14161191059)) (lf 7449468967) (lf 48933972287513) (lf 3252619)) (node (node (lf 10330573015638421438472) (lf 14228676692) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 105015642742935) (lf 1843297) (lf 3473717)) (node (lf 53328528777233) (lf 7822338331541218279556) (lf 136904835899593) (lf 3228003))) (node (node (node (lf 110512261177481) (lf 13087473688) (lf 110512261177481) (lf 110512261177481)) (lf 127005338443943) (lf 1008921229322190992) (lf 1126035161941164210)) (node (node (lf 46732801155093) (lf 12080242740) (lf 46732801155093) (lf 46732801155093)) (lf 26941055115281) (lf 6241869851) (lf 3244301)) (node (node (lf 10404224882845128286226) (lf 15436677192) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16980074669) (lf 9445746396616225063072) (lf 3473729)) (node (lf 1008894837821505688) (lf 99135754527527676485877828) (lf 1941613) (lf 3359091)))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (lf 29140078338083) (lf 1695949) (lf 139104127590605)) (node (node (lf 1302663) (lf 13892812828) (lf 1302663) (lf 1302663)) (lf 1044928033423917192) (lf 117112149942421) (lf 16980598971)) (node (node (lf 117110136348821) (lf 138550679928886) (lf 117110136348821) (lf 117110136348821)) (lf 3691405331) (lf 68725718491165) (lf 3195163)) (node (node (lf 10478164982626875817996) (lf 125359358771296) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 175926222913568) (lf 130307766132933) (lf 3342667))) (node (node (node (lf 11074183301) (lf 12483354682) (lf 11074183301) (lf 11074183301)) (lf 99517413499043) (lf 14027432133) (lf 7449976913)) (node (node (lf 11879456905) (lf 13892911144) (lf 11879456905) (lf 11879456905)) (lf 26941055131685) (lf 1540282755513466902) (lf 1153060609606910172)) (node (node (lf 100615582834835) (lf 647232) (lf 100615582834835) (lf 100615582834835)) (lf 1387137825643986964) (lf 139103053717661) (lf 3457321)) (node (lf 12819095703) (lf 55531042086981) (lf 9076870067985174806694) (lf 3539287))) (node (node (node (lf 22541666230281) (lf 2031623) (lf 22541666230281) (lf 22541666230281)) (lf 8412526037914533249156) (lf 5436448841) (lf 679987)) (node (node (lf 1220629) (lf 116559775957036) (lf 1220629) (lf 1220629)) (lf 11745452199) (lf 123709622493337) (lf 3350935)) (node (node (lf 88520954912905) (lf 15302418532) (lf 88520954912905) (lf 88520954912905)) (lf 1107986125593821334) (lf 12986944728738600517664) (lf 3408183)) (node (lf 53330676293657) (lf 12027628456416746422278) (lf 1049465172316979368) (lf 3424613))) (node (node (node (lf 7379454313395251101828) (lf 116558433779736) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 6715398561535624495238) (lf 5704933395) (lf 141303956185305)) (node (node (lf 46732801122309) (lf 125356405981236) (lf 46732801122309) (lf 46732801122309)) (lf 35737416572945) (lf 1810525) (lf 3260687)) (node (node (lf 102815008792731) (lf 14228774996) (lf 102815008792731) (lf 102815008792731)) (lf 16980025501) (lf 13060772240729089523746) (lf 3178821)) (node (lf 2617548835) (lf 99135754527527676485877768) (lf 68726792478821) (lf 3539315)))) (node (node (node (node (lf 873787397950718084) (lf 10201653272) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528357437477) (lf 1925327) (lf 1135037413930598572)) (node (node (lf 1695919) (lf 15436316700) (lf 1695919) (lf 1695919)) (lf 32438747504683) (lf 990910679573217476) (lf 2072701)) (node (node (lf 1237015) (lf 109963645616186) (lf 1237015) (lf 1237015)) (lf 12550840499) (lf 105181121517887267174711324) (lf 3391773)) (node (node (lf 14832378013) (lf 15436906596) (lf 14832378013) (lf 14832378013)) (lf 680003) (lf 1062977070778040516) (lf 3244369))) (node (node (node (lf 188423) (lf 13422362631) (lf 188423) (lf 188423)) (lf 95119098552453) (lf 15906611405) (lf 7315529777)) (node (node (lf 14027202705) (lf 15436415016) (lf 14027202705) (lf 14027202705)) (lf 11068532859376786243596) (lf 6510288981) (lf 25636487262)) (node (node (lf 1253401) (lf 15301640256) (lf 1253401) (lf 1253401)) (lf 12148056213) (lf 6510338139) (lf 3309867)) (node (lf 35736342749213) (lf 97926681079912863791333380) (lf 57731139051561) (lf 3318163))) (node (node (node (lf 79790579942186610048679940) (lf 85772107743256) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 30239321546787) (lf 6510223433) (lf 2023635)) (node (node (lf 29139004465171) (lf 16644407340) (lf 29139004465171) (lf 29139004465171)) (lf 16040583343) (lf 136904298930377) (lf 3482023)) (node (node (lf 972861642219094152) (lf 2031811) (lf 972861642219094152) (lf 972861642219094152)) (lf 1414197357163462682) (lf 141302345474257) (lf 3522871)) (node (lf 88521357631641) (lf 1646665) (lf 7315742763) (lf 3285391))) (node (node (node (lf 42333143965709) (lf 16644243480) (lf 42333143965709) (lf 42333143965709)) (lf 22542605918217) (lf 981901281160872082) (lf 136905708339416)) (node (node (lf 117108257235091) (lf 102266795671606) (lf 117108257235091) (lf 117108257235091)) (lf 97318524526761) (lf 68725718605909) (lf 3358995)) (node (node (lf 981871590655615122) (lf 15302516836) (lf 981871590655615122) (lf 981871590655615122)) (lf 138550948823196) (lf 15772475619) (lf 3260743)) (node (lf 3422904355) (lf 110514274869385) (lf 7315693645) (lf 3219847)))) (node (node (node (node (lf 4630618117) (lf 11275395112) (lf 4630618117) (lf 4630618117)) (lf 29140078338053) (lf 1679437) (lf 909419)) (node (node (lf 2214731785) (lf 98967321215016) (lf 2214731785) (lf 2214731785)) (lf 96218878664867) (lf 990910679573102740) (lf 1711436586065690716)) (node (node (lf 30238650343447) (lf 123157785346106) (lf 30238650343447) (lf 30238650343447)) (lf 12282388643) (lf 121510733455517) (lf 3211559)) (node (node (lf 2214846491) (lf 16913318012) (lf 2214846491) (lf 2214846491)) (lf 1728707) (lf 1062975421309026468) (lf 3424597))) (node (node (node (lf 1237127) (lf 14227767303) (lf 1237127) (lf 1237127)) (lf 125905424130181) (lf 647239) (lf 1657385143260282928)) (node (node (lf 1812127763) (lf 100067101294636) (lf 1812127763) (lf 1812127763)) (lf 3288719403) (lf 6510288921) (lf 3162371)) (node (node (lf 10330320810210796666888) (lf 13422362691) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 170427993702422) (lf 6510338079) (lf 3522861)) (node (lf 18143888220177) (lf 117111478853765) (lf 128108608659625) (lf 3473761))) (node (node (node (lf 110511187370117) (lf 100065759117336) (lf 110511187370117) (lf 110511187370117)) (lf 96218610196643) (lf 101553310987325458780586000) (lf 2056371)) (node (node (lf 29139004497941) (lf 12080119860) (lf 29139004497941) (lf 29139004497941)) (lf 35737416622121) (lf 1117015867454554312) (lf 3227913)) (node (node (lf 32437673631771) (lf 13893173320) (lf 32437673631771) (lf 32437673631771)) (lf 12550840493) (lf 8302034753247350751392) (lf 3350935)) (node (lf 123705863938201) (lf 57729259986953) (lf 16846282987) (lf 3457393))) (node (node (node (lf 9887797112474236461060) (lf 98966515908636) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10920940888539839889416) (lf 12544200349672429731908) (lf 8389615723)) (node (node (lf 86321931657349) (lf 109963377180726) (lf 86321931657349) (lf 86321931657349)) (lf 97318323159184) (lf 68725987057749) (lf 3277079)) (node (node (lf 51129505521691) (lf 2031823) (lf 51129505521691) (lf 51129505521691)) (lf 105015911309471) (lf 59930162520101) (lf 3457353)) (node (lf 15235063971) (lf 8560262142083443769540) (lf 7315497005) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p2376024 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12025aac25505012d4e34d8b519442190a5a7c26114752d36091833e969717242ce4a87838615523e8ca870fa12cf62648b3c96431324590470d8bea1a6a383c7f30e0d1b6e36d870c8dd71bac04349af8e86051a36ec6dd024626ba5a4c5c10ce11b5e36b872e8f2b021c3ca87f50dd12d1e4df838c968b09a45894b4384d20d2a5a0c1c301c214042aa84810c6e192c2c2472d8fe61cb259fc283071e27364e6872c967b115c2aa4b3b94fa120a59cc789081929860e0838a93f32984595479d93f21e7259bc4dd0ced2cd61d485b30b112cce2da804505052cc626281cf02812cbe2c3864b09052cae2618b2a965b0ea45324b2b8752121a590c1c316412ca61788a9e964f135c592c5c70ce12c8e2638b2180aa051a58fc4db0ce92c762df85989637039c2414b1984c20d2a58bc3c30b3d2c5610a82828f171ed4364c40d0d921e2a385c7c30e1526e632d857313721aba1e0c3c10b392c4e1a7811716230504587c387161b27343834b09860a27a211fcaef047e2c22585c315069d2c2614785990b3a10cc01683c693e3076c4f84b078b72115c1f74b0185da17f45804b058b621624110821b11aa170c44e4b038b7e0a2a580c68315ff1a6c4ec8388868300dc01c834095fb0d6c1bc4afb8b0a191434d4af98c92291a4e9c30313a505de333835d08e606b40bb4af7839e28b6516869a95eb148c266849e8f4f039c199425390121e9a125c24b0012094a579c5c90df708fc14740f1800603c435f87f50df52bc62b883bd0b7a1672577c23f078a1672576c9e315bd2bae23984968bbf177c3334ae984d216aa573c10709352b961dc84968f0b02cc16680988d831b043c2840c95c70c141954ae187aa17141e84adf8cfa1a6a0f5c7f30ffd079e0f3808903d50286050809f071d2b7623584ae95b7039c263832d0c9e120a56cc68906a92b5e32486b4938b19143248587138a0caa56ac8f304362662569c2d5059a0a42568c7ff0f3f1fcc3cf455b8352156a567c6490d392b361de859682e305c45254acb8aea16623c3c78708192b2626886768d9f1b3c3c74ac78a761ad2562c76115871a24403c53b0dba201c35a4ac184ca0df41a44abf8b9a295a55ec30306612aee330849888c311842b34ab994321fe255bc53b0aa52ad614881fb05252ace27f85549563169c49c4aaf8b9a2a9a556c26501312aa626a8aa8955727dc2414aa98206055a553c66b0ced2a9652f8390951b010c5464aa38ae2165a550c6110b311c5e3fe8716953f0e4454eca5f06652a6e21984310d5d2a66134828e94a7136c5294a9794e6101420383bb08cd1dde3eb8776952b19f4301869a95271434548c6830d392a3e25a8a64951b19dc545c66907a92a2632a85988ab7156c0f44a71856e29c434d4a878fc22002542c3bd0b392a0e11482f704be0a32540c261063e0d3a53fc39b073a101253ec7d10fc21e821a8c65906a129ee130831f069129e61658a778356026253ac6d70e8d29ce2228447080d29c6400873d8fc21cf2537c6430b1229b63ed8a6b8ffa1f32534c47309310f2e2038405085e0f2a36ac6d50f79299e33488b6949b19842ba8a4d09352996235848294c71fdc387473b8ffa1cea530c5551447288c3ce49db93b61f3252fc1e10ec529763fb873294b70db44644a5993b61c5a369c7cd0da61f6c3214a5789ba19e24a3c947002d295626b8a538d7219e2528c3bd0b2e198424b4a4f89ba134c4c54a4d81ee005a525c47501991f3e3f987ce922b245441780169493172c11e828e8e471f5c3914a47941a0e22522c66b0ce9290e33485bb0ce129062e48678947f28643dc4729939e1ca23a6c1410e9a20243814a3d810e103437587f70f0d28ee1a5834f035e04ca51cc659067128d651a874c946f1984245859c946b1b743b0838a9467149424c4a31899a148c24c4a2f8cd216ec3394a2d93b20e424e9c9d3071128ae3b487c18f861f02514c66f0b26126a513c4d50ced28962a787fb8ff6288e3fe87ba9443275c3ed4a1f94321f62506c6b313fb27f4403476b8ed6283435a47578db61d5a50ec5c90b31286e28081c90a9d28664048806942f0c541a64a158d1e199a509c5710b7e169a508c53b0a9d283e0e08390941b1b6c4094a0b8ae2169a504c80d0ea31fcc3a84a07862a09a41a585ab0b5a15dc16b8628940b12bc501c80d14031fcc3d549ff88e6199a4fec8090ec127ee36d874a8e871d0c4fcc7fd0e091f9e328869d0fce20243fc49f78db21d224fac0f708ea12624f9c50d0d3927c60f1809893df1f9c32849ed840e16624f5c7790de7021c36786f293d3084c19549e784420caa4f2c21b0655278e4d987fe8db31b643d149e1860a0cb24efc46b090127764ec838a93b71ff43b149d98ec6275e3fe87fa93ab135433a49d3867a27463b089cf90121d324e6c7f30ec9272e0c8818d00f205840af89c98006021c36187f70dd5271e37386c780061b1636386c4938b1d1c4e1c7e10fa12706181832c937f1b6c3b549bd8ec626ee3fe879c9373146c293841c936f000c20686c50fe21e224dac5230d5d26ce36a874493631a0c34d49af8e9a0cfa0f0c7fd0e8507660f081d9013126b648b8921123a0ea423f441b8836005a29ec1290a7a26ae257864f067d26a622885050aa913d627a85370a9d269e1de8496934b235c4d1c2ed0711) (ReplayFast.packedGroup 6 0x1dfc3e0895310ea292c4388501039226a42aa854f0d122b6429f85390d6611742ec8a3c97832eec4608bbf86162ef64e88a609777070407082e517730e443b28707024605025dbc5bb0ae22eb62ce8599175710cc1e34ae181c207045454a8d87222c340a34a8b87161d843b289cf0e0e05040a3804900aa013c49f895d122e254c1858a7f04ae0cf2525c6690d72159c3388a43089a16c443985f90c85281e48e886f1162241444888cf12ae24ca4adc2170505255e0e082e516cd254e1858259067906b645688a7139103260d680c90269253e32e84989297263c1088947929225c442189c892830b8c2f58a3c9257045c5d542a1863a0a841148261040a19541a7834b02620df404c806305f20a22096c0f7025e04b40a88ac100c6026247ec30310720cb4471c1e10e9d231e2b9866691530c1c18486c691130c9452541738bea22d2096c32508ea04b40b980cc90cf1a8434d84fb0a1e19fc59c48418cba126a41ec87b0436225241cc303067d20d6181833c8b5316a432a85ac901314ec5c447fd8cca0c8c3fbc39b09391c6e35f86c70e362ce430082268feb19b450347f3888e2a3200bc845002d1fa642a87e88fc3205c3f047df90a21f7a3e4c82b0f911f0e41987c28f6f209c3db47f19082251a3d9c84d0f651ec640d87b08f5b21243d64793903e1e4a3c8c8230f211d7e41c875e8fdf111c570441d907a10721cec04307391fb616b8bac8fd7111c54543d5888e0f521e8c44707a10f4e22383d2879f10fc1ca83ce883b20d420e4015802a1072005c00b0839004e009841c802f252c00b47e992b6005a3f0c867002d1f7e4ab80168f9323f400b47c39256005a3dbc8e3002d1ece4a980168f63222400b47ad929e005a3c9c8a9002d1e4646380168ebf250400b44198832005a1cec39d002d0e7e1cf801687370e6c00b43a18742005a366c75f0d991c9e3af87268e2b1d7c38a47018ebe1c02370c75f0dc110363db840c810f1edc04340038f6e000a390c7f10e411bf63f886fc8eeb1fc43ba47878fee1e1a361c7f70d851db63fb87b28dcb1fdc37246d18fea1b42398c76d0e611cfe3b6873e8deb1fcc37a477d8fe61df2378c7fd0de1009e3fe80268eb71ff43ad46ed8f861bb2374c7c30dd11e363e187ac8f031f0c3c040a98fc202a23bfc7e10fbd1be63f0877e89d7202427540c190120302328c7ed0ca11bde3f786508deb1fac32846f18fd219422b7c7c90add13ae3d884ea885b1e4421646ed8f2610b2206c78d0819030637b80c08dd31be406040a98dea02a2043c6f1010d1b4637480868d971bb404340278da2009a001c6cb00051b363668002975b17743144b41898a2d025afc4bd175929fe01b8b5e847f002c11f4a4d874229321e5ca7f079526e61d089b8951b0e74546459b8b7e166a570c39d15c12b0618e8ac08ab702d42ad4bb586160cfa524c0691491097601c825c825700dc095425b8072096a2b7c3990add0ede1c983b6876b0e4c1da4059806a016202bc03500ad0f3e01d83ce88bf10f422f4a178cd6285a3c2c44b0f092a2e1ce8a8a878f0e6c1e3406f807a01ba035c03d00d501b601e806c88cb11142324467888a119a099c03f026504d601f813484df01041374271808209c223bc39f08ed0f261cd83c88c4f112c3134629889618a2315c44b0c551516224854487ab0e741ea43d1873a0f421e9c39d07a5053e01e814e8f8f112422287c68ddf1bbc04347458a1a1d125d9c309060e086436346c38d86000a02dc05b051129e63ad87fd10151f1e2af89728f1310342b787890fe21f1a3aec76d0eb927be1ab87410eb320243ac40b3816629e239cc64d0b091cce326832e8e1f0be404c46c5901227ba1c1c0db13910a8e1518204870305a400186c50e21024e1c1809307011b3e14e840d0d9e1ce2000c7f70e1e1ccc0b4800105392d6e5ad832c96af2d5c34e4bb190b2086c43947cd8ffa1f342c44baf8a86150451e447b88f611fa38cc719010d2eb62a683d909552eae0678152975318742d741d3810e074c38cc6e90fea1c625d3c2390b411d1607687448acb11242228564974b19f434e4533881e105429947d78d821dba377c7d70ddd2e8e10d88d297430e8c22683cd08052e7e29d891e8e971db4181874b06592e76197872f04f511ee325847b0b0d166e11c85710b352e6e22584470b592ab61a6834b02622ab25cbc3cd172d07ae33e81ea973318743594b9787460ffa5cac221042622d25c9c041008616b25c8c46b09612e3e0158150971b115c32146fb8ae21692030c0610df51d1619681eb8e8a07ac34e4b8b854208125c4c67d0d691afe3fa86bf00051dc63f887708f57045c1e684b08dbf1fc436f47a38f461f0c401867d0d311b5609181c3095e153c36a87aa829f02b4014814f00d92e1e1968b8593ee12023c7c78f08192e0e26280e716f52e0635e867496ff086c2da828296fb2c3c0a24b7b828e1d0c1964b798a5e12625bbc5250996127a53bc34f069a0b4c53b4b7596d22b4434e4b738672199424d4b718c92193434f8b6f8fa216125b6c46b09720ea42418a7d0b052dae26e85cd00d210125b4c4ff09012d9e185838713a327445a64b6589ae19e25b1c64709012d86181832a96bf047c08d89c8957b086c55e4b5d865e2d6e327848094eb1e9c397ca750e5d2d6634f8b5795a2)) (q (ReplayFast.packedGroup 6 0x221261ac4c501c2140424043f387e619a4335890a87e70b4c61a83f305e21ae41c4876114322eec4c843f385e21ae41f982070d521eac6208c3a8f5715c42dd859887e70bc41f982f118861ae461b8c3f0b8219dc25a831507121d843b2825314321cb42358689158e1acc4c7861d0b6a09ec12a834f0f5616a2622c36d049930fe35c8c4112c50fce35c85bb187e16ec33b83890ec2286434485710d52165c1f98b9997321692621c6b911da3106344853b0ed71dac1c44c3f89c219da61ec36f112d30ee476898f042e30e61b688d094b723944b2821714b530de17880550b720a0c36b8767071130d617886b9120e30ce0e78bef8d122fbc1c74c318b4a16ac16a86288dfb0e8c2c342d390c21bf41694c2f81b603bc4db4bff85e22ffa616c6b11857280c2554a6f85d217e422b8a6e985313c427e878e97ff300457147778bce1bfe30e863c87070744105821907051bf6182886305e20e245ff876303c22b8c43a820717620c4e2b885bb15410b4e42f885d05a619ac33a877710e2135c434846b096a0c4c37e8873145e21d237ec3a90dfa1bfc59a87d50fa61cfc36c848308fe0db41b7885b10ae062c15b47778ce619d42a384e10b8221d2189c2e906251bfe10b83128dfb17e4189c36d10b50b4e42f83150cd6218435c886310e21a2423584b70a761ad44098811101e1d743c687c10efe2b742558117069a0d3c1698385033a0bc4344886b102a0c4c09586ff0dfa1ddc1e785b908ae154c32081d10c461b2a189c313017e0d5a613c61f0f0d1b562e086768107020c36a893c984b1b2c3ba83ce98471df43ee4c218b6e0ea459746d581061b544884bcd80162f3260fc5c10b4d1b5604186d512752f8e0058be2983b14e429f8a3c9837013c0e681469833204c3ab8b4c982b01542dc828294ff051c0a0804f14fd1b560418863182a1b52173c2e700ea0ada60bc74f169930564998c1381ce304609188fc981f11bc2404c0d943e190a603c0150026002c3db46d5981224d4603830b0d1224cc5a688df0ea2203435a85350ac20dbc36a4c0b802a004c00587c2980f0c2c6038bd898130c2c603c689169a30163a8880d158d2fee12c8623067a2b0e50486b286532b0c3a0421586da23ca041c2150606020c4c68879124e039c5fd89e081070c0c041891d10c20ca44608bfd18070b94600c1e10ec60e22194c30306e22ff444181e1038202163b1838a81070c0c0428bff17f62ff441f894512da233c40d82130ec20ca44e787591432037c071808297ff216c5fcc81b0ec607844f4408586060ab45fc837117f62ff444880df065208640424bfd81ce0cb25fdc6dd0e812fe6181886f06e2215c076832d17cf07845e3c76317870bc41c44215842a249c47a8bc311b22f1c43c4083976a046c0414ae18bf22cd2041cbe701062b825fbc5350ac12f0e185887906d62ef444d4215842a0dc45e14bf588a228f2042c30b107e25144b6889114c21a243b089cf0eb228645da8ae1067a2b64359811b010a095c2ec8bf380061cdc14e4bc39786085240bc6691691085610a881717e30dbc46e4817902e0dbc42e481786160dbc40b88bc97771a245634a0785e20e3a411c30b1699206e1728388902f0b944e842158676281c10a88231036205c25d8bba95c30c2c5708bb497872f0c43c836d10b92fbe403876097db005400987e097872f0c493836d11b92f3600a801312292f0e5df887f06da226a583c01500261ec2570cbd50679292e02a84c9160d085610a88a3114221ec5e188a4842b292c503821511ae216c45f88c310fa038425a8ae114c2135c3b288d10e0e048c59842159496281c10a890d10be220447c8bc581c212d417281c107221d943b487070f82051c02a88ff09ae2f3210aca4b140e2f14430885710ee218c17283890ed21f0425a821509ae21c45f0c5010392284210ac30b05ca0e243b089cf10ea19a41e8846b067a09545f0402781d601e41d5804d042a009a5f0ca190d121acc30e85af0ad21b125e2ca07178a1b5449d4bd584b22f8236ac911096a22145ea84d708d624d4280853b0da92f5607084b517a92f161728bc5124a22645f5c1c116cd2f1617284b5178a135c5dd88831126073c5b34be983822ee25e2c2e5096a2b845e2888297cf0c2c3448ad906ae1ad414c8bd789d20e02525ca071496218c45288f909762f5a5f1c01500261f7a5ecc6b912692f5e5ec8bd712752f7e14b89c897af24445ef893d0d7224a44978885126a038428081c317ae2f8c5f2c5c112712f8e0228be5139e2f8c5da4be58f361ee42438555074611342044be3809e012418589cf067a254c5f0c25714fd2f7e33a8bdd8cd224e25edc5f9126d2f5e0918bd697b3244444280e117ab048c5ea8703028601544964bd582462f525ebc1430e062f564e78bb497a70ba43214bd18c862f3e39687dc9497281c52588bf121a243c450885f11ee220425d82e503820e443b487c10ec228645e086b9179b241c2808a1097831a2435a85350a7615844834a4b9782292c25d885897970bb43214a4b949612ec42d4a4b85ca12ec43c887707121d9c3bf887514962f2625b887097832f0443e888310ae21ec5e3c2e5178b0c2c4e8c9d107112f065e088a317872efc42c4bc19782216c43c886110ca2054435887705ca0c2c1c487610ece1da44e787591432) (ReplayFast.packedGroup 6 0x17e410b8643056e01c42c443f3921a0c544be884f12aa1abc1b6836f0bce24ec46b889905e2070407083910ec61d943b387170e761cb43bf83f3133216d410b863d05ce0adc159827b058e01ec14c829b04ba272c38f84f90f0d0fce49d81c101c21abc4bf860f0c122f8c4ce893b05e20e443b28707164625a43b08a19188615c42de866709da1a245dd86b3132618742b0856307f2169208cc11912750eee1dd85bd0b2d01c603883a3089a10e208cc877121a24944be884f1316255417883f3133216d41b688d7103617e410b87630eca1d9c3b4873b14d61cb43bf82b7056616142c4827b0c86109404e8299052e193432583b304ba1c7c39286e50d86021c03f80d10231316e1d78a3c98b3161413d856904aa169a4f6ca1f0c790fce43b898b06da235c40d87650e0e0fcc1b78899038203845918c5712d10fce4c5887713da081c35483f30b3127b61788c4310361d943968c1512d227b462bc5bd1339310e336899c93db206c3b189bb062a1a8c354836f113203844ce85710b2e199c1d184690976120a1f9c57113390b4e04182d3120a0fcc499891d10de23ac18282f113da233c584cc0113d12ac6521898893db0dc444880df0382310a3ebc313130d0fce48e886f07e60db4467866b0cea12d433985b106de0ba4499889103820e443b287070e5a2c4c02a89610b822622374c7d707690fce35c8933189a2612169c08305a60fca360c5870faa1f4c4fd86d9065e193c58d446185622b621dbc2b7056601fc14d86c10dc50b4e16989ed08c20edc17488c2876f0b4c0738b0913da11843748ba306661d1c36b8ab1076d2e8648b8b9d8b82248a558cc5b126d1ba65848461076e16ec37482e911a91ba61db85bb0dd21cf610988d48dd30edc2dd85c701ce1ba448b8c150e56078419946e9860a2ff43a386d7182a259a1dbc0e718ba084c1db87a70e8e270c3bf8911060a0ba410988f9126e19ac2da85f90c7a16145ce861d0ad2095455843b7876e1b9e5d086ae876f317417482130bce1e9c3a386d70e7a0adc60a83b68233058408c86e8876f315c62e82130f4e1d2436c870b0afa039c19388f906e619ac0bc8671096a135c49a846b18362c6c62c801f08520edc3b886e698bb302c45f4c5791fe302e33586729743194c3394b419262302a230cb0901ce31742d88ba106e224c44888937110a0c1410d8bfd0e921d1c36c87c10dae270c62d8b41126a315c2f386af0d161a34631892d09ae11846054c57966a315a632c5af12f531760738c5d06e223e44888937110a19ac182821b0ce22ff425a87490e8e1b644e18c21125a135c630893498bb1844357865b0ca624442cb8671060a0e8c25a8c5d17f9318e2638c20810b27840f0808498c311ac61a4b0780162c1a5d1c213174531762358b0f8e921b6458d49ed85e227b45878c5d1242086c60087a6961f16c417880e70b8e317448b805518c20dc444181c1161e2c8a4f6c2f11612039c4f68c63039e070462e88f7123e2484441866b04360dc433888c109ae1e9c2fc89170e8e270c59a4c639886248410d8a9e93db0bc458480e713da073c0e08c5d11ee247c441866b0ce2135c48b80550b720dc4630c8c104261e9c62fc72f0505317617880e7104d316658d801f085201fa629c213182927b66218c530c221abc54f865b13d9310e55289e09613310c47c891116120ba4461830508d63162584c30501ce2c245d0893704360cbc3a386d718b72dfc02a8c5797ca24b25d0c5bb12712e0e2788a3c96130c143358bd9098a11ac29d8c5718b2230c5848b830e821d24022805504a61b643e0892d09562c6c5d0855298b32f641b8888517fa27dc61a4c5797b214ec23583050d1213140e1888506e2230c584874104a62864362893909561ac42b48c55879a18742d24c438d72039c1788827123e073c629846b039e0dc46214c539182296e1098a9e904f30044f043f387e6020c4138a5b11bd31462e088f094b7209c47c82d306de2214070836d118619ac33a84b50ce611ac52d84d7125a313c5ed8937042e0ea459dcb3b1669313e517893897831cc436d8b1294b72f94270482785a60bc441388f711ba19ac33a8673096a16c452d87630eca26ec383872d1626015448b84d7123e11ac1b78c351105296e178836f07220704441482785a60bc45e0866b14b6209c5e187610eca1d9c50c872d0efe31344768c4f09ae23941e880550b720a0c14081ef04aa239c470868911e21acc35a861d058e187c29a85410b5a09742b185bb0e3e113447787870bee190a627c6710ace15842d8844d0a6a190c2f386af0cf61ad2626cac51785301e4748c0694b719ac178831506de19d433984b50b620e243b0876514321c1c3968b1300aa296a625c2170b09296e33586730b6219d425a82f10d12312c26b8967145e296a589c31505060a04103825506720d3c06781170285296e335888b14b607040708b12989713842e08ac7132131261a5834f035e311e0618132978b073c0e0889297830bc446d836d06de22fc4408bc503820e443b08a1917812c4e13d825516250fce35c808305a60fcc48888dd123e0bc40e784c5173e0dbc1c888830ed214043e0854e98870e444418763137630d261fc2530e050fce04182d307e6237c3448c3e98831f043f14c3f97b22b1c5ec846b101626ec61a8c3b86de))) (q (q (ReplayFast.packedGroup 6 0x245c45184db164621826b1c6b91a7a19ca587cb0f0f4d35860d98070922b03f408889149abf133433a4c418a02115c26181c9188135763b28388987f12bc61f81409ab70c645a74d3b9236147469d4d59838605026abc5990b42195424986769aab28bc4914d53847a172419c86590ce5354632b84891a9931062aa8c410c85353e3358d4d8d5619d26a5c6690ce935261788c149a8f08c4122841a9a8b246c304860f1799350e4e682809a730ce45b9831b063234e26a0c5710b5534fe33b8d3d8cd2248a69dc52b179934e61e2839a9a6f06f41c54d358b9a19da699c38d0c861dfc3b34a2d85da17f45164d3193b21a6a167c36b1185080616782009a5f088c19742ab81da23f2100c20105552b6e0f089bb15b534b659187070eca283a360c21b0d8219343258aab065d1b0610d86c09a5714040e184c51422140407087bb1376339a694c4cf0cca349e2928d2582061262691c4970932348601883c881bb012406e814699b7192435945f18be2336a154c2a90409347e18f832107353476090811d13910c3e186830f0d85346e1de859d1a33198424d4d179952218268ac5f51a19344e50f863a995332a448e4d1195be2886510863c9a1f086c5f387a6995332a4686c9211a1716ec4914ca98cfa16c46548ba09a131c1c3de4d0799fa180c682c9c310021a6a681c5f504361a6c4f1832a9a03094c50c84ab18aa1ac267fc315028a051c08b80cf069e33b412a820704f13386070850d19c22a4a67ec603189533ee33485ab0b4a33e616a826e99ef160c325847e8baf0d541ab85d702d21c543c74b2381c207045914b658b8e2d9267ac5fd05d22d4a679c5c709ae2a9a678ca1f0c81299625d8a6499df131427f8ce10d3133b618a833899d710f421f8c9118460fba507c2f1141d33a618d83190fbd339e25d89de99cb131422e81cd156506d60af81b50319338e263845703862aca628cc5111c932ee06784829953131c02a85f507521a6c3ff88010efa1e7c3e7877f07da0fc4106858919ae160c65d803b072a113c10e864b08fe120c27b8ca895ef0bc457b4ce18ffe1e7c2434cdf8ffe1e7c23f4cdd88de120a66dc56b1895067e0cf838a86230c442b686f099b30b1c161827a833f067c1ab4cd78ad6160a08fc30b023e0cfa66acb390ada1b1a669c819110e28f2668ca5d0dd5333e336857904d6169a666c26b0b5d2cbe53589bb076608745974ccb86321f82664c5d51479331e236847e998b0bbc0e583909987224c1b588d08f171e2c2884cc1912603e40858016997f14242fd8698997b0d044144cbb887a110c31d420d8ada083258ac049162932e619e8bd5067d32de0e586ca996b15d42cf4cb3809208741414cb1990a1e3a657c28303de0a02656c5d90539325e64b85a699570974140408387f2020c2fb8786995303544db47958f2a117a653c983002a002c00987e8994b073c1c54bed8d1a1a2c436800b17d9328e345868d168106fe02781bf028d328617482f11185327e4548b38841b08342c24c9d8d0e1ad264dc04f0396051a5f6c86d0d161a345f64c99838e155264bc255040e09ea613c643184e11743754c7d83920e2a28acc7d0902321428a46218d861b1c375862116713256278854e992700dc01a8144992310f42218640991f108c2108486991b0db41b7887c99170e7c1d08666991310f42208552990f114427e854c990b120421384828a2b1b243da851499071b0c38f4c81872e0e4c2414c7f83720e2a16fc2df071131f623684e3090113ae23684f10a7213aa63dc689034e1ad263cc1a30d6931de22184410d6131d61cb83990d8931ce3448c718a7e1ad2613c6430c7a11446134c6f8d12188c359408387f216241d7878680e301c445188b1117622e404188a511420c2c42c8c6f177a209a2f4c8af0bd131be45088591826227a636c61d0b4d31ae37a880c8e471a24185838b0ec2273c3ac8a19176a0cf456c83570d6a1acc08d811f058e07cc274816904b61c8c3894c6981ce0212041c8a30106227c458885918e222941b7887b0382020c44f866b0cea12d43398859116231ac63488ab08d631bc45a83a9090631b43d24c698cd619d425a84d71166073c6344c7191461ae445288b3039e13146344c6f8b7622da636c9bf071a0bb41b6889c98d703844134c69977614ec40887c10a9e1404413c36f10f5020e458808310b117a6005801500261e4a041c8a50cd6039c2f489e10e921b6433a84b5104e22ac23584830752020a633c6890d89209e07389e10e82286426b8bbb116517a635c85e91165020e45a8a2f116d01c60418071104e2682631c1cf13fb2eec4fe838a904f243c3358879131a209c63186730cea12d449e82f10b6219ac1c4899f0eca1704383872d12d601545894c6398c60bc449e4c638cd621e449e86bd07121d944cf87070e5a1b544b58055098e16e458946d589ae1b5262ec4d7102d272e1828bfc904f21e44c688f501ce249c08c893c8d4b14ec35842d38b722e32038c08305a624940388877131623cc0738119127517a60e7808489db154c21cc6350d6d0fe62f4856b0b090fce30f85e90c790eee163825c82330bc44134071823224944bf887713160fcc32d868b0d1a2f8c1b6836f0d4a24ec46b889905e207040708a61133a1d8c3b287670e7629ac383877f164625a41dd89990b6a) (ReplayFast.packedGroup 6 0x2ade1298a010f7220342764a2b8eca1ef43ee880d071e1adc56381bd03a2188c30f8687147a309c5fa842b0a991b8e3aa87510f1a203469d46d19456154a31cc34f022e281435b45ed8f5634942cb44518da210e6371807e82cf2444587891f1afa2adc0b385ed08a210e429f81bd0d5a154c31c8d9b0ec20e3a356c7b90f8a28644df86b70c660e3a228cb0f173e2c3c48f8451156e35f448886ad190e154c48e81cf1ad51ab60b386ad156e19bc69e882f0f72273c50c8bf1123a134448b83d10b6616e44908923114615c46c985aa97e31eec4dd8ab71afa2c3c48f846b1446321448b84dd10c230d40738bf1110517b655b8d7d161e244448f85390bda33c461687b899e3154c2a681cf09e235b2616c687100d17b629c84571b36245c3dc84dd09a2218448e81cf192910e655b8d7d161e244448f8439173e17b23bac2f5072117b648b84d1123a11ac26e8861039e20b448989190bda2ce43ba83cf1b2e1ebc12989bf0f7236345fa85528bdb1a1430f86a5185a204c40883cf137e1f043ba8d8d0aa61174365443982ce1ab455b866f1afa2c3c4888d3d123e115c2d985b91242248c45184390d0a187c2f689eb11820bb431f87d914321a924f5c6111b1d17b62f385ed0f5608e446044399246247c22b83d7122624643c38b9f124215c4417882d123210e437581d10aa61ee44e78a191b260f442d544398c460b8c6bc86b682cf1ab455b866f1afa2c3c488891f105a244c48c8d71087206f40e781c903a2218426e84d5122e247422b846b14462e9c36586eb0dbe298c4f581670f0d2e9e31182e319e21ada511c4fd074a321c275ca2308fd059e34384f10a9a1ee412984eb15ba02fc0b349eb88d6115c342861f0d4a202c408880f13761e043bf8641174e0bc41f884830036015a21ccd9108ae11746cd87611b1a27ac500880d08720e3a4f5c91709a2247426e8861105a24646cb8add079e04844f54d9b88ae245c268891d09ba218422e882d1232094c50c8d9715ba04846cccd99079d362e3428d8a9b331de437986230d6d36462a987b90f8a273c1298a19137e364430e89231b32364c50388a29b3320bc2d483cd07a2365e268891d1b2b11ac2554d9384aa09a447b8ad7067936462a987b914321ada5d3c64105e2228c1d183a91242190431d82ed0bce2e9c4604d8f84721eaa6c6c2e3071d36165e68552956f34f433b8ab7193b35bc4514ab79a7a19dc686891105e22c3c69e86771afa247c49185c1122e115c64e838f0ed21f0455b4c9d961e247c4888d3d0cee361c6c289230b82245c22b861f0c460bc42d8882d122624640de81d107121d9c3bf8c9c9b171a1c51e4c9d8c8617dc64e4d898d0e2b1a6c3c2f11af335e44094c9d983a327451e4d85973e1ada6becb0f1a7a12d46be86769b0715dc3334d81820e126c01681569aff147424c4d7d923e12f45d04ae7877e2b9a5fac45d17e935ee0918d73897e2d3432784ae9ac712fc65287611a8b094c50c8d3b895e191c5634c2f89e213f46174d2580660f1a356c6ad19b3228c620c923180319a42e18672979b28ac1c74b4988ae16e4320479d94be0cb2356cd550d5a24744888cd911ee0bc4587891f0b6a2d2446e836d06de230444185f91882248c48b85c10f392d264888cd911ee2cc61788aa598022792545c5f90c791ab64888cd911ee0bc4587891f0d5a2484545836d06e2237444189e503922a92545c8c10bf22cc24f2c30313c91ab64888cd911ee0bc4587891f0d5a0db41b888dd11060c0c0e483910ec607841958d6312451ab666c88f70d5a2a2c69d85731a16165c2488d3e9517336447b86ad12361abc32d868d0d162f341e18d0b0b2d1ab648882f1161e247c2f386ad1a8a11cc5a483910ece1dfc6928861151613441698916951712644d380cf122e13245454d2589aa1264081810906e52d260e781c910c2220c26a8d249663230417885b5042e248c3348a57122e115c32187e50e6235ca52bc66909a22d223cec46b14ae218409180e1186a1e745984cd98cd633642d886729aeb26ec2404cd98cd635d443089d5123a19d4587891f09ba245c22b84b512220bc46bd891105e233646bc87c499b32c3c48f891105e219046be8cd9173e154a66cc7650e5a1d8c0f08911161e247c4168913123206f40e481d111060dc41b788c111ba084c4f4833319b20c2418380ef139135f65e189109af724443f28d79937e0e226bac911161e247c0e78d750cd60bc41c8876303c235e44908d0b0ce535e62fc88c106da0dc446e88830436037c1994d758cd619cc335891105e22c3c48f8d75118235e4430867513aa137448e891718820dc44414d7992222c3c48f8ba1039e0bc4699c4571a6535d65ce8d75122d35de0e7838e9aeb24441788b0f123e115c32187e50fb61cc45358d0d0cd6085c59a891d1ae735244ea88609aab35544904d71961e2e7a6b7c5c3124527e6264845701c2070c28089f89adb24746b5c4d510c1358e10382130f5618444604b0f961e358a6b4c57118612c8e07388fc961f1ae46b4891d08d6244449186690b8216ec33a8917124212d426d83a910c22c3c59188829ad31ae42668d3d0ce91b0607386c09acf1b143a04b0f86de0dc446e88c104422c3a591c46b164603842414d6588d611e448b84b913592c8e3d286db124619a42e085c30cea)) (q (ReplayFast.packedGroup 6 0x336434e40d181a224426e1c2070b39364e0e784c509fe153a6b9c30f0dd503460688917105e248c5cfc6690da920be0b389270cfa089c47b8b9d0246247c5cf8ac7102620443ab878d1ae5034617880d08b5b1ad451f854e81a30f5c06885ad0b6e248c49085710cd22e7411388f702ce249c41783d1024616ac2d282550c3a19f4523c6b314120d0a2d6cb9d00aa0f5c068822711ee059c493882f07a2048c3948255124619a42d6861d0cfa291a6bcc10f146534fe5ce822711ee19dc1c484cd0eca247c38381cf1847048c0a24bd5874634624f6c9ed0d651ca6140872906852a3606a80e50d85219e27b8a3c827f190c61183f081a3248c1788167124e16ec49085f5173a170448b80550b62089c47b882d1226246454682811a9232bc6598d79042e23744608bc30ec61d943b389d70e0e1dfc321845b17aa0dac44181c110ce04fc06886c69a7b0c0c4df89fb0eae364c1c44ac38b56169412a861d158620d261bc103093d2e864eb872a973b2e8448b8b9d10c22e8448b8d3d166d2e864308ba1114630dc69f4dc18b9219da61bc167186e249a69fcd6f1a7d36fe3b189d709fe1a7261bc4b5186d36f632b849a9b771a0434e4db98d3a1a6c21584f31671365e3b189d70ec2286433e8b890d662b7c34e84e30baa10ac3c74d93867a09d4195454b8cfa0c0c6aa833d04ea0cac3a089b314321ffc2a54d558cfa1d3c3a889d7101a152e34e854b171132a62f387aa988326ec23f4c3789b613546cb891c9743218413983d7044e20bc1e88923174224844888167124e2bfe33e85f505e22bfa5d0c6690b7615c44d685ab19f6135400481fb175926b633485bb0ced1e8e1038cec844f089c6058ba11882228c4d688610f46081c61b8910951b1cb43b28bc28f471e8c46e8c41114626b4430805519da2a344d688611882228c11387a311ba302c0b3892706f2043c6544a8d8f46237467680cf135a218462088a30cd6089c33a84b506d6220c48881c105e22a324d6c66b044e19d425a8167124e275426e84db123a245c48f846b135a35526c8c2e916a131061138c409a2f037c0e089af935e0cca685c66b13a9336606784ef09312da6199832b01c622a25acc6eb0d961b0c45480d306591e8e48887a3123a089c33586750ce6275426884cd10c2245c48f845716b20bc466c4b59839e16c40b3892707221d9c685877f124217d432147a382ce249c1138b590f4624846b588a316d2136c60584791a2d35ae3358d658b9219ca5b4cb69122e2d6425a81671b2e249a5a8cb510d412da63d18921044e19ac2e386728f472d6425a8167124e17d46b2891709ba135c430891f16d213fc3d14d658b66059c4938b59096a089c23589ad123e136c4308bc119b126b61d485b307ae17d42be847909fe26b43d0879f13861ffc2c18d0d8c8a1a625c2c0e7170a20143ff89fb0f3e2d6a5c2c0e7159e1a745fe864717092f061d486c096b3089c52249c5843616244e28d0495d316d410d827a844f364448f82271b26245a48acaab0665089e335882f07ae0f446b288a31ade089c2d98923124215c4574422782ce249c4888d6511462f0448e846b0cfa34344308915105a244c48c8db911ba039c6b58adf16b220143ff84f70a1227ec3cf87a717fa2c6c183830907520eac00186cd0e3a1e3c113861f05da34426b5c167124e179c2fe85f51182248411c8d6a9b7335944518d6f105e0f5c1e8891b0fea248a6b2cd65122136de1de8af1093e081c06783329783364448f84cd1781294633e869d15be13bc2f385f514a224825e0c167124e364448f89111a1a218448a866b0cee16c46c98917124616ec49085f515be20145e085c311452f0639882f100aa2f045bf88dc9b6b17345644db38bd636ca4a0c2e3128228f46d9c67f0d3536c6311861f147936be1998bb306592dd623584ff16e92da623580e716d12896512869c9b5b28645c44dab8aee18a26d4c38b161a05126d3c029005e0a3a6d2c02d00660a3a6d1c5c904720a2a6d0c5c30b59367e16b83849b3b17bc56f4d759aea1eea6b6c5f50b662d4a53aca751a911fee3fd86a09acb343443082f107121d946b6872d040e3522686c9231a1a244433584db0cee364c48b85b102ce249c33e882d122624642dd85c31242228c2fa82f115be34445a987f90c46187c22d844f14322ebc5c44d0d922a19ac0b38927123e343426e866f09aa245c48e84ff08d62e7c33e84570a9a1ee43dd89bb124635942b88d009b2f11ac48f84ff173e19f434e87f90ffe200c129879f16bf1f045af847e9a1b19ac33b8167124e248c2dd89210bea34346cb4d9b8d321fec2a64d97923e059c493869b1a2b201c3fc4d0d82ce19f449349159b22247c6c98917122a12e448e49159222364448f866b096a19dc6c9891702ce249c41783d11a2a2452666c109048634e248acd0d02ce249c56f87ff0f9e16c433e866b1246170c45182f11a222d4c30e83e10b12160c48a85691999364e33586d5124536460b38d8f8a8e1af26bec6690ced35e65bf8d0c9ae3043c24c4d6d8ec6275c0b3892715be179c2fa89211ad71eac4914d258b8e135c33b4cf18a0e2e9248ac2070436237448a8cec986b277456f4c2d8cd219c2613c5750b3a166430783c697e3115c2a9474d8e9a20e23cec79d19492d2635b8a1f16912c3e12a82ed13a5) (ReplayFast.packedGroup 6 0x156e034815b080e156c0ab4d59824612fc6ac4a35946a20d2719c08900c604d40ac4e31875a088c2c34d278cae349a717c4ff170938b62fa89c49c570c843ef43d190a20f44714c99d1c4f09a43368d409a27039c1d48482846f344c35b405b846e016a030c5cb00c138962e585969a8316fc6a04e1d88ae132433e85f51c3928ee7028a3a8bdb15c42d28c31082617742f64e2380860f42147c0af00da0a3a710c31d04ca0df41a54e1f8af20e8270ec53b1b35030e24b84990062030c1d04e1b8a762fc26a9c5f51212179c2fe87ab047222fa5d5c5c91482359411e8d530caa38642ce859909262eaa70cc0090052369c01882930b3a0b242b882709c2f15a412a85aa9c2b170c33484cd0ced384e2bc82630b4d38461b180a09ba7374c4054b4f80222d3a22cc4590aa5383e1d383ad136d383629d8ac70c8e12aa0d7c34f035e0d2a6f8c3611be134ce1b888c299ef073c69947fb8992115c3fd469f8d3e1ffc3cf87cf19ed382e23a8e090cca0ce2704c22b04760e7a6fdcaef078a37ec2b9852d0a3e002a6f8cdf10d35381e4eb84ef0d4110c624d849908620f22702c03f00820d3a701c31b01f20ce23fdc1c30a0e1fec2aa4e01840e0ce26ffc28b00560a426fec23911852d3e18f8b4e96330c7c58c4dfb95de0434330849c9bf309a41a74df78bfa2b7a201c44d008a100a4e3c36910ad0a661b480a080ff01fc14c89c69aeb07242808d749beb0dbc6f481c910ad37ce25b84ff0a7619f43ff87bd101a1a642a6862f0d4937c634180a09bdf17d46884a6d94da16126f6c0e10a1a2d5a6f5c669121537a61b18bef014131ae3448bbb061631aa6f3c36f110137963448dd49bc718742d44de192720bb446a4ddf926e0bb44694ddd8932125c07e839a9bb72f644ca4d759aea153a6eccab504e118de33e853b0c6e1a9431a86311b3518de405881113ae1f0434c86370a9933066608cec9baf14ec6eac5010b5930160918c050689374e4eb8a94868b0c2c1a24bc9979212ec25f898497932f244374dd18cd221d26e5c5cd00d20a4a15fc1d106aa07c415f89c899ab073c66a4dbb81c6012c0a34bc182aa00a40ac47398f9e1ce41984b93916212dc4594ad38a1a339a387c31f07391b5626385b71781093e2a2855e8267001c008824e815f0a2c057828e80cf09a42e1867700ce1c3c5c9834b0692198c18f803f0b560e741e88dbb09ba0a3c1488ad30daa04ca5cdc0ed01be21ba5c9c5c30cee1c3c13482d71b5616ac02183d11b76137414782911b9628ea387c2690b8636842d38b9307a2198c26e8a3a80cf019c2e1867704d22e6c003800d00220c841a7834b035e37446d085a71b7615c4147829104a20b2c3874dd184d2032a6e7c1c90a7628926e6c1c9144b19f42838a2481970c841a582d7069e032c6d585df8bbe18a26e5c31f063a0e746cf86d5846e022417e406784d20c541a5834f035e00fc2e1867717361b541488dbb1b42019c6cf4dbb87f60f42033c5c304d20c541a7803f17360d2c36a8291035e0df404c806707a21fd236ac31504d20d2c1a781af059630042e187f5070a0f441b186d50d792c1e4478b069b2f13ac2a64d7180660e7a6b7c67d0bea16cc4f6861f0c461a6c6b687f9089e116c50c8baf0d690d4633485c30ced0d261a883489a7f25fc304860f17c5335602a84c9028d3276009800b02252e7610d830901a60cba55cc48314a3192c2c1494188ae1532492c56b19a9248627d8dba8e67125c24c83a3019e1ccc2c3476f8d7e1dbc1da4919826205620d4c15b0352055a48bc7210d95244e108822311521b0c47bc0d70659228e195882f8c9a161a416c21b0b11089e050892482cf028c04f855281a32ae435940a181a2228c6b78911122e059c493867d105e2e7441689131232089c3b087f907123294050838b0d3a35c40dc842b09ee2502113c22711ee245c417804501a2228c4e78a5105b60e243b181e1193a0954147820712422d8446e492181a2228c0b38921124d327611388f7173a048c1a14a51844e23dc417804501a2228c0b3892705260a4412a883511ba248611e82351241245e11388f702ce249c33e882f008a03444518b9d0d361fe44e7891705b60a4412a8911186a04ec1a1491782ce249c33e869b100a26fc1c489108cff19fc2f9869a905f059c49380d1114624444178b9d193a12d425d84c1123a245c2e683890ec6275c5284c9d9b96089c47b8b9d024620bc4888b7d1b9a050c6cb891d099a033c0e088831466195c64e8d3e9b2f089c47b8167124e24444178b9d105a244c48c80d501ca0e246cb87610d9a273c1868b4c9b9b244441787071ab9372e488882f173a089c47b891f039e0e443b28707024612fc0a24dc98bea2b7a591c4ff098a2e12490c8c10c062482417c911105e2e7425d822711ee048c17688c1164623741b58883038236a2417c82f1ae3247448f84cd193a19dc48886571ae132760688c9c9ae3089c47b8b9d123a247c0918167124e19f426682db01a2228c48989191b8e23746b889cf068609546b7828b046a0bb44604d71973a059c49387610ff20e2c34e81c109de35c44414dc7860619f40918b4d11fa1d3c3a880df13ae203456f869d17121acc271842b0baa1e2a417c547105d1c260e682f3028a190c3bf87089b8b096412b89c89a1334240a24cd9865a)))) (q (q (q (ReplayFast.packedGroup 6 0x34e451484158466091c137c475073d02367558977011a23341b689830bea09ba046c93105e2023420a8417081e11144c1836f0d723aa458344459d5625dc10b85f90b6a24c41788ebd088e112c33e869b1a0e33d440287ff0ad21cc43e785af0b4a162412a85c104fa0f8c4af426f92620bc475241e58bea3a920ccceab12f502562fe8d10811b3af4498826f12060bc404689730a7631944368b830ce90236498826f1206103c20a841703322c1c04a808d163e21b40f281c10aca135c266895f184625ba137c19912620bc472688e9012a023422284490cd6302c18a86750b6209bc43681e518c225cc6af84d70ac6257c299805506c6350a630c931081e105420b8199160e393447482f104de21b40e0866b0cea12d460585b107221d8c3b289bb0e0e1cb4589805512be1344630896e84df19ac33a84b5081e105420b8b07163e342c26e897312de257c0e4850108ae2f342aa419983323af433a4199833225cc49882f104de240c29d8b8310da31966bb8761139e094c6bd4b83926214ec25a82f1128620ec21d84dd09aa257c4b785b908ae2d242358ba7145625ec30f87510efa2804755853d12ee0ea41f88d971446014c5c1426f833225cc72688e9181616c413784dd12be0dbc1b584571306233433e8cf484df302c75c819912e624c443681cf1c9a23a460585b105e2257c2708055021e33b41038b3e833324c472688e9088a11240cc81df10da09bc4af84d7032e1572137c26f00aa16e40d982f1032a380459f41999c9a23a44988445089215942b184d709b614a44af886d13060664137c65904dd0666277836b03320d844668339123617f410386830d322e846a4426f84e6111c04b844b0cc60c5418c826f18c93b061d485f508fe3afe56886989c9b39344984ebd8cd225ea75dc0d30e313ae62e0897a9d5f0d9c1134b0995f22c22726c97b1d5625dc757821b05e2250c41d83890ec61d940f0872d06560ccc5bf8ae9060e006e1848af900361b0c3118e4c9d5716ec7554eb78d9a17dc3c74eaf85e209cc19d897b1d5e16ec55289769a87025c04a838506960e2412a8d4297672ecc3d34eb5825e0d3a759c21306653ac6185833c9d5f111c04b844b0cd2169430d857904dd3ab6177838c94e701a45394eab888e112c33486fa9d5325cc0e48de89d4f0b9410982b29d4b0e24751c9d915bd3a7e0e78c34943b0da450e422d8aea08b2315c2d70c551b4e2d984570da5287674f899e845b08b450e4e9f86d23a7a750cac91c453a7e13186690af2170c2d58e991d3619da74ec1af1c42026274dc4d71c453a6635e8c009d2f0e244ec8a949d2b297c4e04e93939e0d0a748c997043623c2747c5b5043a0ecc72d4e8d8e8e26cc4e187ff15f53a2e33e8a0d17853a26135834a983f19a460f4b5d81ce13fc2628699100a1ffc4fd879f16b91d0e3a181409d0f18f430e8e649d0b18744f64e838ffe19343e785849d030ea47164e7f8cd239f62d385af0b82388a73dc4db0abd39e616686289717098c5c54e77933217d44d047ed8b821fb42d34e7594322022200c409080217041ea4e7385e2227a738c5cf0ced2c5e1188613162d39be22b8d6c9cdb0bc44594e6b90ba239460a889e9cd339742d988b49cc7182c7314e6786062d32732ce230b5d398e30980149cc32b1c4834e5f916e16d44cb4e5d8b6a16e44b24e5b8bea162272cc0df03822a7a72bc4dd1c4539560f089d7159e0cb2729c0e91151394626889a6965f03945974c0f81aa303a727c2f305c23072726c71f04b9392e1d48a6e9c9314ec2d64db9915236e2723c4ff090d2bb657683329c8b180c10b8a709c871cc41414dad994a36b43b04afd8cfa367456f869d0c0213cc51e47ad8a0e072429d84bd0b591e46286846b09722d5a3afc66b09b619dc2d883370212041408080f5062a38144d6875f06be1064135857905a306bc1a5820505a20e1220ccc8b0836106434a475f95fa1fa43d887f10ebe1eb43c8867d0bfa14341d484b90d3d2bf6135857906962bf410247198432082c36341d58e320752611c2f100aa131c1c787650e0e308a5c5c3230af208a45c5495b8b6e256a707c7570fa931b612a8c6c9b8b1404076846b096e2e1a2cbc6610b2d320656683bd09a63462384c04f0e11145664085148bdb19a42f64a6f842e29ba096c00d0259356e0078d5a8543003c15040678cda019a154c57b0551186e223844b0b51185e27f867d1a2a1a7217fc6170826186a17dc2fb01160bfa515c53b14551c2622e870899ff19ac67f451588821452310c4430c41358e29d8d6294df16e45374db18726383a065c66d019536862218db097eb10f45fa4d7380723712511c4c31445347601b8d1c975f11045d74c1d88823072061c661018530163448c0496eb12dc5ba476f87261dba613c009184d356e0088d5a99a722346694a7784e601c20d6c81d035908fe7028a7680c3018411f4b4f801e2d3a5d5cd6b17551ff619287fc80b70be402d4d278cd23682154c32305512f8e2678d268fdf25fc5f1404380861fba3f5c0430fd50f5602183d487a7010c1e94c9b8286326c0248d729c832d343ab86f6975b045c0d9815495e719545d6429380ba2bcc14982c904e138fe1e58e3d820a38ee11d83389c731354003866b0cae041c02e8d81035204d271bc6550b8e2a1271ac0b100d5) (ReplayFast.packedGroup 6 0xd9c59488911dca233a594cb291de13bce4c68eeb11353bc6775888a9ddf3bac44a4b2993e23bbc725887d039203b45944eef91a63b9444a4eed916221ec775c53b1dbd3b8e26a8e5709ba36e428188ed113e2394475861711ea0dc445e81711c9623ba6dcc8a5126a24cc4968617127a0dc446181711c9624da281c50311663b8c601c37106d2234460180a08a0736e433e8ee90c2e140c46783651db13ba630b88b09b732e5476c836906ca36e446c4b95915622c445d837106d222740508171172a2eec45a880b14d62b82771ce811329228e409880b13f629ac4514e81930a258c0b8898f1cba3a0276eca5f15c531061d48c4096bf11ac405881113761e345af4ed9989a02826dcc53b0bdb3b8c40d450392c23b644c381718b7617b205ec4b511e6264c49d88b90a7602f444c81c9144a268477288d706ce3ba205ec8f312aa25f40bc8ed709a6388c0b882270d120c145dd8813101626fc4fd875d13ae38ac0cf8357134227845488adf017a13cc28185d682e3040c427895512fa0da41b281711dba268446b87df0cfa006440d876303c2275c4f4867f1b713b5e479898b0c2e3b5a774c2271dcf2b1463e4ee58a76072417283911dc71d843b18a1903c22b5c4f44ee191e6262c76fc46b1d9d3b6610985b71db13b76336857904d60d942d788d70c3a3b6e1728b0882e30c7409781709db3341c301864d1a25296e1728a5a96af03b433e87450c9e2d5a76bc9a106e20da446b82271807084c6018ae29dab08ac11d87de9da70ce411d84309da309a418a857904560b426c1c68b1b053af62bc8ebc9a2300446884e9d81fa04446454d558cc609a474e8d549d9f03b46ba4013817a0afa005c00b002a004a766c5e70c22328432149178072245a744cc9d1d121f7a765c3c5048a167a764c02d08612a8611c8aa09d8f184c30587ee8027004c3f04ec585c60e225e0c851069e0d245e08c9c877f2c641a587df0cca369c1df849a986f14bc61b4ec38a421fba575c59f0c26182c3f7851915d53af613585aa9d73134c64c41e9811607a2463c8c708393aa625b84bd12c101960328ea8857f06f415f4eab80ca0262754c1dd02b52886510869a9d3b16fc0304bc180ba2f040ab80b3005e0a221e9c5c30b9a0f4a731c5ab0b52198c1a582d71b55394e345868d083939364eb8ba49c6307240424de384aa0f346f14e2b86e2206c46b4ddb914a24cc6ed892d126e392c4614dfd81b61c626fdc5af0086169a6d2c2110d991c3e33182690b5637fc3874d5f8bce17f42cc823911ad3556134870f1a81350e13280988e1f0c843874d2187462a8a20ec3c50786107400980150735344e746832a84bb1c9412e4d1184d628ea654c3bf093d327618f8e2a993316f42b88acd1a7e11cc28e89a698cb00fc020834893ef27dc5d145e98c1a17a2630c3a307e1308e1768d76979b084c53a4ba3898e344a583c60f16812b262958b40955b148c4744a738982259a368c1cf0da20e2a4f8cb95174622722c7c49f0b1e1aba4dcc5e70bfa37f43d549838cc2179c2cc497f877a165c728408d811a3a724bdc08d1cc525de0468c9c92e702346fd400b811a002a009c08d002504b6046812c854302341504015811a0052059c08d016525be0468aac847f023411f495f811a26e24a1c08d13e11fd604687f48133023404c41d9811a0762498c6010f15246e24b80310931240e28e852b0fdd23a624b849915363482466c0b1016e0a42457c5c30b7622d2447c8b71b6a259a436c5c30b8222aa0f5c1eb06551f1e2e08ac88ef31a2c34687ee8897081c65444478b6a1612211c98b113214bc4d043c78a9e108c2a943458a5e14742958b06812f0c741a7408d92fe025c4c1808d12e61ae43bc408d812e260c0468447089614ec4bd8eab078e19a42e185a512ee240c2b4834510da1f1c38e867712be25bc25a8457075211ac6cb8c6b0a02246c1b4888e868b25ec1e38903097e048c1a2471d8b8619a4513434592f60f1c481808d088e112c69382550dc61c741a2891a8dc714ec371483b937e0e2a3e3c08d0b9a13745394779811a30044bd471d9206025c4c1883506c623a21d2c3a508fd186e35c86748b4338c41088b58887703b44f0422d88ba32620ccc6cd0ef1025e498867d033225dc2fa869b100a26fc04b89a31199025e04b808d12fe08b4481819912ee17d4223844b06be246c341869b0ff2273c21d422580061c74112408d811a22ba21dc97b1a4e0954758409585da0252207c5af0b6215a4700858484e319ac35e8d64812f23a404688af012e25ec2078903186a28d42fa825504e225da207c3c712fd025e04b88e8878f023445782690b86186a04bc097045a240a138c5bf0c3508b604688af088e112c4bd82691a4e25fa0ccc19912fd025e0d9867d011a22bc04b840f067620ec4b9897f08761a6c34e85e70bea17f42778977119a1f1c11c85c91d5608b426b84cd0b4209c46d283c6887719f43fc8805139e28644df89fb106a1acc1c48b6113820b1c17a843a9077355441a825512fe023445784470896349c4bd443b8042250c41d843b071620e441a80bb034207bc4e4408d811a25fa5c1ce530665245e48b825c811b023472688e8945319f46814565839e158e1788bcd17e114ce1b48226889326fc5e144458e322ce2046c08d12f5105e08484d5144e)) (q (ReplayFast.packedGroup 6 0x2a0449c84d5096a23c44c4846b0a763b3c44b80ff025703cc3d940cd817a24e479884d5017a12d45ad80cd022e3cc426a80bd096a26242358a4f0a7614cc25740cd817a24e479884d5002602f425a815116b619ac190834d069e099405c800d09aa137425a833b026e3ccc04c819d06fe05b405080cd0d1211a4478895112f226244b383051dfe14ec5dd812b1026202c5af87010eba1bc461485db06a9054679884d5017a12d40a88b5b91e22b065ad898892471edc3f88eeb0f6107a60d581e9070907e64778eef130d05460098f310cd62a0426a80bd096a0544050868911e2212c4a8897913121ecc182846b1dfe14ec5dd80191246204c40584fd09e21d74378835706aa176c0fc80bf136d0546799831d158205441bf8e050131106e1c58389014a0b740ea416f9e6605ba1a4c02101e108ee115823b0f85080644d899b1aea08f4067833882df075c04c4151863a3ccc53d8c650692350c1a681d702de194c0a8835d06ca017420d82008fef0e7c3fb4f3380c607740a84533940220345dd85329a8731946a183489247248c3d9805d0d1205440d985ac802702f449c8013017a2642009c013017a3cc426a8989149e12d41b78363044e1a2429d88971bab07246ea4f31817a26725f7c36f113207245f74f2f819e35d2009c0bd127202f400989909e5b1fe44028759137e3c7a5abc50d16ad359e6b38ae29e4f0d9c4684013817a23c405e8013149e3cb44ce4a4f8c2e267a009c0bd116e02f40098f271e52293c796c4d51311293e0e48a4f096a25a4795c53b0ac527f64fe82269e53226426a88909e4f12d45adc53b08d63b3c44b44df83c226ec5ad401389be0da41138bbb102626fc4fd875d1c56135400944df88f2137c26e8ed689bf11e426f8f2586d23b62791c649158d0a9615285e49e430e241c582ef03a90e5e1ca83970a7612aa04fc09f03a93c7e344830507160b7c0cf81d5014a0e22259c037007612ca755c03d1d553c763088cb49e3721fc4438819111a2244445847b112938ee2bc8e3b07413c663368269161604bc18a81af0696381419c8363045608ec1c28f1787423c5616b8dfa9e270b944684f1185ca0e42787c35f07120e2c17281c910f93ba677488ba93bf140407689de99a3334414e4f0d817603c222cc571126d071e0e384589e1706dc0e286ca9e131c644934d95984a30ba69dcdfd13c130be29d8d94984b10fc6124b839432094c1ca8e0c965700dc01d8b90924f2e0c19548839776220a48ecbbb124d004e458896d128a20fc48e83050d120e2c57189e106ae0e2410c801288f70ea453589bb043611ea512c66d063a025c3478e0504d6322a1c1c38313c10afe15f838888f7161c23d8c210ad615b4617447b875229ac4dd847b165502f633680bd062a28941348b29161604bc0a68ed5067130362a787b914322eec113880906c62682512c0bd1a76264c49d8c0d1132072445c84b50a762fbc51289a097df0db41b188d7044e0b945f74f07811206ac0a8802b00dd3c1607a81050fbd303605e8d3b1172303449d4efb82020d8419c838500563bea606c36f1342264c1788f05149e25a422b85b906c20dac11388d7177617f46064f0593263c0e1b78f018c2e2682275c53b08d6185c44d896b1336072428083a909d6153a771c98d0f5b19f43d64d3b9dc6135472b84dd096a05c469d8935126624b444289370a763bf623585010752115c6cb4d3b89ba395c26a81711dc612d469d8963130a224c4c78e6d08d63bf46768207030a265433e850d1d8106161d4836d11a217e457087d50fa626fc39f86d9071a0adc0c284829dfb19b407a8105029a005c1358b0a9a77135426e84b51a762584455888b0a76072428082f10a9e1eec4eb8de9174a25aa69dc4dd1cae13540b884b51a7622c44c388910a763974178845703922fc43dc87bf14321dfc5dd8643014217e41af88ce9a77137472b84d502e212d477e8b8f0a7634ec30b835f1136379605081c91bc92e3e1b180a1171e045c77fc53b1776280c56e4b8f86c60db4676866d1616285c136826b070a09340d58b8e9dfb19b418a8e05096a03d4082814d161609ac64587b10cf6140429d8b5f158d3b8e26a8e5709ba0dbc1b58ee31b711f463e885889df702240374ee382e23b8c4b889491086258c4c789951cda35ba771cee312c23be630b896a9dc734ec4b68945107e22c44c689871cf332846b74d3b8c2e22ec46c8e4b133502f633684b5017a09a45948993127639e42698e2312d214ec6a08ee3113207245f887b904a628645dd8227012e045c69d4ee39332264c49d84570b663b8c2fa8adf1cea1fe2771c99913420dc41b488d7044e0bb42fc8c0d177539e65948993096a39e444c853b1dc139e6594898b132609a426f80690b8a0a44594846b0a7609a433684b51cc60f342558a01101a37cc5dd85331341398e2d585a90aee39e2594c2690cda395c2e18e62817b12d405e84d51dc62ca447688df11d621fc29d81c90a02153c3e289bf1def39cc1c64b299dc6135426e84b5165224d4499892d1deb221429d846b01da1404240879f0f7a2502772c61712792ca626a8e5709ba12d459488b312c62614449846b01da24540b8898e9b9b19f43c8491584360ea448a4b2989aa12d4594853b0c2e37344484b29896a13547768e5709ba3bcc62681710142) (ReplayFast.packedGroup 6 0x4bc07981568b1f253c2c7484595c61d044d987590eca3c7a281c2e51d2d06161828d66824b04945ad866b00262e02092c125126a22cc5ad866b002619dc28181e9130a26444d685c1131e258c23584b918720dbc44982f1042e0612281c12516b619ac00986770a0617044c84503824a22cc49a88ed16b619ac0098677108a210c4a48971132226b44c7821b17fe247c347850306d2224c793831d04360bc42fc8a1b069a0d2c09782550b462ba40bb872b052a1cec7534a1b85e20df41bf8bc3161217b404c87630c46150c04d81e1124e1b2a281ce2312c622cc476898508d612e448a80ed0a06224a092cb5b0cd6004c33a81250d790ff61af8241045e10c423a84188313045c6c08430824b2d6c0098125154e0dbc0f48189110a24cc2808be5125a24e42618457135a24dc1d4853b08d6365a0f4c36f0cd60c547028aa70212353c1b18339093e12640198475073e07ec0d7834b070a07a4045815b07fa01ba0c4cb5b002604941b78aa706c6028434481890b8214ec5638813102226fc3e0889703920e340e982f11161074e25b8a1a83132d6c009812506c60284344836f03a626b4754853b158e202c40889bb0f820624754836f11222254445846b171e0ea465d41d38d123aa429d8ac710221f0444b81898392286c2a9845712c104965ad8189024a1af46854125824a062449e86171265062609288df114a2d6c33580130cee074c29d8cd3135a170449b892d043612f40c48911060a37544428bbb102620444fd87c1066225040c38bf09bab24b449b8c37074629bc69941898cd619dc2e0892d097a26b449b853b0b620da4442821b06ce115c4618ca10bf2190c3f287e30e7e1f0415b894103122fc2669c12512711efe1b388c283a72d6c33580130cee16c409288df114a20c4494892f026e24cc3df8911127226b42e08937125a0ea4261845708f61dec3dd880b07e231cc637853b00a62fc42a6850103a51efe0928b5b0cd6004c33b86970cea24e44d685c106ce376a092cb5b1bca342c09286bc868b266c4ba8847129a3cfc44a412596b619ac6f28a270b6211e40098697068a22b440e889f0a761efc43684bd08ae2e9c09280a10d120c145dd881310221d743e0835717e225040ae84e7036606f40e881c909de1bac43d876d020630dc28b815b03360dc420f802d01560202092cb5b0a7619ac51385b110da115c5d384bd115e207445388ad06d221ec0e48bf10f721f143dd8253143226fc53586b70d6a0e3430f86450c8e1a1c31882f5095e160c2c283a7042228f40928db08f7f22dc1a2c01316b637943358a270b62334c4d6834518a239cc477853b097a115c3df8eef1022203c3e0877f17e2190c0e485f910fe36161b888bc8f7f19ac5138c5108ae12f44d688ef0b620da443f81c917e21efc3bf8dd50c850d165ad83451db11cce10d8bfe868b2d6c6f28cd300262d6c1b489ad0cd6289c2e0853b1c460bc4399821b068a072479d4345843616c440c888d110e0d14445473392ca225425e8d84868b12f4178853b169228ac30e872d13661f3c57482550b5e19842bb83450e65334e66988f09bab17e47784cd39db219ac5138cd30b8e0da46ea4f3b87161d843b18a191e75375629d82f11d22225c0e48dd50722204c3b18f3b83c22b5c1954f3986fa0262669ced906d2334a6c2c45703923612669c9670a7612f444b81c91baa334a737c2f11cdd3c6e30b899a9bcb004c5ad8de50cd62e026f2cb5b0cd6004c34b86771bca227c45888b70b8221b42618e23172a3bb26f2c01316b63ce476c866b0cee26b46f288eb18a223bc7258ef186ce22f26f2c66b0cee170475489ad0b620da429d81f912c222440e48de519a71f145f841f98a763aa40fc8ef108d60ea47678f1b05e2115c511877b0f761f6c6cb83f1174e154c1f984f102ce06f46694f39909625444bc88f1131205b425b846b0a7602847678369112d2d6e4c98b5b127530366c18499159314745644bef852a08125adc01311723ce418a8c0d02120ce45f789a11e76089c5dd8813101626fc4eb8b5b11ae0dac67888989e772fbc4d0836106be226446b81c90a0e0b941c687630fe3275c3f84c0d8a76262c78188990392140425b8c0c9e7322e4427895512fa23cc79c889903923cfc4d08f3b13f93cfe6788f3d900a374e4df89fb1ba53cee29d88f30bda0e0a64cc53b11e625544be8ac715ae1a14343832b16722b541e38c99097a25a279cc8f31e7231341134f398a7617b479bc36511ad3cd61098f31953a206a770c99f1baa3b82784c61d0d6d3bbe5dd88dc9dd70d7c46c4ee1900a33c26f2c9fb137e25b441f89451ba537564fd89bf109625444bc8dd39a8623de784830911ed350e16f8f0b071532561e384f514792d6e1728a95071a26640d982470466055409787de8fe317f435047b19e02262a380cbef11e514ce1b48898815b0554056823e87070d9c46b42f99dc222620b6cbbb102626fc4fd838b05be34dc1c18ae2829b14e464a40cd9dba0e2a05ec22905120bdc17c8098802702f44c88f31002602f406689390a76135426e84b5029a33b411a823d131205b42758897033b0d8c6f2414d8cd60c5470284d5096a03d40808105029a2a043f88c8b0f6219ec6ea416d86de0d8452780a1119e261c4c681519ba62eea066cf310cd6004c05e80cd029a))) (q (q (ReplayFast.packedGroup 6 0x7e46018b951dc625825cac1c90a762e540e94c03896a3ca444d8a99111507e672b84dd096a07e460181c917c225144b689610a7626241cb89870b6e281c3b087630ed2273c1298a1914d61f0429e8ac71c1a2b5c0e38553111e19141ec821d0b0d281e0e48a0697c331f43b487c117c1334e07689c09807072448285010a76153c5cac7c5137e281a0fcce5709ba3ca44458897072e22540fc8e4b191907e644588950b6e07e443f49dd93ba2e92540c16d096a09bc4be89551316226428081c90a7611ac0e985ad0f721f1432489cf04a626fc6ba853d071e03ac177888e806f00dc01c834284df004c486416d82da13544c9816d09aa24ec0b684d5002609bc45c84d5150226844048813137e206c584c36b11ad2a0626a890d11e61354491cb09134109be0b684d5117205b426a8369044e2b14715416d82f2004c0b688b3126a09bc26e8e571246265454088ed19860b9474b8b19931e0e5c4c84a819d022642491c92306de23b2491cc03116509be4c9816d84de395c26e84b502da22c44558a99117622dc4918a0586de227a491c8ab116212d454c8b948f5316942d4856904aa160c707883482db09bc26e801302da395c6dc893882db395c26e84b5140a05b43d48923131a202440989bf10360dac46749239df22a644cf839713360dac54047a98f522c6447547a98f52239454c88f48f5311ac29d83030c2e0d044ac898112d6267c1cb8f1b0b6e11ec3a787a90e56202c41a853d158e0bc45118b7f04b2014c6c543978cd216ec491416d940a395c26e836f096a05b4475883f128a25b44b08303131205c472e898705e228ac10d872d0ea22804141853d00a60134447416d896a0da40508bbb102620444df878d10360e5c0b64341806e1b8c1a04a05920a281465dc617121d2f960b8890a940b0dbc502890484df22e449d8be504de262a5f2ced712752ede4f488c2833306641e74b8f875e2eba5bcc30b0d123ac470b86f096b716ac2d281fb19f12d1e18b8a1496332634584cd3d1583204c404416d86d20dc405088bd1042232c0b64a998a7613fc5af88089503392c46c4a0591b620a447d89010c2e05b414c890e924715c467d85ab001207ec5db488f867a0cfc0938d728c7318741fbc2550b5109be1b0836f06d6089c4d088d70d1236fc40d4125848e08cc3ef4031886200cc24d401380260494018828504de19ac69a8dc106a219d435e899706de2644754853b112e262477e8966850b0c54115804306b509be49d8031062a0494142803d00ba018c4ce866d04d225bc58581af011a04bc04c8ed11e2d08ae034805d007a042419c822b047a09bc21843cb825e08fe11f8154850b00c418a81250026010c142835b8212055c19c8e3d007e08ac704839b09350a1600981250062264c02182850a760c5476a898b1e06226419c846b1e5d0a1625b898a8297098458c857502570b441ad8204808703d40978156806304940098043006202f61a889388063004c092804306a200c44c8409786ce247a018c8f1024a010c335808f00263704018805d00c601a404b8a27050a0a1c05e812f0262052c04c84311c42198433282d1073d02f65408639069d025e0098043024a00c40348063012e19ac0478ea907ee01a4754805d0cd62a044918321069e0a1433b4031812e0494021866b002602f4502866b1b820f540188ea8817b025c09280430cd6023c00982730256342c35e83cb025e04c429d8a99111e225c3d98457039209842a980bd0f8a37845a34a998cd60f2c29d81171a1609cc083815b0366223c5f887b904a612bc2348a1b8d5612621e5c157150203dc08387b280632afc2e68b6b0ab600c41e5412b9582025e02181250026025c02e806300d2286c754812a943701a4031805d0cd6023c6e08a27020602cc2188285050e04bc3308665073e0234168412b80260494021866b011e04ac1fbc11702620fdc04c412b8cd62a040958155047e18e619087b2812f004c09280430cd6025c31c8a059b6a1e1625e89668c7319ac69a8ea8812f004c09280430cd6023c04b8d0b020602cc0d4815b022e1af40ee82f9013211a471080a10a7628145dd409780260494021866b011e025c0988117143618e404c81dd02b603fc3d989891632185c50e83848c7319ac1fbce2101423bfc4c44097943619ac0ab8a8101fe1eca021c993012e04940098851134219f44ce866d04d22f040988617158e262c40589d715be2e9467884ef1132040c24f8abb1bf618e40218e2307ee0a443c2815a8c73350473b43bf8c3a37ea059c10302ae0554799805d047e199468f849a812f24ec31c8013024a2674336808f04d223cc5e08899025e14ec0e48097161212f44b480690b8a0efc54c8291040e0b6c059838d02b61d843b180cf1432078456b8330961314ec3368269178204bc08b8b090ec21ee42a784ef16b60d2c744866512352d6e2a784ef0cda09a45e08131071a0b6c5ad80630296026455d8f1496b709a414885c517e225a2584c53b1a8918e60098125133a19b404782690d2e05e45e08117025e04c431c898b0846040c17c8369157619946fd8d9f069518e629d82690cda11ac25b84af140220345dd8227063a023431c806303ba18740ad8dfb01fe387a17cc10316f1025e4c584b705f10246176838c811f00fc020808f0122319404b83849437) (ReplayFast.packedGroup 6 0x3b9c409887d137e206a039c36f1dde204c4df881b1b09011e1b188db104a2384473853b06d21d5443f87610ece1da40e489cf14321f0456b8ac70d6e0cf419f86850d0e188c1788257024e04a45fa85510a0a368459c86c700e6011a380c45d037a004c3808a23014234f46f14a2386d20d9c1818bf910fa072429d8f3b11aa081c4f88a0b95e2388c1cb470188ba004c3804a0786ce22fa380c53b0bda22fc485870114030dc444047018a76072438049238ec22864730475590fe072477b47538af21be2380c5ed1e7622fc103821b0626242237cc3231429117622e88b9134214f66c3880888bb117445c44c3858e2fd222ec45d0e0111ee0e48a2a88bb004c22e88b91246243222ec8b902da06f4009890d064e11740e48d3d071628d43e288130ec600e40f08955133a23dc64c445d802624341818bf911320dc446b43e783f224421cbc5bb0ae219a45ad8c310c121eaa0fcc369110906f60de8933072e24f427f867d03f205b429d84b708d6202454c8df310162044496879f1402275c3e0847f185e1a642a683a3079a17d422689370b8e0ffa1cbc1f9037a24cc0b683e7072e237c25b89390cd219dc2e08c0312590f9e0de83971876237a1cbc1f9037a004c0b6853b0a7a23e449984b7140a04a44528831125224e43348397125a17042d687410f721f2c1f385690ae224dc10d85b5157a161c23e854d08ba281a1f3c5c10cd211ac25b83e704aa20d43aa87510f1a20346178c550d6d0f9e2e08669183e16ac30e83cd18561ada1cbc93309860f5c45288f9106224a44978457127211ec49b85bb0ae20e5c1e683e70ea6203c41a8c6d0d6d11ee22b85b9098611ec1d4874f0ef61eec40583f11072250464386b700a606846b343e78b721be43bf83e71d9a348229ec01303f206f449988a511f214f425b8a05025224b44188929127217042d687b90aa60f1c22e89e9102620443ab878d106a30bc12c8c24940b1b8c41c45ad896e273c1298a191a8914f65ee84c3106224a449785b917e224e43dc87bb139e286423d88350d6e24dc12a861d0b76282a0dec1f9002614f445088b1037a072448a889f1dd214ec4588b93033906f629e8ee90a7606f227ecda11b161aca0dec53d10f628140fc853d10f6004c45088b109fa06f40e88b93103a229c2d68a230eaa1d443e0880d190e27a2511c8b710da19a440e88a7115a20d412a8a230f72321c4f488110f1a30bc1e68c250b5216ac15e8daa9447094c50c8d99185d281e2358c870a9a11344f4880b102226ec3c6847f172e30ba4f4c6b70d6a1a1c6d045ad903a229c45689e9102626fc2d649e98d6e1ad431186471446362a27ec53d1162004c5c988a113d2281c27e84f1156e1d544e787510f821d8440684ed89da0e3a55bc81d114e20e40948ab70ec21da450c87c10d6e154c22e8da0956f0e3c6c68ab705ea3652503c83b0a9d27a65f8883b90761f122d6c9a306e2227229ec1f902da14f40e485ad13d2281c4c68a2b87161d8c4eb8cf0940f072428089dd1c1d27a629d81c91456281c3b087631432078456b86b513121a2405082f113d20d8c47549e993d22a9479d88cf130e081c1894a2b896e2f822d6c53d03f2004c482853b002605b428081c9121619a44d686771212170447f84c308ae0ea42d686471b2d14f629d8db91122350c0fc816d110e223440c84b708d6225c33489ad0cee225417885b10b8228ac4458751140214f46ba4db99a8637946dc898d1012204c4df881b119e34f41b588ea9b7314ec6f28d431b7207e2707c99f1c1b19a45c04a098d123ac450486b49c1334f44098b889b7305b46dc86bd014238241b088f511e219f427f8b891016275c52186990bea23ba704c2f1149e290c5528f1a88f7130c23d4a29933e28a44cb4de59e4a07e26f1c8131775376e506881a9bab1a241818bf917862ffc5fd861f0ec2082c10c89cf0eb231d401b8bb506ae0d546e6c0bf17e52cde2e08b369b7f0dbc6c24db98d12361c35a4d81820205526bac56308ae0ea45a48a2303a2365c6b3c4f11b41353e71183969a8b20d46178de30d6d10fe21f8443185e280c35b4d4380262414440853b0026350a237c46f170d350e6a1890f09fe2e24726880a9a870dbc46d85ed06e222fa0fcc93b03f222e25caccdb067907e60fc8b951315074e29d81d2808f011c05449df931623cc48ac0ed0f633a541c541f991321ec41b78ed71171028e051855482db07e426a899303f213540b6893a911f14ec0e38a1904a6273c4d58ac715ae1adc4a08129067a0b1c2828d8a82db07e426a88b903f21354269816d08f23ca44b484b503923caa0fcc16d002607e449a889313be13744b188b3120e2614421894912e224544ca850d13ba2e946e681c5036e1fe440280eb01b2273c4df888f1a860c343634915896a241c26e8e57130a11ac48a88ed12c626441cb898f1cda0ea41b1891f06161a241c487610ec61d644dd8357090633e60c1847e9633085c57089db103524564b188b3130a03b448a8b1893bf264c0fcc16d096a004c0fc8933110a24ec26e8e57125a277c46f8c038a76140454c8b5f127a2eec540c3631221277e49988a511f2277c07687a513f624e455e8397126d07e60b684b503f222c443d8501039222e426e8eed1156227c29d8a990b5a22ec3448e1083f305b40098a8109ba)) (q (ReplayFast.packedGroup 6 0xc0c1a0843f01420da41b3888d110e21f4389855102e2225a21fc303068210fa3aac50109ba395c47288f108d6074c0b887bb188223ba21fc53b08d628145dd843f18d6049c4098399137e27ec3ae89e101de0afa2a8c53b139e286441a86b704aa187469389670aa2265a353c761134511be2d9858281e7262c079893a82db15cc304859881e703cc1b7889906c6089c25b86890a02072472440f391e6011c01084b701e60dc4353889881e703cc280897d12aa213c46b889906d2089c34488070e2503ce181846f140a04a446b884f12aa25f40b680f3133a16fc2e289990aa225a2389c7410ec2270469b80db02d91c0607783b315561c0215fc68907160afc571446f81b611ba380c0ef1a5d1be611386891c911bc606d8cdc8da70ca457146a78392277a0cec44308821ada0b6c7410ec227045b0838901de083c17582dd139103ce29d85ad1339011e00988f904de011c46d83631bce028407982ed06da22fa079c6890392248c1c640658a760672023c26f0042004c47c8905008e22fc35380ff11020194484822102da23fc2e68deb0ced01966e085c90fd62f940348a9703ba01940798e328d4f241426e8e5711fe2f944848551844205b62fc82ed0da62b82023c013120a23e4023888101ff14ec25b8ede808f004c010826f008e241434b816d01fe1f2450e80a10d120c1473084b708d6202c40886f10f1a15a4617890b079a170c33481d184c616aa07fc05d01fe06f60d4813502ad05b6009802106d203cc05086891cc214ec25b8eff1022045c3e0815702aa01a40d98bf111fd025e11c8a88808f241447c84b50a7611ac7678a00804305b4010804708a6264a023c1d10042025c4768109126a22cc009890702da011c1b1891f06da234417281bd131e206c10b87610eca273c3968bb5022e2ccc0ab409783a211e401089351166004c4838843129225c404b89950cfa152e7048d3d100a204c56f8ba50d66175421584e316721e2c22ecbe711ed0746010816d008e0744229ce0d13210d16286827586c2224a0e8c021130a011c459816d012e23b40de898f187224d44c886690cee170458c8962837b26b44c84097804224d44598013120e025c4c78e6d1549025e01089351166004c483830317f22344023861113221eac1038bff012d011e4c9802182da07440108e0d068900860de81d1004205b4023827511be042424c89390cd2353213ac04703a2008400981bd02da09d21a4c3250ccd0d16010893884eb229447c89390cd209d406780f7020e1f0c3a989111776204c4fd89e5066624dc1038a0a84eb229449c86690932126c60684530a3a14ac1d189371682086c2da82751222228c5dd427584ea0c941a287c2808f195c3328021037a0744009816d008e237c0848363144e0d2419c89110b6224dc1b68d51040e2eec461849f101617e41d187cc881714ec25e894086930d24711839712710d2632b8661164a0ef42e3840b1599011e00981bd08e6008429d81d1114a23e402380cf091e117449b8abd0e820d2449c445d927216ec5518609160d011e00980210a76074445288f9037a05b42298937008e24445dd881313f62792229c939148616ec1cb8e23077a3204205c6a7093d011e181893906921d0402343498cae19844e78a19106a1adc12a861d1cf90d161d18ae7125a0d9c53788c284eb15ec37c41d1804224ea05dce230b51011e1b38bb68043011c01088bb017611ec43d40bb8026011c4508021117611740de847902da04dc0bc8809102626fc4fd875701760d840508bb50716045c0d98d8081772074453889f060602ae1958839106a27040f781270691011e010845d037a05b40098047015602ec0e887611432202470741d183a231f443f810910123c3c40980a10eae2ed45d6838a83a323d444d8ee71e1e028205dc90f08f62202055c02108ba05b470780ab1cea1d82055c16d08ba00840238013037a02ac707867d02f2206c05d80a105be0e2469b82ef03a20dac185882511ce3bbc29d86eb102628245318a5d0eae1d7412b8bb506aa0d5c093840a83a3383446a40bb86c20d9445e40ab905223ec480882b121e236c33e8e611026202c4df89d710360e2469b82df117e0bbc6668afd1211011e0098021008e02ac181845d037a11e40b6813704ea1d843b189cf03c200dc41c883513ca095c1a280bb03a23b8421ac6bd148509d663e8435113502ae41488fb1202243c79f8880808f06f40bc802108ba11e4009813701560c0c02387610ec6273c0f08037107220d412b80bb03a30c0c19589c104323c3205dc9590cfa31d2023c30302f2206c21a88531302011c29d80a1123a1a2450482df07160e2469b881304ae09d40e889fb0eae1d7419986ef010e20e41aa835701761c4c39b840b82d2102c14e44358712152c1c5404786ca011a055c53d121d011e40d83890716152c46c40218026011c0de845d02da008444f836301423b9c41340218a76228440e88a7115a02ac43d81c918fa28d43b087630ed2273c50c81e10f8220e456386b7024e04a43428687058e2d844e081ef00421b1c0d68b390a0a114c2a840ab91420c0c0818c370a5e0da405086891776204c4df87570eba0e2c41c83570366045c0ae8153033600b4055808186e201ce21a8080808f11740098701008e028403987551dce0db443f47559776) (q (ReplayFast.packedGroup 6 0x66e0838a4c832f170c2bc81d0808f011c5c8416b80a635ca023c773079d00f63018c34807300f401c8047132a004c010899302d623b422989070cfa26140cb87f914321acc30e87ff0f3e11ac25a84dd1cae258c4c885c30cd216942b485710dea263c18583a9123e0d1423f4197974a2b7c28685fd1985063e331833882d7008401c8013120e011c4c98995130a05ac229416f939e286441a86b304aa0efa0b5c3030cfa210c4a48971096a137472b896308d626442e18669158615a42b887e70dee194437a898f09ee14244fd86d90ffe36741d487010f1e2d843788da4808f011c01ec039004200f438e899081d30e241c58ec5014a06dc05e40778452098c146404780720084023803d06a22642023c039126a004c4838021007a137472b804711da0d8c48f836d11a203a44c78963130a11ac344830b00ee0ea44c8866905da16cc2fc89ed0c3a16942b486c50f96160a074c5c9047a05c461380e9002e05a618d80f50671054e4e78b7880ef170c4c84047802600e449a803d00ee011c48f4077920e0c0c4c2846b096a1a2403b889301da24545c3832d02fe27ba03bc4dd1cae05e403b837111a101de34489070606210c4b8813700ee2d84110898f02e22642074c5c9052501de3a089b30eb21d940cf841a808f004c01c8907126a0c0c4c2803d08d613744b184b5108625244b88369112603b41558915170e0cb40938129038a142c3a087491366273c36c8765106a120c1c482c10756251c6c581f50d8900f64c980398072011c010803d0e3a24e2039c4731afd00f649d8039808e00840098039007a042403b84d50e3a0f540a986590cae01cc074849882a71af44ea40e9957e01a42e6855b032e056a03bc0771219032611e8d3880ef01dc4d040ab8b7e267203bc47b113220241b0836b1026202c11388d7137e1d744eb830b0712118456f403d808e00f4010871d00720f5400980ab08f601dc38e84d50d7a225c4ea86790206195c71c85c9086102ae38e899e807b00e4023801311e611e409b890d12aa213c05589a08073011c0108013007200f426a871d03ba01dc4788109010219643328a1b13a90206084822b06b611d4039403d807a0d8c1b78899044e07241b68bbb11ae204c4df809080e70ce411e8ed2807b23cc01cc0470042004c03984d50e3a077403b890b060600f404081c918fa28d43b087630ed200e44e78a1903c21f0441c853b158e049c34286871e7627040f780e90f0a28640ce8b83078e26da040c71d112d00f626a810305f230dc297803d08ea032409a808903ae06a40cd805d010100f626a810305f214bc55481550cc2199432b8475007a01740d9816f144e1fdc1c5825f050e08143b08295054e1d6456c80a080ef135403485cd16d6101c1dc823680e7011c137816900e625f44aa884f0a7612f44b4815303923b9c63e8a350ec21d8c4e78a190e2e078441c8ac70d6e049c09486850d0e0b1c79d89c103de03a436186c70dd61c4459c816b0a0a01dc0c74153913230dc1b883bd11ae0da44cc822704421b4a039c16904de0c0c02380210682255429d8a050252045c03981c918fa28d43b0876914321f0456386b709ea154c34284c280e71a5c23c88990846040c61b837106d2089c3448bbb102626fc3ae838b06ae06cc0ae815303360174031807282d304dc023847904de12d4181834112fa2554269896901e63ca4502812706d20dc411388d717761b4c10f820f102603c43a540f3940a04a429d81c6817b1bac3658913124d011e0108047017a262c07980bd1266011c4c68021131605a447588091016275c4b087ad11220dac4678a95130e1af45d54169817a24cc0098905008e26344a2883f026e02ae181847b1012204c4fd8757015502f60238ee500420a6402380f30532011c05e8ea90c2e0abc01088f508d614ec4b5898112b20804050891d0d120c2c77f8c6b10262d7c09381290eba14042788ad906ae176c0b4871518510806235853b06c20c5c275857d040102f60238299055e0084754843f0c2e3bcc71180a106ca02f2157c01319750a660238f0081e71af455f40bd91b214ec4c0885312b21c4c2a885c90b5a293a023c02101e602f402384b50535011e02380bd12660084079829905370d444c4429992da251441f84dd12c214ec14c88eb06de0d8c1b688910142233c0e4868906162eec6f4881310220bac16e875d0f822b641ab829b02be325214cc53b12da251441f8303140a04a414c8891038f07240e3429986d20dc405088cf1776204c4df875d07122b6415786d283bb0f4c3f941c798fa28d43b0876914321f0456386b7038e1a141638c9482b326fc4fd875d057d02f605e8159004203cc02384b509ba395c496853b03ba237c1b18c3b122214045af8bba83bb24b477a892d06e2230c49c85c30cd205c449b85f903b902f60ac8021017a03ca11bc467011602dc6ec88cc83bb14ec22b83a90b6608dc30e87a882b312dc023802101e605640e4891503ba0d4403288f083bb072448a80650ea90566023802101e61e341a883d50532225c1b783691056028403485cd16d63bfc2038117085e119c0ee8158853310fc14c88968f1b137472b878d10560dbc1b18c8d1116220c407877f112e05c43e68894905721fc4728dbf06d23bbc407877f11e205c447787cd8b6617e422b8bca8f1b) (ReplayFast.packedGroup 6 0x114c261899d0cda22e442789550cfa0f5c18a8477067204940978b0b069a3c1c136838506c20e9444c44c380ca136c4d688b700ca136c4d68951109619f425b8ced0466091c1d287b3112e04bc0ef8154896f033c0808791112d114e33e8453117226641d485b7096e11ac25c847b07a512de54a8603042e1f4223bc0cf02021e4444c445380ca0f5c34b84db154e173c22582070b6219f4229846708c211dc457447b8a1a337c4f944778cfa1184423894d074a2252233c44b0cd6023c26d831506c2077c6c0815b025e00ac0378419011609ac77d834a874b19f428689f30ff220143ff8a19137e1e7c5c486b3087e187c31183a488c30ea42fa8d051cb5114e06781010f22225425c83a9165a29f472d444b8ebe33b221fc1c51d59108e44a841b86d6234a20acdf707a7235c1e7c36b11310efe13485c30cd60d4474d8d271cc6032c3878a3a841f170c1a88e9b0fe906ae0038c448173216443c866b0c3612d426b88690d7211ac51788730772081c1d48315181616c44358865102a11e412a826d0b460d8c4308689077e285c1c281ab00e213bc293851b08fe2fb43cd87a50f42199c50c8731138611dc35a827d0b12161c05c8541009a083a1dfc207022e0db442d85f915c21f2c3ea87cf04a61cc43ee8b9104fa0f7432143b987520db4676885b019e17e410b8b3a874b11ac5d784b907490be617c8a5286b72bcc6e042f98b86242a158c227063a310c1a5418d98ca25bc03181e302b5052e3368b4280eb0d8c775406580ca11e407f88ed029626541b1891f007221c41b780751166079c3b089cf1046241c0c689928297019415889070296264a158c06508f203fc476803910e20be41b0891f02f219f44a4897106160ac43b08763139e1d644eb8bb5023e0d5c34e869b0236139c28485d68563019423c80ff11da00e443882f906c2247c185835b11a20e2460b867d0eb6275c56c82b10d35052e0328075116611e407f88ed007221c417c817906b6234418a866b07721d8c4eb8a95131e08f40a58cc0877311e407f806511da00e4438835b134623420f3cbc5071501d6032899300ca00e4438847901fe23b41ad88d104e60ee44ca836f1126079c0708074877311e407f806511da00e4438835b11a20b9417c83890ec6275c2fe8df0870f072c375435b86da0dac17c8994868b273c50c8eb118da1aca157c233159506d651f8bf0829b1af415740a38f823222032c47900ca06d401c887901460d1465240a388f201940da803901fe053443c83610146226a1a2c761143224720e8c361113506d623c81d1036a13fc72687ba85330b041618a4683a7280c56b41d180ca00e414c41b58a76364a0a6c8f509fe19f401c885d039e1314724407b91ae0d7c1134065807201940e9814d03a20d140bc81e700f630e4176818d120e0d8c5f5891e831b019c4c8407b81c230e403ac363123e1a240e088b305ca0e1c3b187170ec2286442189490d2e01c435984ef031a06d40c8816300ea01ec6d04345829a074c1b7889283a3264c0a6c1d300ca13140e78363029a02843448dd703a10d06033889683a30dbc1b181cf07161d8450c8882829b074c1b1836f00ca073c26288990a021be2051c50101c2073c2628c7d01461da43e081cf0299028e3b287690e0e1f040518146829b13142aa814d0ec21d8c3b28a1913761c1c2628c93090e2d8c647839303a10c3e1878cb8831b0e4452c818c83a7019407f88ed039e0d0443f883b03a50d061b48dbf18461d8450c8eee80cb00e45e4803910ee03fc42e806510e107e61b7885680cb0dbc032885681ff03fc49981f90072218c49a84c51c5e24f2194c61516810c4e30f8b3884c7305449642378dc21e620fcc03901fe24d4431893303f2244419489ca83f308dc28081f8846f131407384df1016339c3d289fb1e462ff20b6c5c902d9074635982370d6903fe13181d101fe00e44378985131a19f44b68945107e32946d687610ec614e450c81e113ae1acc56f8ba50baa10ac59c8b69040e179c2fa89890f56261a17cc893178a0b7628689dc857f078472a832d09ee327a157cc01133d098e07f81d100720abc1318039055e1af44ca82bf116630044c842bf9786343c3b1898f03c2275c4c887a708962b7a157c8710533185c43c40ff81fe261401c886f03a20a64050898518c621ba14cc3691122037c63e876303c20ccc15f82af0532262215fc89118fa1d8c0f080df039e233c52d82af91620abc4e08904855f019c4c44299840e086c3eb429382462812137ca6d0c75071e3b487c10ec228641e381c70a9d03fe0e8803901fe21c4149837104dd0a4e468828701420da41374287939626cc3b289a284df224c5e289150716241c3b181e10f4e081c4c880671166084c10d88d10626263a07fc0ff04c7073c073838b0f3a1d84324880684bf084468e42378a7e3682115c06710e903fe07f803906e20d9c42b8861173638c20acc30502b103fe01c885b01fe215c1b48861158a268a107c5f7124907464c581d10072264c43b8b23134108063368269142507763b08a1915ad074601c88771316264c0e78c69044e0744280853283af1c0c3838a190eca1ef427641d1807221dc4c9898b098a073c0e8879f0f7a28420e8c0e719cd071e6c485170f6a1b2434286b50d6614fc31286ee83530ef457884150935)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11160d6867d014e0bc4222843d088631dc33188131016203c2d885b513f6275c3bf89751bee18fc2b888cb0bce166410382430f4e239a222c1ad0cfa029c23e80e71d162f0c30f876303c2275c72a8bfd0f4e32fc56f84f70612081c10d85e70f561bc4423844488fb06b423e80a687270e4c1cc858288fb19f423e82f107121d843b187651432275c39686b31bee2b7c30e862d0bce17d438787128eab19a44d68d250e2b3a6c0b841ad8cfa029c03281ad115a21ac17886630b6a13ac4ba47119c1224020d6c0a700ca151c388881d10b21c540d6874b15be13ac0b9474b8cfa1fe44028a19137e1acc5c483890716188c0d182f503a906b633e80ed0a1a1d144f989dd1caa193c1838309100a1ffc0e281b70ec627ec3cf838906661214171802503591c56032867d0cd204ac2758173116a3a9444f88a7103a0bb417185f101b221ea388c0a70e220bc433e806507121d843b18765143207844eb872d0d6637dc4f98cbf15be1a746d9861d0bce17d431684f70e1e211c44a894d11a62ce438a874b06ca02823a5cd3b17fd1c3e334870e8e2b13ac389c42311dd1c46178867d0cd20e243b087630eca28644eb872d0d662b7c30e85e70bea18b4439870f8b7615c464b87aa8df307844eb832b1b66327a378c393129a16d471646ef97662ff2370c67d197e0e24762838b0d3a36cc17a81b910cd0afe1c88a9f0ec6086415f469f809e01543ca466398ee287c64840a7933e029c45b45f186d62272053c0a70be219f4178890b109625e44a888f1060634f45e18e8b1d4a20143b1861f0bf61a740f084f716c20cb46fe8b388ca30b7c1c581a31e4118962fe8ea48be30bc433e83891d4a1d8c2fe89d711aa27cc2edc36b112d029e05388b68757131c5c2850901ce2b6c1d585da8b5b072c0288b7c814f029c3358065109625e44a8899f0cfa11f42d688f101ce343c4cb8d2512ce131c53a8b85043214245e385db93ae36cc15f45ad912e0dac46a881b13b237da16ec1c105b9168e1af836110f9130e1b0889488fb283c4ec89f2814f22dc053899e82330d9444d40a788fa15f4053866b00ca151c33e8875109625e44a888f109b6130c33b88970b62077c08c815b008a11ac2d188d506ca02841828bc31e5a2ffc3b0869d197e36cc10586c509ee1e222d1c2f11bee084c72188048233033c79a88d506ca0464050447d916e267c72f80a711e2265c7488e2d145217d45b88e8d08fa0cca2adc3651129130e33e8dd3100a27ca053c0a710ea267c03284c301e9029e43a80a7133d15562d98339019e14fa2a8cda7051d11862d984608a7f17d41d4869b0ffe1e7c3e78ab88a4f17d41d4869b15a2299228dc3390a360a22126c26d04d6250c126802b02b5146e02e8ce8844b1a244f687610ece1d6450c877f06ae1ad43218163034a116c2278da081b316cc2fa83a913e614343ff84610f3e1f3c2c1864b0ada121407580d9044a1b1c7858a2c86b716cc1ad451785da35ba282c583157219343258cf906ad13c63ff879f0f9e29442424407875219f42fa84b91ade15042a1869f05ea14246d0435b840e118217ec5cd1a6a01a432c87eb1c7d0b2626d823d0b9237041ad8dcb15121fac0348a490592101c15c846305f90d6e11e85c91b820d6c70c8a3886b708f42e4835a89db018c0ad44e785da2a2a165c06904d21714148866d1bf6333c33183a10696369c165843e89b309a414882db0cda023c33e85f515be1fe44028a19137e1acc1c6861d036637ec667815b1b4e0e8223bc4db06a1041618a81050cda09a4047834b069e06bc09784771bf60b5c04c820f12d23b542e280ae820b26744b384db155d03d626c866d011e13ac4b4810509ce03d2082c4eb0cda0c5421f833904da3ad409240f589d603d4092810489d7136c4d644d9933a33cc4b344d389b62e7c30d896a896f1ae458f4483848208bc3ef443f89b2250c0aa815b02623aaa095c8b910da136c33b410581ea04143368315087e2e7c7828e8904d615e4095443f889625a2053c67d00ca22dc4ce884b12f225444cb866b09b619dc2d882f10bea27b430f8623087e33b4103869b16a61fe440287ff143226fc3e78b89071a16242a08543014e316a21fc46b12a2212c33e80cf0202225c28689f30ff220143ff8a19137e1e7c5c4843f171e121223bc65b0af238f464543a587ae01941d28e2308ee38a423dc66b09b6370223bc315090626744cc866d04d20ea41a5834f035e04bc23b89a11e320d8c7688f0488ef12e423588510cfa11ec23b88991c760d846cf8dfa890719ac26d8aa706a2186c2d88997133e19f425b87a308c10e961eb831500ca0e9426984df133a268433684e706c60ce4092812f1616120c1a644e78ae219b418a80f51e0a0494135836305a1137e33584db0c3613764d6899e89a70e940328453117226644d0836d11ae085c172836f113216dc1d4897d109e255423584b9030e161c2f885890c9a19143028363044e134c3cd87a50eb228644df8ad90d661ad421f82c5175d134e2db83a90b0e308423f80eb01b213e449244538cd6136c30d899f13360f5c33584db0c36112c10388bb05e20ea423584b908a6119c44d818715c2236403a8241045e1fa40978a171616120e783826d0709061e3ea87d3137e1b641c68483030e11fa229c3d70cd6136c30d875e874b) (ReplayFast.packedGroup 6 0x27c41768e588ee7272c3d380a106ce27c2363c065008a009c1b180a1077211e4363866311420c2c5de81370d2e21ec39185291ac11b1e45a84d711560ea441380e114c226f454743b9804e21640138065008a08de35c84db14ce19d2013c065008a1ae40138b6500ca009c02286b909ae205c1dc82370d8e028211bc065008a0ee411b86b9004e135c40b83690e2b0c9c1788e910c7f396444b43b9808a019435c802709ae205c11b8e5f07ae0ee405080650d72135c40b89970c7e198c34482f10712212c4a8890b0ec21d943b3830b139e1d64396877f17f62b641ab8eb1176a32cc1f981f31b99198e335861a8c7f01942a3821705ca1a242fc881b0cc6212c4f687610ec61d943b386230eb2286439d8a6b0e5a1dfc35a82b718960a0c32184250c9a1a7c0d28356846f011403286b9004e2d9402280650d72009c26b881707ae18fc05082370d8f1ccc4cb42378d72135c1eb823703a118fe1b483b9132e18fc363871186ce21f2363c21b01da2f9c199463f912e18be10980ed1e6108de35c836f046e0db433a866911a908de35c862f046e352c44b462f8cea19a44cb42378a8e016610b82e50b6a17e440d87630eca1d9c39d872d0efe0b9c15b82830c8601e42128059046e117a1dcc6b906c607466288c2d11e1009e03280450d7211e41dc8027043a259a013c3b903a2009c68789648773009c032804503a2015426380e7026e1ae434b84790772087431780a1060a2dec0d981c1112e01c629480708c5f0da41b38d2d179a21f21dcca751a5a0ee44f841d1804e019402286b908f207441ca821d11e10e5635c8479043a259c23c86b9043a0dbc696889683a30e5447282f1004e011431788ff07121d844e7836303a118be1788965106e24fc4ae8e5d004e019402286b90cd619d425a846b03560e24024804f0ec21d8c1298a1906c602843448c6f06221ad468e8543184a2e421cace5d004e0114032863f008a0e541788d2d071222543b08369139e07421f6cb0d14c10e561d48055098e0bc41c48ceb0ec61d94597877d07e20fb41ca862f0d8d18fe02a84c71cba18fc47789090cd606aa31fce5d0e2218fc6968de68e2339cc02a81370d2e11e4696887f0a520da403881b3167e085c6df463f9cba19ac02a84c703570bc431f41538ec2054c3b1402780ca011435c8479004e06ac10e87110ebe242c1818d3d17f2204c46a836701421a246ea86b28e2311e403286b910ea087638a8a4283571ae40d5875f043a23fc5988964843b06ac35c875f05e208741818389154a2fe43b188d303c22d844e080ed07730dc441e421d9212086c2248bff0faa02845708a0683572054432886b10d221cc5d88bff014206ac3ea8dd3138d06ae57080b986ce216a013c04508f202e40d58d4f12ce242c1788389109625e44a888f10ec2273c3ac8a1906de225c1b180a10d120c2c7588bb506ae1ad412b812709d2009c1b688d4804f1d8450c86890d66187c3b185b9044a009c2ff89b6835702e403280450d7206ac10e8669163d08762e78a528357397440a886510d62174434885f10e60d8c10e88608173019402286b90d2e11e4335875f10ba21a417883150cea12d474d887502e211ac05c8d1110e628ec0d583b888831104388475f8cd62c7a389c30b176a0bae72087510ad220345cc4299824619f474b8a9505320bac3fc830d8d96273c3908b4d06860c3412d44a98f06204c1f684a9171106b6091805505ca206c75287290b5a1d8430385f304b2273c1298baf135504d62298764823f022409a40a783460752022c06508f2029c0d688bb008a047c3aa8d0f133519460dc8cb68bef32bc65541d19046028208fc1ad00ca029c45d804511ea194448782f10cd2047c4cd85bb0ae20e243b08253139e12ec0918b4d1722315457c411f85e20e243b2872d0ec228643ac89cf12b2214c2da8cb30bee074405086890616047c7588bb506ae1ad412b811b17ad07462fb81d08c5f0bc41c487650e5a16d4659877d0ec2273c263805507520fc4317845b15f232e2363c5b50ec629ac3b089cf0752116c2c1864d197117de3b3877f05e216d41f987650e5a32cc3b089cf1302256442981c101c21c4c2fb875f0c921a1c19f833d1672046c12b86c68ebf1d9438387611432273c4c0895910a61acc35a86230976048c5a6854319351c4e3b2872d0b6a32cc3b3877f0e0e1d8c535898112b2083431e8623097629fa367c5b50ece1dfc3b2872d0ec629ac178821709ce17e430e8c588ca30bc433484790eaa2e7c4b58e5d098e015431fcd5d08a71c1c3968b12808b06b445d80a710f2114c032804509d6266a310c7ab0eee169a022cbc30eca1cb43b181e109b60bc410d8b7f0666011406780ed02b6077c44d445380ca06b44c0895910a622ec053866911ea13ac5cf84d313363974229890f0c7e028410ec30b0d120bc41c487610ec61d9c4e78759143229ac3bf83f31d62254c5da835506ae1acc35a825718f613a405f821d0bee17e4367421d966a190c10e845b089e188231fcb1900e911163fc8805143226fc3288b88835b029c0328479035a111431f889f0eaa22b4453881d0cfa05cc45a8adf0ff2201450c89bf13f61acc1c58bfd0f4e188c0dc81cb060e088c5ac463f80ca11e43aa82dd10f619f40b9869b100a26fc1c482ed0be111f61aa81f304b5)) (q (ReplayFast.packedGroup 6 0x1941d2810480f7009c4d0807b004e22e433e802700ca151c5e18e8b05e21d843b18765137e110c30f8623143207844eb872d15be27cc5d28cbf0bea18b427b8955109e1e3c2068b39013e1c9c3778c79012e32bc2fb846b0ade0c0c37b409f85e219f41c8876313ae36cc5d28cbf057e13dc07780db16721c6437c407b804e268401388b905e201ea04bc035013d01ee01388f30cfa0e243b189d713e61052022c07b11e5009e01380450b92019423c80970d72294c6b582c9031e1c041eb821d0f29063e0a986b90a0a063c47842c98d720be443a818f87ae087204bc18f00ca009c04b8137133e0efc4878c130591063e04b82c9008a009c1d58c130b92242c2b88d5315be20144fd8bfd0f4e193c10384bb031d0eae164867d012e04dc013806509860efc4b38a7312f2212c4a883ab170a1d8c405850909ee11ee1c586b30372072c6d042c9812e011403284790eaa267c47882dd0bb623546f0828f8bfa1b1a04bc04500ca11e404b8755133d025e23c8065004e01142a8828f060619f43a287550b92151c4bc884b10ea1d2c26d8df715be370446a85e7012d0a3e23d835b05920a3a2a8c47b0eaa242a23dc47b051f1d5443a418f8b3216742f383a315be2b4458d41878c22257c55041538d721e245d540a1901626ec53240618b9208f41478551031e0182022c0a1132e019402286b91802009a050c187008a009c03280a102a61c0603280270f220be435c870109ae205c3cacc1312151e4635c84db157e1c4e1a8896685f31ae443a8c5d10d1054e35c84c30ebe0efc4b340a181420ea456d880b0ec6039c26385b3165a1e944fd8bfd0c9219341c486b30c622db2050c065004e1c4c17c83a907ae019435c80271c4611ac3c8852906d20284344815309b6294c0ef86750ac2194c29a86af0d6a0dc42f3880b14d62c120a9c369014221d433485c302a6268c1b8885a8f2312e43ca84db06a225e44258951112e03b43c84795897211e440a886510d6215c5cd8791880e1e9459642f985f2217a389c6b90cd61d7c1df867510ea25e44258951096a039c59687a513f6272c0508369080e225a0c3c065008a009c0c385058d7230043c48966830f01940138187026e1ae4263850511e219a42e183bf0ce2236c74d812308d61e4405086890e251e461b48ef110fe0bb43c6c1c101c22c42282c3a9098e019435c80270b6630041b68de111aa17e41b180a10d120e243b087630eb226ec53585051879061e35c835b0f12300443a8967163e11ac1d484b906da0dbc06c8de1112e0e240c3876315c226ec1038b2d019e28e23c4c5cd14a91e1658f88688e03304c47f46e1939e28641a186b304aa187469340718c0601c2342c4c7075216cc55c858301aa039449242998cfa17d456f87f9143231dc402884b12a2046e203874a808b011401380650236266c423894d12ea23bc14c813701ce265c1df89090a7f27044d987650ffe1b8217ec3bf132d0a6601382fd00c907961a889968237009c0328299026e07944298959130223d44cf83bf121e14fc32286470d0a1a1c08d8b9f12d5046e18180e7098e0ea42d98ba30e021e6c3d287a1139e27ec4e1833f065e160c08d82111d6d14fe1818c190606039c03285470d661ad430f846b0976048c5a682ab0e9e26ec28a44c389ae2aba1c3c1b9070d079614c85f50cfa04dc013806515be1fe440287ff143226fc4fd877d18ee1acc5c483890716188c3198635034607942618b9f077e239447f830317f9130e425895111e21e9c5fe8223042212164548b590ca21dd214cc02700ca0a6443c84db08370d444cf4407937e27ec074435b90ba11dc47842998bea19f401380650a8e2b7c3fc8253143231dc14c8351096a136c595885d16ae1d2a14cc67d0bea2b7c3fc8a1918ee1ffc3cf802700ca151c43a884b11e2136c14c874a85d712e459642998a1a1d14076864f0606121448583a9155e259a06cc8d508ee216a038cc3503720a62022c071004e019402280a101b2266c16e88951602106a06cc0a10d12009c03280d9133e19a42e1820f06a2243c74d830b08d60bac5a640d981421a2401380650bea0b7438687f9100a1ffc4e78a19137e1df43e78c770d662e241c4838b0c6618d416d839301b208d40f2835b0b9a135c5cf828b155e0954758890a86b70dac44541e5898e0ea429f813d07e1036617686331bc220845cf8407119101161af80451336234c6ef8df7100a26fc1c881c1098501161af8045173e267c6f081e4808b0d7c022836111b225ac4cf889b05da131c10781c101c22ee44874045862e0d7c33e85f5008a0d6c4644045898e0112038c02700ca01c4050802700ca036417ec87308ee265a06cc689004e0c9c13980650a8e11e43c284db05fa0d444b3899f12f2212c4a885f50d8e2b7c17180d90e951e163448027064e09cc032854710f22054432886b0ee621d43fc874b173e28644348c6f01b11dce386887880e311e403884d705fa2e7c43a4071862e0d7c0388351133e265c6f085f50d8f3a944cf45558bea0d6e1768ea480e312d426d887910d221cc33e804586b61552013c02708f2019402280710d721b1c26b8817116d1b1e35c821d116d0ee652188b680e3009c032804507721b1c44f877313661d9409b869708f21ddc0508c6914c206cc038887a8eef0da41b3887b113a) (ReplayFast.packedGroup 6 0x19444e78759013501960778027121a01944be884f004a03b403c812308d612ec0e080e10f1a01ec61f82f505c61c0c2a1830c81eb273c50c8cdb169903be013802506de226403c84bb004a009c03288b906da235c1768315038203844ce866d16890196012802700f20bc4032890d0976048c3c680ed86de2262032c02701de03b411386890cda2554428884f00ca151c19d807905e2009434b813708f212ec23580f5113214a453b81b303b20e3c15e826d0ec21d8c3b2825314321c1c39686b50d66150c30e861f02ba04e42b885af090a169a09cc9bb12aa213c4cc85150b6a0c4409c8a8d0e3e17da0aec4bb1722051402a804f0c5d03d603c84bb0d120bc40e08a6101c22c443b087630eca048450c871713761c1c63786b50d6606fc2a080f51b42121c214819081df009c4ce40ed86c60092075c5f5098e3b042848684817f2ca41a840a9945e13ac35e4097841e3a6203cc02500f202a404b87610ec61d6450c81e1004e22641b780ef11e5025e0548079012e01942a38025004e029a04fc09f03a9029e44c89a306e20e241c588cb1182208445f82f505c60c2c34481d502fa029a054c0790a09027e0d08c790c920cfa01bc9cf0eb2286401b819d1e16026e390809386161a2423e8eb080f303b404b8027121a089c427895512fa0c2c344809301361d843b189cf0eb2286438b8eb1176a0d541ab8c6f0d6607cc05f85d902c6096c38f872114ba1b0c3c38f0b053a01e428580eb0321026e0498027004a26941c4838b055a027c10a409381da089c3448027012e2434185897d12aa213c1788bfb07121d843b18767139e1d6450c873b1d622ed41aa83570d66095c63d80bf0bb2058c04980eb030205ec6b986cd00061e3c39b8455053a02a42ff827705cd024e0138097121a03b4113868905e20e243b08a190d6606c4185875906ae05741aa85d9052a273c5da80bf1d622fec43b8093004a026c03241b1804e3754479409b813605fe1b688d681371a243b08a190d66187435a853518f6045c12a8763137609cc4be895510a2213c15682fb05b2128c4a181b10132026c6b98baf01ea0ec424340ed81da1d8c0f08097004e2434669817e83df28644e7862304b22e520bfc027004a0d8c47940f589f2142c18f40ed81ea268c1c4838b1786027e0db82e305ea03b404b8025004e2434427895512fa235c18182ab13823c2c37587410e921d1c4fd8721139e286436c89c308d620d40bf86330d6e1acc251809e82ff22e44be8955133a096c16481ef03ea266404186870ded03d6012838905da105204bc0970a7e05fc3b087630eb228640f083a501df036c0138227109e2554344830513c22b8c35a835506ae03bc0f880f4874b0094013889906de23ca164c5bf088505fe164853f012e01942a3802707120bd4171817e814f06744608821014d05fe1c58227109e25f40bf42c9812e009c1c482ed0591029e34480a70d690bde2768098833f0da4388417f83aa029c34483050d6a05f653c819e81eb06945eb409785ee009c1e980f502fa1d8c0f08227012e10ec479417d804a0f4c1c482ed071606dc05280f5004e089c427895511ae1a241b688f3060a03b4196899d0e821d2433682690eb228641ab86b302fe058c0be861d0c6218d46d08a130dda0ebc4cc40f587a6009c11388b905e20e243b181e108760bdc0328547004a009c47983a5075603d402c8998814f0e2c1c480a5014d1a7e25e888e866b090c19a443d887a1a7a2b2c4c90ac9023618e808c8ddf19b437743fd84623c7219ac33507f913f66098dc6863f067427e42d1863e0b4234fc0350d3d0e661cc89248e4f19b476847018cda3a22046ce0501191be633487ec8ddf0c7c688462f80763092312c5c712fd030e2ba8b16807f00fc06141978cd2065a2cdc66d1d7915be3f58ea08aa30f5c734453f87a6141601280270a6512162de8e22888715c455043d3804a0be401383d2882b0d8c77843d386c60d9c47988d701da08064d182ed0ec60784199832d0442080457c43ab842a235a17cc025004e0d8c1b388d7004e22e431788f285ef009c43b40db81b60c2419640af863a0be2050c2ed0705027e323809e804b009c01289a0813f32146c5407b838203840a04025813e009c4aa884f12fa02bc07380250a7e2432012c027013e02bc4ce80e7031e235c33e807b04d219b40128adf0bce39dc2cd8a130746187405086b2804b009c33e87f9100a28644df8b890d660e2c0d18623004902be013897d109e027c33e807b00ca151c057890d06061d143a58adf1cee0eac4ce40af804e063c46b8851013e01ec032854707a62b7c73b8239133a09a433685bf1aaa06bc58180af05ee02621e9c97d109e255433e87f9100a1d2c50c84070d6608064cc899d0c3a08021d5c5bf0ae2357a012c0e712fa213c4aa88050ffe26fc4fd879f17fa1e9c1d5802514c90eae183848485f3052c4ce42dd83961dd204fc09f05ba063c01382c987a623ca15fc361113104161af88d6813f01ec01380650a8e027c082421d8ff2201450c89bf0d6618cc1c4418f85da1892082c84f12fa1d2c0828df711ad041644c836b11e5027e33e8273004e14344f989dd0ff220140e281b7139e28644df8c770d660e2431182ed109e23cc43b88d70d961c8404b890d06be089c758830b08d6096c0fa87e6812f))) (q (q (ReplayFast.packedGroup 6 0x1a3c1b388e910b61984019881a819319f42da8d030bea19345b78ade804b1a5c040802710de00947068874815b26b443a40a997422b7a040c85d004e21bc6e88081099a21c429d84d110d2388c1788b4910ea18742b885bb0b4902061398bb1004e21bc266887110e61b4c430853b09a221a425a808110f2158c2f681c9033d020633e8e6e80f316d410b85f91036276c2c440598ec629ac2da82170bf200cc5ea858880671d9c3bf87650e5a16d4178821701b6139c13d8869005b187412a8c1e80270004019802d1316214408480390a8e133c00989a106de148c44c89f509321994705833906da22e409288d713320b942da838901b60162009c033000200b44c58039099e042442880131172032401c84cf0212214445c8e0b093213bc33e812b02b61a740d98943100a26fc1c682db117219f4516899d11ae099c11a851a802700cc000802d1316042433e8013121a00e4267885115fe266469c8ccd024a235c23a89f51036126c27787610ec60ef42c989cf1432275c3598acf0c3a0cf44ce8255017500b60198079015a00b401c84d50212034442a88bb1c1605ec040402d8072042434b84d5005a02a445b817b9b8208f451c402d82f600b445a417b89aa042438e884d1c16020624c812b02b6156458f8abf0cb20202095c06900ba10c2016c1090d2e135440f88b70cd204ac5cf89d502f600b444e417b914e207433e85f50d361fe450c819d0a2d02b6019807904e602b401084d50212034442a899f0cd213ac5cf89d509a6266c72e817b11b200b601680be82f70bc40b1c81b01b717e410b87630eca1d9c535872d0efe162414183e30c85034625b8657146102b61398033004200cc03c81090d2e135400980ad0152213469c8ccd05e2091c11988d507121ecc2fe87631c0e27d2016c6650932126c2188559005902b6084869709aa0bc40568aff0712265c42487610cd22e7c4e7818f11a602fc180866503120cfa05fc335067102b648088fb105224244858b9f1ade23fa016c02d02b501e600080330072136c03c8095853622c203cc03900f2263425b8669131101e601c898909d62bfc4c3403380260004437887700662164018803310b212d426684d110e221a429d807910f20dbc42b81c906c62184045c1b5177501e6266887109a221a440487ad1016215c4eb810f06d6216c54a8873047a17244b983391c06332a019c85f10d6219440a803310f221d433482f100f219dc30d85c110e221a41b7885703920e3c3b087690f821a7a03cc03310f212d426684d110e221a429d8563039207e2019c0250a7a21c2012c4cd10ea26b457f887280270004012803300f2262c45c8285099e004a03cc033004a000403c808b09aa0a1445d805f03d1022e335898d096e004a03cc3150cd638140008033004a1a5c33e80790212342c26a8a270672105c14285b1040e22d40b986bd0d361ffc45b87cf0b82161419a8e230ad222741268ba9012901e645880bf131100ce012887704562162018c35110e9009618a800104e6009403c8031131621444d0810906da0ce41b18043133a022c01c852313ea127c55d81250066093438081af070a0b5c2d785a707ea388a045c4cf004100c603c82730cd600c425b8020806300040128079062a19ac7028273131a267c0848d0b144e135420b83390d7a16c42e0899b05e2388c19a803111b2093433085f90b5e187427389ed0fb619145358c4a80f30004012886f10ee21e4178805f1bea21c202fc4cd0cc5009601280438cd6310a012c07904e6008403c8697062a0004012805f1316042426780430671017e18a8e050ebe02a420b8988804b01e433e86970002017c4aa898b109e00944cc82f111ae16d46838a951c8a025467a856b0ff2109404e862314322ebc5c4405f862a381433e869704e6136c55385b1015a042419c805f132e0bc45cf8031066a388c33088d3049a17f474285ae80bf0c5426d81090672381433e869704e6017c5cf846700620cd4711866108e609341bc834b035e16bc1be80990a8a18744a1815b016239ec27780d10d39017e18a81090672081c26d8aa70b62381433e869704e639c417885f5087e37bc5a9869b0116187422687ff047e1f3c0978589088e0e8c2b484010936127c420805f08e614843d981fd002a08bc17f85e4815b136c55385b10cfa1a5c4c3898905e237bc2fa8b9f0c3a2d4c34d8961089620143ff82070e621f3c72d844707c615a413e82551cc901e6000886f10ee01e443a40a18856175a03cc6690cfa1a5c03c8b8110e21af42688a2f10d239bc439407985e2219440a867d0d2e0c545cf84cd10d226b42dc88731bde35b43b9861f0c46113c22d87f90ffe094c3e78079067200c410384691cb60f841ec8baf095501e608880fd0dde1f82021c125025e02b40214025862a38140848339099e0cd4241843f01160f2a000c0a1004e009403c8227109e25f44e58c690d120a1c1828741038206e43ac8a1915b20d5c63786b30d6a13a41c3861f000102860328162804b141417c807901c201940128163004e213c4aa897d01421d843b18a1903c226ec3d3832d01b62704324864f060e24341008ad70d66235c4ce861f0592266411186cd097615046584163804e23ca050c07903820e4401380a10049057647988b914b6235a09cc9a3191903be3368df880f7) (ReplayFast.packedGroup 6 0xb44114837481e7002c4d0867d002623cc4be884f12aa03cc486830316c207ac3a089b309f6143c4e78a190eca1ffc41a883917121acc1c58adf058e069c2ea816a81e703cc04a800b07a1030e2678353018503ce00589a10cfa004c479897d109e25544cc80f3121a0c0c5b081eb0e8226cc27d850f139e28643b287ff106a20e45c486b30716367416381a702d7071451e40f3801626840ac800b002623cc04a8e23133209cc4b489a10cfa25f442789550ff21ffc50c877d0f9e1acc30e899d04d203cc2d441599cee2b7a094c107093d0366267818d0cae1262061c0d901860ac206cc2610561030e1328943025a05643ef40958016268433e801311e621dc01c8033099e11e42a3897d109e255445c80951332027c44c8845088a040c292822715be1a7424f8a3308560f0c23987ef06ca174c46b878b0a8217b204fc67d1ba620144098adf0d3a2484359842b0baa117459c4095801622e44d0800b0026020602c88f28067002c016c001131500563b1874f10160e241c58835014a0b0404f400b8026002c01880330102005438e85c91b822a9c32a803914a623c4485899f004a273c0c7883501b2095411c8da30b320b6c2f38ea4802b02040198013001600c40bb8039002a025445088b70cd2290c2dd85710d7222ec33e80251586273c50c8e23106a00b4359409582ee00e401880c30d720254521897912a2242c4b382f1071216e43b08765139e1cb441a8839024e04a40b58283040e084c46a8611136a257c729859e818705dc01c803105e206842e383bd0186267c3348a430ae22bc45518207036214642908557194e102430585dd005609240fd85a68363127c0678a9d0711030e178854708f206c431285e701862b7c4f18db6836313bc1c489d91749068601c81a109d6267a0d0c0390a8e11e471180c3032319a42dd8571186216945ad85dd0f55030e220867d05e2212c4a8890b0d8e38241c485eb0bf634f42a0876316721b2440281e10f6a1a7447b8510802b05dc01c80310cd6289c26f84eb116e212c4bc8951002a13bc2928ba51e7a225a00ac8b712a225e433e808f0072151c23c8e8b1786063c30f87610ec623543ac8a1903c2275c00a8b8915be1a7411385410bf60c144f0835703061e2a04ac5230d722c9c32b8e50802b27d418e8189002a0644313862b0bc202541a6401593ea0c740c481910cc2005430582a4802b11cc20e849f020e0e7c06180148323125c2c686668313197434886930303107424b4177807213ac47840db8cfa0e243b0876514321cb4359861d1d4a179c316870e81030204005803901b6266c0c0899681e3148c4da88e90bce1984743408181b6002c01980390062020438e899f01731ae429187890172186a040c013001600cc04080db007203c40bb82371175060633484b680e7148c35c807315ea253c54d85e9136905f64d18a5f16c105ee17282ef19a105ae026816a82ef086c01c8bff044e058e1788aa50b6a0bc4485890f0d72295c47f836702c622fa078c03908f219ac6858a270d7216c44c0895910a622ec4cf8b9f12d602f6178821b071211243b1876510260784396832b06662dfc13d830706122b5c57c804d00a60b1c07885430179036e005803301b61c744cb8013001600cc040803901b61c742a3829882b30174083815a81b7004c00580330102036c45a8975129a211c01c812b8a8e11e47458bc30c3e1d843b18a1903c2275c5c48adf174a15042fd8b3911ee1e2a06dc013001600cc04080390a8e036c456881d114e05cc08dcadf02362012079c5b100af19f45c486b31ade150c2a086230c6a0bd418f86cb074e1b7c72d822300ae0fac25083f081b7016404040958cc219741b28176810300c44778039010223d435c8523012a1e244ea80b98cae194c47440958072020447a86b90a46342c46d8031113e23c43348a570f0a16d4178803911ce23841c487610ece036c4e78759143207bc3bf8ef107e6237418586891d620d5c1aa86b504ae14d4274829d0ac2157439b81e3081a107c232408186b62bfc44f4033801600c40198039004e020448280b9012a263435c8ab0812b009c01c80950cfa009c4a2896d107e151c2a540b9804e00c40408905130e2cc404a4081804e00e4040898709d62622040c0270cd600e425b898d015a11dc04040ad804e2622040c8b100b3086c064403380260004475403189b600e2005c01300150096181867d0e821fe45b08cd915be081c4c1400b804a002c0188858804b002c42c885d004a21e402c8873004e21bc019885f09a2388c43a866905923504587885a80b32054432886b096a009c43784cd10e200cc42f8a05024e01644308bbb0da6204c111815880b3009c437881510ca21ac25a84cd10e21344434803310be03cc4e3403389a2388c3358b4f10ea170c1348d271cc6032c6ff87e0804b002c42c8697004e21bc2668e9910e9002e42e8081004a21e4056887300162cc442f400b815a00cc438866b04e6009c4378873176221d41788bff10c20c74095852b0a3a14bc00588571b060724246839100b202e2095c87304e62ec45ff88610b6a0bc40198871004e21bc4358865102a271c0e48dd307222a7c3ea8763019e078424f832b074620ba019c66b0d7219c401985bb10e900ce013886f0d72148c1398873176221d452b8bff10c2)) (q (ReplayFast.packedGroup 6 0x16e66188ec80a714ec6d64015801604dc00a80ff004e151c4b68945131a014c458898900b6015a02ec5f51d4a30d4171865080b70efc07f405789fa2412029c02700b2261a026c64f1a2607ac2f784e50f1500fe2db83a70c02271201bc02711d5005600a82730016009c475883f12da26344c3867d0bea00dc482818f119e0d7c113870d1d4a30d43fc82e300f500de01380971311005600a800a8067048c4e780f50c720d0a00dc00b038233b406783ed028d005600a802711d626344c388b10cfa085c2fa88cf06d622446988a0e802b009c4b0898d130e22c42fa80a91a91004e28c8ec280170054103800b10ee004c47980390066133c428801b006e148c4fa80530fbe013445c8069007e2664110808d11ae24341b38227133a171403b8a8305b6250c1c487610ec6273c0f08bb512562702026c8f315aa084c1de83fd11ad00de00d8015040e002c43b801311e600e401984cf0a8e21444be884f12aa268401b88b9007e266473b811a807f0ef42e58a850336346a01bc01b002a081c0058877002623cc01c8033099e214456a8213007e0ef446b80af149a2baa00dc00b003600dc02688b900ae0b244ce40578016004c01988f3003600dc02688b910ee00e4267852300b615d402e8099121a089c0f68015109e255446b89a5043e1d844e7875914322ed4637805680bb002c02688b9003621dc019801311e600e426780370a46016c2ba8015040e0d9c19188d705da0f4448689d304aa0aa410282a70c5226742df80ba809b002c43b8033002623cc01c84cf003600dc291805b03da005442789550426235c1b38371044e2264344830517861d843ac8a1915b20d5c63786b30bb20a740b087190e6900de019801b002a081c005887700722684026809300ba089c02682730026002c47989a10066006c43b8039099e151c4be884f00b615d404c890d133a16fc0128d5f14322b7c61a8c6f006e1d2a04cc015040e098402182d080bb013400589a10066006c00a820710ee00e402e80938a3214843f78573133a16fc2cc8ec700c7063c46b405d8036013400589a110ee00e401984cf00b6063c46b8b8b1339016e05789f50fbd013600586bb002623cc4d08877007200cc267897d109e255445c803f1786027c3b088991432077c5fb8b88807f004c00588f3134200cc43b803912fa213c4aa84ef0a4a2e9479e889880370054103800b10ee004c47980390066133c4be884f12aa266456a82210446084445c88d70036148c4fa837111320d9c113803f121a101c4098c6f009a273c3ac8bb500af024c0938c82809b1d043b080e8807f2144711899d008609a45e081310166002402e805b007e0a2404c82cd1bf5006e005801311e600544cc8ad512d216cc4be884f12aa268473b8adf0ff21ffc50c877d0f9e015a00ac013001623cc02682730036243400a88770072151c031822715c603343a089b314321d946378037014d018e00a8013001623cc00d890d16c226cc3b289a307050136005803310ee0054026806313323ae44ce4063801622e400d890d0026002c59888f28037005400d8063011b002c43b8069006600e429184cf13ea014c05e8851011a26741658d9f0e0102f60ed8918811b002c43b80330072148c26789f500a61f7c1308c9d10a2267402187531c4206bc04684731286118c12740638036002c7118e29002a006c0058877006600e42678e230a4627d44288063133a010c1348bc1026202cc004805d020e246c01f815b0cca16bc4a182d7029502ce3ef87010af20e1416b85ae80c7002c43b801b006600e400a8523099e214418e806301b20dfc1be894305ed018e18e800b12d226642d98015003621dc0198039099e388c29189f5020e1f7c13082a111ae17e4176899d008615e43a98a250b5e06bc23981490c3a15144f6855f0c8a1134137401b801621dc019801311e600e400a8523099e27d445c804d00a61f7c00d83bd07fa127c46b80cf1e69006e026833b001622e44cc85b505e2004c4798877006600e400a8523099e27d402987df03da213c4aa8bc30ec61d940f0872d06660cac574801b0505014e0838ca8809b002c43b8033002623cc01c80150a46133c4fa8063015e1f7c0f68969117225f4427895505e216e45e187610ec61d9450c81e10e5a0cac13d828306122b5c57c82c7009a014c2a189c8815f0f14094409597fe089a031c00b133225a400588b90b6e004c479803308f225f4427895501790056009800b11e621dc01c854712fa213c4aa89a10cfa018c486830316c207ac3a089b303c2273c50c87650ffe005441a86b307162b7c0e281b71242143c1638cc880c7002c43b8063012a01a44d0867d002623cc01c8033099e214405783bd0b96102423180c3044e0c140598adf0d3a179c2778597134d030e061837f1e7102be005809500c6004c47989a1133202bc079800b10ee01a401c8033099e21441be8943025a26742e284d8815f002c4d08095002623cc05780f3844e0c140ac80b3801621dc04a806300d2268433e801311e600e401984cf10a21fe44028a1913f61acc198861d019e055c09782cb133902be00580ae80c7004c00588f3006621dc01c854712fa213c04a80f31132018c4868b6103c20052031c0390a4a133c0818abb1a52077c5f18851016606340ad812f068e017403187df011a) (ReplayFast.packedGroup 6 0x3aec328405b98c6376c02d408f9c46023c08d81358cd216ec2b885a516b633ec2cc859d146e0c8c2ee8667014f1a4c20e408f9c4612d433e866b011e028c053811b0b7615c42d2861d0d66204c4df89fb194a0b7c1c5884312920364328411b80a62642074c8b7132203a44b340f58cfa0704506838a811f023c0bc80f4811f12d45e2808e81eb014c07a408f87161d843b287070e5a39d4459896311da01541af8f1319fd01ee1b088f0804b006c00a800b011e046c09a8025044e05242e4857115de19a42668aa70a8e19f4711814b032e350456185250f92010423a807a804b17242b88aef099a19a4553867d1c4604bc0b78024825f19a40cb8c310f921a440974135802a006c266811b0b922a9c09a808e82972204443888d09f904d62a3800b121625e44a884fc8237023c00d84cd002a002c09a8227135a046a0a4c1c101be0212050c3050cfa1d843b18759143207844eb83571712278456f8a91034a13a406980a082370c1433e811b02f222dc4a8884b17862ffc3b08763041608643ac8a1903c20d5c5c489e1034a13a40698380826b006c00a808f099a26b40c7811b06ca235208dc8b712f22544425809f112d023e00d84cd002a002c04785c90236089c09a8d7d11e104d626685c9154e04dc030823d04aa010469c8dc1135a044407e810f1aae19542ce849507360de415c8ab5029e01b4058855f0a6a04c6504890a8237046c26685c9024e19f447886690ae22bbc094876114321acc30e8e130f6e04be23a834882530e241c582ed038222f41b2887e823713342e48aa7047a0c5c1af8339135a033c087890b1bc229cc5f4889681b70704588408f8036133400a800b0252089c047811b0cfa036c45088b70cd216ec2b883450ec20e2453082ed025b17c443d40db81b604b208cc2f10ae216ec33480550b7204646a4412d92160c2c17889d0811f04a400d84cd002a002c09b866b011e239444f8e7300aa16e41c488f10eca1d9c2dd85710e5a1dfc73581198502081c12a8620811f00544d688b7002a26b455385b10cd6023c18a801b0016046446a836b048602fc44b811101fa298420c87650aea1cb4168825512ce0154178828082330ab408c412980360054266811b02520d7c06d812b831e227206dc2f101b504a645b812906be2352094c2f1051d049e348869303121484603411b935a23c208cc18f11a9006e00d800b004e041e029898481eb09d4476401b80360052079c905077e262206ccb690e32034c6d7409785e2036c4c4401b80021d544c44015812e006c45d814d012e005400d80bb117502f608c80958382037c3d8401b8036025c4cd896b0016005404a80bc80f701ec24c40bd81d2265204ac4cd0016015410d84c11a2e226c29280bd06ca086c04a40bd8b6e086c46c82e512b61cac0f08a6b06660cac067864d0dfa127a04bc01b0016025c079894d12ea036400588b5017a002c09b82fc81e7006c00580f501e6014c4b140a38cfa31dc4b88811039e028a07ac0970036005426680f30e2622aa079c00b006b03cc1118211006900ee10882230442070406f838b0ec607844eb832d15be367449083090e3500d6260867d0bea16cc07a8adf0ff220143ff8a19137e27ec3be87cf033a1acc35a83890726188c31a854316b200ec01a83ee81eb0bd422d8d6c81e717d42d98adf1d06344a06cc90900a613f204bc01b0016005404b896501b2263c074c53b0ac903664ba894d108e04aa061c09f1d162f0c30f87610ec628644eb86b515be1a742a085fb0f15025e02c801a80e3070406f8a9d0715006e03880150016006c45d8097121e048c05d8d63132902ee266841a812f01c447a801b1176025c4cf401b80e2002c00d890f12d6048c260885312b226044cd82f1016701542db872904b20e246d485ad0ec21d941c389cf0e5a32cc187401b80e2266c47a80150166265400581cf12d616dc02a801b1136043c1b58ced11b2081c03bc2e5167d006e00581cf0b6e01542608d63022e006c03b40b380e225ac00584c1133616dc47a866b002a015417884530eca283c05d889a80e301c4477800b002a02cc45a80bd099a0792059c00b016602f6029898e816725940058055098202cc44a836b031e234a05dc4cd1af2195c0058aa70b6206aa059c1c1016624240918da8816713343358aa70b620bc409a8a0e815f246c6ee40a98a4a28cc03dc497123603ec1cd407180f62bfc00a800b1c4601c4053800b0bea1af46008e9f1321029e02988b280e319f4053807111b623c409186e10ff21c32038c4cd06a2212c4bc890b0bea01c461a88d50382176a053c89f115a2074450807102e6227461a81c106d621ea04cc8db11da024e0918d6280f72bfc03d88ab00ce259a046c1c110f501ee57f8015001601ec260808d012613042fa86bd15be300440188b30f82073c70d409391e2225c4c8836106d6089c0a888d4811b02340338dcf116502366e7899080f704dc266808d0382024c1df889f103e01ec43d4093899a22dc478884d112e043c7058d78811b1334335813701260efc44f881f062a0234377889d017e044407e8792812719ac09b88b711e221345a78315011a235405f811101fa1eca046c67d145901ee377810f0a4a28cc676849f08ea35c200dc207003501de3358315069e09541c589cd04fd01a62fa8ea3141d)))) (q (q (q (ReplayFast.packedGroup 6 0x22c42668523019a06cc2b085350d6a204c4df89fb1346278444e80cf00e503362668085019a033c03989f082af022c02a81570982148c26686b90d120bc405a81b30ac214d43b54157804e23ac39989868117055c04588ab01670bc40598c3312c502ce02f836f11fe2fac445408b8166023c04580b302df023c1b780550d122f14178838f16fa1d843b28a190e0e1cb467f81231cc102ce0ab836f00be02cc43d8bbf114102ce02f84c10d12397402a82f119d602d40e088951032221c4408123016502d629184cd0d720e3c3b0876514321c1c35a81470a6a033c2b0855d15ea10bc05a846482af055c0ac416b804e26120a8c027116205444c24159804e25820abc0271162397402a84c1131219a40ab836f1121055e1788beb03562412026c0df135d009629d80df18fa07743ce401b804a0d8c026808f08f21a5c00d88ab11ca257449f883712ca258c72e82f1043614ec0e78d771cb22cfc02781c681e318c42c2825f095d012e0a888ec808b386c476401b86d20d9c5e2838b0ec21d9450c8707033a324c00d804513e222d443d804b1165006e00d8414809b1a3c35c84cd009a0d9c32b86710b620da42e780f111ca25944458077119103c634780f10eee227a078c05505e20e243b287670e5a1dfc140825501e100961b18027116223ac012896082a3073c795414f9c2a242a0a6c90501fe1ae46b540f58d72133429189b50ce2183c304858b0b1e27fc4bb40d9804e22c4475836906ce224446780b9838202ae06f8a5a813f16cc26480df135e0ccc02887490e8e1f044e18bf1135202261fc8c1c80ef0bb41108e58809714ec06f89af0666012c3a487470e161f044e18141078e13d42a9811d07320f941f1858680db133405c406986ce2352031c341110101162a882f10089013635c8aac808b01545e28391167e1d9410d883d0e0e263c06f8cd4804b261c10d88b100aa13041b48d171121006e44f88ef0b6e015403b4015802a0114486800b134200944b4897d12aa388c0918d6309fa23cc026818f11ae016c3b0801b0715016e05580331339013600589a112fa255448681231ac613f447984c1109e22e402a8da9133a070444c8b090982206c3b080330b6206b2022c015004a0f440268479002a2684022822712d2002c45c80550cfa25f442789551c46130402d88d700c622641b588f301420c141c58cc505be194406c874113661d6450c87ff15b22e243598a9115be17642158bae80c7002c26080550cfa25f44278955038229846d487610ec61d9408e87591432275c3838b890d6603740a385410cfa2b7c5d2842b0baa060c3c7835906ae07dc366405b8cfa0b9440d87610ec61d9450c873b13ae1c1c3968bbb17121acc2a0861d00a6018c56f8ba50cfe10ac3c54045802a22e44d0897d109e255402288f3013e2264005897d109e255479b881b17f217b479a8763060e0c242a080e313ae1b3402d8ade808b00541938353008a00544b4800b0982388c02a89a10cfa25f4427895505ca206c3b087630eca286439d89d70e0e1cb45c486b30a82187402982bf00c70b940e080dd16fa051c08e86cd00b61a84287818b0f1e176415a405b8c0e17cc3c74053841232bc13c85b107ee2672026c0150059009600a89a10016009401ac0531325009600a8999134225f44aa800b0a8e00941138001006a243401ec30b169a19f43a789cf0ea21d6c4eb8761101a0d5c6ce8adf174a29845c484e9126100d600a89a1133225a4005803d006a23ca01ec0151332009401e800113162684005813700c625a44be884f12aa013416d8d6e809b0c5411a8339022203f43ef8b4f04c21954144820500da0a7c0448385188e29ea01fca61113100f600a89691342151c0128227117200f44cc85b7001619f44be884f12aa23cc56a80a1060a1b5401f814915c6013463f82df0712344c3a081850bde1d642b6817b06a900f600a8025044e26644d0800b0a06235c4b4801b12fa213c00584c100aa19f41c58da90ec21d8c50c89d7171236745d284e3094a0c4402d40258a8e00544d0897d12aa002c034890d004a13f44794025801626844cc803d004a39dc61a403d801600f40e082be80d301a400a89990016005407a88f3134200d44b4411b807601c207ac31d002a268433e800b026e388c1af88d70c062a543fc87ff14321f3c359861d133a010c1348c49081e16a2064c1e101b101de10b807680d3005445c80151342266403488f315aa0322051cba112b501a60058069057d016e26080550b6e0e2c6d489bf023a36c4254402591ae006e0e083ce802b006c00a814d003622ec005801b002a265429d896b0992073c2b18994802b006c00a8027131a133426e401b802a002c00d802500b603d41138271011e028c02985c91292241c18584fd169a23b44e7823d0ec229844498973021e380c19c8319002d03d61388053011e028c09b8949120e048c27e88ed00c203d412a8e930ec103d61b081e681d31724553823d19da124c08880fd0742167202dc025002a002c02d80e881430524182867d0ec231d405040e9886a03a2047c4c1097e258a02dc0250036005400584b51c46023c113805b0322046a02dc05b1156022e45981cf0a76022a02dc66b1c4619f408d85bb0ae2169430e80f500b6028c3598813137e27ec65282df0716278457188431292) (ReplayFast.packedGroup 6 0x2c4d1805b0ec1000e00d8227002e011447983050d12388c4b4884f12aa002c45c805510360b941098f351db61d843b280d301c618744e787590e5a014c5a6835504f2000c14b825c808b002c00b801506de22640e0836d11ae00cc711838b0ec2011445c805b80b638a448640458036089c3448017001607041c5876114321acc30e87650e5a1c1c4b484c11c46213c4aa805505ca03740298da916ce0474001872518de16e42fb401b802e006c00a836706d2226400b88f30016037c0e088d70066388c0ae838b0ec2016c100890c8067005c00580331326073c02289fc8067005c4cc803311e6002c4b4897d109e255400a86970a8e01141138689060a012c03087610ec61d6450c81e106aa31bc35989e115c6187c06980e304222fca030c04b02920184182868909820b7463f838905c61bac37986e50eda018c111821116b23474361807d0e821d244d980d308e203040b2825314321c2c0a186c5096211ec289857f0b020f7421640638b661a2457187410e8e28644e186b30d6a0fe431885410f1e0e9c2c4406188d627dc4e5404b84423b744d14045802e266401988f3002a002c00b836706d2235c03b889880831b8c5a681d31af500ce00d8227002e25a44cc899d0b660054019884f12aa002c09b836d06de235c44c82ed0bf207045f5838d044a24343b183010c9a010c1348a6b0b0a312470040338066089c3448015002e26644b488b90b6e002c02a8e230ba20bc40ab899d11e602d43b0876514321cb43598639050100ce00a801712d222e400580550982006c4798ad51a2e14ca00dc3630029005e0208065003600540058017009600cc1138033011e01cc022806d02ee0c144838b4d139e1d844d188d113d62642022c08f1c460cec713806111aa0dc40318ee7132100ce04585c90066023c2e48e23008a19a42b882c915de30c4097816d0526081c0be88d0808b023c485806105263c9a019c06d011e388c47688db11e2073c01987b90089022e0478e231c4e0d9c46a806193461da43e08991039e14ec5f889668097006c00b85c90082019400a800b0d7213342918e15030e35ac33880b90cae26d451884970c1e1654025822706e606542b085670a6a119405880b7051a0954098404b899a1ae42e486710cae28c40678d6b0096304435c8d6b029d012e1b488e511b63bc443f84c102460bb406d40178082006c00a800b00c2012c11380170d12023c711827300e600940bc808b039e3294391892281171a24139890702461c8c47e89910dc206e40e580d301c61d043b08b611d8a252a00bc1370cd62d3c631866b1c4626442e182691a4e398c6ff80cb002d01ce04788e511da073c7778a3f008900960128123052601cc449402591b6241c01288808097023c711804b00ce022c036c06d11fd022e03385c30116073c22b853b17e2075c3dc87c50f761ab41298a1900662e0c4df8a6b174e067473086b711b6242416e838f0c8a191c6dd80f0811723b4483809500d30da4449404b809601a4485406d811e2394149896280d3023c4c8829311e1012e19d804b06d2018a025c967132e023c4c888f108ae25e4425895100950186032801b00da0052020c0150036019400581371c4601a42e48061047a0954020816d06c60dbc113808b015a19a46b440ad92163ac44e787610123298444b408b8cd6356c0744069802a006c032806900160d8c113808b12c62eec0e78813137e0db404888c8811701a471180ad011603647738c091bcd03662e1890700661d8405aca610271022e1b6808a815b388c1b6808b0b861fd2045c99711aa16cc2fc82ed19ee2642034c15300d901960328159003600540058e23004e05ec47586b900d217240a6818706062d3446789cf0d4d01ce0e080df0e9901a6013817b11d6002c4c3806911220da41138689128a25b441f8273026e16cc4c48669077e170c482803315861c8c3a087610f9615a40dc81cb15c63b142d04069826e0254079406580d2006c005813709c20d44032898880d3006c00a86b900bf3004056404b839e037c03884070da21e7411187c5102614e432488a913520c4c359401b802a002c00d804b044e017c01388b1011622ac26088b3116e073c334806880bf017c0398c4d12c501ce3448bc30ec21d943b38a190e5a1dfc56381191321017e02f86b9016a13342918a43017226d4308807312cd02e632e868b0d1a060205ac027017102ce44988d112ae241a02fc05f016a02cc02f816e816b023c0a8815880bf0e5471180b900be0dbc1cb89670d12015444b82f1038229cc05a40b99c4605c44c4404b809622ac2608363113e02e445981cf052622843358069916614ec4558e23116e2fc42dd85710b4a01a43dc40b9804e22c4045c6b9099a0ee2025ce2306c60364045808f009623944b182930a7623fc33582f11aee259c3b085bb0ae21694034ca191e11012e045808f009601a41b48bc480d30bc42dc8055167e0e3c10987650ece1cb43bf811900d1022e35c8369099a0d9c521807311ca222c05c88c880e70bc41c487650e5a352439e88f080370054005801b044e022c03988ab11ca1ccc4b2417b81fe23aa0abc21b0b6e317c10d8ae280e7022c039808f02ae22cc0bbc4570a761b420abc05500960bc45e187610eca28643968bbb16fe263a039c08b004e1a2435c8157113e)) (q (ReplayFast.packedGroup 6 0xf411340338002266401688d70052268400583150066089c01b88b9046a0dac19c8899022203f453087df0e4e014a01bc00115fe2682019c001020a00b6000818f134100a6000802c804b048c25f853b0081006e26885c7077a10141ff80b100d600ac0148d1a802b19842bc80ae8003000400a80030016006c019803b006e0264022805118c612fc113836900490146483898f024601444718838808b13442e6804480a32d844e0822101be23441b888928077002c0008363044e318c005801500020dbc5e28363044e0db4019890711a20bb45b340338006002c00d8001002a2abc268816b006600da00dc001000600ec268801b0b8e011633c80278d521aac312401b80020054005801b004e0264028804501262282022c00b002e073c1b38369012622fc0558880804f000400a800b06c60db41b7822718c602cc459401b800600ec2688001001619ac022805100b6017c00d88b518c6089c1b38369113a01dc43d401b8016009c00b81cf06ce27c425f82f11cb2006c0cf405f80b6000c02280510002170445b80278016005c1b38369004d016e001803b008a014400581cf08f200041eb889f11de239c4708c63097e14ec1138369082a21fc10b82e507221d8c3b287670ed229ac383877f0f82037427a83c70b6a17e41f986e90b1101460008015001622cc4c788ed043639b45ff8e5900d2089a022c00300761344000801500160d8c55382270b82318c4c8403b802a00ec01bc0ff006d00ee00a816b00160004019c363002d006e29d8a5b1e22033c3b087630ed207843e0832b0a9e192432784ef1576340200bcc63044d000600180150d7a005c00d800b0002290426881071319006e00180150d7a005c2e3801b0002263404b88b0802f000c00b85cd002a1af402f801b89a219e200bc0150d7a000c005801714ae006c022899e8037005435e80030016005c52b84d107ae006c113803303a20dac4cf8053132237846bb4033978a0e2c029899e803701ec5e288f106be0e2c3b189d7133e006c6e488d2802f00044c68987130a22c433e85f515ed005600180150d722d9400184d7002a1ae440b800b0066005c01d85cd098619c432b8a31019e3044485403b802e000c26b80150d72205c00580330076089c02883710e2a02340664051932e012c46a403b86ce0da43bb802793e20bc431f401580660c9c001802700a2005401d85cd06ea0ddc11c8525150a1984728403b8076000c0138033064e014400a88550986243c005805b017a0dea02dc3bd0b9a14944b98b77143a394407d839e807700cc33e8003004e005402e87f9143231dc40289fb00a2130c2e6800b09ae151c0c780610472016c68d890b019e270200ac015004e02ec02840158cfa000c02884c304e6002c01983270a8e005401d822706ea0c140508c7f055a0e2416e82e300c61c3402b87f90e6e273c65e808680c724244a684fc80af0c1433e85f50e1a1fe410e87591432015c689403b802a063c01d40158cfa31dc4ba8015101500ee030836502960254038890911f620a401d4061917e231427e4051800601442e3802700660c9c03088bb00c6149472886250cc22a1403282bb06e901961de8b77019e0d9479a88d880c7000c193837b00b6267a030c027000601442e3805d100a11240c7889d00b622da02ecadf174a179c277862480a3000c0058027006601144cd88bb04360bc45ff8e59044e226c1b288d902c6267c33585c10d9e2f0a022c00b064e19f4022822706ea0c141568051115a207445a817301421c3463f838905ba1fe410e82e30dd61d6450c8d1314ba015e56c86b3042232b2028c059178625d40504045808a22b440e88a7116a046c43d8365025501163788059108e25d4224880515be37dc2fd88d3008a156a013c027131a00cc013894512da002c2a3800300a222c4261805680a319f44a2896d107e030a022cdb3141e24843b180c9167100ce00b800300661ae452b88f1002e000c01986b914ae135c005866306de0d8c1b68227121637845f588968067000c00b8033008a171c02e852500a2394431283750cc20aec542405d80060dec478805b877a2bc415d8aa280a3135c09383bd0b8e14945bb8e510c4a04340c980fb0cc219943db8a8503fa07ec1ae86f911e1011647a88ef0cfa2094473800300161c343fc8805139e1d644df804504e6130c46d81291d8a017404d8226808b19f4477870d100a26fc73983888067000c26b8033077a011419b8dbd1a49011671b8d248067011401982270016000c26b805111b20dac44d899f0cd2170469a8aa71176243c1788bea80a3000c26b800b00a234d45cf86571af20244029c6890ec6275c386899680a31a24028812d05e20e243b189d70e1a108a028c6890006002c530876313ae1c3445a899705e217045538beb12110116019800309ae0ab41bc810f1af22ddc32b83a31a6a0bb41c4876314d6275c6fb899b117617e42da82170b1100ce1b080330b4622542aa889a80670d7c00581c1006601d446985f5186900ce00182ed07221d8c4eb8b9f133e006e54a8996802f000c0138b9f131100564eb870c8007005c02288f30036089c00a896912fa2554005800311ae0dc444c80df03820c1434484c100e229843b087650eb2286438383550d6636ec0a38141058a07c40288d1c8007000c00b80331c46) (ReplayFast.packedGroup 6 0x28643e78301062e0c643e1858319ae244400c89390ada31bc1aa835706a22294025821706d62fcc0b0888480fb00e40808885019e24dc1d484db00f624f45ee850d0cee16c45d285f509e101ee26d8bdd0c3501d63348b3680e3005c3cf87ff19e101b63b8879680d71a44333406586161d743ab833d06aa09545f7405f86ae069435a405d860a279a01dc65b0cba1a2c6518ac90c1e1274010859e805f230c6508c52804f1ae407f4021927601d449b8063005e008401380f702061f0c118837a804f008449e867d00c6237c0138075126e00ec45280cf040e218c03c8333125a1d043a389b314321b5c3ff8c1500d62b7a010c02700ea24dc01d88a500c6237c01780cf040e00844318079066624b43a4874717ba1c2c36b8071110a044c59080c5126a03d42668523017100860138075126e00ec26a802100ca16542c8805f0ce1009e03a89370076018c017802701ee040c3e1823106f61ae4010402780ea24dc01d88a500c6237c067820710c60ccc3a487470e161b5c013892d00e222145908bd900da24f2013c0cf00c6237c103833313661ffc03a8937004e017449e407989a2006c3f58b2480eb00ec452806311be00bc06782070afa092c09982bb00ea00e4032893d0b6a01e2032c5470a462f6403286ae80f319f42fa870d1d1a1ce43ff407591be033c089833306e226cc49e87ff1b9100ee01d807b127500ee49d803b0ade065c49c403b805e1f0c07d806311be033c103833313661ffc01d893d06f608e46e48936807724ec01787c300ea08e415d8367122224dc067806311be081c19989fb01f6221403d803b00f101ee2e1893880f31b9c06783330e82286407d888501ee218c418892917b231bc0e1809f125a13445578077981223e203ac93b019e018c46f8207066627ec01787c301f62214063825106e600ec728868f019e018c46f8207066627ec07b8863018e01d4357805b17b101d62ca8497099a016c49a403b8a4600ea039cbd91b9224f2038c02f040e040c07d88630f8630541188ca080db018c46f80cf040e0ccc4d987ff0e8e1b5c3a08a19005e2b7c33e85fd118608c43e180f710c63054035c6310d6501a635c803880cb194c25b803880c7081c0848063005e03f43e18233045e07ec0ff88c3114a328449b85f910c624ec2da89390cd239fc30e863d0fca1cc460a87c71259018e07e823a80c329f4175405f8cae148c24b401385d2004a02dc4bf0a761f143d7892d1c46102c22b8bf1127206ec0e6805f00b612ba02fc66910261f543c188311252191c32584e50d6218746d084270856017c1f8858300aa24dc45786fa80bf16c42d984590b49016e29d87c5097e24b45f889390cd207340dd840b08ae388c4098783106224a409d89e900b6109c2b883f10b6624da02dc8130f061adc4f4861d084e16942d883f0807724d401c886303861f1401d40578002230a029c937127a230c4888603136101463018afa809724dc4618217114901161238233073d01065788233048e0e7201fc109099e056a01ec48b0b2d00d62fa87fa80670ccc3a389c30e82094c26089af09560f6c1ef8588805b10dc30c400b80162702014c6990c8a111a00bc0e115a500562368480802716d410b827a8017048c3a1400389ee331a000c001002a2434016800311ae0db4479830300162d344e7876106e200fa001c0290006000401a8999005a004c28e89031a7e15cc62b8acc802700a40018001006a26641de802d007a264c2658013134e127c00b8473019e23cc69f8f35006500f60008015121a009400540358002005c4798015121a002c02080951131005e0008015121a00b41b1822706160dbc44c8bbd001500560008015005200b4001803511ae002c09b803d13260d9c00b4035800200d4479800b026e000c0168029002a00f41568993039e12fc29d8c63044e0da444c80df02ba172c06f81cf077a0bb46118e590eca1da410387070f822bc40a3855307aa100a01ac00b026e000c000802d0052005401e836f006a226201ec3bd0a46132c00989a7093e199432b847508e634fc2cf802f0fbe07ec62440158002005444c8999007a23cc020c02d00020da41b882270096235a01ec001005a03b400ac0011332002c0e08015006a23cc06f8085044e00b4000800b00ee0e0a01dc4ef006f12fc50840358002264c0168035001607040168363071a2b141134015800200b400581c11332005447980df00ee021475788d6802b00b40008015006b0bb40bf4015800200b40bf8001133200b41b18227001607041c7876114320c540018001005a00a401b84cb0a46151c428868918de1acc35a899d0086187400a866708ea150c01a8ccf1d3a32a43fb40378996148c32e8ae50ef100d62fc81c107161d9c3bf85b10b8a190c45c821700f22cfc210843c8067389445c402d800226840058035000200b401b88f2805b000c00080290066004c1de84cb10a2002c01688d715d6091411882070fbe01c423a80a9113100de0008033000600a42658851133a2bc40d480fd0249004e26586610ae6004c4d340338002002c4aa884f12fa26644d0803311e6063c46b8037023622641b28227001600044be80a107120e2c427818f05c60e1c52e8056806f00044cc89a1010200ce000899900660004486802d11ae00a42a38479134225f44aa800b06be))) (q (q (ReplayFast.packedGroup 6 0x199a019c033122d025e019809681d700cc075416180660e620afc0331b6105760198d7282b700cc228415980663472041c0330105055601983b6829f00cc3654147800224ec35180be824b000449d410980022d0207fc36b00ad029639886db009e050c0a38117014a2d541a740e989a20106068814e8077033401d8041077a03a4092840507fe08f412381091c6900a62fa802880bf1a2402f40a98a8e14c2022c55d0089023e28c804481171484022407b8a4a0112033c5230089017626d804480b71334022403d8d72011201dc4cb008900e626b8044801719cc35c800a8067000449740138b9a294c01c400b8002011449d800b0026023c49b4013801624f402c893b008a00e401e400b808a24ec01c80ff001600cc01d8937002600f64528105007a003201dc68d0d16107401d4033808a00e4005868f044e34cc019400b808a24ec01c80ff0016089c019886300ee016c01f893706e2230c02e801313f6019c452405b90c6134401e892d00b61cc41b8800d011500ce4428863125220c406f8305065a1d0450c8c730e921f040e18689097e14ec3528b7b09ea0f1c0b38da0801700e4022893b01fe218c019831d11f20da444280df00f6002c3df407b89a201ec02d403386d200cc44287bf0072218c06f8045127603fc00584d100b603444fd8a15066603040aa400b8072218c022893b007e24dc0548221114a12fc06f81c300160ccc47c89fb00cf2abc02d4033808a24ec01c80ff10c611a423984bf0a760da444280df0386019c01984ef0912153c01f87c5126e27ec19982210f7d00ce29d886306ce1abc461803d007e2f6c0194067897e221406f853b038630fc09188f90bce021c01984d100b627ec0338eb3114900ce25f8c3f024623e401f89370152088401988a5155e24b20abc66b00ed0556110893682a7046472b80f281eb032c07a414b8f4219140a5415182120ce2036c421076a01b422f414f817a19da0a6c5f50291052e4e180728293143475f801682770144395895a82730144395400588ea001451b4041808203f40924045800224d2002c005008902be00280ae824b00140924137800a3a7209ac005083104ce0028d4682630014645412f800a0e7a096c0c101b2167205bc0d10ce901d603a80b68143028405b4041808202da095c135016d04a61a280b6824f205c05b40ef81de02da092c1a9016d047e0cb80b68237353c05b411982e202da089c6ef016d043e4dc80b6821b166c05b41078e3a02da082c351016d032e06580b680cf019c05b4101954602da07bca57016d03d669380b681e726b405b40f199f602da076c7ab016d03a657880b681c7290c05b40dd84d602da06dc269016d03662dd80b681a319a405b40cd8b7a02da064c5a7016d031e2d580b6818b169405b40c38aee02da060c571016d02fe51780b6817b170405b40bb8b8602da05cc5a9016d005627b8014801f038c697400d980202da002c00f000a003400087c2816f000449c40b590061f04205402990061f4c01440b38db22d8a058c5fd1b2101362648055009902b634084f30d3102ae36e87f880c3018457040378f3e00da049c97b196901464eb8a6b042e0142039c5f508dd007649e85fd0cfa1a6c402873113f6084c1748a71055a20c4494832b06662d84183830900e6007447c86c3126e1c7c0558cf3125a16e451083bb012502ae49e82130bfa19f434d880513f60cac03989370e620ba4139803901fe1af4431807904c501ce2fc85b5042619341818c4b11f21f543e789fb0ffe24ec03980a98a8e00e400940738bf224d40398adf127a02143af8862802717e42da82e910c620c449480a918961f2c3ea8a1913f61cc45ce8013162a02ac324830706061b0c38f83bb0d6502ae2fc85b50152312c3ea821310c627ec04280aa815317e42da82130c9a24ec05480ab9a2624f2054c9390ad217e42da82e910c6084c05487470dae1dfc60a8013125a095437f8c1e8153218c1098084814f12bc255811d033102862b88b1c813f0474023409b8f36273c7334099860a319a04bc68906ae2b640af816117bd021e04388c28103181415b84290b1100f62a380ff09a224e43348e2310c620cc33786bd012e24dc2b88c310c1200f45518d83078a12442498d1f0ffa020204bc54701fe1344711866f0d7a218c02d89fb010a24e443182070436229404b802511f1025e33482691cc60a2a04ac6130c162d02049c8c31942084c13d4091860a1a0c681408f8a8e1af4627408d863a28ea045c02f1149021e3068328810b0cac199830501be0f9a01bc7bd006d01c60388884810301dc488407d9812244200dc56f003501ee36d8d5880df0d84442402b8d22029a00cc019005624da00cc0191266135401fc9ad127100ae01c807b127a01f400c89331b921ffc5ee87cf163e289c2d889390afa1354084871d00ea00ac1d18e5b040e05a419c81bd0cca3b22015c10916e6127c24d855908ea00fc0aa802b023e01ba03ec07b127a006449984d5021220cc418892f12520c543358d0b050a105c452893700fa24b405f8e7880f70064499810901a200e200cc03900f6006404084eb1271020630b89348033006403ec0751271006601c801900f701ec49e4019926e24b403e803909b60ea4418892917ba19f433b85b108c217d46e482070ff21ffc19c81690eb2) (ReplayFast.packedGroup 6 0x1e407c87c2822b034406c809b0ced044e06080d901a2031c06280f105aa18a42ee82ae822324f42fe892d098e115c08887bb19c62acc08981151646237a08ac23d025a0e8c037868319dd044e26380e7027a05cc1f4823d025d044627f87f0815305e4054410b82f2045203cc10b00f1040e1b7807881f703ec03c40f981f201e207fc52d00f1029e25980a6801f00a4007408580020212015c475005500be000802e81fb16d40c440cd8182033202bc57300ad025e068809681db0d8403c40e386161bd206ec5fd15d902de2dc892c80af068402b40af8b3a0ce41d180cf1c8d025628f80788087036c0218a3a80bb24b4057893c806313fc3504027807a032200ec01d08f2000402e8031004e00640b9403181a200c433a4069833e01e202ec05d00d202dc2fa801d0cfa34540b7405d800224f4034809502e6000402e80d780b2229205bc00112790256000801880eb064c03c406980ea007423c81530301007600e8001127a059c068806913a901ee0b48910803b000400e84d51265007634b8001016e006449988df01ae01ec08189f50932127c5348657074603740c0841d1b82229400e8095026603b206ec0010032237c2fa8dc90ffe1f3c06e85b51059035e000801911be20c403c80f3126e17d46e487f9100a1ffc50c89fb0f9e037410d85b5088e396c074864d125a0cc41d383ad01ae05842a08b8881bb000408388a4816f02dc34b8d8e81ab01ec03c405d80ba0412057c2e90bfa0b4a055c9d714d633f43018d0c813700e402d81650231024e00f806e80f30004442400f8436003a03bc17f012500ae0158325111205d4463407188d6026a01bc501038600dc6734017800201dc00b81771266062c07f8071127901de0c58077030a000400b8177127a06046c780790a0e02ba03cc0f71c3a24b203bc18d044e01e4000801702ee089c055831500ed02ae0bb822702ae02ac19c40798002005c18c80ff02a224f46c7817702ae221403c88a51aca36d40bd818080f3363c0bb8079030200d407b892c80f315d4283827302ee363c0e18079125a132402a8b3d0b721fec22b87bd030e1df463040ab822203f409a408f8ad201ca031c46b1c81005e0478017000205dc0c5893d0cfa018c47c8a45059e016c442814d02cd018e00b800100c600344524063802e0004047818b127a0324496833b106205dc06880ef0cea059c25a80630a1a0354037874f1045023e00b80bf03010196286814a80c700e4496816d01c6060200bc1a90002023c01e801902ee24f405588f9059e22140318a930ffe1e7c00b40638cd60c5401e816700c603f408880650262199c1018c48815700f449e867d015603740b3870d0356060206eca93015f03fc44240ab861602ac0bb408f807a000449e80af032a023a057c001015e081c0c281990336060407f80dc815f000401e893d011f0ce433280ff015e2214499850d011d03764428177114a16d401e893d0bea19f46e487ff0f9e111c72d864b0746037425a805b1bda24ca06ec67d008224b42308167013a126a057c05b093213bc047c68319da00040bb88f906162d343a789d70e1a1a840c085e701d901963328065011e02740cc8338811f19940cd833880cb11cc3328137091e066c0498181031a089c2fa811303361a0c34d880500021994330806480c719ec32e865f0cb60004499805b020a22940d581810bea16d405784ef011e022c34c8b41100a1ffc34885e30f9e089c094849b00c603f408887c3040a0374032c06511f104a632f83a3092a38042c440af8302000433d865d0cbe196c24c80af092e246c03181af035a104c0c786910792037411380bd11f204a43fc8dc8835f104402083c8835b063434a41ab80b603ca0d4c18d044d015e7658056805b0ab40164095812a015a017c2ad005d063e0c7805680a70ab4029404b855a012a099c13300ad069e1568ca0834b0ab430c41a18c16015a0cfc37100ad067630a8056833708bc02b41998482015a0cbc24500ad065611a805683270d9402b4191937629ac240864b1895063e2bd82a2831b0d7c02b404d83860132049c09300ad062e1b68056831317e45e941878bce17f42cf81858486015a066c247019a0f020c1c643058618ea023c123151a011a0c0c001126d05fe118805682b7085c2db82e908ae056a0bec3051b8905ee01a892c82ef006443141738002237a0b8c5dd018905be27f86988187070c68480c280a301443ed40d5875211ac4dd8a6b05d611fc001807301ca0354284816082db12e40a5c46b075211fc0a58ec082d717e40b4c36700ad0426036868b0d1a0422032c68900c9057e074892c82b717e45e88c1482931a2409440c38a0e2a1a007c5f5001d01ae061806a825f0e8c096400f973a16d453580ad088e1624106876f0c9a003a08dc5f50cfa0522056c5f50b72078453589d7173a083441683f9015a057a080c0d9020103be02d86748137026c5d140e384e60f5c071805b0235032601c8126803f37243fc88050ffe1cfc3e7801e81670c54077409d88ea04ba037c06f122100a626284ff01ce086c2fa802901662d7204bc0d901820322036c0670d5d017e3bf89c30b1201b4321401f94321d6433e85f9042e0ba42da8cf51a0e391410680810b12193404e8c6f003e017c04b815a82cf000449941658072388a0b1c3150086)) (q (ReplayFast.packedGroup 6 0x115c25a89291062024410d8709122202b4382872b0ef6050c0a2827f07e2008c06981bb04aa057404688f8800f000c0b384d510c613444968055001224f400689370bea007c02d8457096a20c40038475004e00a424e83a307920fc4537841f0f061dec00b89fb001e237a014c009127a003449b801f0006059c02d84d109de00a40b9801700ba02ac3ed40298006059c23a84d510c613444968055001a24dc068805b08ae002449e84b50122030c48880ff012a0c940358b40804f000c0b384d510c61344496805b001224f43fd80fa801b00344528011804a001400887c2800b000c0b383c5000a008409640258006059c2688e2301b2016c26a8863021a23e4095807c800b000c0b384d510c61344496805b00120f140968005032e237c02e8bcf005d004606c80d10006059c2688e230182031406382d5002211d407883210bbd007e001816709a2016c00480b7003b002c4524015802a24dc06c80d10006059c2688e230182031430e805b125a115c004893d0306190408782e111490056001816700b613444968457001224f42d985f50305001600b80d109a2388c06c80c1000a0404062849d0bba00b2009c00302ce135443184d1125a01542dc8b7f050624dc103812c801b000c0b3800900b6002e6c7800c8013034400a88df0016009449b801511be000c0b380bb017a2294496821b003a218c0048013010e067428e84731a46016c02680688027000c0b3801d10c6005446f8025126e02ec452821b017a24b42d8801300b6019c01e806d0212197433d8085092e1d043a383a3085e286436b89c3008a305441685350c621ac2009c0bd125a02ec4528013003a218c19d801511be009449b85b102d2244400f80df00d1007e34483050992015410d832f0e821d243a38a190e161e0436b8c7118de050c60d8a4b04fe129c019856d0131004e47c800302ce034400980bd017622940128937003e24b4604815b00f50096068801511be036400540158006059c0bb8015007e051c268805b1c46034406c80c1000a031c5a3816304aa244460288f8802b00a41eb8025007a05dc00c8e23002a2294018802711f100c618a80db01ea010a00ac0d10052005449b40298006057c0b34025804a24b400180f702cd009e6048a80804b24dc00688a501a200560bb84c1002e000c0b3801308ae14ec07e87e30f822fc40e18102802700f40774009842600bc39780848007002449b80d90006237c068800b017e03cc6c7809a8013007c00488a50006237c36a892d002617d449e80270006237c00985f5127a05ac48885f902fa01a2009c00311be002445286d5125a039c10d85b5125220c4009893d002a111c2c483f9041a009c326864b07660ebc262832f0e821d243a382530e161b643bf80a71836339c60e8549030500563ea89fb0109004e00488a50006237c01486d501ce086c2da8929106212ec36083b3075e004c55e832f11f20c043268307115219ac22387970f961f543e782530db602943ee845f030605640a7814103462b72009c4bb0daa039c10d85b50e821d243a382530db2270c00a84470106027c0b04009804a004c4968009126e000c46f8071003d009647c801f0cd6002449b8013125a0ea400188df01ce388c17587a10176036c4e1800b018e023c49e40138062173400188df006e24f40098863004a23e4335800a806f00c400188df0d2e363c55f8b2310c500c601c85cd001224dc00188df003a2abc43188f901ce00c401b8075023605a449e40378006237c110802701ba24f2018c00311be039c48880310ad203444f081490e8100c6488800311be0c0c34480628013002400fc01d10c500262e4800311be0344005893d01e62c8c04d4003802e05dc068800301b2030400484c5003e30ec49e85fd00621ffc3be879f006e08f40508b4b015e10cc18d8319034a1f0c2ee80cd018a0f340884037801205dc00f8c3b127a005c2fe803110061f0467284c509fe1ffc3cf8c0f100a1cfc0378683000624a441888a5034e11ac5ba847f01ca0e8c096820714e20acc214807e803f00dc004c115000705dc00b893700060034025800901c201840bb800901c224dc001800d114a16d400b85f9017a049c0648c0b096a140447c81910e0a3562004c937125220c400b8003001a229461d80931279000e49b8177002e24a44188041187601bc076893d0d06014c3ff879f0f9e002426383a900e6000c32580ea8013010461d8937002e03b402988030f821ffc3e7879f100a1cfc49e806f0d0617e40bb8929106224b400f84c509fe33946078009034e16d410b8e8f041a391404086bf087100260208c3b126e005c076805310061f040bb893d00de24b400f8ce509fe131405e87ff0f3e201439f87f904a61a0c00485f9003224a441888a5020a11ac5ba847f01ca0ebc02388f9062a33b405980db0086045c06580b9079a0fec25682910a6e0b6c1038154808f11ac071856d008d007e00b8929106200e4082801f1149010649b8065125a00dc01c8040806f34ac0bb4009926e05dc067800900f2042c032892d008200dc01c406582ee131c07c8a8100ca24f2085c0cf002e24dc068800d0ce6012c05e806180c224b2004c0cf003211e40088009021630ec037893d0d060464496804116ea00e208cc9370a4e05da07cc3a913f2338401e893c80f3) (q (ReplayFast.packedGroup 5 0x27408f88a5016e005422b84bd003602c407f807700ea2d0449b89110ba617d4341801316a2366c1d38e4e802b00440018167001a001424d8e23001e027408f88a508e6127c68c800711be002449e808b1682005402c8936802b034400b400f8022000c0b3800d000a126c71184731a32127c06880150036022c5a08019001224f4002800711be0164007401b8006059c0068005093611cc24f84ef002224b4004893d000e237c49488310152115c25e841f086e040449b85f50b6600d435088630ffe200440181070f9e1dfc3e088a5030608b42a6821b0111006649b801781b205c408040158006059c0068005093611cc24f84ef002224b4004893d01aa03fc22b84bd1682005c02b89370bea16cc00a40178006059c0068005093e002449e80d5002213bc49685fd016a1a8200ac63716a1004e49689370b66002449e85f5002626c2006c00d126e0e8c004893d002224b42d98dc90027002449e85f5000e237c00287ff0f9e20b40074011800603a40b3400f820a2292006c00501e5001e00388a500170014082400784e600640018167000e16c405b85b5003624da003c2730032000c0b38007001624dc06c80c10036005c0d38009127a17f40bb892d00ba015422b84c90fca04fc39883a31b863052005c017034e002449e8177001624b402a813a8017001c00181670012363c07b4007802e069c1398009127a17f40bb800302ce001c02a804f009224b401d8937009619f402f88010e19001e00b81a704e6002449e800302ce001c496803b126e012c09c8282800f001c00b81a704e6002449e83d7027624dc7118112800f005c0d38177000a002449e8aa7017a036449689371b92015405140058012000c0b384b509a2135402d892d10c60344003812311f2002c45285b900aa00140b9801700ba069c22987dc800b000c0b3800900b6002c452893d000a02440088936800b0024001816700b6001c00588a5022e034449e8911001a179c2fa8937004a001408087c3092600aa006c00302ce002402d893d1582002449e800302ce016c268892d09aa218c003800b114a16e422b88311252048408e800f001a0bcc009863b0c3a053c38c80550e6209fc40482551016025c0568936802739d43ec400d8006059c26a886309a224b4004805b0016229402a85b908ae12d409f800d1719003e001816709aa218c268892d0012016c00588a500aa16e422b84b505c2005409f800d8fca0e8c3988012800f000c0b3805b00120074004893d001a24dc00f800302ce016c268800702e6005c028805c800f001c001816709aa218c268892d00aa002449e800d126e17d400f80d100b6) (ReplayFast.packedGroup 1 0x494000800302ce002449e800711be00340028021025a24dc00580d6800b0044496800d001224f4002800302ce24a4418849f093613bc2398e23001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2376024 : (runProg 6 (evenMask 217) (s2376024,get4 s2376024 0) p2376024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h31 h43 h51 h56 h58 h60 h63 h64 h92 h94 h96 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2376024 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z849 65),Z1866,Z2770⟩,⟨⟨(R Z296 u69 69),Z3963,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z995 u28 28),(R Z2140 u58 58),(R u57 Z3111 57)⟩,⟨⟨Z478,Z4039,Z478,Z478⟩,Z1235,Z2342,Z3430⟩,⟨⟨Z657,Z4128,Z657,Z657⟩,(R (R Z1601 u96 96) u127 127),Z2551,Z3658⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3901,(R u1 Z43 1),(R u1 Z43 1)⟩,Z882,(R u37 Z1906 37),(R u56 Z2810 56)⟩,⟨⟨(R u7 Z340 7),Z3982,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1054,(R u43 Z2175 43),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u43 Z500 43),Z4059,(R u43 Z500 43),(R u43 Z500 43)⟩,(R u121 Z1277 121),Z2366,Z3501⟩,⟨⟨(R u7 Z710 7),(R Z4165 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2593 u122 122),Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3922,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z907,(R u37 (R u7 Z1973 7) 37),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z410,Z4001,Z410,Z410⟩,(R u7 Z1135 7),(R u43 Z2232 43),Z3318⟩,⟨⟨(R Z569 u28 28),Z4080,(R Z569 u28 28),(R Z569 u28 28)⟩,(R (R Z1365 u28 28) u59 59),(R u63 (R u43 Z2394 43) 63),Z3563⟩,⟨Z770,Z1754,Z2681,Z3762⟩⟩,⟨⟨⟨Z183,Z3944,Z183,Z183⟩,Z945,Z2048,(R u121 Z2942 121)⟩,⟨⟨Z453,Z4020,Z453,Z453⟩,(R u56 Z1189 56),(R Z2271 u107 107),Z3359⟩,⟨⟨Z605,Z4105,Z605,Z605⟩,(R u94 Z1532 94),Z2484,Z3614⟩,⟨Z799,Z1829,(R u101 Z2742 101),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,Z865,Z1870,Z2784⟩,⟨⟨(R u71 Z320 71),Z3967,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1017 u92 92),Z2144,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z482,Z4044,Z482,Z482⟩,(R u57 Z1245 57),Z2346,Z3436⟩,⟨⟨Z667,(R Z4135 u51 51),Z667,Z667⟩,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z2567 u58 58),Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3905,(R u65 Z63 65),(R u65 Z63 65)⟩,Z891,(R u37 Z1912 37),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z360,Z3986,Z360,Z360⟩,Z1067,(R u43 Z2188 43),(R u94 Z3199 94)⟩,⟨⟨(R u43 Z512 43),(R Z4065 u96 96),(R u43 Z512 43),(R u43 Z512 43)⟩,(R (R Z1309 u28 28) u30 30),Z2371,Z3508⟩,⟨(R u71 Z736 71),Z1726,Z2643,Z3718⟩⟩,⟨⟨⟨Z155,Z3928,Z155,Z155⟩,Z911,(R u101 (R u71 Z1999 71) 101),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z424 65),Z4005,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1161 71),Z2241,Z3324⟩,⟨⟨Z573,Z4089,Z573,Z573⟩,(R Z1388 u92 92),Z2437,Z3569⟩,⟨Z774,Z1761,Z2688,Z3773⟩⟩,⟨⟨⟨Z187,Z3948,Z187,Z187⟩,Z952,Z2064,(R u121 Z3027 121)⟩,⟨⟨Z457,Z4024,Z457,Z457⟩,(R u56 Z1195 56),(R u37 Z2291 37),Z3382⟩,⟨⟨(R Z621 u5 5),(R Z4111 u60 60),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u94 Z1536 94),Z2488,Z3618⟩,⟨(R Z808 u96 96),Z1840,(R u56 Z2754 56),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,Z873,(R u101 Z1891 101),Z2797⟩,⟨⟨(R u71 Z328 71),Z3971,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1021 u92 92),Z2154,(R u121 Z3149 121)⟩,⟨⟨Z486,(R Z4050 u96 96),Z486,Z486⟩,(R u57 Z1253 57),Z2351,Z3445⟩,⟨⟨(R Z678 u30 30),(R Z4148 u51 51),(R Z678 u30 30),(R Z678 u30 30)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2580,Z3674⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3909 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,Z897,(R u101 Z1936 101),(R u56 Z2863 56)⟩,⟨⟨(R u71 Z367 71),Z3990,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1080,(R (R u43 Z2194 43) u59 59),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z525,(R Z4069 u96 96),Z525,Z525⟩,(R (R Z1313 u30 30) u58 58),Z2379,Z3515⟩,⟨Z754,Z1730,Z2647,Z3733⟩⟩,⟨⟨⟨Z159,(R Z3934 u60 60),Z159,Z159⟩,Z915,(R u56 Z2025 56),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z441,Z4010,Z441,Z441⟩,(R u71 Z1169 71),Z2263,Z3330⟩,⟨⟨(R Z593 u92 92),(R Z4093 u51 51),(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1392 u92 92),(R Z2459 u64 64),Z3575⟩,⟨Z778,(R Z1813 u107 107),(R Z2699 u120 120),Z3780⟩⟩,⟨⟨⟨Z247,Z3953,Z247,Z247⟩,Z969,(R u57 (R u43 Z2080 43) 57),(R Z3099 u122 122)⟩,⟨⟨Z462,(R Z4029 u51 51),Z462,Z462⟩,(R u56 Z1200 56),Z2330,Z3388⟩,⟨⟨Z631,Z4118,Z631,Z631⟩,(R u94 Z1546 94),(R u121 Z2516 121),Z3635⟩,⟨(R u1 Z817 1),Z1844,Z2760,Z3854⟩⟩⟩,⟨⟨⟨⟨Z35,Z3897,Z35,Z35⟩,Z878,(R u101 Z1898 101),(R Z2803 u120 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3977 u60 60),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1028,(R Z2166 u122 122),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z494,Z4054,Z494,Z494⟩,(R u121 Z1270 121),Z2356,Z3469⟩,⟨⟨(R u94 Z697 94),(R Z4155 u60 60),(R u94 Z697 94),(R u94 Z697 94)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2589 u122 122),Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3916,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z903,Z1957,(R u56 Z2878 56)⟩,⟨⟨Z387,(R Z3996 u60 60),Z387,Z387⟩,(R u94 Z1117 94),(R u43 Z2225 43),Z3302⟩,⟨⟨Z548,(R (R Z4074 u51 51) u96 96),Z548,Z548⟩,(R (R Z1338 u92 92) u122 122),(R u63 Z2385 63),Z3525⟩,⟨Z764,Z1749,(R u56 Z2666 56),Z3758⟩⟩,⟨⟨⟨Z163,Z3940,Z163,Z163⟩,Z922,Z2029,(R u121 Z2938 121)⟩,⟨⟨Z447,Z4015,Z447,Z447⟩,Z1177,Z2267,Z3337⟩,⟨⟨(R Z597 u92 92),Z4099,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1471 u30 30) u31 31),Z2477,Z3589⟩,⟨Z788,Z1819,(R u37 Z2716 37),Z3826⟩⟩,⟨⟨⟨Z264,Z3958,Z264,Z264⟩,(R Z991 u28 28),Z2117,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z472,(R Z4035 u96 96),Z472,Z472⟩,Z1220,Z2336,Z3408⟩,⟨⟨Z652,(R Z4122 u51 51),Z652,Z652⟩,(R (R u94 Z1550 94) u96 96),(R u121 Z2529 121),Z3651⟩,⟨(R u1 Z830 1),Z1849,(R u56 Z2766 56),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3878,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z853 65),Z1867,Z2771⟩,⟨⟨(R u7 Z304 7),Z3964,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z996 u28 28),(R Z2141 u58 58),(R u57 Z3112 57)⟩,⟨⟨Z479,Z4040,Z479,Z479⟩,(R u57 Z1239 57),Z2343,Z3432⟩,⟨⟨Z659,Z4129,Z659,Z659⟩,(R (R Z1602 u96 96) u127 127),(R Z2562 u58 58),Z3660⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3902,(R u1 Z44 1),(R u1 Z44 1)⟩,Z884,(R u37 Z1907 37),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨(R u7 Z341 7),Z3983,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1056,(R u43 Z2177 43),(R u94 Z3188 94)⟩,⟨⟨(R u43 Z503 43),(R Z4060 u51 51),(R u43 Z503 43),(R u43 Z503 43)⟩,(R u121 Z1279 121),Z2367,Z3503⟩,⟨(R u7 Z714 7),Z1712,Z2624,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3925,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z908,(R u37 (R u7 Z1974 7) 37),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u65 Z415 65),(R Z4002 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1139 7),Z2234,Z3319⟩,⟨⟨(R Z570 u28 28),Z4082,(R Z570 u28 28),(R Z570 u28 28)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u63 (R u43 Z2401 43) 63),Z3564⟩,⟨Z771,Z1755,Z2682,Z3763⟩⟩,⟨⟨⟨Z184,(R Z3945 u96 96),Z184,Z184⟩,Z947,Z2055,(R u121 Z2943 121)⟩,⟨⟨Z454,Z4021,Z454,Z454⟩,(R u56 Z1191 56),(R u37 Z2278 37),Z3372⟩,⟨⟨Z609,Z4107,Z609,Z609⟩,(R u94 Z1533 94),Z2485,Z3615⟩,⟨Z802,Z1831,(R u101 Z2746 101),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,Z866,(R u37 Z1885 37),Z2786⟩,⟨⟨(R u71 Z321 71),Z3968,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1018 u92 92),Z2145,(R u121 Z3136 121)⟩,⟨⟨Z483,(R Z4045 u51 51),Z483,Z483⟩,(R u57 Z1248 57),Z2347,Z3437⟩,⟨⟨Z670,(R Z4137 u60 60),Z670,Z670⟩,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z2568,Z3666⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3906,(R u65 Z64 65),(R u65 Z64 65)⟩,Z892,(R u37 Z1913 37),(R (R Z2857 u120 120) u127 127)⟩,⟨⟨(R u71 Z361 71),Z3987,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1072 u69 69),(R (R u43 Z2191 43) u59 59),(R u94 Z3200 94)⟩,⟨⟨Z514,(R Z4066 u96 96),Z514,Z514⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2372,Z3509⟩,⟨(R u71 Z739 71),Z1727,Z2644,Z3719⟩⟩,⟨⟨⟨Z156,(R Z3929 u51 51),Z156,Z156⟩,Z912,(R u101 (R u71 Z2000 71) 101),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z428 65),Z4006,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1163 71),Z2260,Z3325⟩,⟨⟨Z574,Z4090,Z574,Z574⟩,(R Z1389 u92 92),Z2439,Z3570⟩,⟨Z775,Z1763,Z2689,Z3775⟩⟩,⟨⟨⟨Z188,Z3949,Z188,Z188⟩,Z958,(R u57 (R u43 Z2067 43) 57),(R u121 Z3029 121)⟩,⟨⟨Z458,Z4025,Z458,Z458⟩,Z1196,Z2299,Z3384⟩,⟨⟨(R Z625 u5 5),Z4112,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u94 Z1543 94),(R u57 Z2493 57),Z3619⟩,⟨(R Z810 u96 96),Z1841,(R u56 Z2755 56),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,Z875,(R u101 Z1892 101),Z2798⟩,⟨⟨(R u71 Z330 71),Z3973,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1022 u92 92),Z2158,(R u121 Z3150 121)⟩,⟨⟨Z487,Z4051,Z487,Z487⟩,(R u57 Z1254 57),Z2352,Z3446⟩,⟨⟨(R u94 Z684 94),(R Z4150 u60 60),(R u94 Z684 94),(R u94 Z684 94)⟩,(R u37 (R u1 Z1666 1) 37),Z2583,Z3677⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3910 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,Z899,(R u101 Z1937 101),(R u56 Z2866 56)⟩,⟨⟨(R u71 Z368 71),Z3992,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1098 u30 30),(R (R u43 Z2195 43) u59 59),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨⟨(R Z541 u107 107),(R Z4070 u96 96),(R Z541 u107 107),(R Z541 u107 107)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2380,Z3519⟩,⟨Z758,Z1732,(R u56 Z2659 56),Z3743⟩⟩,⟨⟨⟨Z160,Z3935,Z160,Z160⟩,Z916,Z2026,(R u121 Z2935 121)⟩,⟨⟨Z443,Z4011,Z443,Z443⟩,(R u71 Z1172 71),Z2264,Z3331⟩,⟨⟨Z594,(R Z4094 u51 51),Z594,Z594⟩,Z1447,(R Z2460 u64 64),Z3577⟩,⟨Z779,Z1814,Z2700,Z3782⟩⟩,⟨⟨⟨Z258,Z3954,Z258,Z258⟩,Z970,(R u121 Z2096 121),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z467,(R Z4031 u60 60),Z467,Z467⟩,(R u56 Z1201 56),Z2332,Z3390⟩,⟨⟨Z637,Z4119,Z637,Z637⟩,(R (R u94 Z1547 94) u96 96),(R u121 Z2519 121),Z3644⟩,⟨(R u1 Z823 1),Z1846,Z2762,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3898,(R u1 Z37 1),(R u1 Z37 1)⟩,Z879,(R u101 Z1899 101),(R Z2805 u120 120)⟩,⟨⟨Z334,Z3978,Z334,Z334⟩,Z1032,(R Z2167 u122 122),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z496,Z4055,Z496,Z496⟩,(R u121 Z1271 121),Z2358,Z3488⟩,⟨⟨Z700,Z4156,Z700,Z700⟩,(R u101 (R u65 Z1692 65) 101),Z2590,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3918,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z904,Z1958,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u1 Z389 1),Z3997,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u94 Z1120 94),(R u43 Z2227 43),(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨⟨Z551,(R (R Z4076 u60 60) u96 96),Z551,Z551⟩,Z1341,(R u63 (R u43 Z2388 43) 63),Z3528⟩,⟨Z765,Z1750,Z2675,Z3759⟩⟩,⟨⟨⟨Z179,Z3941,Z179,Z179⟩,(R Z940 u51 51),(R u56 Z2030 56),(R u121 Z2939 121)⟩,⟨⟨Z450,Z4017,Z450,Z450⟩,Z1182,Z2268,Z3339⟩,⟨⟨(R Z598 u92 92),Z4100,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u94 Z1475 94),Z2481,Z3591⟩,⟨Z791,Z1822,(R u37 Z2719 37),Z3827⟩⟩,⟨⟨⟨Z267,Z3960,Z267,Z267⟩,(R Z992 u28 28),Z2126,Z3105⟩,⟨⟨Z473,Z4036,Z473,Z473⟩,(R (R Z1230 u96 96) u120 120),Z2339,Z3412⟩,⟨⟨Z653,(R Z4123 u51 51),Z653,Z653⟩,(R (R u94 Z1552 94) u96 96),(R u121 Z2532 121),Z3653⟩,⟨(R u65 Z840 65),Z1853,(R u56 Z2767 56),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,Z859,Z1868,Z2772⟩,⟨⟨(R u7 Z305 7),(R Z3965 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1006,(R Z2142 u58 58),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z480,Z4041,Z480,Z480⟩,(R u57 Z1242 57),Z2344,Z3433⟩,⟨⟨Z663,Z4133,Z663,Z663⟩,(R (R Z1603 u96 96) u127 127),(R Z2563 u58 58),Z3661⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3903,(R u1 Z45 1),(R u1 Z45 1)⟩,Z885,(R u37 Z1909 37),(R u63 Z2821 63)⟩,⟨⟨(R u7 Z342 7),(R Z3984 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1058,(R u43 Z2183 43),(R u94 Z3193 94)⟩,⟨⟨(R u43 Z506 43),(R Z4062 u60 60),(R u43 Z506 43),(R u43 Z506 43)⟩,(R u121 Z1280 121),Z2368,Z3505⟩,⟨(R u7 Z720 7),Z1723,Z2641,Z3715⟩⟩,⟨⟨⟨Z141,Z3926,Z141,Z141⟩,Z909,(R u101 (R u71 Z1988 71) 101),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z421 65),Z4003,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1145 7),Z2236,Z3321⟩,⟨⟨(R Z571 u28 28),Z4085,(R Z571 u28 28),(R Z571 u28 28)⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2434 u107 107) u127 127),Z3566⟩,⟨Z772,Z1758,Z2683,Z3764⟩⟩,⟨⟨⟨Z185,Z3946,Z185,Z185⟩,Z948,(R Z2060 u120 120),(R u121 Z2944 121)⟩,⟨⟨Z455,Z4022,Z455,Z455⟩,Z1193,(R u37 Z2281 37),Z3373⟩,⟨⟨Z618,Z4108,Z618,Z618⟩,(R u94 Z1534 94),Z2486,Z3616⟩,⟨(R Z805 u96 96),Z1837,Z2748,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,Z868,(R u37 (R Z1888 u5 5) 37),Z2788⟩,⟨⟨(R u71 Z322 71),Z3969,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1019,Z2150,(R u121 Z3137 121)⟩,⟨⟨Z484,(R Z4047 u60 60),Z484,Z484⟩,(R u57 Z1250 57),Z2348,Z3439⟩,⟨⟨(R Z675 u30 30),Z4138,(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R (R Z1630 u30 30) u31 31) u64 64),Z2570,Z3668⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3907,(R u65 Z65 65),(R u65 Z65 65)⟩,Z894,Z1931,(R u56 Z2860 56)⟩,⟨⟨(R u71 Z365 71),Z3988,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1076,(R u43 Z2192 43),(R u94 Z3204 94)⟩,⟨⟨Z520,(R Z4067 u96 96),Z520,Z520⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2373,Z3510⟩,⟨(R u71 Z742 71),Z1728,Z2645,Z3722⟩⟩,⟨⟨⟨Z157,(R Z3930 u51 51),Z157,Z157⟩,Z913,Z2011,(R u57 Z2927 57)⟩,⟨⟨Z436,Z4007,Z436,Z436⟩,(R u71 Z1165 71),Z2261,Z3327⟩,⟨⟨Z576,Z4091,Z576,Z576⟩,(R Z1390 u92 92),(R Z2456 u64 64),Z3572⟩,⟨Z776,Z1765,Z2693,Z3776⟩⟩,⟨⟨⟨Z189,Z3950,Z189,Z189⟩,Z961,(R u57 Z2070 57),(R u121 Z3040 121)⟩,⟨⟨Z459,Z4027,Z459,Z459⟩,(R u56 Z1197 56),(R u101 Z2313 101),Z3385⟩,⟨⟨Z626,Z4114,Z626,Z626⟩,(R u94 Z1544 94),(R u57 Z2497 57),Z3620⟩,⟨Z811,Z1842,(R u56 Z2757 56),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3895,(R u65 Z33 65),(R u65 Z33 65)⟩,Z876,(R u101 Z1895 101),Z2799⟩,⟨⟨(R u71 Z331 71),Z3974,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1023,Z2161,(R Z3155 u127 127)⟩,⟨⟨Z488,Z4052,Z488,Z488⟩,(R u121 Z1265 121),Z2353,Z3449⟩,⟨⟨(R u94 Z690 94),Z4151,(R u94 Z690 94),(R u94 Z690 94)⟩,(R u37 (R u1 Z1672 1) 37),Z2586,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3914,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z901,(R u101 Z1938 101),(R u56 Z2869 56)⟩,⟨⟨(R u71 Z369 71),Z3993,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1100 u30 30),Z2223,(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨⟨(R Z545 u107 107),(R Z4072 u96 96),(R Z545 u107 107),(R Z545 u107 107)⟩,(R u94 Z1319 94),Z2382,Z3521⟩,⟨Z759,Z1734,(R u56 Z2660 56),Z3746⟩⟩,⟨⟨⟨Z161,Z3936,Z161,Z161⟩,Z917,(R u56 Z2027 56),(R u121 Z2936 121)⟩,⟨⟨Z444,(R Z4012 u51 51),Z444,Z444⟩,(R u71 Z1174 71),Z2265,Z3333⟩,⟨⟨(R Z595 u92 92),(R Z4097 u60 60),(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R Z1469 u30 30) u31 31),(R Z2461 u64 64),Z3578⟩,⟨Z780,(R Z1817 u107 107),(R u37 Z2703 37),Z3783⟩⟩,⟨⟨⟨Z261,(R Z3955 u51 51),Z261,Z261⟩,Z971,(R u121 Z2100 121),(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z469,Z4032,Z469,Z469⟩,(R u56 Z1202 56),Z2333,Z3395⟩,⟨⟨Z644,Z4120,Z644,Z644⟩,(R (R u94 Z1548 94) u96 96),(R u121 Z2523 121),Z3645⟩,⟨(R u1 Z827 1),Z1847,(R u56 Z2764 56),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3899,(R u1 Z40 1),(R u1 Z40 1)⟩,Z880,(R u101 (R Z1904 u69 69) 101),Z2806⟩,⟨⟨(R u7 Z338 7),Z3980,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1046 u5 5),(R Z2168 u122 122),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u43 Z497 43),Z4056,(R u43 Z497 43),(R u43 Z497 43)⟩,(R u121 Z1274 121),Z2361,Z3495⟩,⟨⟨Z705,(R (R Z4159 u51 51) u60 60),Z705,Z705⟩,(R u101 (R u65 Z1698 65) 101),(R Z2591 u122 122),Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3920,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z905,(R u37 (R u7 Z1962 7) 37),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u1 Z392 1),Z3999,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1129,(R u43 Z2228 43),(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨Z557,(R Z4077 u96 96),Z557,Z557⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u43 Z2389 43),Z3531⟩,⟨Z768,Z1752,Z2676,Z3760⟩⟩,⟨⟨⟨Z181,Z3942,Z181,Z181⟩,(R Z943 u51 51),(R u56 Z2031 56),(R u121 Z2940 121)⟩,⟨⟨Z451,Z4018,Z451,Z451⟩,Z1184,Z2269,Z3341⟩,⟨⟨Z599,Z4103,Z599,Z599⟩,Z1499,Z2482,Z3596⟩,⟨Z795,Z1825,(R u101 Z2729 101),Z3828⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3961,(R Z268 u5 5),(R Z268 u5 5)⟩,Z993,Z2135,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z476,Z4037,Z476,Z476⟩,(R (R Z1232 u96 96) u120 120),Z2340,Z3425⟩,⟨⟨Z654,(R Z4126 u60 60),Z654,Z654⟩,Z1590,Z2541,Z3654⟩,⟨(R u65 Z843 65),Z1860,(R u56 Z2768 56),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,Z864,Z1869,Z2773⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3966,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1012,(R Z2143 u58 58),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z481,Z4043,Z481,Z481⟩,(R u57 Z1244 57),Z2345,Z3434⟩,⟨⟨Z665,Z4134,Z665,Z665⟩,(R (R (R Z1627 u28 28) u30 30) u31 31),(R Z2565 u58 58),Z3663⟩⟩,⟨⟨⟨Z61,Z3904,Z61,Z61⟩,Z887,(R u37 Z1910 37),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨(R u7 Z343 7),Z3985,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1060,(R u43 Z2185 43),Z3198⟩,⟨⟨(R u43 Z509 43),Z4063,(R u43 Z509 43),(R u43 Z509 43)⟩,Z1288,Z2369,Z3506⟩,⟨(R u7 Z723 7),Z1724,Z2642,Z3716⟩⟩,⟨⟨⟨Z153,Z3927,Z153,Z153⟩,Z910,(R u101 (R u71 Z1997 71) 101),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z422 65),Z4004,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1148 7),Z2238,Z3322⟩,⟨⟨(R Z572 u28 28),Z4086,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1384,Z2435,Z3568⟩,⟨Z773,Z1760,Z2687,Z3769⟩⟩,⟨⟨⟨Z186,Z3947,Z186,Z186⟩,Z950,(R Z2061 u120 120),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z456,Z4023,Z456,Z456⟩,Z1194,(R u37 Z2285 37),Z3375⟩,⟨⟨(R Z620 u5 5),(R Z4109 u51 51),(R Z620 u5 5),(R Z620 u5 5)⟩,(R u94 Z1535 94),Z2487,Z3617⟩,⟨(R Z807 u96 96),Z1839,Z2753,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,Z869,(R u101 Z1889 101),Z2796⟩,⟨⟨(R u71 Z327 71),Z3970,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1020 u92 92),Z2152,(R u121 Z3138 121)⟩,⟨⟨Z485,Z4048,Z485,Z485⟩,(R u57 Z1251 57),Z2349,Z3443⟩,⟨⟨(R Z676 u30 30),Z4147,(R Z676 u30 30),(R Z676 u30 30)⟩,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2579,Z3670⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3908,(R u65 Z69 65),(R u65 Z69 65)⟩,Z895,(R u101 Z1932 101),(R u56 Z2862 56)⟩,⟨⟨(R u71 Z366 71),Z3989,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1077,(R (R u43 Z2193 43) u59 59),(R Z3205 u122 122)⟩,⟨⟨Z522,(R Z4068 u96 96),Z522,Z522⟩,(R (R Z1312 u28 28) u58 58),Z2374,Z3512⟩,⟨(R u71 Z748 71),Z1729,Z2646,Z3724⟩⟩,⟨⟨⟨Z158,(R Z3933 u60 60),Z158,Z158⟩,Z914,(R u56 Z2023 56),(R u57 Z2928 57)⟩,⟨⟨Z440,Z4008,Z440,Z440⟩,(R u71 Z1167 71),Z2262,Z3328⟩,⟨⟨Z583,Z4092,Z583,Z583⟩,(R Z1391 u92 92),(R Z2458 u64 64),Z3574⟩,⟨Z777,(R Z1788 u51 51),(R Z2696 u120 120),Z3778⟩⟩,⟨⟨⟨Z190,Z3951,Z190,Z190⟩,Z964,(R u57 Z2074 57),Z3095⟩,⟨⟨Z460,Z4028,Z460,Z460⟩,Z1199,Z2329,Z3386⟩,⟨⟨Z628,Z4115,Z628,Z628⟩,(R u94 Z1545 94),(R Z2511 u51 51),Z3632⟩,⟨(R u1 Z814 1),Z1843,Z2758,Z3841⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3896,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z877,(R u101 Z1896 101),(R Z2801 u120 120)⟩,⟨⟨(R u71 Z332 71),(R Z3975 u51 51),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1025,(R Z2164 u122 122),Z3158⟩,⟨⟨Z493,Z4053,Z493,Z493⟩,(R u121 Z1268 121),Z2354,Z3452⟩,⟨⟨(R u94 Z694 94),(R Z4153 u51 51),(R u94 Z694 94),(R u94 Z694 94)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2588 u122 122),Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3915,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z902,(R u101 Z1939 101),(R u56 Z2875 56)⟩,⟨⟨(R u71 Z370 71),(R Z3994 u51 51),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1102 u30 30),(R u43 Z2224 43),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z546,(R Z4073 u96 96),Z546,Z546⟩,(R u94 Z1331 94),(R u43 Z2383 43),Z3524⟩,⟨Z761,Z1735,Z2663,Z3756⟩⟩,⟨⟨⟨Z162,Z3939,Z162,Z162⟩,Z919,(R u56 Z2028 56),(R u121 Z2937 121)⟩,⟨⟨Z446,(R Z4014 u60 60),Z446,Z446⟩,(R u71 Z1175 71),Z2266,Z3335⟩,⟨⟨(R Z596 u92 92),(R Z4098 u60 60),(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R Z1470 u30 30) u31 31),Z2475,Z3579⟩,⟨Z785,Z1818,(R u37 Z2710 37),Z3823⟩⟩,⟨⟨⟨Z262,(R Z3957 u60 60),Z262,Z262⟩,Z973,(R Z2112 u107 107),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z470,Z4034,Z470,Z470⟩,Z1209,Z2335,Z3401⟩,⟨⟨(R Z647 u69 69),Z4121,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R u94 Z1549 94) u96 96),(R u121 Z2525 121),Z3647⟩,⟨(R u1 Z828 1),Z1848,(R u56 Z2765 56),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3900,(R u1 Z42 1),(R u1 Z42 1)⟩,Z881,Z1905,(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨(R u7 Z339 7),Z3981,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1050,(R Z2169 u122 122),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z499,Z4058,Z499,Z499⟩,(R u121 Z1276 121),Z2362,Z3500⟩,⟨⟨(R u7 Z707 7),(R Z4160 u51 51),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2592 u122 122),Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3921,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z906,(R u37 (R u7 Z1971 7) 37),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u1 Z398 1),Z4000,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1132 7),(R u43 Z2230 43),Z3317⟩,⟨⟨(R Z567 u28 28),Z4079,(R Z567 u28 28),(R Z567 u28 28)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u63 Z2392 63),Z3534⟩,⟨Z769,Z1753,Z2677,Z3761⟩⟩,⟨⟨⟨Z182,Z3943,Z182,Z182⟩,Z944,Z2033,(R u121 Z2941 121)⟩,⟨⟨Z452,(R Z4019 u96 96),Z452,Z452⟩,Z1187,(R Z2270 u107 107),Z3353⟩,⟨⟨Z602,Z4104,Z602,Z602⟩,(R u94 Z1531 94),Z2483,Z3613⟩,⟨Z797,Z1828,(R u101 Z2740 101),Z3829⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3962,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z994 u28 28),(R Z2138 u58 58),(R u57 Z3110 57)⟩,⟨⟨Z477,Z4038,Z477,Z477⟩,(R (R Z1234 u96 96) u120 120),Z2341,Z3427⟩,⟨⟨Z656,(R Z4127 u60 60),Z656,Z656⟩,Z1591,Z2548,Z3656⟩,⟨(R u65 Z847 65),Z1865,(R u56 Z2769 56),Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2376024 ok2376024)
