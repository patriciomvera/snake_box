import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2292801 : Store4 := (node (node (node (node (node (lf 286739) (lf 16174686383) (lf 7315742763) (lf 16107233392)) (node (lf 5436088337) (lf 106115691405471) (lf 811059) (lf 819252)) (node (lf 2214846487) (lf 1794243) (lf 3424537) (lf 126457259802696)) (node (lf 15503646887) (lf 1826911) (lf 3178861) (lf 15503646887))) (node (node (lf 10000343173) (lf 3959873587) (lf 68726792429613) (lf 14362001432)) (node (lf 84672462880915) (lf 175926223028256) (lf 8389615675) (lf 131953610063926)) (node (lf 14966841503) (lf 647239) (lf 3195179) (lf 126458199326806)) (node (lf 102815948431523) (lf 53332555735073) (lf 3424633) (lf 102815948431523))) (node (node (lf 1122313) (lf 1573046) (lf 110620845065368920025317422) (lf 117658213859356)) (node (lf 118209782145171) (lf 1613893) (lf 140754603065566) (lf 12885450816)) (node (lf 123705863938193) (lf 6107619411) (lf 3440955) (lf 16107143280)) (node (lf 8707655931444491223180) (lf 59930430971941) (lf 3408255) (lf 8707655931444491223180))) (node (node (lf 918828891648401540) (lf 35738356244535) (lf 62129722695729) (lf 117659287601196)) (node (lf 120409073901723) (lf 114912455614661) (lf 3293443) (lf 15033172035)) (node (lf 29140078338083) (lf 794649) (lf 3342667) (lf 29140078338083)) (node (lf 12819226791) (lf 1071984270166769830) (lf 12885426183) (lf 12819226791)))) (node (node (node (lf 1597573) (lf 16174686381) (lf 16040943787) (lf 17046757502)) (node (lf 10805715081) (lf 140200686117023) (lf 974951) (lf 17046683700)) (node (lf 6375596059) (lf 5436448837) (lf 3244315) (lf 14362001487)) (node (lf 1368229) (lf 123710025195735) (lf 3285391) (lf 1368229))) (node (node (lf 11074183301) (lf 169328347856916) (lf 132507057627309) (lf 16107044888)) (node (lf 29139004497941) (lf 12953575585) (lf 208915598884972) (lf 12482797626)) (node (lf 53330676293663) (lf 1695943) (lf 3244337) (lf 15033204832)) (node (lf 129205167022243) (lf 140752589668512) (lf 3539321) (lf 129205167022243))) (node (node (lf 13490069641) (lf 11585104749883086422042) (lf 132507192090799) (lf 131951865233436)) (node (lf 2214797335) (lf 13758963909) (lf 140203706269886) (lf 117660629778496)) (node (lf 1008894837821505680) (lf 6376054807) (lf 3408193) (lf 1008894837821505680)) (node (lf 3288719399) (lf 13134550210374361710628) (lf 196615) (lf 3288719399))) (node (node (lf 647215) (lf 35738356211759) (lf 141303419363565) (lf 131952938975276)) (node (lf 1286173) (lf 1044949476249731208) (lf 3449251) (lf 15435874371)) (node (lf 55528894275589) (lf 6241869907) (lf 3178845) (lf 55528894275589)) (node (lf 1450033) (lf 7047274597) (lf 13422362631) (lf 1450033)))) (node (node (node (lf 1597603) (lf 12953460881) (lf 68726792478821) (lf 12214255640)) (node (lf 1543675923) (lf 140200551866543) (lf 8523800663) (lf 13087719478)) (node (lf 10805829787) (lf 7315628109) (lf 3522845) (lf 15435874383)) (node (lf 1400875) (lf 123710025162911) (lf 3457393) (lf 1400875))) (node (node (lf 1105927) (lf 1499191) (lf 131957301805228) (lf 10469408796)) (node (lf 10537312403) (lf 9445602264933595480224) (lf 2089087) (lf 13893058618)) (node (lf 35736342700049) (lf 123709085556937) (lf 3424565) (lf 139653010145376)) (node (lf 59926672416811) (lf 6913040483) (lf 3391869) (lf 59926672416811))) (node (node (lf 95118293082253) (lf 855787295844155546) (lf 140203773485287) (lf 100067101294636)) (node (lf 32437673615379) (lf 1630279) (lf 141303419248833) (lf 131954281152576)) (node (lf 2885984291) (lf 122060220711062) (lf 3178821) (lf 2885984291)) (node (lf 4228243499) (lf 61029942616103) (lf 11543085063) (lf 4228243499))) (node (node (lf 1302663) (lf 69823350956063) (lf 9445818464107209818288) (lf 12482723892)) (node (lf 88521223397517) (lf 745551) (lf 3162383) (lf 1015875)) (node (lf 1368103) (lf 14967070875) (lf 3293535) (lf 1368103)) (node (lf 62126769446957) (lf 7047258185) (lf 14362402902) (lf 62126769446957)))) (node (node (node (lf 2483200005) (lf 3691421747) (lf 62129722662957) (lf 1597464)) (node (lf 1812127763) (lf 9371810785588483047582) (lf 25233899624) (lf 117659958689846)) (node (lf 10671579287) (lf 13758931085) (lf 3211559) (lf 1695868)) (node (lf 10994736874783114616866) (lf 9371954918371161129118) (lf 3424627) (lf 10994736874783114616866))) (node (node (lf 581639) (lf 11437512780695877238806) (lf 69826572574823) (lf 10469531676)) (node (lf 30238247673875) (lf 680003) (lf 14093884496544365527102) (lf 126456320278586)) (node (lf 106113677910173) (lf 132506252353737) (lf 3408183) (lf 17046683748)) (node (lf 103915460010125) (lf 59930430972003) (lf 3506557) (lf 103915460010125))) (node (node (lf 112710479093893) (lf 106115557187741) (lf 9372022478413690945710) (lf 13087637548)) (node (lf 120407194837147) (lf 7896134315035445444742) (lf 3195139) (lf 13423370312)) (node (lf 6644129827) (lf 794711) (lf 3195211) (lf 6644129827)) (node (lf 7449600047) (lf 130857454854342) (lf 12214255623) (lf 7449600047))) (node (node (lf 1187857) (lf 69823216672815) (lf 974947) (lf 13422362676)) (node (lf 846764701413228684) (lf 12175328519692063703106) (lf 3326223) (lf 13422420040)) (node (lf 10847144907794593103878) (lf 68725987057741) (lf 3391845) (lf 10847144907794593103878)) (node (lf 11879702701) (lf 15638257865) (lf 1106020) (lf 11879702701))))) (node (node (node (node (lf 9518817198302440767492) (lf 132504104607919) (lf 7449960491) (lf 1015815)) (node (lf 5436219409) (lf 140200686117051) (lf 679987) (lf 15435874356)) (node (lf 4228128799) (lf 1925315) (lf 3490073) (lf 131954818023496)) (node (lf 127005338427555) (lf 69825498701911) (lf 3309933) (lf 127005338427555))) (node (node (lf 13221568645) (lf 3691405331) (lf 68726792233005) (lf 15033171992)) (node (lf 1220629) (lf 175926222913568) (lf 8523833403) (lf 12214829110)) (node (lf 1318945) (lf 778319) (lf 3309867) (lf 131955757547606)) (node (lf 129205167038635) (lf 141302345490593) (lf 3449251) (lf 129205167038635))) (node (node (lf 9740205138888510980100) (lf 1531963) (lf 110621361578709332567638062) (lf 123155772080156)) (node (lf 118209782210711) (lf 55530505183301) (lf 140754603065534) (lf 13087801408)) (node (lf 123708011454621) (lf 5839151123) (lf 3522875) (lf 139654083887216)) (node (lf 8707709976289488486540) (lf 59930162274341) (lf 3441023) (lf 8707709976289488486540))) (node (node (lf 253969) (lf 35738356244527) (lf 13577312605488510992464) (lf 123156845821996)) (node (lf 120409073868947) (lf 110514274869385) (lf 3326211) (lf 15033983072)) (node (lf 55528894275619) (lf 598041) (lf 3227987) (lf 55528894275619)) (node (lf 16040452263) (lf 130857387475110) (lf 12886007872) (lf 16040452263)))) (node (node (node (lf 1335431) (lf 106114751766673) (lf 130857723322538) (lf 10469212184)) (node (lf 11879587985) (lf 105015911309487) (lf 974935) (lf 102266795671606)) (node (lf 4228112407) (lf 6241787981) (lf 3277083) (lf 14362992726)) (node (lf 1908901) (lf 140202833862875) (lf 3342703) (lf 1908901))) (node (node (lf 13221666949) (lf 1387137825643986964) (lf 131957302051020) (lf 1015832)) (node (lf 29138736029701) (lf 17248559295) (lf 208915598884956) (lf 13087752250)) (node (lf 18143888220177) (lf 1827023) (lf 3326257) (lf 126458870415456)) (node (lf 1053937981860438178) (lf 1153045214564843680) (lf 3187075) (lf 1053937981860438178))) (node (node (lf 900799099506311300) (lf 105015911211163) (lf 140203907735783) (lf 10469998620)) (node (lf 2214797333) (lf 13490495621) (lf 141304358904033) (lf 123158187999296)) (node (lf 1008911880453079184) (lf 47834326425623) (lf 3440961) (lf 1008911880453079184)) (node (lf 4228259887) (lf 13134568224772871192612) (lf 1105944) (lf 4228259887))) (node (node (lf 9961593105864873607174) (lf 35738356211743) (lf 141303419363505) (lf 11543740460)) (node (lf 18143888236565) (lf 647245) (lf 3490053) (lf 15436636262)) (node (lf 10773348923200854310916) (lf 6241869851) (lf 3277149) (lf 10773348923200854310916)) (node (lf 35737416622125) (lf 7584161895) (lf 13422878792) (lf 35737416622125)))) (node (node (node (lf 873787397950718084) (lf 16174817457) (lf 68726792478765) (lf 12482723864)) (node (lf 1812111379) (lf 140200551866527) (lf 8523800631) (lf 109963377180726)) (node (lf 10805829783) (lf 15906513101) (lf 3178785) (lf 16107044943)) (node (lf 32438747504683) (lf 140202833862815) (lf 3482023) (lf 32438747504683))) (node (node (lf 73735) (lf 11437260579116744491030) (lf 1957999) (lf 100066027552796)) (node (lf 10537312389) (lf 1597507) (lf 14093884496544902529118) (lf 117660227125306)) (node (lf 53330676293657) (lf 132505178579145) (lf 3473717) (lf 15435874404)) (node (lf 59926403964965) (lf 7181475939) (lf 3416479) (lf 59926403964965))) (node (node (lf 112710479126669) (lf 103366643761306) (lf 140203773485231) (lf 102266124582956)) (node (lf 10404368998033204142098) (lf 56630687899719) (lf 141304291786944) (lf 12885917760)) (node (lf 3422855203) (lf 14899929238) (lf 3227973) (lf 3422855203)) (node (lf 7449468971) (lf 108203214782563847118798918) (lf 11543830572) (lf 7449468971))) (node (node (lf 1433759) (lf 69823216705591) (lf 9445818464106941382832) (lf 12885426228)) (node (lf 86322065875085) (lf 876623) (lf 3211535) (lf 1597564)) (node (lf 56628540137507) (lf 14899962010) (lf 3318163) (lf 56628540137507)) (node (lf 62126769446929) (lf 7584161865) (lf 15033171975) (lf 62126769446929)))) (node (node (node (lf 4630683653) (lf 3959857203) (lf 68727060930637) (lf 13422362648)) (node (lf 10134659219) (lf 1581121) (lf 8523849851) (lf 123157516910646)) (node (lf 12819095707) (lf 15906480269) (lf 3227943) (lf 17046683727)) (node (lf 96218878664867) (lf 1843297) (lf 3252619) (lf 96218878664867))) (node (node (lf 1122439) (lf 11437512784544503480342) (lf 62129856897071) (lf 13087506460)) (node (lf 30238650343447) (lf 811075) (lf 14093884494345342271550) (lf 131953878499386)) (node (lf 123705863954589) (lf 123709085524113) (lf 3424567) (lf 131956831289446)) (node (lf 130303739076749) (lf 57731139264549) (lf 3539325) (lf 130303739076749))) (node (node (lf 112711552835717) (lf 103916399599773) (lf 1974385) (lf 109962706092076)) (node (lf 102814874558611) (lf 8486430125394151096454) (lf 3227907) (lf 1597519)) (node (lf 11476967587) (lf 712777) (lf 3244363) (lf 11476967587)) (node (lf 12819243183) (lf 130857454854310) (lf 12214919222) (lf 12819243183))) (node (node (lf 3288473613) (lf 69823216672799) (lf 974899) (lf 647220)) (node (lf 846763051944411276) (lf 1679555) (lf 3178773) (lf 117661166649416)) (node (lf 15503515811) (lf 68725987057693) (lf 3424613) (lf 15503515811)) (node (lf 106114751783085) (lf 16175145161) (lf 15435874311) (lf 106114751783085))))) (node (node (node (node (lf 1106053) (lf 12953460909) (lf 16040960235) (lf 1106044)) (node (lf 10805715085) (lf 140200686117047) (lf 13651140118577370775602) (lf 16107044916)) (node (lf 6375612447) (lf 1925339) (lf 3522841) (lf 13422788680)) (node (lf 127005875298467) (lf 69825364451415) (lf 3211631) (lf 127005875298467))) (node (node (lf 10000375941) (lf 29140480991253) (lf 110016382146554406048989228) (lf 819224)) (node (lf 29138736029715) (lf 12953575613) (lf 68727732019293) (lf 139650191573046)) (node (lf 35736342749213) (lf 909391) (lf 3326251) (lf 14362312790)) (node (lf 102816082649251) (lf 140752589668560) (lf 3473785) (lf 102816082649251))) (node (node (lf 9731907717) (lf 11585104751532957909034) (lf 132507192090855) (lf 10469802012)) (node (lf 819742003734659206) (lf 55530236715013) (lf 140754602934462) (lf 109964048269376)) (node (lf 123708011454609) (lf 12470404365078690807826) (lf 3350935) (lf 17046683772)) (node (lf 8707709976289488437388) (lf 13134568226422340206660) (lf 3506559) (lf 8707709976289488437388))) (node (node (lf 647185) (lf 35738356244511) (lf 13577312605488510992432) (lf 11543543852)) (node (lf 981871590655615122) (lf 1044949476249747652) (lf 3350935) (lf 819267)) (node (lf 29140078338053) (lf 1794139) (lf 3342675) (lf 29140078338053)) (node (lf 16040583343) (lf 1908841) (lf 1597447) (lf 16040583343)))) (node (node (node (lf 1335443) (lf 132504104607917) (lf 1941613) (lf 11543085080)) (node (lf 14027071633) (lf 105015911309471) (lf 974903) (lf 105565330604086)) (node (lf 6375596055) (lf 6241755205) (lf 3326235) (lf 15033172047)) (node (lf 1908873) (lf 123710025195679) (lf 3408241) (lf 1908873))) (node (node (lf 13221798021) (lf 1387137825643986964) (lf 131957302050988) (lf 17046683672)) (node (lf 29139004465157) (lf 17248559293) (lf 1711436586065690716) (lf 109963645616186)) (node (lf 35736342732825) (lf 1958095) (lf 3375413) (lf 131956428636256)) (node (lf 1053944579064422562) (lf 1153045214564843680) (lf 3219847) (lf 1053944579064422562))) (node (node (lf 86321394720901) (lf 104466222637226) (lf 132507192058031) (lf 139648446742556)) (node (lf 10330320810210796666888) (lf 13758931077) (lf 141304358904001) (lf 12885721152)) (node (lf 1335331) (lf 103367511432038389123694614) (lf 3522881) (lf 1335331)) (node (lf 7449485359) (lf 13134568226422339960868) (lf 10469212167) (lf 7449485359))) (node (node (lf 1302673) (lf 69823350956087) (lf 9445818464107210014896) (lf 139649520484396)) (node (lf 10477894764999764770828) (lf 745549) (lf 3547567) (lf 16107044931)) (node (lf 11611185315) (lf 6376087635) (lf 3211615) (lf 11611185315)) (node (lf 62126769446959) (lf 7047274569) (lf 1105999) (lf 62126769446959)))) (node (node (node (lf 1089541) (lf 16174686353) (lf 68727060930661) (lf 12885426200)) (node (lf 3422724115) (lf 140200551833775) (lf 7986798647) (lf 12214460470)) (node (lf 12819112095) (lf 14027432077) (lf 3178789) (lf 16107823216)) (node (lf 32438613270563) (lf 140202699612375) (lf 3359091) (lf 32438613270563))) (node (node (lf 188423) (lf 11437512784544503578662) (lf 62129856929895) (lf 102265050841116)) (node (lf 85771907383428) (lf 565315) (lf 14093884496544902529086) (lf 123157785346106)) (node (lf 53330676293649) (lf 132506252353741) (lf 3522869) (lf 16107044964)) (node (lf 59926672416805) (lf 7181492323) (lf 3441021) (lf 59926672416805))) (node (node (lf 112711552868493) (lf 104466155389082) (lf 140203773452463) (lf 105564659515436)) (node (lf 10404369013426501148690) (lf 98530627489893313900199942) (lf 141303352131776) (lf 139650862661696)) (node (lf 6644080675) (lf 14430027926) (lf 3211591) (lf 6644080675)) (node (lf 4228243495) (lf 108203214782563847118798886) (lf 425991) (lf 4228243495))) (node (node (lf 1695903) (lf 69823216705583) (lf 9445818463007429755056) (lf 548916)) (node (lf 720662262378037388) (lf 745539) (lf 3244303) (lf 17046683715)) (node (lf 56628540203047) (lf 68725987057755) (lf 3514795) (lf 56628540203047)) (node (lf 11215908654132681342992) (lf 132506789404873) (lf 15033491552) (lf 11215908654132681342992)))) (node (node (node (lf 4630814725) (lf 3557187619) (lf 68727060930605) (lf 647192)) (node (lf 10403094675) (lf 35738356162593) (lf 8389615723) (lf 12214632502)) (node (lf 14966579355) (lf 1062963875027648652) (lf 3309863) (lf 123159664394326)) (node (lf 102816082665643) (lf 6510338141) (lf 3375481) (lf 102816082665643))) (node (node (lf 1237127) (lf 104465886920854) (lf 69826572574767) (lf 109961632350236)) (node (lf 47832447000599) (lf 1614019) (lf 141304358756543) (lf 12483264570)) (node (lf 123708011454623) (lf 132505178546321) (lf 3522871) (lf 15436054630)) (node (lf 6936768500368374268044) (lf 59930162520133) (lf 3359103) (lf 6936768500368374268044))) (node (node (lf 112711552966797) (lf 106115557073053) (lf 62129856946281) (lf 11543371820)) (node (lf 120409073885339) (lf 8486466157489704943750) (lf 3252619) (lf 14362001475)) (node (lf 93469629776035) (lf 712729) (lf 3260747) (lf 93469629776035)) (node (lf 12819226795) (lf 1071984270166769830) (lf 12482723847) (lf 12819226795))) (node (node (lf 3288473609) (lf 106115691405495) (lf 1007715) (lf 14362001460)) (node (lf 846764701413179532) (lf 1794253) (lf 3211543) (lf 123158724870216)) (node (lf 12282355879) (lf 68725718491165) (lf 3457381) (lf 12282355879)) (node (lf 132503030849709) (lf 1925227) (lf 15436144742) (lf 132503030849709))))) (node (node (node (node (lf 1335429) (lf 11879686289) (lf 15906726059) (lf 17046683655)) (node (lf 14026940557) (lf 140200686117039) (lf 1040503) (lf 1015860)) (node (lf 2080595991) (lf 1053962173398220994) (lf 3195163) (lf 139651399532616)) (node (lf 127005875364007) (lf 105784551419033653416149022) (lf 3244399) (lf 127005875364007))) (node (node (lf 13221601413) (lf 169328347856932) (lf 132507057873069) (lf 15435874328)) (node (lf 29139004465171) (lf 12953575601) (lf 1711436586065690716) (lf 105565599039546)) (node (lf 35736342749209) (lf 1712335) (lf 3178801) (lf 139652339056726)) (node (lf 129205167055019) (lf 123709957996704) (lf 3506553) (lf 129205167055019))) (node (node (lf 13490004101) (lf 11585104751532957909018) (lf 140203907735787) (lf 126454307012636)) (node (lf 1677910037) (lf 11953832472922519257092) (lf 1153061708313116862) (lf 13893107776)) (node (lf 864779649745649808) (lf 1605780) (lf 3375425) (lf 864779649745649808)) (node (lf 3288719403) (lf 13134568226422340206628) (lf 3539327) (lf 3288719403))) (node (node (lf 647199) (lf 69823350956091) (lf 13577312604388730732592) (lf 126455380754476)) (node (lf 981886983952621714) (lf 1044949476249747592) (lf 3416479) (lf 1597540)) (node (lf 55528894341157) (lf 6376104027) (lf 3490135) (lf 55528894341157)) (node (lf 8781505959783715651750) (lf 62129454243941) (lf 1105987) (lf 8781505959783715651750)))) (node (node (node (lf 1597587) (lf 132503030833297) (lf 68727060930667) (lf 426008)) (node (lf 7674638256168252833928) (lf 140200551866551) (lf 8523800679) (lf 12214362166)) (node (lf 6375858207) (lf 7315497029) (lf 3391773) (lf 819279)) (node (lf 1044931881714614408) (lf 140202833862871) (lf 3441009) (lf 1044931881714614408))) (node (node (lf 7231862348606289805445) (lf 169328347742228) (lf 130307833036972) (lf 94568469331996)) (node (lf 10182728842672787832836) (lf 17248559265) (lf 208915598770268) (lf 12482895930)) (node (lf 35736342732817) (lf 62128917192777) (lf 3391797) (lf 15033401440)) (node (lf 1417261) (lf 140752589553824) (lf 3375485) (lf 1417261))) (node (node (lf 95117487743109) (lf 104466222637210) (lf 140203907735727) (lf 11543150636)) (node (lf 1269787) (lf 918844288368394372) (lf 141304358772929) (lf 126456722931776)) (node (lf 2617548835) (lf 14899929286) (lf 3547567) (lf 2617548835)) (node (lf 3154468903) (lf 1892455) (lf 10470088732) (lf 3154468903))) (node (node (lf 1433745) (lf 69823350956079) (lf 8892402629997261095088) (lf 12214255668)) (node (lf 10478164982626875768844) (lf 876621) (lf 3211529) (lf 16107724912)) (node (lf 11611185285) (lf 6376087579) (lf 3244383) (lf 11611185285)) (node (lf 35737416605713) (lf 7584161893) (lf 14362001415) (lf 35737416605713)))) (node (node (node (lf 2483101701) (lf 132504104607889) (lf 62129722662989) (lf 548888)) (node (lf 5570207763) (lf 140200551833759) (lf 7986667575) (lf 13893025846)) (node (lf 14966595743) (lf 15906480325) (lf 3227941) (lf 1015887)) (node (lf 58827831877675) (lf 140202699579551) (lf 3391859) (lf 58827831877675))) (node (node (lf 319495) (lf 11437512784544503578646) (lf 69826572574827) (lf 105563585773596)) (node (lf 1237015) (lf 581699) (lf 14093884496544902398014) (lf 12483067962)) (node (lf 87046200935750735069642768) (lf 132505178579089) (lf 3359031) (lf 1015908)) (node (lf 130304007577771) (lf 106993846205060452603936802) (lf 3473789) (lf 130304007577771))) (node (node (lf 95118293049477) (lf 106115557187757) (lf 8855513644349823500462) (lf 11543273516)) (node (lf 102815008792731) (lf 127008023060679) (lf 3162371) (lf 13422362691)) (node (lf 2886000675) (lf 122060220711062) (lf 3227975) (lf 2886000675)) (node (lf 7449468967) (lf 108203214755541699262988326) (lf 1105972) (lf 7449468967))) (node (node (lf 927837191354318982) (lf 69823216705567) (lf 1007735) (lf 1597492)) (node (lf 846764701413228692) (lf 876635) (lf 3260687) (lf 17047249022)) (node (lf 10846928735012479320070) (lf 68725718605853) (lf 3342691) (lf 10846928735012479320070)) (node (lf 11216124826914795126800) (lf 16175145191) (lf 819207) (lf 11216124826914795126800)))) (node (node (node (lf 78582687194285503361908741) (lf 3557187603) (lf 68726792429645) (lf 1695768)) (node (lf 10403111059) (lf 175926223028272) (lf 8389615707) (lf 126456051843126)) (node (lf 14966579351) (lf 663631) (lf 3326247) (lf 14362116182)) (node (lf 129204361732267) (lf 6510321697) (lf 3408249) (lf 129204361732267))) (node (node (lf 1630343) (lf 1581239) (lf 69826438291503) (lf 13892812828)) (node (lf 84023517546408279781031942) (lf 1630403) (lf 140203773386943) (lf 139650460008506)) (node (lf 106113677893777) (lf 132506252353681) (lf 3359035) (lf 139653412798566)) (node (lf 8707709976289488486564) (lf 59930162520101) (lf 3383707) (lf 8707709976289488486564))) (node (node (lf 774704907479523460) (lf 1564735) (lf 62129856946225) (lf 13892943916)) (node (lf 102815008776339) (lf 1646665) (lf 3285391) (lf 14362894422)) (node (lf 1351717) (lf 794697) (lf 3293515) (lf 1351717)) (node (lf 16040452267) (lf 127558852591782) (lf 12483354682) (lf 16040452267))) (node (node (lf 3288604689) (lf 106115691405487) (lf 1007667) (lf 15033172020)) (node (lf 2214846491) (lf 1925325) (lf 3408153) (lf 13422592072)) (node (lf 15503581351) (lf 12839366271999406604316) (lf 3359079) (lf 15503581351)) (node (lf 12953460911) (lf 7449976939) (lf 16107044871) (lf 12953460911))))))
set_option maxRecDepth 524288 in
private def p2292801 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16cc278401f8aea007a2afc5750acd13d62c98590890b166424244f18b2e12121dbc577076d0d162b1834489d715941a242f98abe0be2035c4f100d5138627a806a803f13ac00f400389c2000a05dc0350175156619285588223096c3ed407580ea044221dc49508751d3e1f487e285bb0afc16e44fb84421f5a221c3f10e9d05de01b817682f300dc0bc434585720d121dbc2bb076d11061928442870f0c9422042c786460e1a021c2b5058d00ce019804285ab00e416a40bf806a02fa22cc3f71035115e19584fa818b00f4062432d865a115a1ccc32b07310b3e15e82ce85b30afc16c42db865a11620d5c2bf05b5012e0ef81aa807700ec025409f807a027a427c33b00ed1f8621c83b107a916fe16b83d889ef13dc03544fd80061f8427e45bd82fe079a171c2e307bd136626c800288bb16fc22e85bc8a9f10340df45438a9e150a426c52d0a7f16fc29f47af81161eba425c481078d135e001816b09ae16ac28a4849871e211e19c83a48b2b16fc2ca41fd841e07f403b484583420932421c20700ed136e069800309b614222acc2f9088215642d6858490831e3c2ce483f84b620f60d1824c9067111c261451384b2144c4194589881a11c2289c28304b2080c06b824e875b01ac27885ab0a250c9e1958327075913de2c484f6900b121c402483b8916123434c48398f12206241bc42908e120d612b883385060ac2418c3f5089611ca417c049011d20b624d84aa8a6b123424c85a90a9e14d43b245a1893216842d185b5095d12ee24d84ba8abb121c2ae478b88661e2a415c2590c6507fe10881fe90530a5414b8076904f108420e8734904b05fc22a83da8a6302dc1a944bb8a6212ec2554823816e0e041a941ab881206aa410c16d034206f240fc1a102b9207606d80f6903705fc22683da845b086c1164819893612da40bc5ab09ae000a2a9c59b0aa5022610c80a90f09012e0448021009520561bd84aa8ac3158417c481386ba18b23c2c2290f0a0332408c40508e5203e10c82388b6f02a411445278afa0f1a24bc219044d02ee05d80b90ed5082e05e8497046d07ee10581fb00ed07d60fa852700d515f62db857c901b105425445018b461402282c70706c618b2276c4ed0a09202e2a482a089e713cc035480987620f4a403c48d0931201624686a48ab7156c17c456b825a0a822aec4890e7d137e2b582f909be1572401c05d0389140e2ba850290031dbc14f47fd806a00dc11c47f5878e1fae23e84a88eaf1d5c11344fb822e022c03b40af800602bc26b85ab09f51f9e3f3863d06c6182a3f3c7eb0fce190c1f2863f0c761fd43fd864105ae1ff4324833905ca1ffc1648307088a0f623ffc389069d1ff61f786448ff70d7430547f984da0a7a3c0c7810a7d1fde3b987de8feb191c1f486448403080403b47f383020f7a3f8c44b03020f6a3f5c7eb0fce190a3f5c7eb09311fbe1fd84748407085c10180768fdb0cf403b47eb8fd21934244848b0c8e19041c7860b06c618f416b834e8fd3121c24c47e786c2182a3f2c21b044d1f8e1d883c68fc316b426c42dd85ba0fe416c47df893612a225dc5a30b6912e625d847709711f7625182448fb701443e947698ed2089a3ecc44f040211ca3ebc49304e608da3eac47f09551f4e3e78077051b035c146824e8f9f06743e7435785ae0d5a3e8c55905f11f3e145824c8f9b0a4414980768f970e3c26247c98342094a140c27f0501044608887c3849e094c08a87c28f8f1e3c2d747c5850e0a2403b47c383ba01da287c5b30a1d1f063d2822e8f7f103423747bd874a0ebc08b81468a5f08bc273c4e70a5d1e4616b835489cf139c3c847b38936108425447758eea1eca3ddc54d05451ee625084aa8b6f164c2db47b7891a08643bf822a8f6b086411547b387620fa41e447b189121e82140c28100ed1ebe0ed811500ed1446276851083ff07fc03b45798b6615e23d1c4d1075d1dd62bc84e70b3e1e8a274c4e90b4212622a6c54d0eea12623d6c3ef09311eae16b83de8f53035427e85078b5a141a3d3c7a7040a082436847a78caa084c334477d8efa15e23d2c7550a9114862d68520871b0e341b947a387d212623d0c3eb09311e7e19c83ae8af7168c2bd46ab8d56177c009479d842611b23cdc21308e516f62de84b48f330474072479784e612da3cac06b05f213cc2d685588f271dbc15147918a920a8a2c6c5b10b1914f6276853c8f1f16fc2de478d8b46168204fc119013e03123c5c38109651e262e1853b8b4614ea3c3c4ed0a691e1629785b309fd1e0e20684a88f0316fc2d745958b2a121227cc61b06ba1bea272c06b09ca13e23bfc52f0efb139c2cf84988ef7059c1134779827a051403b47778b3a12623bac4ed0b511dce3af85b48ee3086c114415b838a070c0ad81ac8edf15242d8c5b30b6115fe2df857e8edb151c29bc5bf0a6d1dae001806b09b216b427944dd8006136e26e84da8ed314cc3b3c5930af91d9610c82288ec713b42a6476180060be426d859b0ab51d7e274853089c7000c27284e28ebb1284254475b895212643acc5b10b66167a3abc59f0eab16cc297475380d607dc293c4f10b56149a125c25b0496070a3a8c141027601da3a7c3e903021c02181c303002510ee0ba843b07a91d361ac83610c411d2e3a4873307d61cd23a4c3ef07d21cea3a3c1f1053d) (ReplayFast.packedGroup 6 0xdf444a44ff82ce1084113847f095113be10988b5089a1de41d743bd902e1544021410b8eb21f7a031c455050e130a019c613115200cc35c88bb07f20ef4031854b0f1a042a1dec48b090e1acc35f81f785ae21da031c0a900661ae445d83f900c608a43aa859f021712643ff88c080c722740b380330d7204b415082a3039607a412f80a911760fe40b4815f0bba1aa410c821f0bc61a2c2848529030208f40c780b70082033427f85030a1e169c031849907de07da019c89d02d2058c45d82df077a177435486af09120fa424c859d0b5215fc3b1878709da14444658613015204b411482a3043e178c46684d90a1213bc03180331132042c06648cb891212642d4876311960a7a44ec89d11a222ec1f283e907de1ae435d86130ffe22a61b086b48fff1ffc1ae86b28fff0ce435882d7118a0b943ff88a8913b227411748d385820d1a468c7550efe167c45ec489117a1ae2467c51b09c1035605384dc80c7018c097807b01da03bc1b580d49197122424c859d0b5215fc3b187870542049409788cd09c213742f188ca919b07340e483d4917322e435a43bd877a1af244ec0a90c250ef623e88cd09520ee41de889c919b11e424085bb0b6a1e1c3c682270776126244ec3b10d72120445e85a90b3e1e1c2bc85b1044e0efc44e48cb814e08a21e4c22709020f22464c16309b9231e0b381f6917f04fc45f48c5888a16fa461c44507b5200e104880291830fbc35d48bf827201da45ac4d1067211ca3f6c831116a1fb244ec89d095122f624c84870d7e122c35988b90d6a0e3c1a782d711771ab41b1861291730d8430948b7871e132c26048b58896130409084c291670fec23948b1829e089a457c49d082612a2456c4150fbd15f62be87de91570d9c26f40c5823e0312454c2c90d55229e2bc83c48dbf124c1ef83d902e210cc36f85ce914b0dd4451c49f0955228625584a906220dd42ad489f853e0a8c43f8269026a1e5244ec47d0789226e11782270156178a44cc4f309c213642f180a50451225e4258226912b10442ad485588662152449c26f04e21e5221ec40f087919de0f686770f2a10f624e84a8886f10f421b8794835b05bc02b81c5037a101c0d648918b6212ba447c7c70fbd22361f3848f087220223f0c3e70fc1222e1aa834f023e026c06248898dce11f41e948878afe0f4a442c167045d220e2ca852c91031a2c25086a2890b12142da487f84d604a4150487d86660c72115c1690455085606d824e84030854100487b843209b411b487986720ba2427c77f045120de1d483af0726213a1a1c47f09690d061a083430ec10cde0d4815c841f083c19b883690ef0e3c1a7445388a6130a2c6c7df0b1a1192248c4f508cd0e0e2488383096521d6254858d08c521ce2548773044d21c612380990a1b0914123840101a614342b0486f81821e42436c433096521ae37e82d70e3903fe13282a101fe091a434c1cd0ab1219e22384c08a431484279458384e612d217cc42505f2160a432c7350e52132c39c44df89be0dfa431c107048d218618f832508c5217e38786e50bee1e5242ec221046d216e09884e090b3049c15047198e320044004800f0b45215e1d48381096d1c5638a80110012003c009485582e20f52429c48d0cdd214610d82469037049c13282a08fb715b416344fd89fa02fa3ebc325064612ca3e9c2b9057616523e8c267096d1bde21c848f09651b8e3d282268d8f1b1c37146f38ee2099c37946d980121b62273c4e70ee11bce3d282a08ddf09bc13884e0826704cc09686428dd71a5c0088009001e1662373c48f087212d2355c0090d551b6e00486da8dc7004400780090b2d1b7e3c484b486a30e0416883508a47100c001c0030a46066236dc00f0022159a355c011001e1aaa36cc011001e15d2361c49304691a4612d8051037919de0f6840f0f29047607280c3023a0d4a32cc20d09a20ac231dc83d001d16462cd835d0b21186634d860986c21842302c5ab06c2166a300c74d0e3a0d7431145f98432174c11487550a7117d634983630c2113e627c835b06c618822f5c5eb0bdb188c1b186fc8bd70d842f3c35f0c35179616483310639178e10e821f09b90e36070838c8baf12bc254837706fa12742ad45d3843208da2e7c219046916ce07183008b5b205c26e85150ab6107c0b54513899a144a03ac25b0fa501c603880748027180400945ab8bea16ca2d1c6050b59166e2e585aa8b33176c2d145978bc6166a2c9c5d70b3116462f885968aef17f42c945758b9e16422b9c5f90aed15c630485748acf174c2b945458bd615c216ec32905b90c1e2f68566806300c42a242bf807e0afa159c5e705650b6619482d883570ca40d542d586420adc16a401180220c1a004c009060d003e007830680271bbc00945b38dc6004a2d6c6f3002516ae30c80128b471a44009459b8d86004a2ccc6770025165e36f80128b271bac00945918c76004a2bbc6e7002515d637b80128ae7196400945718db2004a2b3c6db002515162f2801286030c0400942bf857e004a159c2b300250bee17d8012857b0af4009452b8a8a14aa292c5450a49147e2a2851e8a1b151428642f98ae60be2001c573000515962b98570868b166c1a2451b8b36146a28bc59b0a2d155e2cd85568ac716b43e844d98b5a1362035c5ab00d512162d1848489e3)) (q (ReplayFast.packedGroup 6 0xb76245847908f61c9438f82dd08961c8c1f783e3910210542dd85b50f0e15ec11484ef07890b761f182dd07b523ae36487f506c61b12474c3630e090f761fb844b07b9239e243848b0e4e060428287ab87f21eaa1a8c0b706a12366244848b0e41186624488d9091a1864472c60111c71fd42f548e191c21cd41f8870291c30fcc1f786fe91bb03dc07d8113010a052a46dc00f001200442d548d986c21caa46bc00f00220af21e6c3cd044d23561658346919700442a2403f859602cc1a3403d807a00fc1aa48bf83560d3a440c47710190c9e3a883268653112c1ed40c5818a0d3a0ffc32903fd002e194800a8fdb0ca43f64857865222fa100c329040100261948008801f0ca4007463b865218ea0fdc32903f50046194801090530ca441447cd86521f323e2c3290f8907f619481fc84070ca41014111865204423e1c3290f8501d6194807485030ca41404077865201da3a8c3290ea1210e05982cd068d208e46983ca9043058c2d6481f82de063c0118021068d1fd61fc82d70fe512ee25d82268dc71b8c15147e384ce0a823e4c261053d1ebe28d86ee826b04d40f982a28f471e343f4478387de1c2a3bec53f0ec616c4123829f01fe12ac1b584368ef30fbc403476f882a0f9c256476b829e1daa3b4c41b0eaf0df4257470b882a076a375c1d100051b0e20e84a8842f085c11746a582c61d8234bc16f11a91a460b780250389092e110824a81ab03542ad468f812208e232cc1ef0f29187e10c826d0d85021e04385328bb71e1c3f245998ed20f1a2a7c3e90a9d144e1f485128a9f12240b385138efa1d3a195c7f90ede1f7a05cc223017208e2085c10b09310ca6194832b0c3e0d741a7870a895b12243ad432f865e118a205c29f0ede1eca11dc7a50ec908ce11d847b04650f36299875f0ece16d43fa4315904612da14cc17b103d079640382190ead076e08587e88017096c00588448367070c0de840d02be0f1a005c00b03660c543d781db03ca046c42141e584b603e20d9c1a1001606cc12d805d00a2004414087cd04a6046c03a829903c207940dd840a862b0684005825b02da1a4412981e1023601da153c4150799092e13986c2845b1d542d887d50451085e05685e28367096c06e87c8832b0a0c12640f384fe0942068c473062611b2030c06102861862030c061041a03440d9821700ba015c079819501ed03ce02b80b101e616640d08250842f03f405980b1104216620d9c0d100c208342ed86970502014407c824b01ba10a421386ea81a3034407b806101fa014434586a30cde220410685db0d2e06cc32c86188367033c10d825f0236091c03b85410a7e07743af85af044e12a40af854e81a31a2c03086a30cde086c440820d0bb61a5c05187710a5a1e3c068805111960ac412f87c50d4a201442b861881a31d7c2da852d0a7e083407c80cf049206443c181c2810f1d9c3a7406180c2034407e80870f4618620cbc21b0b3a16a42cf853f0f0e16c41248227036612a20cac0dd095a1baa068c66f01a21a9435186510146236c34e41938ebe1de2068c6510146018410b80790bb61a5c266851305621a2c440825f04361dc429685330a7e1d9c1228247032e064c0ca80cf01f2014c043869d02ce1a8c32886950bb21a3c210822d06d60a9c217840508e60f941e683c7061a0ec43ca869f01a220c41618692854f11c423a844b07ca1f8c34f40618cde237434586970bb6235c3e286a509460a9c12f88d91196028c10d87710a5a1d5429f859f048e033c07c802500c20c6c18a847507ca237e402849891bb236432886a30d3a1a5c2ed85130d4a028c33788db8842059c3fb822e91b303f446c8319068d236607e8061004e0d1a46bc8cb04260ac246ac0570389234625b81d90965069e13f81a70499232e2688618895b085412681a90b3108b62108167094208b43b984ac918b06740de48c181ba093a026c13f009a03f243dc73904da1a7241bc41f06f212ba1d6c49b0a061f7c255841f06ea1e5209bc3ad026d207e0b6881e9007124c43d47198852109c38c467781ba03ea218c1a3084e1114205442d81ba0dca17fc42d05fe10c221bc1f30ced0b0e15a82c2877b0c9421b4327864e20da1a0c2b5077906b600381ac85730ae41a047598852200a2dbc21b0b6d1b6e266875880e301b403846b187ea231232fc65f0db51aae35886aa85bb00fc16e41ab807e06aa45ec25b01fa03dc02b80db0ae122ee0ce824c9173068c12948b5811a0b9a454c773095d228e060835285b300fc16c489d82f60f6a44cc25b01b603ea44ac50311410b0e16182c50ec1205e23b84a8902b058426e47ff883a1f7a3c5c2d70b7e1e2c1a7443f891e09bc21f84b48d530c5c23a458d87ce10542c6457d882a15f435447798b6a1eca3acc2870db3113c26146a9882a0ec41f383c68c7f123c3f045df880a0b6a14ec135053a09140a881c70ed5177624d88148b4f18fc36c43e187f20b5c1f041e183ba07840ae4503893a10442544033806622e2277c0a311a500ce28180330d4e1ac42ef85a707ca0fc41f483ef0d5a1ae435d833909a213ba2d3c8bd0931140e2ee86a90d5e16a42cf87870b621af4287816302d2140c11480a709ba175c20f84110ab615461bb88a28a0711fc3ea85e30a05143e1178227014e02b423f821d0faa1374281c4a906ee) (ReplayFast.packedGroup 6 0x32c2fc4939808a1f0a46ec35d0e4905860b08165113521261ae8722861309a40f5829e80e30d74320402f90ee212418481aa800b096c0b78057118a0014166802f01fa01c403b41ad84b623720a5c14b00de081c0d6432787f60ce419343dd83020f723b9c7b90ee61dc2450c55b093e22820b0c5e302c10c2e18584de91db059c24b4161845202940b0476d85421db42a4875511d924de0a784d6864f1f64193476d85421db42e748c982d22322022c0fb010a03da017c04502de00ba36cc0770f9a1b623f7c33d0fdd1a2e10c821b0d1521262658848926b1ae42fe80750ccd102635a82610d350cb620481df0659139e0f984e692671c24499479986e21e62499c6dd0bde1e523ebc7d709361c5a44cc1d70969038607085a68ba7226402e85d290c7004c00288630d2d15de005857691e7126c2dd85c70fbe1efc25a48e791e612ca0b0c4dd0bc605841134875890e0fbc43a43438d060b5c33e42338eca14b43af85370f1e152c4738233090e0a7c150812f024a0d0c3a949318fae158c3ed8478910f221c2ce40bb846a08dc0ba81730175248e24083ca8817248c205492f81521d92496c27104de1d4a495c40704a524a6110820a88ef1f7c416831106ce11da493c7df105a22bc492c31109bd246e21184130ac1102e3d98167081616ec0f5891b0ec62162491c26f04e21ecc0b385bb12361d8c3c382a31136216a2c5c921043607dc24d85470fa6162a1dac3b507a5248609680a90de5162e10d826703ee126c2a385490a7e1e3c3aa85b1048e20643b887df0f7204241b780a50b15247e05485f8847704b4054823a923b02cc07e491b8f6607bc2dd84e10f0e226a48cc16302d2059c3aa85b104521f7c2818551043e16b248bc0b1016616aa3e0c12d01521f0415049158162004a18ac78f0a6e128c18a84fa922707b442d4911804e0b3c18b81c0921f02bc117490d87821f7a485c25b107e230430c4909816202cc2cd43e7891e0f9a2c5c3110a190fb61f683e90dfd00e601c803707ad147e11085370a7e1e3c12587dd096a075c20188e3070e147c2c54907830208f2481c0db0aed238e11084a31206092a082c2a1053e01fc082465983d61962290c1f70a41065e25081968f13124c3c448bd83ee238a3f0c25b0fc1020618f80809113123c444478984e61e2245cc00b117917e60fb85f88a27122428945d384b622e22e7c1f70ba50c660fb85ce804f0c640134905843e08a247fc12f054523e62ce85a90a6e1d8c3c3880305421d9447f8496900307c440087fe90eb126c24c859d0f1e12d424c85a90ec624143ad47e18016241a3d7c4610fbd16362b1851902f115f609388f887cf0f9c21c841509361f7c2be858d10ea16bc0f981ed063e15fc3c787e1096a00dc0a7826d0f5d232e007800911950416082813690b7049c42d490781ee03f406d80570025241622f829e92070914480c15702f10aee15a82bb078923fe080876a8f5f1ebc0bb48fd881a1d3a15bc2b705760f4a47dc09d04a9163621c858c80570084015887891f304c427948dd81b6237405047bf88661efa47bc2bb056a0f2c37243bd88360ef247ac1d507a923ce219846e8cb322bc32c43458bc60d142ca48f18aa6010a476c0c70ec922a63bd8421115121fe43f88af0cb2227a3b5c0190ba6024414f82a10b9e01fc0e4876a911310e42bf878f111123ae0b6817b031d064e0c9877a90130fa440448e7864a0c8c25c48c583f22312471c5370f1e0c542e948d9849a094c08d80e48f13128c1258789096d22e606d88b9001d234606e8008868707240e68343046908ee11d82a09123075c11a4233806a00dc1194027804e0b3a040c081026d14862508520910710543ad4521843614822ccc47f08fa1662094c5a90f0e1dc409487e4861f0c3c1a043f387e61f8a440c59f082a2242438c5850881218e0fc820700ed1f1e150829f00fe07ac09b47ab89b214640bb47a58f8e1eca094c0190436099c251859d0b5214fc3b182470fc604a414f452191061f92169c2d30c7911ee09784e4876714fc2ca824704920ecc13185210331085e10b822680b3016407e447991a2156425943f38f4a1f920c3c187051608f21f1c86310e107de1f1848903ee189a1f1c48d03ee184444088d911c60c240fb862903ee060447187ab0c3611e423d83f30c4a0f8c31548e3891607dc31048d9891a23640fb8610908f211c2624129812604a246cc1f70916238c31048b78cd60974325405380a603f230cc00900221862440c48703ee18b2434c33d1061211e1cb80768a4f149c2544805872a130230cc00f0b35157613481ed053d0a76004800f002215ca094c129053911de1ff886885bb0e5426241f785ba122424681f7047e1a7a0fbc48d05ba11dc30c855d047e07dc2fa455d847e20ea23bc2dd047e201216ec2dd0c32157446c838f069e06ac23b84cb108d11de16e84890e7a1ccc23c847b0e761d2c1f14309889622da16ec241091623ac473818105ba1fd447684330896238447488ef11e211e423b847b110210541b185bb0b6a21d42f487870af608a411383c5015602940b18309068123b6473818105ba1fd430c88b711da23c61b1870291db239c0c082dd0c320e3c264825f11da11ec47888810b761d8c3c382a1019608a2478c8e703020b743fa88ef86c61bfa476c7f511d1))) (q (q (ReplayFast.packedGroup 6 0xe842cf85b10d0616a43c3822908fe16321d0c45b0d0607dc23041978d0607dc1d0819708c31d2c24c419787421cec39e8683047e1a7c31385a90f0e1d940548647032e199c40d889d0d71065e34189430e560e8439d823f0d3e16a43c387650146189c054864702861cf42cf85b108ce03dc06785fd083a21d40cb87df08c21ae439f80d7099e07fc158446784b2097436186b88743250c39584670e7e1e7c0a18647047e1a7c39e86830c4e02a44a1835d07421cca3cfc9430e561344313879f0e15119e4a1872b08ce189a44ec9430e56050c2bb881290f302a4208841f03ee1794114822f043a05a41e0876109320ddc116859e90eb1a0c0fb845b083a1d2c3ad481b8942167c2d8858c88cf00bc233458b89421a0c10d862703ee1c4437485fb01aa162c13384990e66206c3f1829f10ea09fc09887530a7e1e3c0e941cf8c4e0d7439089430e56030c1c881ce90971dec0b384191095213e13e824c908f167c2bc83c508fa1d6a41cc16f1189204e12d8812904723242ad4577816602c42bb4813801603dc1dc89028f971f14423451f84e6147a2efc1f70b3a09fc24c406f867a01bc1fd84730bbe1fba3cbc85701e6067407881c28f03086c124434583ee0d12293c59f0b6216a43b18526894f127c1ba84a68e93128c3cb46c389421b0c33345998506133c3e5458d901a1cca230c4a109361ae4141873e873f10843ad41cf86ba0d4c39041578942123424c85990b7612a4255831104c2088411a80c90a8e14fc123824506d6073c0ab84010b1903261308221091a08d411b84a1095212ac18887c905420724230807f019204041cf8753026e154432c459984c2088424687630a7a150c3e482a1046a091407f81c900fe233c4804479848e1e0425443b980ae24721d0c49b0432123438886e907421d941dc845b0a5a1d7c29b878f0b6a140c3ef8551083e11e4498810f021a08da1dcc49b043212343b2852d0ebe1d542da859f0a0612a44168499083e0ee42cc84de8e170d8c380446786ba1c821d0c73b0e921c2a185c4990b4a13d42cf85b1083a10f43ad84af08ce127c1d0830a8fef0da427847dd9192226a3a8c6ef0542244c14f46eb81b624e236fc7b90942086c0fb843d0bca1d6c20d84df06d6092437582468bcb029448245b38b3e16c42ce84a1043607dc3dc850309520c4426f83bf0b330da42ca4583843615760fb884e805700ac313440383a600643ee8247096a100c0a880930005148e0e9801904e613ec12587dd096a02440a785228a4f15743b4846b04d62532235c43d0aa21da43ca843711fd11a616582c911ad0f3605e891e871b07dc245867c865b204c393431586ba1c7a171c3cd0b321204293423384e60c5210bc4330373128c2c141878fee1d92090c09d049d0456126832d098503d619e847281ab099c21a405f80161832015c60f024204542e580d507ca0604015860b030e0d1c1ef83db04660b8c16482e10c4a0fbc3148445089a18643a8805f074e1e7c306837108d603dc07a81b9031d061e06a8233022a03541f2802b0c16242444e8433014618ac307849b090e172c31283ef0c52113419c8751074e0e0425985c70b821e1c2d8890d045d00ae090811501aa06041f2862b0c1e172c30e86170b9203a431283f107de00ac30d86291186186423483650b7616d43c3857b042e11dc0af81670c1a082440f818f00920b8c05180b50ee2026c3098187071a01da171c2e3068d11de11782270146120441142178782104420f82170ab511a608a862b0c1e0354090818107ca189401583f10c360fbc31488c30c320ce424d84870b96187430b85c90fbe10343d983c10c1a143c104852d0f0e11bc40f878f11e610cc25982670702184c1b982990b650356315860f0936121c30e86170b9212643ad85a90b3e1e1c2d8882d062211a430585510c4a16c4287850302d2058c06a891888d3185c1e7862b086a099c309825f0b3e16c42e586250f66183412d890b0016085442182fa886b126c243859d0b52167c3c787630b62206425a829f0fbe117c23b41218242184413684870c3a185c2e488f90c1d04863078487093218440908621043218ac21a827f0c4910d613684870a6e1e3c11b8349103109fe29685af121a089a090c12105ae08ce30d83f10c490486308826d090e0d541a780b70702200c41c862a822b121c307811511ca1844136812109320f94315849b0dbd048613684870c3a185c2e488f8822b17ac16b860080bf059c1a382c1124618aa015c3f10c360fbc314833907ca03a414d85cb05920d1c43c80a3005602d4024809b0f7a11641ed807708d2179402f81af04661844483811502420e9a119c26d046509de13f88ba821309dc1238109096d0ed621a83b4929b154414f82a1024a10da4a3c21b0ef503ce12d8857033a03ca153c3ef054d248e21087b30b7616d43c3857b1246089a0d4c1a9049909d620a894683a709d412281d30969252e1fb8328929307dc3d6494783ee0fbc2cc875a8d930d7436441ad816206b23f8c3f70fe125161f4857292870d84313477d894212642ce85a90efa167a0d8c4a10b3a16a42cf853f0ec616c412280ff053e06c42544941894212643ad859d0b5214fc3b1824501fe0a7c0d8c1c703621d4a49fc10d0b9d24f614d824090b309ac42c493b91da1ca23b6c76d0192) (ReplayFast.packedGroup 6 0x1c2c2ebc30d068116361b581510f01022639786430cfe02242f986e10e1a1ca4099c0a903ee0fa424c855d0b5211fc3c388790eb50226321867f01521cbc09983dd035e1c3437085f30b1a1a6c11d87650c0217ac13582690ebe152c2da858b054611ac05b875300fa02222c6c5d70b1a0d741b185fa87bb0f7433f474b893612241f4839e8baf0fe42f543c787de12643ad859f08fa15e42d883c5078e1da42eb801d11e1198e1fc868288f710840b383e905c50f7623d869b0cc618042f586230e5e1c3437085f30e961cb4394842102ce08fc365840b0a261cc416b83dc8e971d2c39746e983b2110223dc6630dd21dac394872f04be10840b382190ef6119c3af85b50a9614cc3b3870d0dc217cc45784a9032622a423e849f0e620f2c39f830d099a158426f86cb04d609a432c847b05451dae39786630e5a1d2e394816704e91ba6397866303ee08643a5823706321ba4233872888a7114c22780d111b5119e21084668de707dc3d046e983ee1ba43b584970eaa167c37984988ed7059c39446e982e2086439786e10e5a1ba4398876b0ebe08a406386228ed7126c0fb85b50b8622642acc1f70936206425a88af105a1f7c1b383110ab11d2e29c87551276198a39fc44b09851cf622584c08e7708fc3654733847e1a6a395c71109de1dd2388c1f707d21dfc44244778b52167c3c3857908ed1bce1f787288ae30a041274403887207dc0dc831b90821e82189c4030ed50bfe0bf8076836f002c379801301621f820c3c5710da21aec3888187036e0bfc21582fd0e410aa611f86a0836f061c00987430e82126c206868505fe10ac0fb831b06260c5c3958253049e06dc14082a9011e1d6c02488e08e5702741a34721801a068400588d8830f1d0c31487411256101c42786a1060a103439080db0c921a1405481868e43004c46c800b05fd1c4639086d1049a1a14140827d0e221924059804c8e231a8438887428e43101c390831708551c861a387430e82126c203840d004218a434281f70eb60f941b1870305d20c4c21547118e82103410c87df0b761e1c1148701815218a201ec03d0f951bce01e87968dd700f437540f3807a03ca234c03d08d11b6601e86d88ccf00f433346ab807a215a100c03d040107ee01e81fa857b00f415e4301807a0c0217dc03d05f5181601e88288b3300f43e64593807a1f120fec03d03f9080e01e8202822300f40884457807a115a2c8c03d0f8501d601e8074850300f41404077807a01da0ffc03d03fd15c636886bb0ace1664181872c8acf1c8c27ec35d0c510c0e1b08628832f07dc2bb8196856700d427e40618d1a18cc03086a08063168c2c983630a8a00c40fb82bf0b221c042b8849b105a0d3c2d785b507021e3c3c684b3093210cc1f289450b7d00c601e86ab060e00c415982bd06c618142c88701068e15143798571014602d42b9840b0ace0c0c3af85b50a061c82355c49f03ee1aac25585af0b6a1e3c3c6849906c6164438083e50a8a15c44a286828d5700f4183803105660af41bb83630c0a16443808575068e15143798571014615cc205856706061d542cf8710860700f417d830106061dc4355807502220504103833b105d1c8601e830705660af41b08701068e15c405a87df01d22492388c1f709320d8c2c883e90a8a1a7c379470b8a06179427f87d5095612bc113822b093e2082380c2bf0c0a21dc2c846f3857e03160628354879f113c14384c6822b0f3c08a402f8fe200ba374c94b005d0ca6194802e8d9f0f3c45f43dd87ba00ba361c907005d1ae6475802e8d6321a4017469f8fea00ba218c431005d0d5e1ab802e85330a6401746838f1600ba1f0c3e1005d018e031802e8ccf1fb401745bf8b7e00ba323c6b1005d189e461802e8bfb21bc01745fb90d600ba22cc459005d16f62de802e8be3209401745cb906200ba2c6c7f3005d162e3c8802e8307060c017417f82fe00ba0bdc17b005d06160c2802e85af0b5c017444d889a00ba22ac455005d1146228802e888b11140174181830200ba1fbc3f7005d0fe61fc802e87eb0fd401743db87b600ba1efc3df005d0f661ec802e8aef0f3c3a5444b889600ba16dc3cf05b506ae1e781aa88cf08643bd8167010d118610282b088070404150434582aa0d12115c0ab045500f601e85f106ba172a1d0c3eb095901be29f878f0f0e01bc3b8432782ce248a0e7c4c3098a073c025824c839f00343cc824e832f1dfc4a3406f88061f92017c73d032e090436786830c4e250c39581f70e221ba42fe85fb07421cec1938647015204b4399835d0e4200bc265873f0de6102c35c8363039e199c380820106720fec037807908c21d7c3c3854b11e624b41514461825a02a42f2822f11922464377880a80df051c03b817d0516067411e825501821e641d3402f8c4e065c193835d0e42250c39583a10e7609042fe802f06c6073c3808201067201bc3de43278e66119c33383270d7215dc230432788ce0e8439d81970d9e189c4a1872b0bfa162c39f84cb064e1c2a233c3a10e761a0c0cb86cf0c4e250c39587110dd217f42fd840b02ce108439f82e309960c9c1f8870088c3090c4a1872b032e09040d7846687431a0c0cb82410c4e250c39587110dd20e842d4859f0f0e16c423080a30152191c399827509fe16cc33386b908cf24d40a0881288c3)) (q (ReplayFast.packedGroup 6 0x114e19c838e864b085c1c7419183221c4a18fc3ef0e1d067e17982f105d601a40338065063e067c1f7885e863f1c5c17982f105d601a40338065082a217a0c8c717064a0c7c387867b082a0fbc0fb819108c511363eb87a30b85103e16b834e811b0e44046838e88130c4c4334407867211d21eec31312650f3e0c586f882f705ec0dd43c7871e0e2c08b8145077b01dc10183af889a11ca1d5c415078d02ee24a80ba875309cc471439f89360e7a0e9c4a303a504262518108874f00dc3d541b9892606e21d2c4930e910e8e26683ce87370e6c26a439987360e62037c3a700dd0e4e1d5806e87230ea4037438f874a01ba1c5c3af00dd05160a2806e827704ec037413d827a01ba1c4c38900dd0cfe19f806e86770cec0374339867201ba1a5c39100dd0cf61d1806e866b0e4c0374331871601ba189c38f00dd085e19a806e84170cc40374207899601ba0a0c14100dd07e6268806e83bb133c0374143828601ba0ddc2d707bd067e0fb8861032313a42c7418b86c6187208dc11b07621c3a08dc1f70e1e0fa408d817f8afe1dda0a4c3610c39046e190832507a503ce41182f8818f0d842ee862c8113081c0fc807680df031c321872f01121b2c38686e100de1cb42f682df0e5210541e3848d0e6501be07986b50292057c1ee867f0fca14cc3b3872900de022436584cd040a188c1b186fd02361fbc47e86b082931ca403780890d96133407986b5018e190c1ee8205029219fc31181f70b6e0d8c29686fd0afe0fec024833d0d6211cc0c783e9076221520a4c06f01121b2c08dc4cd0c021b6c01e410d8f0e16da037c7290cfe01bc22d8731018e190c39780f30d6a1c3437085f302361a6c2498221094204340c885de821b086c24384a10eb615743f4841f082202b405385a90b3e1e1c2d887e50aa21a92037c7310e5e03cc35a83dd035e1b842f9872d0cfe043403782730d36046e044873a821b1cbc456872880df086c0fb84a10b5e01bc2dd40f38cfe0224365823f01e61a6c06386430c4602a410c81230aba17ac30083e502fe162c16b80b702261e140a48041116903ce04486cb07ba095c0638643040a1cbc37085f3023620d415886230e62097c13e828101521a6c03c810d01e61cb208dc0c70c86022436583dd04ae046c311823f01521a6c10c86010bd615740bf81898b16027c127417f87d21ca20b6c2d71115046e04482ab0d95043634d82190e5e07dc31180a90eca15743c383e50bd60cf447940f3893607dc3b285f90a5a1d7c3c785b5096e12d42a884a9021a0ef2063c0890d96031c35a811b07ba002c12e86ab01e6036c07888390b55046e1ee800b0d96097448b881d077216aa063c62307ba0224365825d01d208140d7872f0e1a1b842f98313047e1a6c11080c705621aac33f811b0e6205b4396860102fe1bcc0c485430b5105fe0bf845507c217aa0c4c4a10de60fac1d085a90b3e157420d840f0f0e16c405587e50f721b7c2c684de82db046c39880890d960f7412e8313018e1cbc10282b10d56188c227816d0b5e0d8c37e83fb08da10343ae416d8626046c39880890d960f7412e8205018e0ac435583cf02da067c30083dd072a236c229818b0eb105b62bf853707ba0224365820504ba0c4c06382b10d561ca408d8731089e0f3c11f869b091a1cbc11084a10b7a079c1f483b102e206242ca83d704721d640df834b084e1c741ca88da82371cbc04486cb07ba19fc11f869b044203a40d7870d0dc217cc39481dd0bbe107c208878f02d9031e1ee80c70c460224365825d062608fc34d822104be1cbc08d867f02be1f94296853704161c740fb8237016e14cc3b3878f0e5208141b182750dfa1cb41fd81bb0386103421484270e9e077446d8357072a1cc20ddc3dd00a206ec2c9846d042e1cc2063c72f023619fc0fb825f01121b2c1ee825d047e1a6c1108623040a06fc206875d0b5e16ec29b8787046e031c3b841dd83ee0884250810b0bbe0fbc0c8c3e90a3d046e12f80890d960f7411f869b04421cbc250820503220774355867f048a15043af87710146046a189c67f04361cbc0fb84a10c460f7404486cb04ba1b842f983130eba16bc2dd85b50f0e1e342f287710fca02ac0af872902c6138c3ad85eb12920fa41dd860106ba1cb432385950eb2236c1b284ea86271ca410d872f01d20f7404486cb035e1c3437085f3082a107c208872d099a1cc42ef878f0e6605b60fb816d11561d2208dc21b0e5e128412f83dd04ba03f402880f7019e046c23c824700ee10342a081dd0ebe06fc0af87e482db086c25081f70f721dcc25d85af0a6e14fc3c78522811302243114045808a164407b414b8eb611fc2ae40fb843207dc24c81e50aba16742d485370ec60c4c11b40d983ee0fc40d684988193032424c408985360f74397870d0dc20224074872901b205b40b785ab0cfe052c0fb86b501f606b41b184990dfa18041f485fc81b3022414d83dd0e161cb4104840704b6052c3ac80d8880f022433f81f70e5203a4397870d0dc21ad407d81ad093218042f583e90d3d06b62d485b30bb5052e1ee800b035a16aa07dc69b08121db206cc3dd00ae02cc34b81bd080e236c1dc80fb0cee03640a5470b8e521cbc38686e10be617ac16f867f0bf70fbc20a81f7129209d43ad85a90b3e05a40b1847d0f0e15e42d883c50bca) (ReplayFast.packedGroup 6 0x6d61b0860c82a704641b94129868e0b043ba41058a9a0a82075c21b04ce128c243859d0b5214fc3c78763025212dc0e9810480eb16a43c387630b3a14fc3f1804301d61dc2021c4a304ce2142002c7410dda17fc03a873502a616a42cf87870b62010c27f847f0936128433482e7044e08a43a186bb0d42057c051828f000a19241bd85db095d054e03a81f709320d640f140438bfe1bb403a873506be11b425584a90aa60de402181530782226c314415383ee12642ce859f0a4e17ca021c01b008501d60da81530c9218a40fb86ed0bfe1cd42bb847b093219a417385a90b3e06b435087870b621aec2f287dd0a06002c03a41b582a6192431481f70dda17fc2c885a90b3e1e1c2d885e50e6a06b43ee850309fe1aec33482e705321a8403ac075081a107c1758365036a02cc48a41b584b61f842e9813b10c501d6254847f00ea08a40a080a30fc1054e31481f70dda17fc054812d0ace16442d4859f0ec61e1c27685b10ad60a8c49785e5045e08a412f86a102a611fc36184a9016e13a40da80cd002e135a2c8c49906ba078e0f187228acf18a437685ff02661cd20dec1f7093216a43c3844d02d2058c0de44fd867601da1abc1ef03d609fa173c3570cd2086437685ff0e6a0b9c2c886bb0e821d9411380fb0146057c0b1816904be001432481bd8bb60b0a002c00b04b608540098057000a19dc38a81a3037a094406b808885cf159c0f1c3e50aee238416b858b069e047c0dd85bf03c601dc02482e706060cea1abc3030eaa167c246849909fa1c8c296853706ae200c05b860086af1d542cf848d093213f4391852d0a6e1d0c18983e50aee23840dd83570c3b05c405b85bc8c0315dc2c588e08bf709b421a405f8c26182c02f8908804b03dc01280f8865f10cc19745f98b3a1e3c29b849b090e09b430f84b5086a0f4407d45c5884217122f9c579079117b60fc879c8b8b059c17145bd83ee203a287c33f02820e2a196c3ef1095031e30380c7065a058c0b482c307de0fa431683610a1d0b0e0fb84990eb6167c23f847d093a127c2bc85b10aba0f1425780a7061a0b0c1a040c78b7a07dc37a8607082a104420f85c5018d17ae2d4859f0f0e16c422645db883e104420a81f70b8b0f0424c859f0b621544079821f014e15722dec16708420cb2063c27503ee16f43af87550b6a167c24c83e90c5a031c287c35d0a1d0cb619685bd845e02a4316432d85c60fc4383851304ea1d0c3af85b5095e0dec033832c842307fc10880d70ae116de1fd833905d116ce1fb81810c4d007619088708037007400d822e8b5b07dc1f788c9092609fc2d5c1f30f75137610d859d0b5214fc3b18787048a0a7c15087e50ee217940e381510926006426e459184c203ea2c7c3390715040e24c85a90ec6040c14f4565828201da28ec281049904f609e834b0725046e19c831301420e8c08d839287530fec3ec40bb80f202ea1b7c22109460ea4123851d06de1594163458d852e0cd4262440184c2123411084a10a8e15242a5853f0b621e34122855109561e84403840106220fa417c442b85fa0c14215457d890e2062238c1fd08e115b609e814500ed138627087788ac709b43b64561867e0e4a2afc25902860ac226ac221091a126413085a90ec61f24150807f09a9101e1fd84068ab70c4c2624543892e14cc3af87670b6a1fac1e5452783ee23241df821f0b2a025c114452386220ffc17c451f89360c6e18d86e6808b037402243c786720fd41e343bd83f2051409e83bc8a1f1414393874300cf0b5c1a783f500cd14361bc830b8086154c17541038546040c20e859f0b4a16c427a881708ca0c2c0ec846a89ef137413f406580ca2282079c06501e503ee03280fa81b3019406c40c980ca03220d6c065035913ce03285fa8267019409943ab80ca0eaa274c06510f11396032875089c30194293415780ca055a185c0650615137e03285b289ab01944a041b180ca06c2235c06508d5134e032877c8817019420544d180ca246a267c0650ec1132e03289268177019405d44bb80ca224a24ac0650af9124e032885a820b0194082448b80ca1962241c0650ea511e6032887e88eb01943e343b380ca0eca094c065025104de032813683eb01940fa43ad80ca0eb2236c06511290b0e03282c2889b0194287443780ca10da218c065113d0f8e03283e28573019415c43dd80ca14321e7c0650ddd0d36032879485f3019417c432380ca137a190c0650ac50c7e0328560860f019427242f380ca13da178c06509e501ae032806a85d701942ad427f80ca13820cfc0650b5906462ce87e883170c4c1a7414980ca15bc2b685570ac60b541da411b827a01da050c33b028a0e4a034c313071d01960a4806500d207740fc871b0e26121c18f844c80d30194034871b040e0642034c0650962134c03483e5090e1f5c2e2855f0b8216c42e387870f1e1c5c19183210cf6062c08d87df0df21c3c3d9827f078219742418219043608bc10486950d5e028c0c0829908620d1c40f830708d206ec0718709014202dc1a64069890e1132032c7170e1e0f3c032867b0316046c0cf86f90e260ce41fa80690b9611d438d840d111e1f5a034c2090cba019438b8201066a1c6c3d287d680cf0ce41c482d70c8e11a4172406585e60bc4175806900ce0194243848b07ba1c6a1e7c191079e)))) (q (q (q (ReplayFast.packedGroup 6 0x14ec2d780c8841f083c02342c5840e0c4c39e411183ee183a075c59d0f1e126c21f826f086901d603a80ea805718ac312802b0b92185c1f481110c22201c2fc860e82230f9c31485b70842011c104841f00560fa424385c90c2e0b1416f860f09320ef42d4821f043a1e1c088801b068104462e484870c2e00ac1f483bd0436184c21080470b961dd42ed81110c150b161f386290b6e1084023820900560fa416285bf004e183c2e5c421008e10341f484870b92185c1de87750436057c2ed8613038a096c30545bf80560fa42db82c50842121c2e486170c1e0ef43ba821b0bb6017c1a342c58c36121c2e4861707860b143078499077a16a42f5821f043a1e1c48745b780560fa40ed43e78c5618941f3802a88d716d4235459986b219022c8c4891011159605980b10ae5134600583b90ae602c42e943e386ea1d7c2da852d0a7e14dc10c849b04e61ee43ae84fb06f20f8a23ac41d10e50f7e30e83de860f0a7c0f788af08ea0c1c2a884d10eae0c7a245c2a1054609ac24545558672081c1c7439f8c1e0d0e1b1867906ba19f41b083430ce60e7c34484d383ba06d21cfc6810d0e0d0c339835d0cfa0d8c33c83610aaa0e7c269868503f20ce409e820303b610341c244d389361dba1cfc36106ba19f41b186790aaa1a1c24d848700ce220c34243438d0e0d0c344848706c20d7433e83630cf2134c34085550932167c2d8859d0f1e126c33a839f008e042c2068411083e105434284ab067208241fd832308de0d9c436455587d215921cfc487073d134e1a186890aaa1a021a1c35d0cfa0d8c33c836106260d3c1a184d30c6204b433c84d30c62122418986870cea1a041f483ab020a1a1412f82070989134e2448313069e0b4434386750baa1a041f483b1093216742cf857f0b620f4c219833b0ace19c425084d3101a19bc3428605040e131a2b3c59909910cee0a0833b00dd0e7e3a5839f0acb019c1f786848aab1a1c24d848706c619e41ae867d06c219d409683ab0d0a0ce403383fb07d212b424c87bb020a1034208841f0b3a167c0f482710f1e16c4237855108660c843ed84b28aa70a0c261420d841a011a12bc257008d09de12b827689fb19141f7864b082a128431881f70eb51356054888483ab076447a417783aa05da23bc13b0ac9069e0d386c488330fbc20c816703ee11dc24c44b986c2186a200c3610c490d463648614834f0d8c30a404d828602cc07b804d01ae069c03b4191917a064215cc3eb0f1e14dc21c848d063611fc444823706a212e20dac3130ab602842c94047808e193a083c56d07220e2c19a84fc808f19ac2b382b90cda011c328848d0cca041c29a80a3036a234c23241b58cd218341b0835d00d21982083c1b5020d0ae633586650936011c3288219091a195c2e885df0f1e0ae433083bd07d20fc4331865a877b177c24d87e9021616a42cf8411083e1e1c2d88227105a149c1df87f705d50ae624d80470ca2086424685d106b2041c3f4810b0b52167c208841f0f0e089c0b48163077e0ae42784107820e19541f283ef07d20fc4334865b03f20ce41de858e820f011c328848d0cd61994083866d04da126c32782190bbe14dc3c788bd0b9e20641a48660820f06d4200810688cb1eb420a83ef108d100620084650cb619940238651091a0c4c034834f099219a416882d708661eb41f783b1110d1006232865b080213543298599036a050419d8408897b22043d64409871612f40374069867201a2200c1b508ca196c08385d1008e1944332866b0cae18bc2708669091a0ce403383e9093216a43b180690cda09b42a94069840e01a21eec2070811055e1348890820f19841ae860c8133123413082210a8e14dc11b854b0f1a15242d8853f0942055c12384a90956041c04c840106d60c441ee44d58aaa193a269c4a104c2088424684d50eb6106c269456788ca196a2aac0470ca209843b6860c8aa715ac306445188a213222a6c38906a6027c1b9446586c61832231c49d093e0baa111c2230d1d020e232808308c505260a482c688830ce41c9442d87ee11ca1c2c1f9080d07d60fc81430b1d020e04181f4800717940014047847e011a1bdc3b107aa23340ea829e8417043422041cd840e172a099c33908dd04360ec81cd053d011e332860d021a193c32b85d106c20d741b186610cb6011c1c4842d069e18bc16b81330cd5011e105860d06c61994086864f0462195c2e880470cd213cc335404786c6196c1ae866106c2195c2e88067008e0b0419bc3b107d20d8c1ae81f709321dd42ce85a902d2058c2bf87870bca13642aa851905aa0f4c1c283d6808f0d74330836106c6196c03383b107d20ce41fd865503ee195c2e883470b6e0b9402382d10cd61264099859d0b52167c317857f0f0e15e405883d7035a00c40b8815f066d082e306835d0cc20d8c32d83610cca193c0fb82310cae174432f8469041619ac1a384f301460dec34f86690b3a16a42cf83e907620fec2bf87870af2157417285e5035a0874168816909b20f4c1eb8519070b075c0bb430f8bca0e9c10e88b0835b089c1e48897043a087c00d830e821b1834327866b06c60d8432986650cb607dc32b85d109e619a4086849907d20d740338660821b16a408681ac86f7193c0fb849907d20d7434f866085cf0e14191417b87f205ea0f1c2070e7d) (ReplayFast.packedGroup 6 0x19143258503044e125c13a847f0faa18cc32484a90622067c1f283f10c7a00bc0c0869f0c9a0f6c320843309660e0c173419f8fce167c2d48787045e028c2bc88d30791035632284070c9a03541f383e50c6e18c43f3859f0b6216a43c3859d0a6e18e42e683ef07e2192431e80870c9612a43ae847f0c6a08a40cf863303ee17c4194866702e2081c11188c907bd101e06a83e70fce167c2d887df0c950f9e1e0864481ab18dc31887e70c72192c32283e702d218cc2138649033e00bc31a80d50c990f9e31886370fce16a43c387650032167c2d8859d0a6e07dc31c85cd0bf603ec326864504be09a40b184270c92078c21483de833f18e42e686490c161f9c2d487870bca23242c3816902c6167c2d8864b0a060f9c0cf864d051e078a0cfc59f0b6216743c781f7093603ac3ef882d070e101c0cf44298a3623240bc8222884f1f9c2cf85b103ee18e420a880d0a061194257849f061a0c8c1af830a80eb07ec03a440786ce12ca0fdc4a304ce13720e2c28303ba15b426281fb038906be14181dd035d07ee19a81fa869b09ac1a640c9810e101a063c74501921a2406580c6881311142f640c981921a220fac14300b203f20dec1f907120e442b6834f03561162064c7450e720324063c50506c20d7439380670e720fa40fb86f508b6031c24c85350aba19342d4859f03ea1e1c2d886d5045e140c0de40c98a0a0d841ae872700ce0ec41f48209067207dc05180a90c9a07d436a858f071e0d1c24c87bb08ee0e242cf81e90af20322104c35d0e4e14141b0806703ee1bd422d81f90e8a1b5420480a30152193439c83e908f600441a384990596137c35f8209004a002c37582bc88130d840fc86d50e8a14141ae872700ce07dc37a860708b61ce41f48011093214d42ae859f066e11fc2d883c309510f9e3aa85e50eaa16c43ee83de80c30a6c10c868b105601821efc46d106e118a0d4c1c30216068c0d4437b88ee1022187c15f02dd082e1f484990b3e15e41d883c5095e1d6c186846282ef07dc1f484990b521d8c1d88176837b058c0b483b107d207dc24c859d0afe00e42d48763043e178c26c85290b0e146404a8177853e0414466807f118d0256374817707a900460fb83e90932167c2d88503076216742bf80390b521e1c3b1847b03ca1dd41178227056a006c10e80950bc606f42c380af04160dec18783d480130044004400f8c7a0d6c3204009801e0024018859a808b01141dc404789a2011a1e6c471008d0ee62e9804686071c8402340898112011a16ac83f008d0abe35c804685330a6402342ad88c2011a0e7c3b9008d06be0d781ce84ef09dc02342a9918a011a12ec697008d096e48880468017002c02342458d22011a10ac81f008d084638c8046836706cc02342099172011a102c845008d07f631d804683f707ec02341c5906a011a025c1af0095070e0fe8046838320f402341bf8f9e011a028c051008d013e02780468337066c02341a38346011a0dbc1af085d015e02b80468343068402341b5840a011a0adc15b008d06a60e08046832f070c023405d80ba011a02dc05b008d015602a8046830f06fc023416f838a011a085c427008d03ce2148046817705bc02340878412011a02cc25d008d009612d8046802718a401282d50da208fc35080130c921a1405485350eca0d8c1ae83e50a5a1c0c391853705ae0f7c2c540258c52122400986490dda17fc3a087350aee1a140548087004a0ef408587e9048a087c20f84110b3e03cc1bb822c804b009434280050da20d843a181dd05060162043c167110a209c04340598ab62122029c25f01760a02012c30303ae0aa434280130c921c0431480250e86075c0ee836306ba1c0c0da8722804b1aec11080130c9208a4296878f0a6e09cc12584fb079a02dc39183630e06162c2ae83d10371004e0cb862903ae1a1411f86a104b21d04012821900260844029804706c2157c141843e80a70a6c12c8243030e06da012c25906c2050c026802500a62342009c19703ae096431482af0026014c1b0804d11a20092029c0b300b1004e0cb81d704b20aac10a82af00260934460824f055a06a40d2871501ae028c0298076832f065c05180b10166004c156c1d70d0a08fc35082190c5215741b1835d0e061c8c2bb817a832f18a41b086bb0e820f9c02381d70d0a08fc35082190c52050c0cb82ad086a10fe3a181930e6910d621a8848832f075c0a186bb07ce011c342823f0c5203dc04f8196886b0c4c1c8419786c60d7438187230e6a065c2c543e783ae1a140fb823f0c5203a4376825d0606050c07e80f70772017404f835d0e460d1c16082cf06a61cd42c583130eea0fa426f88de85ab001434241d9904e1f7a0ebc685000a1b420cec19d008d05d60eb81d906310196087893e803b0d7c1f3816907d207dc24c859f0b6215e41d88503003a12bc1e284a70576143200ec3e903ee12642cf85b106be0d841f3850302d2058c10c859d0a6e1ff42d487870afe0d6420a841f0c2e02bc1de80650446155c293817505aa127c00e859087cf08640fb83e90932167429b87fd04c3167c2bc85a90f0e06b2122c1f707d217ac24c41c786260d4a0d8c60b017a1902064c2c108d20f142248588805700ac30a409984420984250809905421f2403f81b10192091407f81c70905032624685410a7e)) (q (ReplayFast.packedGroup 6 0xec15741298fd20fb42d988e0820f0d8c2dd8787073e02a43b28063847e1a4a025c36100960c4c031818b0356077404683910b2615b422a84c680c70d84269804b873e13e41b0835d009607dc359872509421c940948723029a1c7a025c36103ba0a0c2ad84f900c6065402581a5020d018e1b0835d073e095c12c800f01520774141855b09f21c941c6839f0292018c0834149829210741f5814a829313e409487228097012c0ca410f833a15b4156404b83ba154c0ef804b038903161cf835d06c60d84379859d0b3e15fc3c785b1021e00f40a480c506261b3a0a4c35d06c617bc36e84f30e3d043e1f5848909360c6c21c81db0dee20b415b841b06ce043c0a440c58de616742bf83eb09120d84189834f05a2026c20e85c5074211fc23e817b0aba0f4c0548433001e0cec2b3409b873e0d84189834f05ae1bcc2d487870b3a14dc1f5848906a602dc2f280c51146026c1a382c108ca17dc372869d04321d940f2823902e605d2062c36109a60c4c1cf834f05ae1bcc2d487870b3a15fc1f5848906a602dc0d78177029a031436641af873e1224168836108fe11f42ae822707a6028c054815f08660d1c00784c905960af417081e106f505de168848907d61bcc2ce857f076a167c2d885a909da1e1c0a683a109561b342fb86e50d6e106c0bb8377001e002c01f82be82ef0d8419182eb025a02a444d855d019a005c2f1414d87de220a062c39f03ee0d840a6818b018a00f4133851f0d3d053610d84a1048607dc16b83eb0f620e842c1859d082a028c3e9814d068e0b2c15f414d829a1adc0fb84990b5217dc0bb417b89421ada0bbc7870bca160c3f281758156135a08dc29b03ae0fbc1f588e102f60c5208ac49906ba0fbc38f40e187de1cda06ac335052e131a068c3e507d20eba063c33908e502ee0fb8852812b02ec154406586720732030c5390a6e16c42a38309054215ac092830680b70754087808280b324bc11d875f04d609a42a5846a809f0164007403d8a0a1d1431680c700260b7c39c86890dea181c27940338286003a017c62b0e4a24a435e401d806619c2008c3e907de112c009400f8c62182c0088649001e13f431a864507de007412f828304fa193431987fb0c82064424d864a803b035400e80110c92003c27e863504ae093a00ec00f047e027c00886490c8a1f9c2cf85790b521e1c1b0832d0022192400784fd0c6a19143f3859f0af216742bf81b504ae007432687fb0c820d4c1aa83710f320b440fe809d111a162c1a3864b0582009c18b830f054d0076008800f03ba045400e40118fce167c2d8803d0c9a0044325849b0952103404a863501a218c4017824d03460814127800f04ee0834030816f00aa15d4027805b01c201da030c63108b61f9c2d48787001e057c113823f00c100be01e864d0c96025431a8487001e0a04017838100ca07e40a2856080cb025431a800f050201e43f3859d0a6e09f4319803d0c9a192c243802f00ca173424d878f04be12d40ba86450b3e16c431c83ac81a3192c32287e70b3e16c42d4878709fe18c2008c0950c6a00f432686450fce167c2d8800f0022095a04ac64b007a19343f385cd0c7216a43c3859f0b6219143188071890e086c3f2875d07820ef2036c7e5094212a429383de807b01c42cc800f099a025408d848901a205dc31e883305ba169c0d7807300da00f208dc095001e133422588050236060439f8633091a05de3f3859d0a6e003c12f8283050a18d442e863281a30d7c0384095816e0d4c00784cd016e02544198213072a0e5c2d381af02ee112c1fb80d0835f0fec23483330fb20ba4024807682ef02dc0bb4095801e084c26687e70b3a14dc12f82830b260a1431a86330442123411a817106a60e5425f8095023605de0d583548237003c10983f701a2189c2d3409587f603d2038c7e70b3a14dc007811b0c661234038825f050618d41108237016e071c0d840718c16025418980708253133419c83a9020d025600784cd0c8a1f9c2ce857f0746131c2b684330896164404a864108820b4a08dc23f001d02560c5811b035500be3f3859d0f1e003c12f82831032193200ec1dd035e018c0e240118f66192a007c011001e1914017854f0c61004600786450842192a007c645005e0ec41f484890c6e18e431887e70b3a16a42cf857f0f0e16c4194864b05ce140c00783df114a20dc28d831f064214ac2c28011105a1f542578227082a058c0bb801d012900462e686390fce167c32285b107be15e42d487870b3a00bc1f48011094a0d7c29381ac802319143f3859f0af200bc1d883e911a60f12007c6450c621f9c2cf85b10c96140c1948579005e0ec41f486390252003c1e284af061a0c8a007c6310652192c09486450c6e1f9c2cf85b10a0616742bf802f0c72103420a841f0c920c8c18f882d0a5619340088177040e097c2ad80c9001d04a617387e70b3e16c4322802f0762122424f84ab06d213c411281288653028c32582e78c1600bc32283e90a6a18e43f385a90f0e08bc2ae847f0b9a12b4071c3c3066d037e3ef849b096a15f41b3852280ab0934127819d01c6037c03b81fd011201540b7422389120fac0f88102826f04dc0cfc16104fd00be318802f01ab1f9c2cf85b10b521e1c32584ff0c8900be31887e70b3e16c42d487870b3a1e3c0fb863901aa) (ReplayFast.packedGroup 6 0x7dc14d847f029a12a43ad81d70b5e16d42dc83f10f1e15ec1b0800700ca00f413883cf058e01f403d84b3070e0bbc00d401f8b0e17940fb82ed05ee011c25a826f04e20f3c24982a300fa01ec00dc04d02d202ac00d801e809b086410e834105660f2c11280cc808f04341c3404383ee0fa41d884ad093211fc2ce85a90b3e15742bf87870b62029401c87dd041500fe0fb83c1093216a43c385e50b3e16c42ce878f0afe0efc208841f081a0d8c003833908b6058c0b4816706ba00ec04383fb019211bc1038433007a126c0758563096a20b42598271074e0d9c1ea8930807707dc15a86dd08ca1bb4033833908f60fa424c859d0b3e15fc2bc808707f60adc3df82ba80630c4c01e400386c20bd422d85f700061adc01883e511c215dc01d800f00b21a741ae818103761c7a01dc0030d6e00c42fb849f05ea0d9422d803b03e2209c25485bb0b6a1d8c3c3878d0e8e0a8c0b0804d02620f3c01e403b91c200fc08d8565077215ca018c49f06ca07dc24c875b0b3e103420e85b1114a1544007800b004a159402383b9027600ec2b940038062000c0314031811200c401e8921001d000e133803d000616d43c683610099000e133803d0086098c17b821b094207dc2fb86e5095622941b58369011601342ce85a90a7e16543c3824902aa000a026c1f708b61264379804c80c70bdc10d84a10fca11d4296875f0eaa14fc2da859f09560dac1b48249048e14840e8815903321bcc29283b6800300c407486e500021f9403a875f0b6a10f2000c0e9094207dc22d85f70dca099c01e8043011600042ce80628117010c10d845b015615741ae88e101361c7a021c1f708b617dc37281f106c2088c081835d11c2012c38f400184c6099400084d702d6029428a851700d6124c27340018a7e098c132821b00020544021824880eb12843f283610ebe16d4255875d06220c8a021c4db01a61424285850705e612540f986e306ba0d12018c29b0062010c34e403183ee116c2fb86e5011200f403a851f0932045408d88e10bfa00fc0184089894207dc22d85f70dca1374031c6f309320d84026c11511c2012e189840e80871db4366403b81120972016c0fd001d00a60fc83c680430b2401040238f0e04da010c05d10f9005613984fb049604240e981b9074a0d241e8836e801b186c003c39f0e0a003401e80070bea123410c80150dae17a437f83ed077900560318361000e13e438285f5001a00f42b186c500461ab42a688cb0432008400a800b03261bfa011c219091a08cc2ef86fe80430d8438280070bea003401e85630d8a003c05481070a6a1f7c1f288e1081a102200ac259009a0b3c2a280b1068d003600385f500c613e41b0804b0626062c1a986c50356027c1b988cb08a2097c3b6839e800f1c1427c83610dae17a4003803d031606ac162839f0e0613cc37f4007873e1bfc3828015000e003427c806306c20b3c1a380a3011602d41a781ab030a00844a487e902521c0c1f2803b119500862d4859f0f0e16c43b884ff00161ab200ac70500c61b5c2f4839f0dfe00841a382cf002a008c465802d007a04a4014859f001e16c4054855101c500b638284f906c21b5c2f483dd09e61c0a014c0630046232c0108347059e00b401382c1073e1bfc38286d70bd204a419385a90b3e1e1c2d8807109e61ab43818025051a06a2011c021068e018c1678023005a005401382c1073e07dc37f84f90e0a0d841b2838906e60d4c1a780cf023206ac014800f01ba1ab4250821b029a1c0c162803d0bbe064c29f81f500861b12014c1f70e0a13e41b086d70bd202a41d58703058a00f419380e303861fa41f28443031d00861cf81f70dfe13e4382806306c21b5c2f480a301160d4c451834f018615140d5801500520084059800f07561c0c162803d01a2232c1b280e30fd20f942218201031d038e2d4859f0bd61e1c2d8822d02c61794281837d099d034638286d7073e1bfc0fb83ab0b661c0a045c0a3073e07dc37f84f90e0a018c1b0838106260e2401e88cb093604a42ce85a90b3e1e3c3c385b1096e1dc427f825f0d5a0b540d188fb023a0952031c70500c61b1407184f906c21bfc36b85e90116210c1cf84f30e06085c192806f040e082409184770816158c34988a3069e0afc0d5800b0306066c356815d02be0fca045c4f906c2022c0c581ab0dfe1b5c2f4839f09e60b14381408b80c61b1400784f901c60d4c1b086ff007a121c24d814d0e06085c0378113028e022c04280d101e60c74166839f0ac6248434986ad069e228c07282be81a31bfc03186c50dae17a4205839e80c70d8427c804b007a1c141cf849b090e1bfc0a68703042e07e409e838b0406050c2b6800f01a202a429a806281c71c141cf836109f20c4c01e849b090e0d2c1c086ff0dae17a4279840b0ac6052438181c301e61ab410b80e50296038c2378433096617042e185b10f1a1f7c1e087e881c70f941fb80e30eb5052e20580f30936121c0a584b3086611bc1f282610931052e17e85c70b821e1c2d8844d045e003c051884307720bea072c5e90dfe1b5c1cf840b05fa003400381a10016003c05a80e5068e095412d825f02be1f020a4c49b090e1f4410d878f0bbd00ee37f861b0dae17a417e838906e606f41a988a302321b1422c839f0402102c03b8215067e0b3c180806f068e))) (q (q (ReplayFast.packedGroup 6 0x116c005803d10ca00ec49e400b8016000400f81eb03de07a4011873708b61b942fb801703ee0f3c24d801b02c20f94296875f0f1e16d426587df105a0d9c206836309661bfc21981328017000400f81eb03de07a401187370dca17dc00b81f7004a0a8409381370eaa1e1c2cf800a804b007c0f480230e6e00040fb854b0ec61e34005c49906c6002c1f286ff007a0ce4479401f8e6e1b942fb8001004a0a7c2a485b1001600f400f87de804b008c39b80030d6e1b942fb8001002e003c0fb804b008a0584296875f0eaa1e3c2da859f0049012e01187370dca000400b81f70a8e15242a5878f0b621e34012c49906c60d7400583e50dfe1c7c01e887b0672132c3ef882d093600941b3840d0402239a022c45b0bee0a8c0988493079e0c2401e88650d3a00ee2c6850f0db1008e1ae80010e6a07c437285f7002e07dc38f873702062384011804b0079008e40087ff00d209bc13885bb0262008a001c6e50bee00040fb800b007a07ec133849900061cd440080e0800700041b0835d0e3e002c01e85630d3a009410080030e6d0096061834b06a5002e1ae871f06c61bfc1b0804b0e6d00061b08065007a00041b0800b002207dc30186f103f60d8c4a4849906ba0164382400b802e003c000801106c21af4012800b00c6011401d85a280030d8400b800f0e6e000439a8087009a000e37285f7007a07dc0fd826709320d8c00383e5067223cc035878701961dc2000c017001e000c000804d8d6e00940058565008a15cc01dc057039e025423b4017807601341ae8016809b00ec37285f7025a02a439b836106c60d74003871f009600f402685bb0fbe22bc2a8882d06220bac0b0875f0a960a8415181ef097501363b1878705420a8c11785e504e2059402640698ffe07c43c9404b8dca17dc034804b04461cd201dc011025a07dc01d835d0f760d8c1b0800707de01661f4805880770044054836306c20d74003803b03e21c4402cc00500ce1c9201dc363000e0d741b08011025a02a40fb803b000a1c9430186f100ca019c01e83e90ac615740828499043a087c0e582710b52120c3c384ed00fa08bc0668169056500ee1b0812d0152019401d803c802f23bc38f80590e6a1cdc1b086e50bee04b405481f70672019c034803d0936158c04383fb00e614bc15185470a92152c3c787550b6208b428085e504521f7c2a8821d0a46135c2598017070214c40664073807a04b403582711242126c07481f70536072c241807900f601f403a85bb0b8e1f7c2a8882d081a0c4429182f908de12cc1fe82db070201cc0a3806e80eb02a43c384ed0a22179406680ef01da02fc1bb87a880d707dc150876311e5016639b86e50bee016434e8363000e1cdc062869e807707dc00883ef0de2180c01d406586c60d74003806500221bc430187250316012c16883e900d21d0403587b10b3a16a42cf857f0ec61e1c2bc85910bca06b4086845f1192124c151406b87620fa400886030de207dc3a087b10a26058c0b4859d0b5215fc3b187870b220f5c2f2810d074e21642d640658e6e1c7c189855501360012031c0b30162168a030c0ad014e133a01bc2170d5100d601a80370b7a1762026c81506ad011e012800e803f104c211849b0a8e15243c787550b6215f40b084ab06ce0baa00dc48709361d6c24c859f0b6212ac18885a90f0e011c13883cf00d6006c0b085690b021eec00f812d06fd011e24d84870932167c2d884ab0b521e1c3b1859d0f1e041406f856b024e04da021c49b090e09b400c85bb0b8e1f7c25584b50afa0c4406f83ff06ce010c1ce80610645010e24d848704da12d410c831902ae0f442ac401984da1d8c3c3853d0ff20a843b284970b9e0c6403f8091003204040e4814f09ed00fe136849b090e1fe4195845d0a8d00ee2d589490b521e1c3b184e50bca23241174021840e00f200fc2ed05ee109200dc19f090500461b0801106c60d7401d8006802307dc14d836106c60d74003801b081a108420f84150822075c19c804309320f941f4801f0b76171c0088087007a126c479882d004209c41b3893080430ce4032846f10da00f200fc1f7008612641f483e506c20d741b180070536006c20a81d7003e00fc19c8411083e108420687630f0e17943ee822f09d20bac065800f06ca0a8c0f4846f088a0084004404383ee0d841ae8363000e0a6c00d841503ae007c01f8411083e16742d4859f0f1e1d8c3c385790b6217943ee822f044e06b43ea858708c60bac06583e9008e0d9c15184b303d2019401e401f80ea0fa41d8817f0071006e1b08363000e0d7400d800504ea0fbc279816703b617bc04d803c8037010c1ae801b0936128401e82c503c61acc12f828f0eda1a6200dc04306ba0d8c003807508b607dc254875b0b761d8c3c385e50fba018c0088587007a007c086838705ee006a00fc4a90b761e1c03185e50fba16d42bd84ed0ec616bc3c785b9008607dc25a84b304de006c1b6801f00990046008820700ca080406a893c80eb019c2f7406383ee120423e822707761d6a00dc76309260a8412f87870bca010c0fb829b0036089c115816309c613ac026803d00c6118c03a85b50f1a25240eb836103c501d60fb8837095e078c18684650009018e24284a8809b07dc24d85950bbd006e3b18493054607a415087870bca13b42c3856f0086) (ReplayFast.packedGroup 6 0x7b41a6403584620054476852d0a6e00d43af85b50a9614cc3b3816708420c2428184af095223dc2a1849f061a0c8c2458321025e018201ec01305b200f4034804b07ee0f62034c48d04620fa424c859d0a6e00d4026835b0dad00f636e85ef0df60fc404240258672012c0348025007a115c2c74027808e017c1a38027009201d6062802c80d3012c2164061824a0bc2024c04700ea010a01dc0150076018401080490da5018601d80150da60d4403c80498026178401f8672807700ec00a804900421b4c0538012809301841a88031009201a404540618c2a005434680ab00c2008436980ad00250186055868d0c2a005436980ad00c21b42056c48d0d820d8c1d540ab815a00840558012815b1a3401d801501561b4433986d308ce069c025858f0672032c06e40ab802a00ec36980a787de1714339409587de004a046c2190efe1dea01dc03b0da5018603c86c8807700542f086c10ce600ec01f86d10f4e013401083e507d20fc402580c70d8901360fb804c807f10541f7827502c605a4161403b802a185401d86d1007e001a01dc6150ce607dc2f0841507de1eb42d4859f0f0e16c43ae86a700761a3410c822b06c609d423285a10bca058c2eb403b81c2011c0df803b00ea093c03b809500a203142cb80b30059013624c804d0b3e17ac2d8816302d2154428184cf00c2087c2ae4085891a201c29a804d03ca167c05385b11192154428182ea80fb0444309805789420532004c33900120e3a026c37d083e1682004c58f0672045c0698003010a015c026800908d203cc18e4079806203a41928079001203bc1c8808d01a501e602680f880af036c10780088087043403b403f8042163c19c80cb018a0e3c03b800300b2036c1e680f30d8d00de010858e802b100400a402580f2035a00cc02501da046200ac0ab006e1cdc34080570d3a006400a811d0c4a24bc3af85b501ee1f7c2068010802b00dc34e80190d02086439b849b00ae07dc08e8625015224bc29a852d0ebe0d7429b853f0f1e16d438f80150fbe1adc2068257002215dc45e825f0311006639b868103ee1b942fb86cd0bf2126400c8043007e16ec3d7403781561a7409986cd00f603f406780ad002203c419c840500b206dc2b6803700fa0e4a056c0ad0d3903f609986cd00f602b4067801101e2042c0798059053a15b409440cf82661b34056809f0dfe06ac1ad80ce815b1a0405687650eaa167c10c81f70e6a157447085770c4a047c08a40ad80ae1a04054862481571a0411f813080af1004055868100ae189400086cd006602b40fc80de815b1a0439b849b03ee1cd407b85af0b6a1e3c3c681150fd202b400383e50d0503de0ec8736815718941b080ab0c49037e2c78006819f03dc38f409f84260fdc04f40ab8d020004366803300f6048c1c8409f80f6046a021c04301f9015e2008681025a02ac366804f00f607e402b86b7019e09cc04f405781be1b34019804f040a015c05880b30ae5037e05582ab0d99027e31287350e6e126c340823108060d7438f819111c2162c04f80de81571a0409680aa80af011c068802d012a015a055c6cd009e00cc15686cd0156033e11f869c81571a0439b86cd006604dc35b80cf04be128410d86e50bee18941ae871f117a0e4429683810ee2089c2f28789015624da067c25f0e6e1a04250821b009e03d4028800f005a033c0518247109a08a209bc6cd0066013c09b8281055904de028800f005a02d404a80b3060615ca099c12d0d01020600081f701f6201c3dd826904d61694040849082631b34096c0010c4904a60018390824f019405a824e824700c418a411f85ae03da08ec0070c49017602e802c80af015c2b9411b809611cc19f8118815b1cd441383a080eb01d4056410d80f20432056c047015a093a08cc0f50111044e018808a8113012c0128088821b06741264109916e014402b8281040a168c04a8570820f0e7c14d800100550416003802a8207001c315410186c218aa07ec26d01f503e6018803c81ef00c41a740f580e601ac03b40f187f60ce40fc879a8013002436340ef823e054a048c58b0122103a076c3f501e903ae000834281d300c41a9400f80a2003a072c0510059038e01d808881c3011c0d08303016a094a048c11f0121023e028808e81bf0b5c0b6834f067a0342024c391011a032c03b403787f60ce403b8201009200dc17440dd840222ca06dc10b0799035e02c808881ab0ce42c783fb071e045c0018201102211a2038c5a90b3e1e1c2d8807081a703a40a3400f81f2003a068c0f7001d032e09d800e818b050400740c38272003a028c051001d015e02b800e816702cc00740bf827e003a058c0b1001d017602e800e816b037400740ad81ae003a04dc0f1001d025606d800e812312c41cc403d898200f2045c4c500790226261803c80ff131c01e407d866a00f203dc1dd007901e6148803c80eb0a4c01e4073851200f2035c287007901a614a803c80cb0a0c01e4063850a00f202cc44f00790136223803c8097112c01e4045897e00f201dc28f00790096266803c8047121c1de401f856a0c2a00dc49b0969005e24487748023084c1c2400786c6001a005c4370861001623b800e80070cc401e400183ee0004001801102ce1064002836106c60d7438287250e56019a001c361002e003c00186b70046)) (q (ReplayFast.packedGroup 6 0x3e3158005002a0fbc000829b00260b7c00586030de21a8c34387e9043216742d485a50a6e15fc3c384f50456003c1d884390c7e10ec0298173003609ec041840d082e00740af8017003e1eda00ec257036a061c0d0801d00aa23542d1401d848a04842d1401b86ba0ae4392400f800a000400a83ef0fd216a427687870b3a14dc00986870de2180c0058257090e06d41fc800f0532173c13d8279004200cc00d801c804316f40b88219045602a43da815f02c6063c010804102560332009c01302050076084802c803702c405985a28027001400a80118f060002003c0150002121c3d685a509ea16743c7857f07de105424d800b076210e428f805b0ded00160128001000e004c015801d000a004436480eb00550046000802b01d6019c339868d0d8200541f48001090e0ec43f4859d0afe00e410c8022800b0004003802b01d6004c01280070002007400286c900550016000802b01d6005403383e907620fec19c8001090e002c04386c10bc219cc02684990b3a01c42bf878f0d4e011c002825f0382009c16883d702e208f410a80c101c20afa002c001090e126c005801b096e10cc1c0806f000a05f40084027869e0b941c48468803b0004003810480230a2c0ce81e6800f004c0fc8001004a126c2438007002203c4229840d08660e0444784b2800f0074003860e803b009400981f9002a001c30d83f10b92185c000800b002a1fa40268071003a013c019861300be039414040258026000408386d30c5623a400581f906720044108838f07122372010c2f104fe136428d81790171002e1cf800b08320052005c39f0042002c0128001020e1b4c009862b002a13541b185330ece059c3828015002210343a78028804b0e7c0058101002a059c00085dd0b761e1c24b8609001308fc004400b873e002c010c01500021ecc2dd878702ce0c9c277822e80070244001840e8017004c00581010c56000408386d3005223a2005c0130002041c005862b0da607e401980de8017002c010823f0d450086000801507d2121c046400b800200261b0802a80070dc4068400180060d840108001002a002430786170b920132000c00300420004005804f002a002430786170b9207dc24c859d0b52167c3c385b1003201b4309802500ba01940278127049a068c30c4025809e030c05f80428033028c3b8805e8013002c000801507d20fc400480190c350086010862a803f02941a040198096083400c400f816e02f42c5872480170e7c00a800b0002000c0078009003d003e007801f8b8a0402007c3f1009602240398203003212e2005c003002a0e7c23d81008003002c0018015001e004c01281010842007c00080270a9e0e7a000c611000219ba013c04b004e0d84307861b07e2171200fc39f000223b410c86170b921d7c454854b0b6a0de41ba830908f1003e00a800b08320e7a005c00306c218ac00180150016003c1f8861b00260fa4025801f0c22009e0c083e10e99007e1188240801f004c043835f003e185c2e4800f009a183a007c60f0b92185c20681f7093216742d4859f04c21e1c2d8815f07be149c250800f0c25007e30781f705c612642d0875b02d2167c1bc837508fa127400f88a6801f011c0b780510091002e0128003002a116c1cd860f0b92185c1f7841503ee0134171849908ca1d6c25e800b001e05a42d2849f093a0de4308861309ea007c19780e2804b1854010c3610005002e0fb83ef0f5a053425e80fb0b52167c24f849d06f209ac3b185b10015003e171816902c607dc10d84a10eba16bc2dd853f0ec61e1c07f8135045202bc04b80930765002604a801480070024001862b001e01ec1ae81130e4900760da8020801f002407a80030c5601ec1ae8725006200d2001c009047e003c0098003001201ec00e856d00b200ec012807e803b002403d8026801f000c0048015001e00741f7803700f6095c087824c801f01ec007803d0369003e01e80208007000c00480f5028a01ec2b0800f0012018c03280150026007600e80bb00ad003e001800901ea051403d8015001e00f42b08012807b0fbc01bc5c5073d003e004807b00ca01cc07a806b028a00dc028804f03fe003c016809d01ce0c14215815a806f0cfc1c540038012018c018883b01ea0514032801500f6000c01e801d0942053401b403d802a0024001835d00c600c441d804501ea051403981ff00ca01ec34c86b30cfa12840a68013013e0cfc2398467031a023a001c2a500c600c441d804501ea051403286110c26183c250814d0026027c233800280770164078403786ba001c2c78722806b0284003402787160e4419c8025806213e2010c033009e0ac2001c20d00f60ac403980f5067e083c06d839300061862004c03b01d6183c00a862b004a184400484190b8a11ec00983e5009606041ed40098c1e172430b8027007e013400983f10042002430d40278c2e009c12180d900fa186c009803707f60ce40438021000a016423940278c26017c023804900a201d2012c62b0076009401a839e804b183c01d862b0b92185c00a8061002602640108613004e013403c83e9004a00f2013c015007618ac30b85c900c2004c010809900be009c06480d5068d009e2e486170c5600ec00a80610132009c3094061891a10541f78465029a12f4270808101f60c3424f849d03e6) (q (ReplayFast.packedGroup 3 0xfa43c786828007000c00080070055000e001800b800e185a001c003000f0d8400240038002000c24780150762002c027829b0b9218ac1f4860f036a126400380710b3e18a4309805f0af2004400780c3017e01dc140819d04a2026c0d94011836a013c08581a3032e014428e4003847e0014000800b0c56184430780030146017c00c83e30ee5000e00283590c42000c2f3400f80ba003c06840038016013c002800100060fe406180bf05fe06ea007c0b50c31001600280150022000400781070da5003e002801500220014343800f047e004a007c23f001d004e00080151292167429b86a30d7a09cc25188bd005d) (ReplayFast.packedGroup 1 0x58005000200241cf80050002121c0018015000e184431585c906b2086424d835f009a18842ef800d07ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292801 : (runProg 6 (evenMask 217) (s2292801,get4 s2292801 0) p2292801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  intro h30 h44 h58 h60 h64 h76 h84 h92 h106 h110 h122
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2292801 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u84 Z1215 84),(R u37 Z2710 37),Z3932⟩,⟨(R u7 Z343 7),Z1582,(R u57 Z2927 57),(R (R Z4028 u90 90) u114 114)⟩,⟨(R u7 Z710 7),(R u101 Z1898 101),Z3434,Z4109⟩,⟨(R u84 Z952 84),Z2382,Z3810,(R u84 Z952 84)⟩⟩,⟨⟨(R u65 Z63 65),(R u57 Z1248 57),Z2771,(R Z3952 u76 76)⟩,⟨(R (R Z436 u89 89) u105 105),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z3112 57),Z4046⟩,⟨(R u71 Z751 71),(R u37 (R u7 Z1971 7) 37),Z3519,Z4142⟩,⟨Z1054,Z2450,Z3860,Z1054⟩⟩,⟨⟨Z141,(R (R u92 (R (R Z1443 u76 76) u90 90) 92) u124 124),Z2829,Z3972⟩,⟨Z535,Z1712,(R (R Z3258 u123 123) u125 125),Z4065⟩,⟨Z799,(R u57 Z2076 57),Z3593,(R Z4163 u126 126)⟩,⟨Z1125,Z2554,Z3882,Z1125⟩⟩,⟨⟨(R Z296 u69 69),Z1554,Z2872,Z4009⟩,⟨Z641,Z1845,Z3325,Z4089⟩,⟨Z869,(R u60 (R u44 Z2242 44) 60),Z3670,Z869⟩,⟨(R u71 Z1172 71),(R Z2645 u123 123),Z3909,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u84 Z1221 84),(R u101 Z2742 101),Z3938⟩,⟨(R u71 Z365 71),Z1589,(R u60 (R u57 Z3001 57) 60),(R Z4033 u90 90)⟩,⟨(R u7 Z720 7),(R u37 Z1906 37),Z3445,Z4116⟩,⟨(R u92 (R u84 Z998 84) 92),Z2409,Z3823,(R u92 (R u84 Z998 84) 92)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2795,(R Z3956 u76 76)⟩,⟨Z452,(R u92 Z1638 92),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4051⟩,⟨Z768,(R u101 (R u71 Z1997 71) 101),Z3547,(R Z4147 u114 114)⟩,⟨Z1067,(R (R Z2484 u108 108) u110 110),Z3864,Z1067⟩⟩,⟨⟨(R u84 Z186 84),(R Z1472 u30 30),Z2836,Z3976⟩,⟨(R u44 Z553 44),(R u106 Z1749 106),(R (R Z3263 u123 123) u125 125),Z4071⟩,⟨(R Z806 u76 76),(R u44 Z2177 44),Z3615,(R Z806 u76 76)⟩,⟨(R u7 Z1135 7),(R Z2565 u58 58),(R Z3895 u76 76),(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z316 7),Z1558,Z2887,Z4013⟩,⟨Z652,(R Z1870 u108 108),Z3333,Z4093⟩,⟨Z884,(R u37 Z2281 37),Z3742,Z884⟩,⟨Z1182,(R u60 Z2649 60),Z3915,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u84 Z1225 84),Z2758,(R Z3943 u76 76)⟩,⟨(R u1 Z389 1),Z1594,(R u57 Z3011 57),Z4037⟩,⟨(R u71 Z733 71),(R u37 Z1913 37),Z3458,Z4122⟩,⟨Z1023,Z2415,Z3829,Z1023⟩⟩,⟨⟨Z88,Z1341,(R (R Z2805 u114 114) u126 126),(R Z3962 u90 90)⟩,⟨(R u106 Z473 106),Z1656,Z3211,Z4055⟩,⟨Z775,Z2048,Z3566,Z4152⟩,⟨Z1080,(R u57 Z2490 57),Z3874,Z1080⟩⟩,⟨⟨Z287,(R Z1497 u125 125),Z2843,Z4000⟩,⟨Z611,Z1765,Z3310,Z4075⟩,⟨(R u1 Z817 1),(R (R Z2218 u105 105) u108 108),Z3632,(R u1 Z817 1)⟩,⟨(R u7 Z1143 7),Z2601,Z3901,(R u7 Z1143 7)⟩⟩,⟨⟨(R u71 Z327 71),Z1563,Z2909,(R Z4018 u90 90)⟩,⟨Z680,(R u37 Z1879 37),Z3382,(R Z4099 u126 126)⟩,⟨Z917,(R u101 Z2317 101),Z3755,Z917⟩,⟨Z1197,(R u60 Z2661 60),Z3924,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1239 57),Z2766,(R Z3947 u76 76)⟩,⟨(R u1 Z398 1),Z1604,(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64),Z4042⟩,⟨(R u71 Z742 71),(R u101 Z1938 101),Z3500,(R Z4129 u126 126)⟩,⟨(R Z1046 u5 5),Z2432,Z3837,(R Z1046 u5 5)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1365 u28 28),Z2811,Z3966⟩,⟨Z496,(R u37 (R u1 Z1677 1) 37),(R Z3235 u64 64),Z4060⟩,⟨Z787,Z2054,Z3574,(R Z4157 u114 114)⟩,⟨Z1119,Z2542,Z3878,Z1119⟩⟩,⟨⟨Z291,Z1529,Z2858,Z4004⟩,⟨Z629,Z1813,Z3319,Z4080⟩,⟨(R u1 Z830 1),(R u60 (R u44 Z2229 44) 60),Z3663,(R u1 Z830 1)⟩,⟨(R u7 Z1149 7),(R (R Z2641 u113 113) u123 123),Z3905,(R u7 Z1149 7)⟩⟩,⟨⟨Z334,Z1571,(R u57 Z2920 57),(R Z4022 u90 90)⟩,⟨(R Z702 u110 110),(R u37 (R Z1888 u5 5) 37),Z3390,Z4103⟩,⟨(R Z940 u20 20),Z2343,Z3776,(R Z940 u20 20)⟩,⟨(R u84 Z1209 84),(R u84 Z2683 84),(R Z3928 u114 114),(R u84 Z1209 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1217,(R u37 Z2716 37),(R Z3935 u126 126)⟩,⟨(R u7 Z344 7),Z1583,(R u57 Z2928 57),(R Z4029 u90 90)⟩,⟨(R u7 Z713 7),(R u101 Z1899 101),Z3437,Z4110⟩,⟨Z956,Z2388,Z3816,Z956⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1251 57),Z2773,(R Z3953 u76 76)⟩,⟨Z440,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z3118 57),(R Z4048 u126 126)⟩,⟨Z758,(R u37 (R u7 Z1973 7) 37),Z3524,Z4143⟩,⟨Z1058,Z2471,Z3861,Z1058⟩⟩,⟨⟨(R Z164 u20 20),Z1447,Z2830,Z3973⟩,⟨Z538,Z1724,(R (R Z3259 u123 123) u125 125),Z4066⟩,⟨Z800,(R u57 Z2080 57),Z3596,Z4164⟩,⟨Z1126,Z2560,Z3883,Z1126⟩⟩,⟨⟨(R u7 Z304 7),Z1555,(R Z2880 u64 64),Z4010⟩,⟨Z644,Z1848,Z3327,Z4090⟩,⟨Z873,(R u60 (R u44 Z2243 44) 60),Z3701,Z873⟩,⟨(R u71 Z1174 71),(R (R Z2646 u113 113) u123 123),Z3910,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1222,(R (R Z2748 u113 113) u125 125),(R Z3939 u76 76)⟩,⟨(R u71 Z368 71),Z1590,(R u60 (R u57 Z3002 57) 60),Z4034⟩,⟨(R u7 Z722 7),(R u37 Z1907 37),Z3446,Z4117⟩,⟨(R u92 (R u84 Z1011 84) 92),Z2411,Z3825,(R u92 (R u84 Z1011 84) 92)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1312 u28 28) u58 58),(R (R Z2800 u114 114) u126 126),(R (R Z3958 u76 76) u126 126)⟩,⟨Z454,(R u92 Z1639 92),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4052⟩,⟨Z769,(R u101 (R u71 Z1999 71) 101),Z3551,Z4148⟩,⟨(R Z1072 u69 69),(R Z2485 u110 110),Z3866,(R Z1072 u69 69)⟩⟩,⟨⟨(R Z189 u76 76),Z1487,Z2837,(R Z3978 u126 126)⟩,⟨(R u44 Z559 44),(R u106 Z1753 106),Z3298,Z4072⟩,⟨(R Z809 u76 76),Z2185,Z3616,(R Z809 u76 76)⟩,⟨(R u7 Z1137 7),(R Z2566 u58 58),(R Z3896 u76 76),(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1559,Z2894,(R Z4015 u126 126)⟩,⟨Z653,(R u37 Z1873 37),Z3336,Z4094⟩,⟨(R Z887 u20 20),(R u37 Z2285 37),Z3746,(R Z887 u20 20)⟩,⟨Z1184,(R u60 Z2652 60),Z3916,Z1184⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u84 Z1226 84),Z2762,(R Z3944 u76 76)⟩,⟨(R u1 Z392 1),Z1595,(R u57 Z3012 57),Z4038⟩,⟨(R u71 Z736 71),(R u101 Z1934 101),Z3469,Z4124⟩,⟨Z1025,Z2418,Z3830,Z1025⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1362 u28 28),Z2806,Z3963⟩,⟨(R u106 Z484 106),Z1659,(R Z3232 u64 64),Z4057⟩,⟨Z777,Z2049,Z3568,(R Z4153 u114 114)⟩,⟨Z1083,(R u57 Z2493 57),Z3875,Z1083⟩⟩,⟨⟨Z288,(R (R Z1498 u89 89) u125 125),Z2847,Z4001⟩,⟨(R Z621 u5 5),Z1773,(R (R Z3312 u124 124) u126 126),(R Z4077 u126 126)⟩,⟨(R u1 Z819 1),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3635,(R u1 Z819 1)⟩,⟨(R u7 Z1145 7),Z2615,Z3902,(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 Z330 71),Z1566,Z2910,(R Z4019 u90 90)⟩,⟨Z683,(R u37 Z1880 37),Z3384,(R Z4100 u126 126)⟩,⟨Z932,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3756,Z932⟩,⟨Z1202,(R u60 Z2664 60),Z3925,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z1242 57),Z2767,(R Z3948 u76 76)⟩,⟨(R u65 Z415 65),Z1606,(R u57 Z3106 57),Z4043⟩,⟨(R u71 Z745 71),(R u101 Z1941 101),Z3501,Z4130⟩,⟨Z1050,Z2435,Z3854,Z1050⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1366 u28 28),Z2813,Z3967⟩,⟨Z499,(R u37 (R u1 Z1678 1) 37),(R Z3236 u64 64),Z4061⟩,⟨Z788,Z2055,Z3575,Z4158⟩,⟨Z1121,Z2545,Z3879,Z1121⟩⟩,⟨⟨Z292,Z1534,Z2859,Z4005⟩,⟨Z631,Z1814,Z3321,Z4083⟩,⟨(R u65 Z843 65),(R u60 (R u44 Z2231 44) 60),Z3665,(R u65 Z843 65)⟩,⟨(R u71 Z1163 71),(R (R Z2642 u113 113) u123 123),Z3906,(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 Z337 7),Z1572,(R u57 Z2922 57),(R Z4023 u90 90)⟩,⟨(R Z703 u110 110),(R u101 Z1890 101),Z3412,Z4106⟩,⟨(R u84 Z947 84),Z2345,Z3778,(R u84 Z947 84)⟩,⟨Z1210,(R u84 Z2692 84),Z3929,Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u84 Z1219 84),(R u101 Z2729 101),(R Z3936 u126 126)⟩,⟨(R u71 Z362 71),Z1586,(R (R u57 Z2929 57) u58 58),(R Z4030 u90 90)⟩,⟨(R u7 Z714 7),(R u101 Z1901 101),Z3439,(R Z4112 u126 126)⟩,⟨Z958,Z2394,Z3820,Z958⟩⟩,⟨⟨(R u65 Z66 65),Z1296,Z2776,(R (R Z3954 u76 76) u114 114)⟩,⟨Z443,(R u92 Z1633 92),Z3166,Z4049⟩,⟨Z761,(R u37 (R u7 Z1974 7) 37),Z3525,(R Z4145 u126 126)⟩,⟨Z1060,(R (R Z2482 u108 108) u110 110),Z3862,Z1060⟩⟩,⟨⟨(R u84 Z179 84),(R Z1469 u30 30),Z2833,(R Z3974 u114 114)⟩,⟨(R Z540 u76 76),Z1728,(R (R Z3260 u123 123) u125 125),Z4067⟩,⟨Z804,(R Z2086 u42 42),Z3613,(R Z4167 u126 126)⟩,⟨Z1128,(R Z2562 u58 58),Z3885,Z1128⟩⟩,⟨⟨(R u7 Z306 7),Z1556,(R Z2881 u64 64),(R Z4011 u114 114)⟩,⟨(R Z647 u69 69),(R Z1865 u108 108),Z3328,(R Z4091 u114 114)⟩,⟨Z881,Z2276,Z3706,Z881⟩,⟨(R u71 Z1175 71),Z2647,Z3912,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1223,Z2753,(R Z3941 u76 76)⟩,⟨(R u71 Z369 71),Z1591,(R u60 (R u57 Z3003 57) 60),Z4035⟩,⟨(R u7 Z723 7),(R u37 Z1910 37),Z3449,Z4118⟩,⟨(R u92 (R u84 Z1016 84) 92),Z2412,Z3827,(R u92 (R u84 Z1016 84) 92)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1313 u30 30) u58 58),(R (R Z2801 u114 114) u126 126),(R Z3959 u76 76)⟩,⟨Z457,(R u92 Z1645 92),(R (R Z3183 u30 30) u58 58),Z4053⟩,⟨Z770,(R u101 (R u71 Z2000 71) 101),Z3563,Z4149⟩,⟨(R Z1075 u69 69),(R Z2486 u108 108),Z3868,(R Z1075 u69 69)⟩⟩,⟨⟨Z284,(R (R Z1495 u89 89) u125 125),Z2839,Z3979⟩,⟨(R Z567 u28 28),(R u106 Z1756 106),Z3299,(R Z4073 u114 114)⟩,⟨Z811,Z2196,Z3619,Z811⟩,⟨(R u7 Z1139 7),(R Z2567 u58 58),Z3897,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z320 71),Z1560,Z2907,Z4016⟩,⟨(R Z673 u30 30),(R u37 Z1875 37),Z3339,Z4095⟩,⟨(R u84 Z891 84),(R u37 Z2287 37),Z3752,(R u84 Z891 84)⟩,⟨Z1191,(R u60 Z2655 60),Z3919,Z1191⟩⟩⟩,⟨⟨⟨Z35,(R u84 Z1227 84),Z2764,(R Z3945 u76 76)⟩,⟨(R u1 Z395 1),Z1597,(R u57 Z3014 57),Z4039⟩,⟨(R u71 Z739 71),(R u101 Z1935 101),Z3488,Z4125⟩,⟨Z1028,Z2420,Z3833,Z1028⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1363 u28 28),Z2807,Z3964⟩,⟨(R (R Z487 u76 76) u90 90),(R u37 (R u1 Z1666 1) 37),(R Z3233 u64 64),Z4058⟩,⟨Z778,Z2051,Z3570,(R Z4154 u114 114)⟩,⟨Z1089,(R u57 Z2499 57),Z3876,Z1089⟩⟩,⟨⟨Z289,(R (R Z1499 u89 89) u125 125),Z2850,Z4002⟩,⟨(R Z625 u5 5),Z1787,(R (R Z3316 u124 124) u126 126),Z4078⟩,⟨(R u1 Z821 1),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3644,(R u1 Z821 1)⟩,⟨(R u7 Z1146 7),Z2616,(R Z3903 u90 90),(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z331 71),Z1568,Z2911,(R Z4020 u90 90)⟩,⟨(R Z700 u110 110),(R u37 Z1882 37),Z3385,Z4101⟩,⟨Z935,Z2332,Z3763,Z935⟩,⟨(R Z1203 u20 20),Z2679,Z3926,(R Z1203 u20 20)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z1244 57),Z2768,(R Z3949 u76 76)⟩,⟨(R u65 Z418 65),Z1614,(R u57 Z3110 57),(R Z4044 u114 114)⟩,⟨(R u71 Z746 71),(R Z1957 u110 110),Z3505,Z4140⟩,⟨Z1051,(R u44 Z2436 44),Z3858,Z1051⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1393 u89 89) u123 123),Z2815,Z3968⟩,⟨Z503,(R u101 (R u65 Z1692 65) 101),Z3247,(R Z4063 u126 126)⟩,⟨Z794,Z2056,Z3579,(R Z4160 u126 126)⟩,⟨Z1123,Z2547,Z3880,Z1123⟩⟩,⟨⟨Z293,Z1540,Z2860,Z4006⟩,⟨Z635,Z1817,Z3322,Z4087⟩,⟨(R (R Z859 u89 89) u113 113),(R u60 (R u44 Z2233 44) 60),Z3666,(R (R Z859 u89 89) u113 113)⟩,⟨(R u71 Z1169 71),(R Z2643 u113 113),Z3907,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z340 7),Z1580,(R u57 Z2923 57),(R Z4026 u90 90)⟩,⟨(R Z704 u110 110),(R u101 Z1891 101),Z3424,Z4107⟩,⟨(R u84 Z948 84),Z2349,Z3780,(R u84 Z948 84)⟩,⟨Z1212,Z2700,Z3930,Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u84 Z1220 84),(R u101 Z2736 101),Z3937⟩,⟨(R u71 Z364 71),Z1588,(R u60 (R u57 Z3000 57) 60),(R (R Z4032 u90 90) u126 126)⟩,⟨(R u7 Z716 7),(R u101 (R Z1904 u69 69) 101),Z3443,Z4113⟩,⟨Z961,Z2404,Z3821,Z961⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2783,(R Z3955 u76 76)⟩,⟨Z446,(R u92 Z1637 92),(R (R Z3179 u58 58) u64 64),Z4050⟩,⟨Z764,(R u101 (R u71 Z1988 71) 101),Z3545,Z4146⟩,⟨Z1064,(R (R Z2483 u108 108) u110 110),Z3863,Z1064⟩⟩,⟨⟨(R u84 Z183 84),(R Z1470 u30 30),Z2834,Z3975⟩,⟨(R u44 Z550 44),(R Z1734 u42 42),(R Z3262 u123 123),Z4069⟩,⟨(R Z805 u76 76),(R (R (R u106 (R Z2165 u105 105) 106) u108 108) u110 110),Z3614,(R Z805 u76 76)⟩,⟨(R u7 Z1132 7),(R Z2563 u58 58),Z3886,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z315 7),Z1557,(R Z2885 u64 64),Z4012⟩,⟨(R Z651 u69 69),(R Z1869 u108 108),Z3331,(R Z4092 u114 114)⟩,⟨Z882,(R u37 Z2278 37),Z3722,Z882⟩,⟨Z1177,Z2648,Z3913,Z1177⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1224,Z2755,(R (R Z3942 u76 76) u90 90)⟩,⟨Z386,Z1592,(R u57 Z3010 57),Z4036⟩,⟨(R u7 Z725 7),(R u37 Z1911 37),Z3452,(R Z4120 u114 114)⟩,⟨(R u84 Z1019 84),Z2414,Z3828,(R u84 Z1019 84)⟩⟩,⟨⟨Z87,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2804 u114 114) u126 126),Z3961⟩,⟨(R Z462 u42 42),(R u92 Z1651 92),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4054⟩,⟨Z772,Z2028,Z3564,(R Z4151 u126 126)⟩,⟨Z1076,(R (R Z2487 u108 108) u110 110),Z3873,Z1076⟩⟩,⟨⟨Z285,(R (R Z1496 u89 89) u125 125),Z2841,(R Z3999 u90 90)⟩,⟨Z599,(R Z1761 u114 114),Z3300,Z4074⟩,⟨(R u1 Z814 1),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3620,(R u1 Z814 1)⟩,⟨(R u7 Z1141 7),Z2594,Z3898,(R u7 Z1141 7)⟩⟩,⟨⟨(R u71 Z321 71),Z1562,Z2908,(R Z4017 u90 90)⟩,⟨(R Z678 u30 30),(R u37 Z1876 37),Z3352,Z4096⟩,⟨(R u84 Z902 84),(R u37 Z2291 37),Z3753,(R u84 Z902 84)⟩,⟨Z1196,(R u60 Z2658 60),Z3923,Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1228,Z2765,(R Z3946 u76 76)⟩,⟨(R u1 Z396 1),Z1598,(R u57 Z3015 57),Z4040⟩,⟨(R u71 Z740 71),(R u101 Z1937 101),Z3491,(R Z4128 u126 126)⟩,⟨Z1032,Z2427,Z3835,Z1032⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1364 u28 28),Z2808,Z3965⟩,⟨Z493,(R u37 (R u1 Z1672 1) 37),(R Z3234 u64 64),(R Z4059 u114 114)⟩,⟨Z780,Z2053,Z3572,(R (R Z4156 u114 114) u126 126)⟩,⟨Z1106,Z2511,Z3877,Z1106⟩⟩,⟨⟨Z290,Z1528,Z2855,Z4003⟩,⟨Z628,Z1799,Z3317,Z4079⟩,⟨(R u1 Z823 1),(R (R Z2222 u105 105) u123 123),Z3645,(R u1 Z823 1)⟩,⟨(R u7 Z1148 7),Z2618,(R Z3904 u90 90),(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1569,(R u57 Z2919 57),(R Z4021 u90 90)⟩,⟨(R Z701 u110 110),(R u37 Z1885 37),Z3386,Z4102⟩,⟨(R Z938 u20 20),Z2339,Z3774,(R Z938 u20 20)⟩,⟨(R Z1205 u20 20),(R u84 Z2680 84),(R Z3927 u114 114),(R Z1205 u20 20)⟩⟩⟩,⟨⟨⟨Z61,(R u57 Z1245 57),Z2770,(R Z3950 u76 76)⟩,⟨(R u65 Z424 65),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z3111 57),Z4045⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1962 7) 37),Z3506,(R Z4141 u114 114)⟩,⟨Z1053,(R u44 Z2448 44),Z3859,Z1053⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u92 (R u84 Z1425 84) 92),Z2824,Z3970⟩,⟨Z519,(R u101 (R u65 Z1698 65) 101),Z3257,Z4064⟩,⟨Z798,Z2057,Z3589,Z4161⟩,⟨Z1124,Z2548,Z3881,Z1124⟩⟩,⟨⟨(R Z294 u69 69),Z1553,Z2863,Z4007⟩,⟨Z637,Z1818,Z3324,Z4088⟩,⟨Z864,(R u60 (R u44 Z2240 44) 60),Z3668,Z864⟩,⟨(R u71 Z1171 71),(R (R Z2644 u113 113) u123 123),Z3908,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z342 7),Z1581,(R u57 Z2925 57),(R Z4027 u90 90)⟩,⟨(R u7 Z707 7),(R u101 Z1892 101),Z3433,(R Z4108 u114 114)⟩,⟨(R u84 Z950 84),(R Z2351 u42 42),Z3784,(R u84 Z950 84)⟩,⟨(R u84 Z1213 84),(R u37 Z2703 37),Z3931,(R u84 Z1213 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292801 ok2292801)
